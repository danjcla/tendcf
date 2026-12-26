import Lean.Data.Json
import Oracle
import Oracle.StrictJson

open Lean
open Tendcf.Oracle

def die (msg : String) : IO UInt32 := do
  IO.eprintln msg
  pure 1

def readJson (path : System.FilePath) : IO Json := do
  let text ← IO.FS.readFile path
  match parseStrictJson text with
  | .ok json => pure json
  | .error err => throw <| IO.userError s!"{path}: invalid JSON: {err}"

def jsonString (json : Json) (ctx : String) : Except String String :=
  match json.getStr? with
  | .ok s => .ok s
  | .error _ => .error s!"{ctx}: expected string"

def optionalField (json : Json) (key : String) : Except String (Option Json) := do
  pure ((← json.getObj?).get? key)

def expectObject (json : Json) (ctx : String) : Except String Json :=
  match json with
  | .obj _ => .ok json
  | _ => .error s!"{ctx}: expected object"

def optionalObjectField (json : Json) (key : String) : Except String (Option Json) := do
  (← optionalField json key).mapM fun value => expectObject value key

def checkVersion (json : Json) (key : String) (expected : Nat) : Except String Unit := do
  let version ← json.getObjValAs? Nat key
  if version != expected then
    throw s!"{key} is {version}, expected {expected}"

def writerKeys (doc : Json) : Except String (List String) := do
  checkVersion doc "contract_version" 2
  let writers ← (← doc.getObjVal? "writers").getArr?
  writers.toList.mapM fun writer => do
    let _ ← expectObject writer "writer entry"
    let _ ← jsonString (← writer.getObjVal? "writer") "writer entry.writer"
    let keyJson ←
      match (← optionalField writer "prefix"), (← optionalField writer "label") with
      | some prefixKey, none => pure prefixKey
      | none, some label => pure label
      | _, _ => throw "writer entry must have exactly one of prefix or label"
    let key ← jsonString keyJson "writer key"
    if key.isEmpty then
      throw "writer key is empty"
    pure key

def goalWriterKeys (goal : Json) : Except String (List String) := do
  checkVersion goal "schema_version" 11
  let domains ← expectObject (← goal.getObjVal? "domains") "domains"
  let some supervision ← optionalObjectField domains "supervision" | return []
  let some entries ← optionalObjectField supervision "entries" | return []
  let some writers ← optionalObjectField entries "unit-writer" | return []
  (← writers.getObj?).toList.mapM fun (key, writer) => do
    let ctx := s!"unit-writer.{key}"
    let _ ← expectObject writer ctx
    let _ ← jsonString (← writer.getObjVal? "state") s!"{ctx}.state"
    let _ ← jsonString (← writer.getObjVal? "writer") s!"{ctx}.writer"
    pure key

def stringList (json : Json) : Except String (List String) := do
  let arr ← json.getArr?
  arr.toList.mapM fun item => jsonString item "list item"

def optionalStringList (json : Json) (key : String) : Except String (List String) := do
  let values ← (← optionalField json key).mapM stringList
  pure (values.getD [])

def parseRole (name : String) (json : Json) : Except String Role := do
  let main ← jsonString (← json.getObjVal? "main") "role.main"
  let backups ← optionalStringList json "backups"
  let peers ← optionalStringList json "peers"
  pure { name, main, backups, peers }

def parseRoles (json : Json) : Except String (List Role) := do
  let obj ← json.getObj?
  obj.toList.mapM fun (name, value) => parseRole name value

def parseService (json : Json) : Except String ServiceDecl := do
  let name ← jsonString (← json.getObjVal? "name") "service.name"
  let launchd ← json.getObjVal? "launchd"
  let label ← jsonString (← launchd.getObjVal? "label") "service.launchd.label"
  let hosts ← optionalStringList json "hosts"
  let role ← (← optionalField json "role").mapM fun value => jsonString value "service.role"
  let managedBy ← jsonString (← json.getObjVal? "managed_by") "service.managed_by"
  let platform ← jsonString (← json.getObjVal? "platform") "service.platform"
  pure { name, label, hosts, role, managedBy, platform }

def diagnosticMentions (diagnostics : List String) (host service role : String) : Bool :=
  let message := s!"service '{service}': host '{host}' is a backup/peer of role '{role}'; " ++
    "not rendered (only `main` receives a role-bound service in this version)"
  diagnostics.any fun line => line == message || line.endsWith (": " ++ message)

def checkWriters (path : System.FilePath) (expectOverlap : Bool) : IO Bool := do
  let doc ← readJson path
  match writerKeys doc with
  | .error err =>
    IO.eprintln s!"{path}: {err}"
    pure false
  | .ok keys =>
    let overlapped := !checkWritersOverlapFree keys
    if overlapped == expectOverlap then
      IO.println s!"writers {path}: overlap={overlapped}"
      pure true
    else
      IO.eprintln s!"{path}: overlap={overlapped}, expected {expectOverlap}"
      pure false

def checkGoal (path : System.FilePath) (expectOverlap : Bool) : IO Bool := do
  let goal ← readJson path
  match goalWriterKeys goal with
  | .error err =>
    IO.eprintln s!"{path}: {err}"
    pure false
  | .ok keys =>
    let overlapped := !checkWritersOverlapFree keys
    if overlapped == expectOverlap then
      IO.println s!"goal {path}: schema v11 writer overlap={overlapped}"
      pure true
    else
      IO.eprintln s!"{path}: writer overlap={overlapped}, expected {expectOverlap}"
      pure false

def checkPeer (path : System.FilePath) : IO Bool := do
  let doc ← readJson path
  let parsed : Except String (String × String × List String × List Role × List ServiceDecl × List String) := do
    checkVersion doc "goal_schema_version" 11
    let host ← jsonString (← doc.getObjVal? "host") "host"
    let platform ← jsonString (← doc.getObjVal? "platform") "platform"
    let diagnostics ← stringList (← doc.getObjVal? "diagnostics")
    let roles ← parseRoles (← doc.getObjVal? "roles")
    let servicesJson ← (← doc.getObjVal? "services").getArr?
    let services ← servicesJson.toList.mapM parseService
    let renderedLabels ← stringList (← doc.getObjVal? "rendered")
    pure (host, platform, diagnostics, roles, services, renderedLabels)
  match parsed with
  | .error err =>
    IO.eprintln s!"{path}: {err}"
    pure false
  | .ok (host, platform, diagnostics, roles, services, renderedLabels) =>
    -- Laws 1 and 2 compare the entire projection, including its multiplicities.
    let mut ok := checkPeerProjection host platform roles services renderedLabels
    if !ok then
      let selected := services.filter fun svc => rendered host platform svc roles
      IO.eprintln s!"{path}: rendered label projection mismatch: expected distinct {repr (selected.map ServiceDecl.label)}, got {repr renderedLabels}"
    -- Law 3 checks the diagnostic independently, even when hosts selected the service.
    for svc in services do
      if peerDiagnostic host svc roles then
        if let some role := svc.role then
          if !diagnosticMentions diagnostics host svc.name role then
            IO.eprintln s!"{path}: missing backup/peer diagnostic for {svc.name} on {host}"
            ok := false
    -- Pick E is staged. A refusal test needs the original input and compiler
    -- outcome. This command checks an observation of successful compilation.
    if ok then
      IO.println s!"peer {path}: host {host} matches select_services output law"
    pure ok

def usage : String :=
  "usage: formal-oracle writers PATH expect-clean|expect-overlap\n" ++
  "       formal-oracle goal PATH expect-clean|expect-overlap\n" ++
  "       formal-oracle peer PATH"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["writers", path, mode] =>
    let expect ←
      match mode with
      | "expect-clean" => pure false
      | "expect-overlap" => pure true
      | _ =>
        IO.eprintln usage
        return 2
    if (← checkWriters path expect) then pure 0 else pure 1
  | ["goal", path, mode] =>
    let expect ←
      match mode with
      | "expect-clean" => pure false
      | "expect-overlap" => pure true
      | _ =>
        IO.eprintln usage
        return 2
    if (← checkGoal path expect) then pure 0 else pure 1
  | ["peer", path] =>
    if (← checkPeer path) then pure 0 else pure 1
  | _ =>
    die usage

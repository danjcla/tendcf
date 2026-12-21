import Lean.Data.Json
import Oracle

open Lean
open Tendcf.Oracle

def die (msg : String) : IO UInt32 := do
  IO.eprintln msg
  pure 1

def readJson (path : System.FilePath) : IO Json := do
  let text ← IO.FS.readFile path
  match Json.parse text with
  | .ok json => pure json
  | .error err => throw <| IO.userError s!"{path}: invalid JSON: {err}"

def jsonString (json : Json) (ctx : String) : Except String String :=
  match json.getStr? with
  | .ok s => .ok s
  | .error _ => .error s!"{ctx}: expected string"

def objectField (json : Json) (key : String) : Except String Json :=
  json.getObjVal? key

def writerKeys (doc : Json) : Except String (List String) := do
  let writers ←
    match objectField doc "writers" with
    | .ok value => value.getArr?
    | .error err => .error err
  let mut keys : List String := []
  for writer in writers do
    let hasPrefix := (writer.getObjVal? "prefix").isOk
    let hasLabel := (writer.getObjVal? "label").isOk
    if hasPrefix == hasLabel then
      throw "writer entry must have exactly one of prefix or label"
    let keyJson ← if hasPrefix then writer.getObjVal? "prefix" else writer.getObjVal? "label"
    let key ← jsonString keyJson "writer key"
    if key.isEmpty then
      throw "writer key is empty"
    keys := keys.concat key
  pure keys

def goalWriterKeys (goal : Json) : Except String (List String) := do
  let version ← goal.getObjValAs? Nat "schema_version"
  if version != 11 then
    throw s!"schema_version is {version}, expected 11"
  let domains ← goal.getObjVal? "domains"
  match domains.getObjVal? "supervision" with
  | .error _ => pure []
  | .ok supervision =>
    match supervision.getObjVal? "entries" with
    | .error _ => pure []
    | .ok entries =>
      match entries.getObjVal? "unit-writer" with
      | .error _ => pure []
      | .ok writers =>
        match writers.getObj? with
        | .error err => .error err
        | .ok obj => pure (obj.toList.map (fun (k, _) => k))

def goalServices (goal : Json) : Except String (List String) := do
  let domains ← goal.getObjVal? "domains"
  match domains.getObjVal? "supervision" with
  | .error _ => pure []
  | .ok supervision =>
    match supervision.getObjVal? "entries" with
    | .error _ => pure []
    | .ok entries =>
      match entries.getObjVal? "service" with
      | .error _ => pure []
      | .ok services =>
        match services.getObj? with
        | .error err => .error err
        | .ok obj => pure (obj.toList.map (fun (k, _) => k))

def stringList (json : Json) : Except String (List String) := do
  let arr ← json.getArr?
  arr.toList.mapM fun item => jsonString item "list item"

def parseRole (name : String) (json : Json) : Except String Role := do
  let main ← jsonString (← json.getObjVal? "main") "role.main"
  let backups ←
    match json.getObjVal? "backups" with
    | .ok value => stringList value
    | .error _ => pure []
  let peers ←
    match json.getObjVal? "peers" with
    | .ok value => stringList value
    | .error _ => pure []
  pure { name, main, backups, peers }

def parseRoles (json : Json) : Except String (List Role) := do
  let obj ← json.getObj?
  obj.toList.mapM fun (name, value) => parseRole name value

def parseService (json : Json) : Except String ServiceDecl := do
  let name ← jsonString (← json.getObjVal? "name") "service.name"
  let launchd ← json.getObjVal? "launchd"
  let label ← jsonString (← launchd.getObjVal? "label") "service.launchd.label"
  let hosts ←
    match json.getObjVal? "hosts" with
    | .ok value => stringList value
    | .error _ => pure []
  let role ←
    match json.getObjVal? "role" with
    | .ok value => pure (some (← jsonString value "service.role"))
    | .error _ => pure none
  let managedBy ← jsonString (← json.getObjVal? "managed_by") "service.managed_by"
  let platform ← jsonString (← json.getObjVal? "platform") "service.platform"
  pure { name, label, hosts, role, managedBy, platform }

def diagnosticMentions (diagnostics : List String) (host service role : String) : Bool :=
  diagnostics.any fun line =>
    line.contains s!"service '{service}'" &&
    line.contains s!"host '{host}'" &&
    line.contains s!"backup/peer of role '{role}'"

def checkWriters (path : System.FilePath) (expectOverlap : Bool) : IO Bool := do
  let doc ← readJson path
  match writerKeys doc with
  | .error err =>
    IO.eprintln s!"{path}: {err}"
    pure false
  | .ok keys =>
    let overlapped := anyOverlap keys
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
    let overlapped := anyOverlap keys
    if overlapped == expectOverlap then
      IO.println s!"goal {path}: schema v11 writer overlap={overlapped}"
      pure true
    else
      IO.eprintln s!"{path}: writer overlap={overlapped}, expected {expectOverlap}"
      pure false

def checkPeer (path : System.FilePath) : IO Bool := do
  let doc ← readJson path
  let parsed : Except String (String × String × List String × List Role × List ServiceDecl × List String) := do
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
    let mut ok := true
    for svc in services do
      let want := rendered host platform svc roles
      let got := renderedLabels.contains svc.label
      if want != got then
        IO.eprintln s!"{path}: service {svc.name} rendered={got}, law expects {want}"
        ok := false
      if peerDiagnostic host svc roles then
        match svc.role with
        | none => pure ()
        | some role =>
          if !diagnosticMentions diagnostics host svc.name role then
            IO.eprintln s!"{path}: missing backup/peer diagnostic for {svc.name} on {host}"
            ok := false
          -- A diagnostic does not refuse compilation. Reaching this artifact
          -- means compilation continued. The render decision is checked above.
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

/-
Schema v11 artifact oracle.

Python remains the JSON Schema validator. This module checks two cross-field
laws on already accepted artifacts: one launchd writer per unit claim, and the
peer-collision output of `select_services`. It does not change the compiler.
-/

namespace Tendcf.Oracle

/-- Literal unit-writer overlap. Mirrors `tools/schema_lint.py` `unit_keys_overlap`.
A `.*` style key ends in `*`. Two prefixes overlap when one stem is a prefix of
the other. A prefix and an exact label overlap when the label starts with the
stem. Two exact labels overlap only when equal. `foo.service` and
`foo.service.*` stay disjoint. -/
def endsStar : List Char → Bool
  | [] => false
  | ['*'] => true
  | _ :: rest => endsStar rest

def stemChars : List Char → List Char
  | [] => []
  | ['*'] => []
  | c :: rest => c :: stemChars rest

def isPrefixChars : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | x :: xs, y :: ys => x == y && isPrefixChars xs ys

def overlapChars (a b : List Char) : Bool :=
  let aStar := endsStar a
  let bStar := endsStar b
  if aStar && bStar then
    isPrefixChars (stemChars a) (stemChars b) || isPrefixChars (stemChars b) (stemChars a)
  else if aStar then
    isPrefixChars (stemChars a) b
  else if bStar then
    isPrefixChars (stemChars b) a
  else
    a == b

def overlap (a b : String) : Bool :=
  overlapChars a.toList b.toList

theorem overlapChars_symm (a b : List Char) : overlapChars a b = overlapChars b a := by
  unfold overlapChars
  by_cases ha : endsStar a = true <;> by_cases hb : endsStar b = true
  · simp [ha, hb, Bool.or_comm]
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
    exact Bool.beq_comm

theorem overlap_symm (a b : String) : overlap a b = overlap b a :=
  overlapChars_symm a.toList b.toList

theorem overlap_exact_self (a : String) (h : endsStar a.toList = false) : overlap a a = true := by
  simp [overlap, overlapChars, h]

theorem nested_prefix_overlaps :
    overlap "com.djbclark.*" "com.djbclark.caddy.*" = true := by
  decide

theorem exact_label_under_prefix_overlaps :
    overlap "com.djbclark.*" "com.djbclark.caddy" = true := by
  decide

theorem service_and_star_are_disjoint :
    overlap "foo.service" "foo.service.*" = false := by
  decide

def anyOverlap (keys : List String) : Bool :=
  keys.zipIdx.any fun (key, i) =>
    keys.zipIdx.any fun (other, j) =>
      i < j && overlap key other

theorem disjoint_example_writers :
    anyOverlap ["com.djbclark.*", "com.tendcf.example.*", "org.tendcf.execd"] = false := by
  decide

theorem nested_writers_overlap :
    anyOverlap ["com.djbclark.*", "com.djbclark.caddy.*"] = true := by
  decide

/-- Role placement used by the peer law. -/
structure Role where
  name : String
  main : String
  backups : List String
  peers : List String
  deriving Repr

structure ServiceDecl where
  name : String
  label : String
  hosts : List String
  role : Option String
  managedBy : String
  platform : String
  deriving Repr

def backupOrPeer (host : String) (role : Role) : Bool :=
  role.backups.contains host || role.peers.contains host

/-- `select_services` appends a backup/peer diagnostic and does not refuse.
The diagnostic is independent of whether `hosts` already selected the service. -/
def peerDiagnostic (host : String) (svc : ServiceDecl) (roles : List Role) : Bool :=
  match svc.role with
  | none => false
  | some roleName =>
    match roles.find? (fun role => role.name == roleName) with
    | none => false
    | some role => role.main != host && backupOrPeer host role

/-- Output behavior of `select_services` for one service on one host.
A backup or peer that is not also listed in `hosts` is not rendered.
If that same host is listed in `hosts`, the reason is already `hosts` and the
service still renders after the diagnostic. Compilation continues either way. -/
def rendered (host platform : String) (svc : ServiceDecl) (roles : List Role) : Bool :=
  let byHosts := svc.hosts.contains host
  let byMain :=
    match svc.role with
    | none => false
    | some roleName =>
      match roles.find? (fun role => role.name == roleName) with
      | none => false
      | some role => role.main == host
  let platformOk := svc.platform == platform || svc.platform == "any"
  (byHosts || byMain) && platformOk && svc.managedBy == "cfengine"

theorem backup_without_hosts_is_not_rendered :
    rendered "vps-1" "macos"
      { name := "litellm-proxy", label := "com.djbclark.litellm", hosts := [],
        role := some "llm-gateway", managedBy := "cfengine", platform := "macos" }
      [{ name := "llm-gateway", main := "mac", backups := ["vps-1"], peers := [] }]
    = false := by
  decide

theorem backup_listed_in_hosts_still_renders :
    rendered "vps-1" "macos"
      { name := "litellm-proxy", label := "com.djbclark.litellm", hosts := ["vps-1"],
        role := some "llm-gateway", managedBy := "cfengine", platform := "macos" }
      [{ name := "llm-gateway", main := "mac", backups := ["vps-1"], peers := [] }]
    = true := by
  decide

theorem backup_diagnostic_fires_even_when_hosts_renders :
    peerDiagnostic "vps-1"
      { name := "litellm-proxy", label := "com.djbclark.litellm", hosts := ["vps-1"],
        role := some "llm-gateway", managedBy := "cfengine", platform := "macos" }
      [{ name := "llm-gateway", main := "mac", backups := ["vps-1"], peers := [] }]
    = true := by
  decide

theorem main_receives_role_bound_service :
    rendered "mac" "macos"
      { name := "litellm-proxy", label := "com.djbclark.litellm", hosts := [],
        role := some "llm-gateway", managedBy := "cfengine", platform := "macos" }
      [{ name := "llm-gateway", main := "mac", backups := ["vps-1"], peers := [] }]
    = true := by
  decide

end Tendcf.Oracle

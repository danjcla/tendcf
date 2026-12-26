/-
Schema v11 artifact oracle.

Python remains the JSON Schema validator. This module checks two cross-field
laws on decoded artifacts: one writer per unit claim and exact service
projection for a successful compiler run. Backup/peer diagnostics are modeled
separately from rendering.
-/

import Init.Data.List.Perm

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

def overlapChars (a b : List Char) : Bool :=
  let aStar := endsStar a
  let bStar := endsStar b
  if aStar && bStar then
    (stemChars a).isPrefixOf (stemChars b) || (stemChars b).isPrefixOf (stemChars a)
  else if aStar then
    (stemChars a).isPrefixOf b
  else if bStar then
    (stemChars b).isPrefixOf a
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

/-- Two claims overlap according to the literal prefix and exact-label laws. -/
def WriterClaimsOverlap (a b : String) : Prop :=
  let a := a.toList
  let b := b.toList
  if endsStar a then
    if endsStar b then
      List.IsPrefix (stemChars a) (stemChars b) ∨ List.IsPrefix (stemChars b) (stemChars a)
    else
      List.IsPrefix (stemChars a) b
  else if endsStar b then
    List.IsPrefix (stemChars b) a
  else
    a = b

private theorem overlap_iff (a b : String) : overlap a b = true ↔ WriterClaimsOverlap a b := by
  unfold overlap overlapChars WriterClaimsOverlap
  by_cases ha : endsStar a.toList = true <;> by_cases hb : endsStar b.toList = true <;>
    simp [ha, hb]

/-- Every pair of distinct list positions has disjoint claims, including
positions containing identical exact labels. -/
def WritersOverlapFree (keys : List String) : Prop :=
  keys.Pairwise fun a b => ¬ WriterClaimsOverlap a b

def checkWritersOverlapFree : List String → Bool
  | [] => true
  | key :: rest => rest.all (fun other => !overlap key other) && checkWritersOverlapFree rest

theorem checkWritersOverlapFree_sound (keys : List String) :
    checkWritersOverlapFree keys = true → WritersOverlapFree keys := by
  induction keys with
  | nil => simp [checkWritersOverlapFree, WritersOverlapFree]
  | cons key rest ih =>
    intro checked
    simp [checkWritersOverlapFree, Bool.eq_false_iff, overlap_iff] at checked
    exact List.pairwise_cons.mpr ⟨checked.1, ih checked.2⟩

theorem disjoint_example_writers :
    checkWritersOverlapFree ["com.djbclark.*", "com.tendcf.example.*", "org.tendcf.execd"] = true := by
  decide

theorem nested_writers_overlap :
    checkWritersOverlapFree ["com.djbclark.*", "com.djbclark.caddy.*"] = false := by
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

def boundRole (svc : ServiceDecl) (roles : List Role) : Option Role :=
  svc.role.bind fun roleName => roles.find? (fun role => role.name == roleName)

/-- Law 3. For a non-main backup/peer, `select_services` emits the backup/peer
diagnostic even if an explicit `hosts` match selects the service. -/
def peerDiagnostic (host : String) (svc : ServiceDecl) (roles : List Role) : Bool :=
  match boundRole svc roles with
  | none => false
  | some role => role.main != host && backupOrPeer host role

/-- Laws 1 and 2. A non-main backup/peer without an explicit `hosts` match
receives no service. An explicit match renders when platform and management
are eligible, even if the backup/peer diagnostic says "not rendered". -/
def rendered (host platform : String) (svc : ServiceDecl) (roles : List Role) : Bool :=
  let byHosts := svc.hosts.contains host
  let byMain :=
    match boundRole svc roles with
    | none => false
    | some role => role.main == host
  let platformOk := svc.platform == platform || svc.platform == "any"
  (byHosts || byMain) && platformOk && svc.managedBy == "cfengine"

def RenderEligible (host platform : String) (svc : ServiceDecl) (roles : List Role) : Prop :=
  (host ∈ svc.hosts ∨ (boundRole svc roles).map Role.main = some host) ∧
    (svc.platform = platform ∨ svc.platform = "any") ∧ svc.managedBy = "cfengine"

instance (host platform : String) (svc : ServiceDecl) (roles : List Role) :
    Decidable (RenderEligible host platform svc roles) := by
  unfold RenderEligible
  infer_instance

private theorem rendered_iff (host platform : String) (svc : ServiceDecl) (roles : List Role) :
    rendered host platform svc roles = true ↔ RenderEligible host platform svc roles := by
  cases h : boundRole svc roles <;> simp [rendered, RenderEligible, h, and_assoc]

/-- The observed artifact contains exactly the labels of the eligible services
with their multiplicities, in any order, and with no duplicate rendered labels. -/
def PeerProjectionExact (host platform : String) (roles : List Role) (services : List ServiceDecl)
    (labels : List String) : Prop :=
  let eligible := services.filter fun svc => decide (RenderEligible host platform svc roles)
  List.Perm labels (eligible.map ServiceDecl.label) ∧ labels.Nodup

def checkPeerProjection (host platform : String) (roles : List Role) (services : List ServiceDecl)
    (labels : List String) : Bool :=
  let selected := services.filter fun svc => rendered host platform svc roles
  labels.isPerm (selected.map ServiceDecl.label) && decide labels.Nodup

theorem checkPeerProjection_sound (host platform : String) (roles : List Role)
    (services : List ServiceDecl) (labels : List String) :
    checkPeerProjection host platform roles services labels = true →
      PeerProjectionExact host platform roles services labels := by
  have sameFilter :
      (services.filter fun svc => rendered host platform svc roles) =
        (services.filter fun svc => decide (RenderEligible host platform svc roles)) := by
    apply List.filter_congr
    intro svc _
    apply Bool.eq_iff_iff.mpr
    simpa using rendered_iff host platform svc roles
  simp [checkPeerProjection, PeerProjectionExact, sameFilter, List.isPerm_iff]

/- Pick E is staged. This projection models successful output today. A future
refusal test must retain original identities and binding provenance before
merging, and assert the compiler outcome for that contradictory input.
An output-only check cannot establish rejection or detect a pre-serialization
overwrite. -/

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

import GoldWatch
import GoldLateWindows
import GoldEarlyRecovery
import GoldOuterReplay

/- Read digest references before exposing a stream, using the three
   disjoint input grammars. A generic scan of every 32-byte window
   also covers these references. -/
namespace No.GoldReferences
open GoldRoleSeparation
open Encoding (Bytes)
open MerklePrefix (Pin)
variable {b : Bytes}

noncomputable def watch (bs : Bytes) : List Pin :=
  match GoldLateRoles.parse bs with
  | some a => a.refs
  | none =>
    match GoldEarlyRole.parse bs with
    | some a => [GoldEarlyRole.parent a]
    | none => GoldOuterRole.references bs

theorem late {r : GoldLateRoles.Role} (ok : GoldLateRoles.parse b = some r) :
    watch b = r.refs := by rw [watch,ok]

private theorem late_none {g : Group} (name : Issued g b) (ne : g ≠ .late) :
    GoldLateRoles.parse b = none := by
  cases h : GoldLateRoles.parse b with
  | none => rfl
  | some r =>
    obtain ⟨valid,rfl⟩ := GoldLateRoles.parse_iff.mp h
    exact False.elim (ne (unique name (GoldLateRoles.grouped valid)))

theorem early {r : GoldEarlyRole.Role} (ok : GoldEarlyRole.parse b = some r) :
    watch b = [GoldEarlyRole.parent r] := by
  have name : Issued .early b := (GoldEarlyRole.parse_iff.mp ok).2 ▸ (GoldEarlyRole.starts r).early
  rw [watch,late_none name (by decide),ok]

theorem outer {r : GoldOuterRole.Role} (ok : GoldOuterRole.read b = some r) :
    watch b = r.references := by
  obtain ⟨valid,rfl⟩ := GoldOuterRole.read_iff.mp ok
  have name := GoldOuterRole.issued valid
  have none : GoldEarlyRole.parse r.bytes = none := by
    cases h : GoldEarlyRole.parse r.bytes with
    | none => rfl
    | some role =>
      exact False.elim (distinct name (GoldEarlyRole.starts role).early (by decide)
        (GoldEarlyRole.parse_iff.mp h).2.symm)
  simp only [watch,late_none name (by decide),none,GoldOuterRole.references,ok]
  rfl

theorem reserved (bs : Bytes) :
    (watch bs).length ≤ 5 ∧ watch bs ⊆ GoldPublication.windows bs := by
  cases h : GoldLateRoles.parse bs with
  | some a =>
    have same : watch bs = GoldLateRoles.references bs := by
      rw [late h,GoldLateRoles.references,h]; rfl
    rw [same]
    exact ⟨Nat.le_trans (GoldLateRoles.bound bs) (by decide),GoldLateRoles.subset _⟩
  | none =>
    cases hit : GoldEarlyRole.parse bs with
    | some a =>
      rw [early hit,← (GoldEarlyRole.parse_iff.mp hit).2]
      refine ⟨by simp,?_⟩
      intro k member
      obtain rfl := List.mem_singleton.mp member
      exact GoldEarlyRole.parent_window a
    | none => rw [watch,h,hit]; exact GoldOuterRole.reserved _

-- Merkle traffic has a disjoint grammar. It consumes no extra
-- declarations in this monitor. MerklePrefix still tracks children.
theorem other (input : Issued .merkle b) : watch b = [] := by
  unfold watch
  cases h : GoldLateRoles.parse b with
  | some a =>
    obtain ⟨valid,rfl⟩ := GoldLateRoles.parse_iff.mp h
    exact False.elim (distinct input (GoldLateRoles.grouped valid) (by decide) rfl)
  | none =>
    cases h : GoldEarlyRole.parse b with
    | some a =>
      obtain ⟨_,rfl⟩ := GoldEarlyRole.parse_iff.mp h
      exact False.elim (distinct input (GoldEarlyRole.starts a).early (by decide) rfl)
    | none =>
      change GoldOuterRole.references b = []
      unfold GoldOuterRole.references
      cases h : GoldOuterRole.read b with
      | none => rfl
      | some a =>
        obtain ⟨valid,rfl⟩ := GoldOuterRole.read_iff.mp h
        exact False.elim (distinct input (GoldOuterRole.issued valid) (by decide) rfl)

theorem covers_outer (bs : Bytes) : GoldOuterRole.references bs ⊆ watch bs := by
  unfold GoldOuterRole.references
  cases hit : GoldOuterRole.read bs with
  | none => exact List.nil_subset _
  | some r => rw [outer hit]; exact List.Subset.refl _

theorem covers_late (bs : Bytes) : GoldLateRoles.references bs ⊆ watch bs := by
  unfold GoldLateRoles.references
  cases hit : GoldLateRoles.parse bs with
  | none => exact List.nil_subset _
  | some r => rw [late hit]; exact List.Subset.refl _

open GoldJournal GoldTyped GoldRegistry GoldPolicy GoldScript GoldWatch
open NativeWorld (Tape hashes pool)
variable {m : GoldProtocol.Mode} {P : Record.Plan} {cmd : Plan m P} {source : String}
  {support : NativeRaw.Support} {fuel D R H horizon : Nat} {z : List LinkedRetry.Stage}

noncomputable def chargedRoots (cmd : Plan m P) (z : List LinkedRetry.Stage) (ω : Tape) :=
  ((registered (registry m P) ω (script (rules m P) cmd z)).map
    fun d => (roots d).length).sum

theorem sound (parsed : TextRecord.decodePlan source = some P)
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (raw : ∀ ω ∈ pool support horizon, Raw fuel support ω cmd [] D R z)
    (limit : ∀ ω ∈ pool support horizon, chargedRoots cmd z ω ≤ H)
    (ok : ∀ ω ∈ pool support horizon,
      Available watch cmd ω z → Supplied watch parsed cmd fuel z ω) :
    GoldFiles.Bound hashes fuel m P source (offers · cmd)
      (state (program (monitor watch cmd) z)) (pool support horizon) D (R+(H+5*D)) z :=
  GoldWatch.sound watch parsed fit room raw (fun a h =>
    Nat.le_trans (cost_bound watch (fun b => (reserved b).1) (raw a h))
      (Nat.add_le_add_right (limit a h) _)) ok

#print axioms late
#print axioms early
#print axioms outer
#print axioms reserved
#print axioms other
#print axioms sound
end No.GoldReferences

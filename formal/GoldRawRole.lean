import GoldRaw
import GoldOutsideRecovery
import GoldEarlyResolve

/- Every sampled request in the zero-cap reader belongs to a unique
   BLAKE3 family. All counters share one outside family. Every other
   sampled stream has a singleton family, independent of its answer. -/
namespace No.GoldRawRole
open GoldLink GoldTyped
open GoldProtocol (Mode)
open NativeMerkle (Proper)
open NativeRaw (Support)
open GoldRaw (Key key)
open Encoding (Bytes)

variable {m : Mode} {P : Record.Plan} {hash : NativeFri.Suite}
    {fuel : Nat} {source : String} {proof : Bytes} {v : View}
    {id : Request m P} {k : Key}

def family (k : Key) : Support :=
  match k.1 with
  | .blake => (GoldOutsideRecovery.group k.2).getD [k]
  | .shake => [k]

theorem valid (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) (actual : id ∈ GoldZero.requests parsed read) :
    GoldTyped.Valid fuel id := by
  rw [GoldZero.requests,List.mem_append,List.mem_cons] at actual
  rcases actual with (rfl | late) | early
  · exact GoldOutsideRegistry.valid proper parsed read
  · obtain ⟨d,hit,rfl⟩ := List.mem_map.mp late
    have route := GoldReplay.routedGeneral parsed read
    cases m with
    | plain =>
      exact (GoldLateRegistry.plain_ready (p:=params .plain P)
        (GoldProtocol.plain route).1 rfl d hit).1
    | padded =>
      exact (GoldLateRegistry.padded_ready (p:=params .padded P)
        (GoldReplay.padded route) rfl d hit).1
  · obtain ⟨d,hit,rfl⟩ := List.mem_map.mp early
    exact GoldEarlyResolve.geometry parsed read hit

private theorem not_outside {p : PrimeField.Modulus} {pin b : Bytes}
    {t : NativeFri.Transcript p} {rot : Option GoldLateRoles.Rotation}
    {st : LinkedRetry.Stage} (parsed : GoldLateRoles.Parsed pin t rot st b) :
    GoldOutsideRecovery.group b = none := by
  cases eq : GoldOutsideRecovery.group b with
  | none => rfl
  | some xs =>
    obtain ⟨_,_,name,_⟩ := GoldOutsideRecovery.group_iff.mp eq
    obtain ⟨_,role,_,valid⟩ := parsed
    cases Option.some.inj (role.symm.trans name)
    contradiction

private theorem family_eq (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) (actual : id ∈ GoldZero.requests parsed read)
    (hit : k ∈ inputs id) : k.1 = .blake ∧ family k = inputs id := by
  rw [GoldZero.requests,List.mem_append,List.mem_cons] at actual
  rcases actual with (rfl | late) | early
  · rcases k with ⟨engine,msg⟩
    obtain ⟨rfl,_,name⟩ := GoldOutsideRecovery.group_of_valid
      (GoldOutsideRegistry.valid proper parsed read) hit
    exact ⟨rfl,by simp [family,name,inputs]⟩
  · obtain ⟨d,mem,rfl⟩ := List.mem_map.mp late
    obtain rfl : k = (.blake,d.msg) := List.mem_singleton.mp hit
    have route := GoldReplay.routedGeneral parsed read
    have lone : GoldOutsideRecovery.group d.msg = none := by
      cases m with
      | plain => exact not_outside (GoldLateRoles.plain (GoldProtocol.plain route).1 d mem)
      | padded =>
        obtain ⟨_,_,_,all⟩ := GoldLateRoles.padded (p:=params .padded P) (GoldReplay.padded route)
        exact not_outside (all d mem)
    exact ⟨rfl,by simp [family,lone,inputs,GoldLateRegistry.inputs]⟩
  · obtain ⟨d,mem,rfl⟩ := List.mem_map.mp early
    rw [inputs,GoldEarlyRole.inputs_eq] at hit ⊢
    obtain rfl := List.mem_singleton.mp hit
    have lone : GoldOutsideRecovery.group (GoldEarlyRole.message d) = none := by
      cases eq : GoldOutsideRecovery.group (GoldEarlyRole.message d) with
      | none => rfl
      | some xs =>
        obtain ⟨_,_,name,_⟩ := GoldOutsideRecovery.group_iff.mp eq
        obtain ⟨ok,same⟩ := GoldLateRoles.parse_iff.mp name
        exact False.elim (GoldRoleSeparation.distinct (GoldLateRoles.grouped ok)
          (GoldEarlyRole.recovered_input read.2.2.2.2 mem) (by decide) same)
    exact ⟨rfl,by simp [family,lone]⟩

theorem same (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) (actual : id ∈ GoldZero.requests parsed read)
    (hit : k ∈ inputs id) : family k = inputs id :=
  (family_eq proper parsed read actual hit).2

theorem blake (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) (actual : id ∈ GoldZero.requests parsed read)
    (hit : k ∈ inputs id) : k.1 = .blake :=
  (family_eq proper parsed read actual hit).1

private theorem listed {msg : Bytes} {n : Nat} {support : Support}
    (available : NativeLift.Listed support ⟨.blake,msg,n⟩) :
    (NativeJoint.Engine.blake,msg) ∈ support := by
  unfold NativeLift.Listed at available
  dsimp only at available
  cases own : NativeOwnership.owner .blake msg with
  | none => rw [own] at available; exact available rfl
  | some a =>
    rw [own] at available
    obtain ⟨ok,alg,group⟩ := NativeOwnership.canonical own
    have mem := (NativeOwnership.blake_iff ok).mp (by rw [group];exact own)
    have endMem := List.mem_of_getLast? (NativeOwnership.forced_last alg)
    rw [group] at endMem
    cases a with
    | candidate => contradiction
    | outside | weight | fri => exact available.2 _ endMem _ mem

theorem support {support : Support} {q : NativeCalls.Request}
    (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) (actual : id ∈ GoldZero.requests parsed read)
    (available : NativeLift.Listed support q) (hit : key q ∈ inputs id) :
    inputs id ⊆ support := by
  obtain ⟨engine,eq⟩ := family_eq proper parsed read actual hit
  rcases q with ⟨e,msg,n⟩
  change e = .blake at engine
  subst e
  rw [← eq]
  cases group : GoldOutsideRecovery.group msg with
  | none =>
    simp only [family,key,group,Option.getD_none]
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact listed available
  | some xs =>
    simp only [family,key,group,Option.getD_some]
    exact GoldOutsideRecovery.listed group available

#print axioms valid
#print axioms same
#print axioms blake
#print axioms support
end No.GoldRawRole

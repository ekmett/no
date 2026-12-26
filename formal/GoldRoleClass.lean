import GoldPreview
import GoldOutsideRecovery
import GoldCell

/- A shared sampled input fixes the side of the proof, including
   the distinction between an outside group and a single late draw.
   Seeing one of these groups leaves all SHAKE replies available. -/
namespace No.GoldRoleCoherence
open GoldTyped GoldLink GoldOrigin
open GoldProtocol (Mode)
open NativeMerkle (Proper)
open NativeWorld (Tape hashes xof)
open GoldReferences (watch)
open MerklePrefix (History)
open Encoding (Bytes)
variable {m : Mode} {P : Record.Plan} {source : String}
    {fuel : Nat} {proof other : Bytes} {v w : View} {x y : Tape}
    {histX histY pre : History} {i j : Request m P} {k : GoldRaw.Key}

def side : Request m P → Option Bool
  | .outside .. => some true
  | .late .. => some false
  | _ => none

def issued (b : Bytes) : Option Bool :=
  (GoldLateRoles.parse b).map fun a =>
    match a with
    | .outside .. => true
    | _ => false

theorem early_inputs (d : GoldEarlyRegistry.Descriptor (params m P)) :
    inputs (.early d : Request m P) = [(.blake,GoldEarlyRole.message d)] := by
  cases d <;> rfl

private theorem after_outside {M : PrimeField.Modulus} {t : NativeFri.Transcript M}
    {rot : Option GoldLateRoles.Rotation} {pin b : Bytes} {stage}
    (ok : GoldLateRoles.Parsed pin t rot stage b) : issued b = some false := by
  obtain ⟨a,name,_,canonical⟩ := ok
  rw [issued,name]
  cases a <;> first | rfl | contradiction

theorem classify {hash : NativeFri.Suite} (proper : Proper hash)
    (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v)
    (req : i ∈ GoldZero.requests parsed read) (mem : k ∈ inputs i) :
    k.1 = .blake ∧ issued k.2 = side i := by
  rw [GoldZero.requests,List.mem_append,List.mem_cons] at req
  rcases req with (rfl | late) | early
  · obtain ⟨engine,b⟩ := k
    obtain ⟨blake,⟨_,_,name⟩,_⟩ := GoldLateRoles.outside_public proper parsed read mem
    exact ⟨blake,by simp only [issued,name]; rfl⟩
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp late
    have hit : k = (.blake,d.msg) := List.mem_singleton.mp mem
    subst k
    refine ⟨rfl,?_⟩
    have call := GoldReplay.routedGeneral parsed read
    cases m with
    | plain => exact after_outside (GoldLateRoles.plain (GoldProtocol.plain call).1 d hd)
    | padded =>
      obtain ⟨_,_,_,roles⟩ := GoldLateRoles.padded (p:=params .padded P) (GoldReplay.padded call)
      exact after_outside (roles d hd)
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp early
    rw [early_inputs,List.mem_singleton] at mem
    subst k
    obtain ⟨_,r,name,_⟩ := GoldEarlyRole.recovered read.2.2.2.2 hd
    refine ⟨rfl,?_⟩
    change issued (GoldEarlyRole.message d) = none
    rw [issued]
    cases found : GoldLateRoles.parse (GoldEarlyRole.message d) with
    | none => rfl
    | some a =>
      have early := (GoldEarlyRole.starts r).early
      have late := GoldLateRoles.grouped (GoldLateRoles.parse_iff.mp found).1
      rw [(GoldEarlyRole.parse_iff.mp name).2] at early
      rw [(GoldLateRoles.parse_iff.mp found).2] at late
      cases GoldRoleSeparation.unique early late

-- Replay selection on the recovered pin before consulting the answer
-- of the newly exposed BLAKE3 stream.
theorem common (proper : Proper (hashes x)) (proper' : Proper (hashes y))
    (parsed : TextRecord.decodePlan source = some P)
    (read : General (hashes x) fuel m source proof v)
    (read' : General (hashes y) fuel m source other w)
    (log : GoldPriorBytes.Logged proper m P source v histX)
    (log' : GoldPriorBytes.Logged proper' m P source w histY)
    (ri : i ∈ GoldZero.requests parsed read) (rj : j ∈ GoldZero.requests parsed read')
    {msg : Bytes} (hi : (.blake,msg) ∈ inputs i) (hj : (.blake,msg) ∈ inputs j)
    (apart : GoldCell.Apart (inputs i) (hashes x) (hashes y))
    (px : ∀ d ∈ watch msg, Access histX pre d)
    (py : ∀ d ∈ watch msg, Access histY pre d) :
    frame m v = frame m w ∧ v.run.late.sel = w.run.late.sel := by
  have left := GoldOrigin.from_prefix proper parsed read log ri hi px
  have right := GoldOrigin.from_prefix proper' parsed read' log' rj hj py
  have same := Option.some.inj (left.symm.trans right)
  have shake : (hashes x).shake = (hashes y).shake := by
    funext b n
    exact apart .shake b (fun h => nomatch (classify proper parsed read ri h).1) n
  have select : NativeProjection.select (hashes x) = NativeProjection.select (hashes y) := by
    funext pin
    apply congrArg (fun f => NativeProjection.search f NativeProjection.limit 0)
    funext i
    simp only [NativeProjection.candidate,shake]
  have first := GoldPreview.selection (xof x) parsed read
  rw [same,select] at first
  exact ⟨same,Option.some.inj (first.symm.trans (GoldPreview.selection (xof y) parsed read'))⟩

theorem rest {msg : Bytes} (apart : GoldCell.Apart [(.blake,msg)] (hashes x) (hashes y)) :
    ∀ b, b ≠ msg → ∀ n, (hashes x).b3 b n = (hashes y).b3 b n :=
  fun b ne n => apart .blake b (by simp [ne]) n

#print axioms classify
#print axioms common
#print axioms rest
end No.GoldRoleCoherence

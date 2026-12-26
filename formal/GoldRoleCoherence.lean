import GoldRoleClass
import GoldEarlyResolve
import GoldLateRecovery

/- Recover the descriptor from a shared byte input without fixing that
   input's reply. Late recovery uses the digest window in this very
   input to justify every lookup in the common prior history. -/
namespace No.GoldRoleCoherence
open GoldTyped GoldLink GoldOrigin
open GoldProtocol (Mode)
open NativeMerkle (Proper)
open NativeWorld (Tape hashes)
open GoldReferences (watch)
open MerklePrefix (History)
open Encoding (Bytes)

variable {m : Mode} {P : Record.Plan} {source : String}
    {fuel : Nat} {proof other : Bytes} {v w : View}
    {histX histY pre : History} {i j : Request m P} {k : GoldRaw.Key}

private theorem context {hash : NativeFri.Suite}
    {d : GoldLateRegistry.Descriptor (params m P)} (proper : Proper hash)
    (parsed : TextRecord.decodePlan source = some P) (read : General hash fuel m source proof v)
    (log : GoldPriorBytes.Logged proper m P source v histX)
    (mem : d ∈ GoldTyped.late hash fuel P source v m)
    (access : ∀ key ∈ watch d.msg, Access histX pre key) :
    GoldOuterLinks.Linked proper m P source fuel proof v watch histX ∧
    ∃ key, Access histX pre key ∧
      ∀ role, GoldLateRoles.parse d.msg = some role →
        GoldWatch.Depends watch histX key (NativeMerkle.pin role.table) := by
  obtain ⟨a,h,_⟩ := GoldOrigin.parsed_late parsed read mem
  have mark := access _ (GoldReferences.covers_late _ (GoldLateRoles.table_mem h))
  refine ⟨⟨parsed,read,?_,log.external⟩,_,mark,?_⟩
  · intro b r parsed
    rw [GoldReferences.outer parsed]
    exact List.Subset.refl _
  intro role other
  cases Option.some.inj (h.symm.trans other)
  exact .root

private theorem restore {hash alt : NativeFri.Suite}
    {d : GoldLateRegistry.Descriptor (params m P)} (proper : Proper hash)
    (parsed : TextRecord.decodePlan source = some P) (read : General hash fuel m source proof v)
    (log : GoldPriorBytes.Logged proper m P source v histX)
    (mem : d ∈ GoldTyped.late hash fuel P source v m)
    (access : ∀ key ∈ watch d.msg, Access histX pre key)
    (same : GoldLateRecovery.Agree alt hash d.msg) :
    GoldLateRecovery.recover m P fuel (frame m v) v.run.late.sel pre d.msg alt = some d := by
  obtain ⟨linked,_,mark,deps⟩ := context proper parsed read log mem access
  exact GoldLateRecovery.recovered linked mark mem deps same

variable {x y : Tape}
    (proper : Proper (hashes x)) (proper' : Proper (hashes y))
    (parsed : TextRecord.decodePlan source = some P)
    (read : General (hashes x) fuel m source proof v)
    (read' : General (hashes y) fuel m source other w)
    (log : GoldPriorBytes.Logged proper m P source v histX)
    (log' : GoldPriorBytes.Logged proper' m P source w histY)
include proper proper' parsed read read' log log'

private theorem early {b : Bytes} {d e : GoldEarlyRegistry.Descriptor (params m P)}
    (l : d ∈ GoldEarlyRegistry.requests (params m P) (hashes x) v.keys v.packet
      v.run.late.context m.r v.spec)
    (r : e ∈ GoldEarlyRegistry.requests (params m P) (hashes y) w.keys w.packet
      w.run.late.context m.r w.spec)
    (origin : frame m v = frame m w) (sel : v.run.late.sel = w.run.late.sel)
    (hi : (.blake,b) ∈ inputs (m:=m) (P:=P) (.early d))
    (hj : (.blake,b) ∈ inputs (m:=m) (P:=P) (.early e))
    (apart : GoldCell.Apart (inputs (m:=m) (P:=P) (.early d)) (hashes x) (hashes y))
    (px : ∀ a ∈ watch b, Access histX pre a)
    (py : ∀ a ∈ watch b, Access histY pre a) : d = e := by
  rw [early_inputs,List.mem_singleton] at hi hj
  rw [early_inputs] at apart
  have dl := (Prod.mk.inj hi).2
  have dr := (Prod.mk.inj hj).2
  exact GoldEarlyResolve.matching proper proper' parsed read read' log log' l r
    (dl ▸ px) (dr ▸ py) origin sel (dl.symm.trans dr) (rest apart)

private theorem late {b : Bytes} {d e : GoldLateRegistry.Descriptor (params m P)}
    (l : d ∈ GoldTyped.late (hashes x) fuel P source v m)
    (r : e ∈ GoldTyped.late (hashes y) fuel P source w m)
    (origin : frame m v = frame m w) (sel : v.run.late.sel = w.run.late.sel)
    (hi : (.blake,b) ∈ inputs (m:=m) (P:=P) (.late d))
    (hj : (.blake,b) ∈ inputs (m:=m) (P:=P) (.late e))
    (apart : GoldCell.Apart (inputs (m:=m) (P:=P) (.late d)) (hashes x) (hashes y))
    (px : ∀ a ∈ watch b, Access histX pre a)
    (py : ∀ a ∈ watch b, Access histY pre a) : d = e := by
  have dl : b = d.msg := (Prod.mk.inj (List.mem_singleton.mp hi)).2
  have dr : b = e.msg := (Prod.mk.inj (List.mem_singleton.mp hj)).2
  have fields := rest (msg:=d.msg) apart
  have left := restore proper parsed read log l (pre:=pre) (alt:=hashes x)
    (dl ▸ px) (fun _ _ _ => rfl)
  have right := restore proper' parsed read' log' r (pre:=pre) (alt:=hashes x)
    (dr ▸ py) (by rw [← dr,dl]; exact fields)
  rw [origin,sel,← dl,dr] at left
  exact Option.some.inj (left.symm.trans right)

-- The origin, selector and role are fixed without asking for the
-- current reply. The outside case even permits a different answer
-- at every counter in the group.
theorem same (ri : i ∈ GoldZero.requests parsed read) (rj : j ∈ GoldZero.requests parsed read')
    (hi : k ∈ inputs i) (hj : k ∈ inputs j)
    (apart : GoldCell.Apart (inputs i) (hashes x) (hashes y))
    (px : ∀ d ∈ watch k.2, Access histX pre d)
    (py : ∀ d ∈ watch k.2, Access histY pre d) : i = j := by
  obtain ⟨engine,msg⟩ := k
  obtain ⟨alg,role⟩ := classify proper parsed read ri hi
  change engine = .blake at alg
  subst engine
  have sides := role.symm.trans (classify proper' parsed read' rj hj).2
  obtain ⟨origin,sel⟩ := common proper proper' parsed read read' log log' ri rj hi hj apart px py
  simp only [GoldZero.requests,List.mem_append,List.mem_cons,List.mem_map] at ri rj
  rcases ri with (rfl|⟨d,l,rfl⟩)|⟨d,l,rfl⟩ <;>
    rcases rj with (rfl|⟨e,r,rfl⟩)|⟨e,r,rfl⟩ <;> simp [side] at sides
  · have first := GoldOutsideRecovery.from_prefix proper parsed read log hi px
    have second := GoldOutsideRecovery.from_prefix proper' parsed read' log' hj py
    rw [sel] at first
    exact congrArg Request.outside (Option.some.inj (first.symm.trans second))
  · exact congrArg Request.late (late proper proper' parsed read read' log log'
      l r origin sel hi hj apart px py)
  · exact congrArg Request.early (early proper proper' parsed read read' log log'
      l r origin sel hi hj apart px py)

#print axioms same
end No.GoldRoleCoherence

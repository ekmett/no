import ProtectedOracle
import GoldOutputSuite

/- Ordinary staged leaf calls and independently sampled occupied labels
   produce the same finite distribution. Keep the nonce, plan and checked
   assignment fixed. The printed proof or refusal and even the whole
   protected leaf oracle are retained in this comparison. -/
namespace No.ProtectedOracle.Instance
open Encoding ProtectedPrefix
open SaltedBatch (Word Salts Site Key)
open SaltedOracle (Oracle)
open ProtectedCausal (base rank)
open NativeProjection (Selection)
open LinkedComplete (Field)
open ProtectedSetup (Chosen)
noncomputable section

variable {p : Prefix} {P : Record.Plan} (i : Instance p P)

open Classical in
def issue (labels : Salts) (o : Oracle) : Option Bytes := do
  let rs := (base P).roots labels (parents p)
  let sel ← field p P (rs[0]?.getD 0)
  let u ← outside p P sel (rs[0]?.getD 0) (rs[1]?.getD 0) (rs[2]?.getD 0)
  if ok : Chosen P sel u then
    let a := (ProtectedPrivacy.run p i.plan.limits ok).c
    GoldHonest.output p i.plan.limits ok (a.witness i.witness i.valid) (a.data i.witness)
      rs (i.tape.input i.plan.limits ok) ⟨i.salts,labels,o,parents p⟩
  else none

variable (o : Oracle) {sel : Selection} {u : Field sel} (ok : Chosen P sel u)

def ordinary := i.issue (i.labels o) o

-- Public samplers (including rejection), mixed oracles, scalar FRI
-- Merkle trees and both query schedules see exactly their old replies.
theorem agree (chosen : i.FieldAt o sel) (point : i.OutsideAt o u) :
    let q := install p P o
    let a := (ProtectedPrivacy.run q i.plan.limits ok).c
    i.ordinary o = GoldHonest.output q i.plan.limits ok (a.witness i.witness i.valid)
      (a.data i.witness) (i.roots o) (i.tape.input i.plan.limits ok) (i.coins o) := by
  intro q a
  unfold ordinary issue
  refine Eq.trans ?_ ((unchanged o p P).output i.plan.parsed i.plan.limits ok
    (a.witness i.witness i.valid) (a.data i.witness) (i.roots o)
    (i.tape.input i.plan.limits ok) (i.coins o)).symm
  unfold FieldAt roots at chosen
  unfold OutsideAt roots at point
  simp only [chosen,point,Option.bind_eq_bind,Option.bind_some,dif_pos ok]
  rfl

theorem selected {proof : Bytes} (issued : i.ordinary o = some proof) :
    ∃ sel, ∃ u : Field sel, i.FieldAt o sel ∧ i.OutsideAt o u := by
  obtain ⟨s,first,rest⟩ := Option.bind_eq_some_iff.mp issued
  obtain ⟨u,next,_⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨s,u,first,next⟩

-- A successful call verifies under the very suite that supplied the
-- ordinary leaf replies. All field and point refusals are preserved.
theorem verifies {proof : Bytes} (issued : i.ordinary o = some proof) :
    let q := install p P o
    GoldVerifier.verify q.hash q.fuel .padded q.source proof = true := by
  obtain ⟨sel,u,chosen,point⟩ := i.selected o issued
  let ok : Chosen P sel u := ProtectedSetup.accepted p point
  let q := install p P o
  let a := (ProtectedPrivacy.run q i.plan.limits ok).c
  have fit := GoldEnvelope.fits q i.plan.limits ok (a.witness i.witness i.valid)
    (a.data i.witness) (i.roots o) (i.tape.input i.plan.limits ok)
    (a.represents i.witness i.checked) (a.honest i.witness i.valid i.tape.three)
  rw [i.agree o ok chosen point] at issued
  exact GoldHonest.verify q i.plan.limits ok _ _ _ _ _ i.nonce
    (i.branch o ok chosen point) fit issued

theorem emitted (chosen : i.FieldAt o sel) (point : i.OutsideAt o u) :
    let q := install p P o
    let a := (ProtectedPrivacy.run q i.plan.limits ok).c
    (i.ordinary o).isSome = true ↔
      ¬ GoldEnvelope.Refused q P sel u (i.roots o)
        (GoldLateActual.observation q i.plan.limits ok (a.witness i.witness i.valid)
          (a.data i.witness) (i.roots o) (i.tape.input i.plan.limits ok)) := by
  intro q a
  refine Iff.trans ?_ (i.honest o ok chosen point)
  have same := i.agree o ok chosen point
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨b,h⟩ => ⟨b,same.symm.trans h,i.verifies o h⟩,
    fun ⟨b,h,_⟩ => ⟨b,same.trans h⟩⟩

-- The finite ideal experiment covers every possible occupied address
-- (including headers for all field branches), plus optional external
-- queries. Compare joint distributions including the complete oracle.
def publish (t : SaltedOracle.Tape) :=
  let suite := (base P).real ⟨i.salts,t.1,t.2,parents p⟩ (i.rows t.1) i.salts
  (i.issue t.1 suite,suite)

def direct (t : SaltedOracle.Tape) := (i.ordinary t.2,t.2)

theorem joint {support : List Key} (nd : support.Nodup)
    (cover : SaltedOracle.Covers (base P) support i.salts i.rows) :
    let pool := SaltedOracle.population (base P) support
    (pool.map i.publish).Perm (pool.map i.direct) := by
  intro pool
  have h := (ProtectedCausal.joint p i.plan.limits i.nonce i.witness i.valid i.tape
    (parents p) i.checked support i.salts nd cover).1
  have law := h.map (fun x => (i.issue x.1 x.2,x.2))
  rw [List.map_map,List.map_map] at law
  exact law

-- A tape keyed by a different public nonce cannot supply a protected
-- leaf of this instance, even at another supported shape or field.
theorem previous {history : List Bytes} (fresh : p.nonce ∉ history)
    {prior msg : Bytes} (seen : prior ∈ history) {l g : Nat} {k : Key}
    (old : ProtectedOverlay.Names prior l g msg k) (n : Nat) :
    (install p P o).hash.b3 msg n = p.hash.b3 msg n := by
  apply ProtectedOverlay.outside
  rintro ⟨_,a,na,_,_,ta,x,_,sa,va,ha,_⟩
  obtain ⟨b,nb,_,_,tb,y,_,sb,vb,hb,_⟩ := old
  have eq := ha.symm.trans hb
  simp only [ProtectedWire.Shape.message,SaltedMerkle.leaf,
    List.append_cancel_left_eq] at eq
  have key := (List.append_inj eq (by simp [SaltedMerkle.id,a.freshSize,b.freshSize])).1
  have same := (List.append_inj key (a.freshSize.trans b.freshSize.symm)).1
  rw [← nb,← same,na] at seen
  exact fresh seen

-- One support works before the witness, nonce, branch and salt choices.
-- The label component of the ordinary population is ignored. It only
-- equalizes multiplicities with the independent-label experiment.
theorem experiment (P : Record.Plan) (extra : List Key) :
    ∃ support, support.Nodup ∧ extra ⊆ support ∧
      ∀ (p : Prefix) (i : Instance p P) (history : List Bytes), p.nonce ∉ history →
        let pool := SaltedOracle.population (base P) support
        0 < pool.length ∧ (pool.map i.publish).Perm (pool.map i.direct) ∧
        ∀ t ∈ pool,
          let q := install p P t.2
          NativeJoint.Xof q.hash ∧ ProtectedSuite.Agrees p.hash q.hash ∧
          (∀ prior ∈ history, ∀ l g m k, ProtectedOverlay.Names prior l g m k →
            ∀ n, q.hash.b3 m n = p.hash.b3 m n) ∧
          ∀ b, i.ordinary t.2 = some b →
            GoldVerifier.verify q.hash q.fuel .padded q.source b = true := by
  obtain ⟨ks,nd,more,all⟩ := ProtectedCausal.manifest P extra
  refine ⟨ks,nd,more,?_⟩
  intro p i history fresh pool
  have cover := all p i.plan.limits i.nonce i.witness i.valid i.tape (parents p) i.salts
  refine ⟨?_,i.joint nd cover,?_⟩
  · unfold pool
    rw [SaltedOracle.size]
    exact Nat.pow_pos (Nat.two_pow_pos _)
  intro t _ q
  exact ⟨i.xof_installed _, unchanged ..,
    fun _ seen _ _ _ _ old => previous _ fresh seen old, fun _ => i.verifies _⟩

#print axioms agree
#print axioms verifies
#print axioms emitted
#print axioms joint
#print axioms previous
#print axioms experiment
end
end No.ProtectedOracle.Instance

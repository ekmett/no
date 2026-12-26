import GoldShared
import SimulationDemand
import GoldPaddedReadRate
import GoldWriterExtension

/- The writer, the adaptive probe and the verifier use one product.
   The completion estimate concerns the very population of honest
   views compared to the public simulator. -/
namespace No.GoldShared
open Encoding (Bytes)
open NativeWorld (Tape hashes pool)
open NativeRaw (Support)
open GoldClaim (Query Agrees Satisfied verify FalseQuery)
open GoldFinish (Observer)
open GoldProtocol (Mode)
open GoldCorrect (completed)
open NativeCalls (Program Entry)
open Distance (count)
open SingleRelease (Source Space)
open SimulationVerify (after accepted)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} {text : String} {A B : Type} {q : Query}
  {support : Support} {horizon : Nat}

open GoldWriterRelease (streamed cost)
open SimulationVerify (View)
open GoldPaddedRate (price)

private theorem transfer {W U T V S R p e : Nat} (live : 0 < T)
    (writer : R*W*U ≤ p*T)
    (views : (R*R)*(T*V) ≤ (R*R)*(S*U) + e*S*T) :
    (R*R)*W*V ≤ (R*p + e*W)*S := by
  apply Nat.le_of_mul_le_mul_left _ live
  have one := Nat.mul_le_mul_left (R*S) writer
  have two := Nat.mul_le_mul_left W views
  calc
    _ = W * (R*R*(T*V)) := by ac_rfl
    _ ≤ _ := two
    _ = (R*S)*(R*W*U) + W*(e*S*T) := by rw [Nat.mul_add]; congr 1; ac_rfl
    _ ≤ _ := Nat.add_le_add_right one (W*(e*S*T))
    _ = _ := by simp only [Nat.add_mul,Nat.mul_add]; congr 1 <;> ac_rfl

theorem simulated_rate {issued sim : List (View B A)} {e W : Nat}
    (live : 0 < issued.length)
    (writer : 2^256*W*count issued (fun x => accepted x = false) ≤
      price W (2^20+68)*issued.length)
    (near : LateMask.Close 1 e issued sim) :
    2^512*W*count sim (fun x => accepted x = false) ≤
      (2^256 * price W (2^20+68) + e*W) * sim.length := by
  have compare := near.symm (fun x => accepted x = false)
  rw [Nat.one_mul] at compare
  exact transfer live writer compare

variable (src : Source P) (prior : List Bytes) (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A)

def Replayed (q : Option Query) (v : View B A) :=
  ∃ h, NativeJoint.Xof h ∧ v.2.2 = (after src probe v.1 v.2.1).run h ∧
    accepted v = (v.2.1.map (GoldVerifierInput.verdict h 256 .padded src.text q)).getD false

def PaddedVerified (q : Option Query) (xs : List Nat) (z : Tape × Bytes) :=
  ∃ b rest, GoldPaddedStream.replay (GoldPaddedStream.program (hashes z.1) src xs) z.2 =
    some (b,rest) ∧ GoldVerifierInput.verdict (hashes z.1) 256 .padded src.text q b = true

def Padded (f : RawManifest.Profile before (after src probe))
    (support : Support) (horizon : Nat) :=
  ∃ s : Space P, s.support = support ∧ s.blocks = horizon ∧
    let worlds := pool support horizon
    let trials := GoldPaddedRate.population P worlds
    let sim := SimulationDemand.ideal f.N before (after src probe) src s
    let err := cost prior f 256
    let refuse := price worlds.length (2^20+68)
    ∀ q, Linked q src.text P → Holds q src.text P →
      0 < sim.length ∧
      (∀ v ∈ sim, Replayed src probe q v) ∧
      2^512 * worlds.length * count sim (fun v => accepted v = false) ≤
        (2^256 * refuse + err * worlds.length) * sim.length ∧
      ∀ xs, Record.check P xs = true →
        let issued := streamed src s before (after src probe) xs
        0 < issued.length ∧ issued.length = trials.length ∧
        2^256 * worlds.length * count trials (fun z => ¬PaddedVerified src q xs z) ≤
          refuse * trials.length ∧
        LateMask.Close 1 err issued sim ∧
        ∀ v ∈ issued, Replayed src probe q v ∧ accepted v = SimulationVerify.emitted v

-- Every view the on-demand simulator reaches also occurs in the table
-- model, even when the two populations have different lengths.
private theorem subset {xs ys : List A} (live : 0 < ys.length)
    (same : ∀ event, ys.length * count xs event = xs.length * count ys event) :
    xs ⊆ ys := by
  have eq := same (fun x => x ∉ ys)
  rw [Distance.count_zero (xs:=ys) (fun _ hit h => h hit),Nat.mul_zero] at eq
  have zero : count xs (fun x => x ∉ ys) = 0 :=
    Nat.eq_of_mul_eq_mul_left live (eq.trans (Nat.mul_zero _).symm)
  rw [← Distance.filter_count] at zero
  have empty := List.length_eq_zero_iff.mp zero
  intro x mem
  apply Classical.byContradiction
  intro absent
  apply List.not_mem_nil (a:=x)
  rw [← empty]
  exact List.mem_filter.mpr ⟨mem,@decide_eq_true _ (Classical.propDecidable _) absent⟩

theorem padded (fuel : src.fuel = 256)
    (f : RawManifest.Profile before (after src probe)) :
    Eventually (Padded src prior before probe f) := by
  obtain ⟨a,n,ready⟩ := covered
  obtain ⟨_,base,_,large⟩ := GoldWriterExtension.privacy src prior f
  refine ⟨a++base.support,max n base.blocks,?_⟩
  intro s h sub room
  obtain ⟨t,rfl,rfl,_,ok,_,typed,law⟩ := large (fun _ mem => sub (List.mem_append_right _ mem))
    (Nat.max_le.mp room).2
  -- Use the writer's exact allocation for the simulator and its replay.
  have same := SimulationDemand.ideal_eq src t f ok typed.2.1
  obtain ⟨localSpace,shake⟩ := ready (fun _ mem => sub (List.mem_append_left _ mem))
    (Nat.max_le.mp room).1
  refine ⟨t,rfl,rfl,?_⟩
  intro worlds trials sim err refuse q agree sat
  obtain ⟨x,checked⟩ := agree.exact.mp sat
  obtain ⟨pos,live,close⟩ := GoldWriterRelease.production src prior f law checked
  have vd (hash : NativeFri.Suite) : GoldVerifierInput.verdict hash src.fuel .padded src.text q =
      GoldCRTReader.verify hash src.fuel .padded src.text := funext fun _ => agree.verdict_eq
  have writer := GoldPaddedRate.streamed (s:=t) localSpace shake src fuel checked before probe
  refine ⟨SimulationDemand.ideal_live _ src t,?_,
    simulated_rate pos writer (SimulationDemand.replace live close same),?_⟩
  · intro v hit
    rw [Replayed,← fuel]
    simp only [vd]
    exact SimulationVerify.simulated src before probe t f (subset live same hit)

  intro xs valid issued
  have counts := GoldPaddedRate.count_eq src fuel before probe t xs
  obtain ⟨issuedLive,_,near⟩ := GoldWriterRelease.production src prior f law valid
  refine ⟨issuedLive,counts.1,?_,SimulationDemand.replace live near same,?_⟩
  · simp only [PaddedVerified,agree.verdict_eq]
    exact GoldPaddedRate.bound localSpace shake src fuel valid
  · intro v hit
    refine ⟨?_,GoldWriterRelease.honest src t before probe xs hit⟩
    unfold issued at hit
    rw [GoldWriterRelease.streamed_eq] at hit
    obtain ⟨x,_,_,replay,_⟩ := GoldWriterRelease.verified src t _ _ _ _ hit
    refine ⟨_,NativeWorld.xof x,replay,?_⟩
    have result := congrArg Prod.snd (SimulationVerify.verdict src probe (NativeWorld.xof x) v.1 v.2.1)
    rw [← fuel,vd]
    rw [SimulationVerify.accepted,replay]
    exact result

#print axioms simulated_rate
#print axioms padded
end
end No.GoldShared

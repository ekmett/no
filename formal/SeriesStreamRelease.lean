import SeriesStream
import SeriesAdaptiveRelease

/- The public statements, common ideal suite and byte simulator are
   unchanged when the real observation uses prepared handle loops. -/
namespace No.Series.Adaptive.Stream
set_option autoImplicit false
open Encoding (Bytes)
open NativeCalls (Program)
open NativeRaw (Support)
open LinkedBatch (Link View Caller Calls)
open LateMask (Close)
noncomputable section
variable {A B : Type}

theorem transport (cs : List Link)
    {views : List (Option (View B A))} {out sim : List (View B A)} {e : Nat}
    (same : views = out.map some)
    (near : Close 1 e (out.map (disclose cs)) (sim.map (disclose cs))) :
    Close 1 e (views.map (Option.map (disclose cs))) ((sim.map (disclose cs)).map some) := by
  rw [same]
  simpa only [List.map_map,Function.comp_def,Option.map_some] using near.map some

variable {support : Support} {horizon : Nat} {cs : List Link} {pre : Program B}
    {caller : Caller B A} {sim : List (View B A)} {e scans pair charge : Nat}

theorem real {cmds : List (Command B)} {policy : Choice B}
    (uses : Implements cs cmds policy) (ok : Allowed cs pre caller support horizon policy) :
    observations cmds pre caller support horizon =
      (publication cs pre caller support horizon policy).map some := by
  obtain ⟨rfl,eq⟩ := uses
  exact observations_by eq ok

theorem fixed_real {cmds : List (Command B)} {vs : List ByteArray}
    (uses : Implements cs cmds (fixed vs)) (ok : Issued cs vs)
    (pre : Program B) (caller : Caller B A) (support : Support) (horizon : Nat) :
    observations cmds pre caller support horizon =
      (Series.publication cs pre caller support horizon vs).map some := by
  rw [real uses (fixed_allowed pre caller support horizon ok),fixed_eq pre caller support horizon ok]

-- Both comparisons have the original charges. Mapping some preserves
-- every multiplicity and includes refusals and stopped histories.
def Comparisons {I : Type} (cs : List Link) (pre : Program B) (caller : Caller B A)
    (support : Support) (horizon : Nat) (sim : List (View B A)) (pair charge : Nat)
    (input : I → Choice B) (valid : I → Prop) :=
  let actual := fun cmds => (observations cmds pre caller support horizon).map
    (Option.map (disclose cs))
  (∀ cmds x, Implements cs cmds (input x) → valid x →
    Close 1 charge (actual cmds) ((sim.map (disclose cs)).map some)) ∧
  ∀ left right p q, Implements cs left (input p) → Implements cs right (input q) →
    valid p → valid q → Close 1 pair (actual left) (actual right)

private theorem lift {I : Type} {input : I → Choice B} {valid : I → Prop}
    {population : I → List (View B A)}
    (eq : ∀ cmds x, Implements cs cmds (input x) → valid x →
      observations cmds pre caller support horizon = (population x).map some)
    (one : ∀ x, valid x → Close 1 charge
      ((population x).map (disclose cs)) (sim.map (disclose cs)))
    (two : ∀ p q, valid p → valid q → Close 1 pair
      ((population p).map (disclose cs)) ((population q).map (disclose cs))) :
    Comparisons cs pre caller support horizon sim pair charge input valid := by
  refine ⟨fun cmds x u ok => transport cs (eq cmds x u ok) (one x ok),?_⟩
  intro left right p q l r a b
  dsimp only
  rw [eq right q r b]
  simpa only [List.map_map,Function.comp_def,Option.map_some] using
    transport cs (eq left p l a) (two p q a b)

theorem adaptive (bound : Adaptive.Bound cs pre caller support horizon sim e scans)
    (issued : ∃ vs, Issued cs vs) :
    Comparisons cs pre caller support horizon sim (2*e) (e+scans)
      id (Allowed cs pre caller support horizon) :=
  lift (population:=publication cs pre caller support horizon)
    (fun _ _ => real) (bound.2 issued).1 (bound.2 issued).2

theorem preselected
    (bound : SeriesSimulator.Release.Bound cs pre caller support horizon sim pair charge) :
    Comparisons cs pre caller support horizon sim pair charge fixed (Issued cs) :=
  lift (population:=Series.publication cs pre caller support horizon)
    (fun _ _ uses ok => fixed_real uses ok pre caller support horizon)
    bound.2.2.2.2 (fun _ _ a b => bound.1.disclosed a b)

-- One witness-free simulator for every allowed policy and all eligible
-- fixed files, independent of fragmentation and private preparation.
theorem audited (cs : List Link) (pre : Program B) (caller : Caller B A)
    (old : List Bytes) {Q N : Nat} (early : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → Calls (caller (pre.run h)) cs.length N) :
    let after := N + cs.length * GoldFinish.perFile 256
    let total := Q + after
    SeriesSimulator.size cs total 256 ≤ cs.length * 491813184 + 32*total ∧
    GoldShared.Eventually fun support horizon =>
      let sim := SeriesSimulator.distribution cs support horizon total 256 pre (strategy cs caller)
      Comparisons cs pre caller support horizon sim
        (margin cs.length Q after old.length)
        (SeriesSimulator.Release.error cs.length Q after old.length 256) fixed (Issued cs) ∧
      ((∃ vs, Issued cs vs) →
        Comparisons cs pre caller support horizon sim
          (2 * error cs.length Q after old.length)
          (Adaptive.charge cs.length Q after old.length 256)
          id (Allowed cs pre caller support horizon)) := by
  obtain ⟨size,names,width,all⟩ := Adaptive.audited cs pre caller old early later
  refine ⟨size,names,width,?_⟩
  intro s h sub room
  obtain ⟨_,constant,online⟩ := all sub room
  exact ⟨preselected constant,adaptive online⟩

#print axioms transport
#print axioms real
#print axioms fixed_real
#print axioms adaptive
#print axioms preselected
#print axioms audited
end
end No.Series.Adaptive.Stream

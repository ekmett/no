import Residual

/- A public policy can decline any affine definition. Its gate then
   stays in the trace at its original position and the destination
   becomes a boundary input. Selection still sees every original read. -/
namespace No.AffinePartition
open Record AffineTape

def definitions (p : Plan) (allow : Nat → Bool) :=
  (Boundary.definitions .affine p).filter fun d => allow d.z

private def emit (allow : Nat → Bool) (g : Gate) (d : Option Def) :=
  if d.any (fun a => allow a.z) then none else some g

def residuals (p : Plan) (allow : Nat → Bool) :=
  Boundary.collectGates .affine p.slots.toArray (emit allow) p.gates ∅

theorem sublist (p : Plan) (allow : Nat → Bool) :
    (definitions p allow).Sublist (Boundary.definitions .affine p) :=
  List.filter_sublist

theorem partition (p : Plan) (allow : Nat → Bool) :
    Boundary.Split p.gates (definitions p allow) (residuals p allow) := by
  let slots := p.slots.toArray
  suffices ∀ gs seen, Boundary.Split gs
      ((Boundary.scan .affine slots gs seen).filter fun d => allow d.z)
      (Boundary.collectGates .affine slots (emit allow) gs seen) from this p.gates ∅
  intro gs
  induction gs with
  | nil => exact fun _ => .nil
  | cons g gs ih =>
    intro seen
    unfold Boundary.scan at *
    rw [Boundary.collectGates, Boundary.collectGates]
    cases pick : Boundary.select .affine slots seen g with
    | none => exact .emit g (ih _)
    | some d =>
      have eq := (Boundary.selected pick).1
      subst g
      cases keep : allow d.z
      · simp only [List.filter_cons,emit,Option.any_some,keep,Bool.false_eq_true,if_false]
        exact .emit d.gate (ih _)
      · simp only [List.filter_cons,emit,Option.any_some,keep,if_true]
        exact .omit d (ih _)

private theorem ordered_sublist {ds es : List Def} (sub : ds.Sublist es)
    (ord : Ordered es) : Ordered ds := by
  induction sub with
  | slnil => trivial
  | cons _ _ ih => exact ih ord.2.2.2
  | cons₂ d sub ih =>
    have smaller := (sub.map Def.z).subset
    have both := ((List.Sublist.cons₂ d sub).map Def.z).subset
    exact ⟨fun h => ord.1 (smaller h),fun h => ord.2.1 (both h),
      fun h => ord.2.2.1 (both h),ih ord.2.2.2⟩

theorem ordered (p : Plan) (allow : Nat → Bool) : Ordered (definitions p allow) :=
  ordered_sublist (sublist p allow) (Boundary.ordered .affine p)

theorem private_slot (p : Plan) (allow : Nat → Bool) :
    ∀ z ∈ (definitions p allow).map Def.z, p.slots[z]? = some none :=
  fun z hz => Boundary.private_slot .affine p z (((sublist p allow).map Def.z).subset hz)

theorem region (p : Plan) (allow : Nat → Bool)
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) :
    Region (definitions p allow) p.slots.length (fun i => (p.slots[i]?.join).isSome) := by
  have full := Boundary.region p scope
  have sub := sublist p allow
  exact ⟨ordered p allow,fun d h => full.scope d (sub.subset h),
    fun i hi h => full.retained i hi ((sub.map Def.z).subset h),
    fun d h => full.scales d (sub.subset h)⟩

theorem active_order (p : Plan) (allow : Nat → Bool) :
    (Residual.active (residuals p allow)).Sublist (Residual.active p.gates) ∧
    (Residual.active (residuals p allow)).length + (definitions p allow).length =
      (Residual.active p.gates).length :=
  Residual.active_order (partition p allow)

theorem allow_all (p : Plan) :
    definitions p (fun _ => true) = Boundary.definitions .affine p ∧
    residuals p (fun _ => true) = Boundary.residuals p := by
  have same : emit (fun _ => true) =
      (fun (g : Gate) (d : Option Def) => if d.isNone then some g else none) := by
    funext g d
    cases d <;> rfl
  exact ⟨List.filter_eq_self.mpr (by simp),by rw [residuals,same]; rfl⟩

theorem allow_none (p : Plan) :
    definitions p (fun _ => false) = [] ∧ residuals p (fun _ => false) = p.gates := by
  have empty : definitions p (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
  have same {gs ds rs} (sp : Boundary.Split gs ds rs) (eq : ds = []) : rs = gs := by
    induction sp with
    | nil => rfl
    | «omit» => contradiction
    | emit g _ ih => rw [ih eq]
  exact ⟨empty,same (partition p _) empty⟩

variable {p : Plan} {inputs xs : List Nat}

theorem check_iff (allow : Nat → Bool) (ready : prepare p inputs = some xs) :
    check p inputs = true ↔
      Accept ((definitions p allow).map Def.gate) (values xs) ∧
      Accept (residuals p allow) (values xs) :=
  Residual.split_check_iff ready (partition p allow)

-- Over any linked column the omitted equations follow from replay.
-- This implication assumes no modular checks on the retained gates.
theorem pass_iff (p : Plan) (allow : Nat → Bool) (seed : Values) {f q}
    (link : Bridge.Linked p.gates (replay (definitions p allow) seed) f q) :
    let w := replay (definitions p allow) seed
    Bridge.Pass p.gates w f q ↔ Bridge.Pass (residuals p allow) w f q :=
  Residual.split_pass_iff (partition p allow)
    (((replay_iff (ordered p allow) seed _).mpr rfl).2) link

-- Neither the boundary values nor the replay imply that retained gates
-- hold. In particular, a refused result gets its own consistency check.
theorem replayed_iff (allow : Nat → Bool) (ready : prepare p inputs = some xs)
    {seed : Values} (ran : values xs = replay (definitions p allow) seed) :
    check p inputs = true ↔ Accept (residuals p allow) (values xs) := by
  rw [check_iff allow ready]
  exact and_iff_right (((replay_iff (ordered p allow) _ _).mpr ran).2)

-- An accepted assignment supplies the boundary in declaration order.
-- Every restricted replay returns those same words.
theorem pack (allow : Nat → Bool) (ready : prepare p inputs = some xs)
    (valid : check p inputs = true) :
    let slots := Boundary.mask p.slots (definitions p allow)
    ∃ seed, fill slots (Boundary.collect slots xs) = some seed ∧
      values xs = replay (definitions p allow) (values seed) := by
  obtain ⟨seed,bound,agree⟩ := Boundary.seed_for (definitions p allow) (prepare_iff.mp ready).1
  exact ⟨seed,fill_iff.mpr bound,(replay_iff (ordered p allow) _ _).mp
    ⟨agree,((check_iff allow ready).mp valid).1⟩⟩

open Wiring
variable {F : Type} [Lean.Grind.Field F]

-- The incoming form can be the scatter of any public row weights.
def request (p : Plan) (allow : Nat → Bool) (cast : Nat → F) (a : Form F) :=
  pullback p.slots.length (fun i => (p.slots[i]?.join).isSome)
    (fun i => cast (p.slots[i]?.join.getD 0)) (definitions p allow) a

-- Reuse the boundary scan's slot array for both lookups. Out-of-range
-- reads have the same defaults as on the original list.
def requestIndexed (p : Plan) (allow : Nat → Bool) (cast : Nat → F) : Form F → Form F :=
  let slots := p.slots.toArray
  let ds := (Boundary.scan .affine slots p.gates ∅).filter fun d => allow d.z
  pullback slots.size (fun i => (slots[i]?.join).isSome)
    (fun i => cast (slots[i]?.join.getD 0)) ds

@[csimp] theorem request_eq : @request = @requestIndexed := by
  funext F inst p allow cast a
  simp only [request,requestIndexed,List.getElem?_toArray,
    List.size_toArray,definitions,Boundary.definitions]

#print axioms request_eq

theorem support (p : Plan) (allow : Nat → Bool) (cast : Nat → F) (a : Form F) (i : Nat)
    (excluded : (p.slots[i]?.join).isSome ∨ i ∈ (definitions p allow).map Def.z) :
    (request p allow cast a).coeff i = 0 := by
  simp only [request,pullback,specialize]
  split
  · rfl
  · exact removed (ordered p allow) _ _ (excluded.resolve_left ‹_›)

theorem pullback_eval {q : Nat} (e : Air.Encoding F q) (allow : Nat → Bool)
    (ready : prepare p inputs = some xs) {seed : Values}
    (ran : values xs = replay (definitions p allow) seed) (a : Form F) :
    eval p.slots.length (e.cast ∘ seed) (request p allow e.cast a) =
      eval p.slots.length (e.cast ∘ values xs) a := by
  obtain ⟨binding,_,scope⟩ := prepare_iff.mp ready
  rw [binding.width] at scope
  have region := region p allow scope
  have agree := ((replay_iff region.order _ _).mpr ran).1
  rw [ran]
  apply AffineTape.pullback_eval e region
  intro i hi
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hi
  rw [← agree i (region.retained _ hi),Scalar.constant binding (Option.join_eq_some_iff.mp hx),hx]
  rfl

-- The authenticated payload may put zeros in public literal positions
-- and replayed destinations. Only the retained variables are consulted.
theorem payload_eval {q : Nat} (e : Air.Encoding F q) (allow : Nat → Bool)
    (ready : prepare p inputs = some xs) {seed : Values}
    (ran : values xs = replay (definitions p allow) seed) (a : Form F)
    (payload : Values) (agree : ∀ i < p.slots.length, p.slots[i]? = some none →
      i ∉ (definitions p allow).map Def.z → payload i = seed i) :
    eval p.slots.length (e.cast ∘ payload) (request p allow e.cast a) =
      eval p.slots.length (e.cast ∘ values xs) a := by
  rw [← pullback_eval e allow ready ran]
  let c := (request p allow e.cast a).coeff
  have same (n : Nat) (bound : n ≤ p.slots.length) :
      dot (e.cast ∘ payload) c n = dot (e.cast ∘ seed) c n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have lt : n < p.slots.length := bound
      rw [dot,dot,ih (Nat.le_of_lt lt)]
      by_cases off : (p.slots[n]?.join).isSome ∨ n ∈ (definitions p allow).map Def.z
      · have gone : c n = 0 := support p allow e.cast a _ off
        rw [gone]
        grind
      · have slot : p.slots[n]? = some none := by
          rw [List.getElem?_eq_getElem lt]
          cases h : p.slots[n] with
          | none => rfl
          | some _ => exact (off (.inl (by simp [lt,h]))).elim
        simp only [Function.comp_apply,agree n lt slot (fun h => off (.inr h))]
  exact congrArg (_ + ·) (same _ (Nat.le_refl _))

-- The first add is repeated, and another equation reuses its destination.
-- Declining that first definition does not make a later occurrence fresh.
-- A comparison also precludes a subsequent definition of its operand.
private def control : Plan :=
  ⟨16,[none,some 3,none,none,none,none],
   [.add 0 1 2,.mul 1 2 3,.add 0 1 2,.add 0 2 2,.mul 2 3 4,.lt 0 5,.add 2 3 5]⟩

#guard (definitions control (fun _ => true)).map Def.z == [2,3]
#guard residuals control (fun _ => false) == control.gates
#guard (definitions control (· != 2)).map Def.gate == [.mul 1 2 3]
#guard residuals control (· != 2) ==
  [.add 0 1 2,.add 0 1 2,.add 0 2 2,.mul 2 3 4,.lt 0 5,.add 2 3 5]
#guard residuals control (· == 2) == control.gates.drop 1
#guard check control [0,3,9,27,12] && !check control [0,4,12,48,16]

-- Form 5 + literal(3) + wire 3. With the scale admitted the result
-- uses the retained operand at 2, and otherwise uses 3 directly.
#guard Id.run do
  let a : Form Rat := ⟨5,fun i => if i = 1 ∨ i = 3 then 1 else 0⟩
  let cut := request control (· == 3) (fun n => (n : Rat)) a
  let kept := request control (· == 2) (fun n => (n : Rat)) a
  return cut.bias == 8 && cut.coeff 2 == 3 && cut.coeff 3 == 0 &&
    kept.bias == 8 && kept.coeff 2 == 0 && kept.coeff 3 == 1

#print axioms partition
#print axioms region
#print axioms active_order
#print axioms allow_all
#print axioms allow_none
#print axioms check_iff
#print axioms pass_iff
#print axioms replayed_iff
#print axioms pack
#print axioms support
#print axioms pullback_eval
#print axioms payload_eval
end No.AffinePartition

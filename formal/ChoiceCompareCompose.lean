import ChoiceExact
import ChoicePartial

/- Additional observations may need auxiliary rows. Each segment reads
   the same original selection and determines all of its own digits. -/
namespace No.ChoiceRelation.Ordered
set_option autoImplicit false
open ChoiceTape (Within)

structure Segment where
  sizes : List Nat
  tests : List Observation
  digits : Array Nat → List Nat

def Segment.Exact (s : Segment) (ns : List Nat) (start : Nat) (P : List Nat → Prop) :=
  (∀ a, (s.digits a).length = s.sizes.length) ∧
  ∀ js pad xs tail : List Nat, Within ns js → js.length + pad.length = start →
    xs.length = s.sizes.length →
    ((Within s.sizes xs ∧ ∀ t ∈ s.tests, t.Agrees (js ++ pad ++ xs ++ tail)) ↔
    P js ∧ xs = s.digits js.toArray)

def finish (ss : List Segment) (head : List Nat) :=
  let a := head.toArray
  head ++ ss.flatMap (fun s => s.digits a)

def join (p : Partial.Reduction) (ss : List Segment) : Partial.Reduction :=
  ⟨p.sizes ++ ss.flatMap Segment.sizes, p.tests ++ ss.flatMap Segment.tests,
    fun js => finish ss (p.lift js)⟩

inductive Batch (ns : List Nat) : Nat → List Segment → List (List Nat → Prop) → Prop where
  | nil {i} : Batch ns i [] []
  | cons {s i P ss Ps} : Segment.Exact s ns i P → Batch ns (i + s.sizes.length) ss Ps →
      Batch ns i (s :: ss) (P :: Ps)

variable {ns js pad rest : List Nat} {i : Nat} {ss : List Segment}
  {Ps : List (List Nat → Prop)} {p : Partial.Reduction}

-- The padding consists of digits already checked by earlier segments.
-- Each remaining observation still sees the entire assignment.
private theorem Batch.exact (ok : Batch ns i ss Ps) (within : Within ns js)
    (offset : js.length + pad.length = i) :
    (Within (ss.flatMap Segment.sizes) rest ∧
      ∀ t ∈ ss.flatMap Segment.tests, t.Agrees (js ++ pad ++ rest)) ↔
    (∀ P ∈ Ps, P js) ∧ rest = ss.flatMap (fun s => s.digits js.toArray) := by
  induction ok generalizing pad rest with
  | nil =>
    simp only [List.flatMap_nil, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨fun h => by cases h; rfl, fun h => h ▸ Within.nil⟩
  | @cons s i P ss Ps first _ ih =>
    have next {xs : List Nat} (len : xs.length = s.sizes.length) :=
      show js.length + (pad ++ xs).length = i + s.sizes.length by
        rw [List.length_append, ← Nat.add_assoc, offset, len]
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.forall_mem_append,
      List.forall_mem_cons]
    constructor
    · rintro ⟨bounds, left, right⟩
      obtain ⟨xs, tail, rfl, hx, ht⟩ := Within.append_iff.mp bounds
      rw [← List.append_assoc] at left right
      obtain ⟨yes, eq⟩ := (first.2 js pad xs tail within offset hx.length_eq).mp ⟨hx, left⟩
      rw [List.append_assoc js pad xs] at right
      obtain ⟨more, eq'⟩ := (ih (rest := tail) (next hx.length_eq)).mp ⟨ht, right⟩
      exact ⟨⟨yes, more⟩, by rw [eq, eq']⟩
    · rintro ⟨⟨yes, more⟩, rfl⟩
      let tail := ss.flatMap (fun s => s.digits js.toArray)
      obtain ⟨hx, left⟩ := (first.2 js pad _ tail within offset (first.1 _)).mpr ⟨yes, rfl⟩
      obtain ⟨ht, right⟩ := (ih (rest := tail) (next hx.length_eq)).mpr ⟨more, rfl⟩
      rw [← List.append_assoc js pad] at right
      rw [← List.append_assoc]
      exact ⟨hx.append ht, left, right⟩

private theorem original (pre : preflight p.sizes p.tests) (within : Within p.sizes js)
    (rest : List Nat) :
    (∀ t ∈ p.tests, t.Agrees (js ++ rest)) ↔ ∀ t ∈ p.tests, t.Agrees js := by
  have lookup {e : Endpoint} (fits : e.Fits p.sizes) : e.lookup (js ++ rest) = e.lookup js := by
    have lt : e.row < js.length := within.length_eq.symm ▸ (List.getElem?_eq_some_iff.mp fits).choose
    simp only [Endpoint.lookup, List.getElem?_append_left lt]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro mem
  obtain ⟨l,r⟩ := (preflight_iff.mp pre).1.2 t mem
  rw [Observation.Agrees, Observation.Agrees, lookup l, lookup r]

theorem join_complete (pre : preflight p.sizes p.tests)
    (ok : Batch p.sizes p.sizes.length ss Ps) {js : List Nat}
    (valid : Valid p.sizes p.tests js) (yes : ∀ P ∈ Ps, P js) :
    Valid (join p ss).sizes (join p ss).tests (finish ss js) ∧
      (finish ss js).take p.sizes.length = js := by
  let rest := ss.flatMap (fun s => s.digits js.toArray)
  obtain ⟨bounds, agree⟩ := (ok.exact (pad := []) (rest := rest) valid.1
    valid.1.length_eq).mpr ⟨yes, rfl⟩
  rw [List.append_nil] at agree
  exact ⟨⟨valid.1.append bounds,
    List.forall_mem_append.mpr ⟨(original pre valid.1 rest).mpr valid.2, agree⟩⟩,
    List.take_left' valid.1.length_eq⟩

theorem join_exact (pre : preflight p.sizes p.tests)
    (ok : Batch p.sizes p.sizes.length ss Ps) {full : List Nat} :
    Valid (join p ss).sizes (join p ss).tests full ↔
      let js := full.take p.sizes.length
      Valid p.sizes p.tests js ∧ (∀ P ∈ Ps, P js) ∧ finish ss js = full := by
  constructor
  · rintro ⟨bounds, tests⟩
    obtain ⟨js, rest, rfl, within, more⟩ := Within.append_iff.mp bounds
    obtain ⟨left, right⟩ := List.forall_mem_append.mp tests
    have last := ok.exact (pad := []) (rest := rest) within within.length_eq
    rw [List.append_nil] at last
    obtain ⟨yes, eq⟩ := last.mp ⟨more, right⟩
    rw [List.take_left' within.length_eq]
    exact ⟨⟨within, (original pre within rest).mp left⟩, yes, congrArg (js ++ ·) eq.symm⟩
  · rintro ⟨valid, yes, h⟩
    rw [← h]
    exact (join_complete pre ok valid yes).1

#print axioms join_complete
#print axioms join_exact
end No.ChoiceRelation.Ordered

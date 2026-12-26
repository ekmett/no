import AffinePartition
import GateWidths

/- Select only first-use affine equations safe for every bounded seed.
   An unsafe destination retains its encoded capacity. No comparison or
   residual equation is assumed true when computing later widths. -/
namespace No.AffineWidth
open Record AffineTape

-- A missing width means the retained input capacity. Literal widths come from
-- the statement. Only the affine candidates write new entries.
abbrev Table := Array (Option Nat)

def initial (p : Plan) : Table :=
  p.slots.toArray.map (Option.map FirstFailure.bitlen)

def width (w : Nat) (c : Nat → Nat) (t : Table) (i : Nat) := min w ((t[i]?.join).getD (c i))

def estimate (w : Nat) (c : Nat → Nat) (t : Table) (d : Def) :=
  match d.op with
  | .add => FirstFailure.add (width w c t d.x) (width w c t d.y)
  | _ => FirstFailure.mul (width w c t d.x) (width w c t d.y)

def step (w : Nat) (c : Nat → Nat) (t : Table) (d : Def) :=
  let n := estimate w c t d
  t.setIfInBounds d.z (if n ≤ w then some n else none)

def scan (w : Nat) (c : Nat → Nat) (t : Table) (ds : List Def) := ds.foldl (step w c) t

-- Store the table in the closure once, outside the per-address test.
@[macro_inline] def policy (p : Plan) (c : Nat → Nat) : Nat → Bool :=
  let slots := p.slots.toArray
  let t := scan p.width c (initial p) (No.Boundary.definitions .affine p)
  fun i => slots[i]? == some none && t[i]?.join.isSome

@[macro_inline] def allow (p : Plan) := policy p (fun _ => p.width)

abbrev omitted (p : Plan) := AffinePartition.definitions p (allow p)
abbrev remaining (p : Plan) := AffinePartition.residuals p (allow p)

private theorem unchanged {i : Nat} {ds : List Def} (w : Nat) (c : Nat → Nat) (t : Table)
    (fresh : i ∉ ds.map Def.z) : (scan w c t ds)[i]? = t[i]? := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at fresh
    change (scan w c (step w c t d) ds)[i]? = _
    rw [ih _ fresh.2,step,Array.getElem?_setIfInBounds,if_neg (Ne.symm fresh.1)]

private def Fits (w : Nat) (c : Nat → Nat) (t : Table) (ds : List Def) (v : Values) :=
  ∀ i, i < t.size → i ∉ ds.map Def.z → v i < 2^width w c t i

private theorem estimate_ok {d : Def} {ds : List Def} {w : Nat} {c : Nat → Nat} {t : Table} {v : Values}
    (ord : Ordered (d::ds)) (xy : ∀ i ∈ d.gate.reads, i < t.size)
    (h : Fits w c t (d::ds) v) : d.result v < 2^estimate w c t d := by
  have x := h d.x (xy _ (by cases e : d.op <;> simp [Def.gate,e,Gate.reads])) ord.2.1
  have y := h d.y (xy _ (by cases e : d.op <;> simp [Def.gate,e,Gate.reads])) ord.2.2.1
  cases e : d.op <;> simp only [Def.result, estimate,e]
  · exact FirstFailure.sum x y
  · exact FirstFailure.product x y
  · exact FirstFailure.product x y

private theorem advance {w : Nat} {c : Nat → Nat} {t : Table} {v : Values} {ds : List Def} {d : Def}
    (h : Fits w c t (d::ds) v)
    (small : d.result v < 2^estimate w c t d) (fits : estimate w c t d ≤ w) :
    Fits w c (step w c t d) ds (write d v) := by
  intro i hi free
  simp only [step, Array.size_setIfInBounds] at hi
  by_cases eq : i = d.z
  · subst i
    simpa [write,width,step,Array.getElem?_setIfInBounds,hi,fits,Nat.min_eq_right fits] using small
  · simpa [write,width,step,Array.getElem?_setIfInBounds,eq,Ne.symm eq] using
      h i hi (by simpa [eq] using free)

private theorem retain {w : Nat} {c : Nat → Nat} {t : Table} {v : Values} {ds : List Def} {d : Def}
    (unused : t[d.z]? = some none)
    (h : Fits w c t ds v) (large : ¬estimate w c t d ≤ w) : Fits w c (step w c t d) ds v := by
  intro i hi free
  simp only [step, Array.size_setIfInBounds] at hi
  by_cases eq : i = d.z
  · subst i
    have prior := h d.z hi free
    rw [width,unused] at prior
    simpa [width,step,Array.getElem?_setIfInBounds,hi,large] using prior
  · simpa [width,step,Array.getElem?_setIfInBounds,Ne.symm eq] using h i hi free

-- Each candidate writes a distinct destination. Looking up that
-- destination at the end recovers exactly the decision at its step.
private theorem sweep (w : Nat) (c : Nat → Nat) (keep : Nat → Bool) (ds : List Def) (t : Table) (v : Values)
    (ord : Ordered ds) (sub : Ordered (ds.filter fun d => keep d.z))
    (scope : ∀ d ∈ ds, ∀ i ∈ d.gate.reads, i < t.size)
    (fresh : ∀ i ∈ ds.map Def.z, t[i]? = some none)
    (agrees : ∀ d ∈ ds, keep d.z = (scan w c t ds)[d.z]?.join.isSome)
    (ready : Fits w c t (ds.filter fun d => keep d.z) v) :
    ∀ i, i < t.size → replay (ds.filter fun d => keep d.z) v i <
      2^width w c (scan w c t ds) i := by
  induction ds generalizing t v with
  | nil =>
    intro i hi
    exact ready i hi (by simp)
  | cons d ds ih =>
    have head := scope d (by simp)
    have hz := head d.z (by cases e : d.op <;> simp [Def.gate,e,Gate.reads])
    have choice := agrees d (by simp)
    change keep d.z = (scan w c (step w c t d) ds)[d.z]?.join.isSome at choice
    rw [unchanged _ _ _ ord.1,step,Array.getElem?_setIfInBounds,if_pos rfl,if_pos hz] at choice
    have tail : ∀ a ∈ ds, ∀ i ∈ a.gate.reads, i < (step w c t d).size := by
      simpa only [step,Array.size_setIfInBounds] using
        (List.forall_mem_cons.mp scope).2
    have unused : ∀ i ∈ ds.map Def.z, (step w c t d)[i]? = some none := by
      intro j hj
      have ne : d.z ≠ j := fun e => ord.1 (e ▸ hj)
      simpa [step,Array.getElem?_setIfInBounds,ne] using fresh j (List.mem_cons_of_mem _ hj)
    have rest : ∀ a ∈ ds, keep a.z = (scan w c (step w c t d) ds)[a.z]?.join.isSome :=
      (List.forall_mem_cons.mp agrees).2
    intro i hi
    have next : i < (step w c t d).size := by simpa [step] using hi
    by_cases fit : estimate w c t d ≤ w
    · simp only [if_pos fit,Option.join_some,Option.isSome_some] at choice
      simp only [List.filter_cons,choice,if_true] at sub ready ⊢
      exact ih _ _ ord.2.2.2 sub.2.2.2 tail unused rest
        (advance ready (estimate_ok sub head ready) fit) i next
    · simp only [if_neg fit,Option.join_some,Option.isSome_none] at choice
      simp only [List.filter_cons,choice,Bool.false_eq_true,if_false] at sub ready ⊢
      exact ih _ _ ord.2.2.2 sub tail unused rest (retain (fresh d.z (by simp)) ready fit) i next

/-- The seed carries the public literals and a bounded word at every
    retained coordinate. No premise mentions the value of an omitted word. -/
structure Seed (p : Plan) (b : Values) : Prop where
  literals : ∀ i k, p.slots[i]? = some (some k) → b i = k
  retained : ∀ i, i < p.slots.length → i ∉ (omitted p).map Def.z → b i < 2^p.width

variable {p : Plan} {b : Values}

/-- A retained variable is encoded at capacity c i. A literal comes
    directly from the statement and needs no payload coordinate. -/
structure Sized (p : Plan) (c : Nat → Nat) (b : Values) : Prop where
  literals : ∀ i k, p.slots[i]? = some (some k) → b i = k ∧ k < 2^p.width
  retained : ∀ i, p.slots[i]? = some none →
    i ∉ (AffinePartition.definitions p (policy p c)).map Def.z → b i < 2^min p.width (c i)

private theorem begin_ok {c : Nat → Nat} (seed : Sized p c b) :
    Fits p.width c (initial p) (AffinePartition.definitions p (policy p c)) b := by
  intro i hi free
  simp only [initial,Array.size_map,List.size_toArray] at hi
  simp only [width,initial,Array.getElem?_map,List.getElem?_toArray]
  cases hs : p.slots[i]? with
  | none => exact absurd (List.getElem?_eq_none_iff.mp hs) (Nat.not_le.mpr hi)
  | some slot =>
    cases slot with
    | none => exact seed.retained i hs free
    | some k =>
      obtain ⟨same,hw⟩ := seed.literals i k hs
      change b i < 2^min p.width (FirstFailure.bitlen k)
      rw [same]
      rcases Nat.le_total p.width (FirstFailure.bitlen k) with h|h
      · rwa [Nat.min_eq_left h]
      · rw [Nat.min_eq_right h]; exact FirstFailure.literal k

-- An omitted destination has the width propagated by its definition.
-- The supplied capacity only matters for an actual retained variable.
@[macro_inline] def propagated (p : Plan) (c : Nat → Nat) :=
  let t := scan p.width c (initial p) (No.Boundary.definitions .affine p)
  width p.width c t

theorem propagated_bound {c : Nat → Nat}
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) (seed : Sized p c b) :
    ∀ i, i < p.slots.length →
      replay (AffinePartition.definitions p (policy p c)) b i < 2^propagated p c i := by
  have region := No.Boundary.region p scope
  have size : (initial p).size = p.slots.length := by simp [initial]
  intro i hi
  apply sweep p.width c (policy p c) (No.Boundary.definitions .affine p) (initial p) b
    region.order (AffinePartition.ordered p (policy p c)) _ _ _ (begin_ok seed) i (by rwa [size])
  · rw [size]; exact region.scope
  · intro j hj
    simp [initial,No.Boundary.private_slot .affine p j hj]
  · intro d hd
    have slot := No.Boundary.private_slot .affine p d.z (List.mem_map_of_mem hd)
    simp [policy,slot]

theorem bounded_by {c : Nat → Nat}
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) (seed : Sized p c b) :
    ∀ i, i < p.slots.length →
      replay (AffinePartition.definitions p (policy p c)) b i < 2^p.width :=
  fun i hi => FirstFailure.widen (propagated_bound scope seed i hi) (Nat.min_le_left ..)

/-- Uniform fallback. The full replay fits even if every residual check fails. -/
theorem bounded (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) (seed : Seed p b) :
    ∀ i, i < p.slots.length → replay (omitted p) b i < 2^p.width := by
  apply bounded_by (c := fun _ => p.width) scope
  constructor
  · intro i k slot
    have same := seed.literals _ _ slot
    refine ⟨same,?_⟩
    rw [← same]
    apply seed.retained _ (List.getElem?_eq_some_iff.mp slot).choose
    intro h
    have := AffinePartition.private_slot p (allow p) i h
    simp [slot] at this
  · intro i slot free
    simpa using seed.retained i (List.getElem?_eq_some_iff.mp slot).choose free

/-- Exact arithmetic reduces to the remaining checks, with no separate
    range premise on the reconstructed vector. -/
theorem eliminate (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) (seed : Seed p b) :
    (∃ v, AffineTape.Boundary (omitted p) b v ∧ Checked p.gates p.width v) ↔
      Accept (remaining p) (replay (omitted p) b) := by
  rw [AffineTape.eliminate (AffinePartition.ordered p (allow p))
    (Residual.covers (AffinePartition.partition p (allow p)))]
  exact and_iff_right fun g hg i hi => bounded scope seed i (scope g hg i hi)

-- Honest small operands fit. An arbitrary boundary may instead contain
-- the largest word, so the increment must be checked.
#guard
  let p : Plan := ⟨16,[none,some 1,none],[.add 0 1 2]⟩
  let b := values [65535,1,0]
  check p [7,8] && !check p [65535,0] &&
    replay (No.Boundary.definitions .affine p) b 2 == 65536 &&
    replay (omitted p) b 2 == 0 && remaining p == p.gates

-- Propagate 0, 8, 16 and 16 bits. The first output is declared out
-- of order, an exact-width product may be copied, and repeated rows
-- keep their original positions. Two variable operands always stay
-- nonlinear, even when one happens to denote zero.
private def chain : Plan :=
  ⟨16,[none,some 0,some 1,some 255,none,none,none,none,none,none],
   [.mul 1 4 0,.add 0 3 5,.mul 3 5 6,.mul 6 2 7,.add 7 2 8,
    .mul 3 5 6,.mul 0 5 9,.eq 7 6]⟩

#guard (omitted chain).map Def.z == [0,5,6,7]
#guard remaining chain == [.add 7 2 8,.mul 3 5 6,.mul 0 5 9,.eq 7 6]
#guard check chain [0,7,255,65025,65025,65026,0]

-- A literal comparison and a retained writer could force wire 0 to
-- zero. Neither is a premise for dropping either later row.
#guard
  let p : Plan := ⟨512,[none,some 0,some 2,none,none,none],
    [.le 0 1,.add 1 1 0,.mul 0 2 3,.add 3 3 4,.mul 4 1 5]⟩
  (omitted p).map Def.z == [5] &&
    remaining p == [.le 0 1,.add 1 1 0,.mul 0 2 3,.add 3 3 4] &&
    check p [0,0,0,0]

-- The discarded placeholder may itself exceed the header.
#guard
  let p : Plan := ⟨16,[none,some 0,none],[.add 0 1 2]⟩
  replay (omitted p) (values [65535,0,65536]) 2 == 65535

#print axioms propagated_bound
#print axioms bounded_by
#print axioms bounded
#print axioms eliminate
end No.AffineWidth

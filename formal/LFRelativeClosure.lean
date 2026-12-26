import LFRelativeHorn
import LFRelativeAbsence

/- Reference semantics for the Horn criterion. A derived family must
   remain unmarked. A derived headless clause rules out every proposal.
   This specification runs independently of any bounded agenda. -/
namespace No.LFRelative.Horn
set_option autoImplicit false

inductive Derived (cs : List Clause) : Option Nat → Prop where
  | fire (c : Clause) (mem : c ∈ cs)
      (need : ∀ i ∈ c.needs, Derived cs (some i)) : Derived cs c.out

variable {cs : List Clause} {o : Option Nat} {m : Nat → Bool}

theorem Derived.least (hit : Derived cs o) {p : Option Nat → Prop}
    (closed : ∀ c ∈ cs, (∀ i ∈ c.needs, p (some i)) → p c.out) : p o := by
  induction hit with
  | fire c mem _ ih => exact closed c mem ih

theorem Derived.forced (hit : Derived cs o) (ok : ∀ c ∈ cs, Respects m c) :
    ∃ i, o = some i ∧ m i = false := by
  apply hit.least (p:=fun a => ∃ i, a = some i ∧ m i = false)
  intro c mem need
  rcases ok c mem with ⟨i,h,on⟩ | off
  · obtain ⟨j,eq,off⟩ := need i h
    cases eq
    exact Bool.noConfusion (off.symm.trans on)
  · exact off

private def ready (live : List (Option Nat)) (c : Clause) :=
  c.needs.all fun i => decide (some i ∈ live)

-- Each step removes one satisfied clause. Even a repeated head or
-- an empty list of premises consumes exactly one step.
private def scan : Nat → List Clause → List (Option Nat) → List (Option Nat)
  | 0,_,live => live
  | n+1,pending,live =>
    match pending.find? (ready live) with
    | none => live
    | some c => scan n (pending.erase c) (c.out :: live)

def closure (cs : List Clause) := scan cs.length cs []

private theorem fixed {pending : List Clause} {live : List (Option Nat)}
    (sound : ∀ x ∈ live, Derived cs x)
    (waiting : ∀ c ∈ cs, c ∈ pending ∨ c.out ∈ live)
    (halt : pending.find? (ready live) = none) : o ∈ live ↔ Derived cs o := by
  refine ⟨sound o,fun hit => hit.least (p:=fun x => x ∈ live) ?_⟩
  intro c mem need
  rcases waiting c mem with left | known
  · exact False.elim ((List.find?_eq_none.mp halt c left)
      (List.all_eq_true.mpr (fun i hi => decide_eq_true (need i hi))))
  · exact known

private theorem exact_scan (fuel : Nat) {pending : List Clause} {live : List (Option Nat)}
    (size : pending.length ≤ fuel) (valid : pending ⊆ cs)
    (sound : ∀ x ∈ live, Derived cs x)
    (waiting : ∀ c ∈ cs, c ∈ pending ∨ c.out ∈ live) :
    o ∈ scan fuel pending live ↔ Derived cs o := by
  induction fuel generalizing pending live with
  | zero =>
    obtain rfl : pending = [] := by simpa using size
    exact fixed sound waiting rfl
  | succ n ih =>
    rw [scan]
    split
    · exact fixed sound waiting (by assumption)
    · rename_i c hit
      have there := List.mem_of_find?_eq_some hit
      have enabled := List.find?_some hit
      apply ih
      · rw [List.length_erase_of_mem there]
        omega
      · exact fun _ h => valid (List.mem_of_mem_erase h)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|known
        · exact .fire c (valid there) fun i hi =>
            sound _ (of_decide_eq_true (List.all_eq_true.mp enabled i hi))
        · exact sound x known
      · intro d mem
        by_cases eq : d = c
        · subst d; exact .inr List.mem_cons_self
        exact (waiting d mem).imp (List.mem_erase_of_ne eq).mpr (List.mem_cons_of_mem _)

theorem closure_iff : o ∈ closure cs ↔ Derived cs o :=
  exact_scan _ (Nat.le_refl _) (List.Subset.refl _) (by simp) (fun _ h => .inl h)

-- Mark the complement of the least closed set. Only user families
-- have mark bits, so a derived none is an independent obstruction.
def strongest (cs : List Clause) : Nat → Bool :=
  let live := closure cs
  fun i => decide (some i ∉ live)

theorem strongest_iff (cs : List Clause) (i : Nat) :
    strongest cs i = true ↔ ¬ Derived cs (some i) := by
  simp only [strongest,decide_eq_true_eq,closure_iff]

def Justified (cs : List Clause) (m : Nat → Bool) :=
  ∀ i, m i = false → Derived cs (some i)

theorem justified (cs : List Clause) : Justified cs (strongest cs) := by
  intro i off
  simpa [strongest,closure_iff] using off

theorem dominates {candidate : Nat → Bool} (just : Justified cs candidate)
    (ok : ∀ c ∈ cs, Respects m c) : ∀ i, m i → candidate i := by
  intro i on
  cases bad : candidate i <;> try rfl
  obtain ⟨j,hit,off⟩ := (just i bad).forced ok
  cases hit
  exact Bool.noConfusion (off.symm.trans on)

theorem maximal (ok : ∀ c ∈ cs, Respects m c) : ∀ i, m i → strongest cs i :=
  dominates (justified cs) ok

theorem consistent :
    (∀ c ∈ cs, Respects (strongest cs) c) ↔ ¬ Derived cs none := by
  constructor
  · intro ok bad
    obtain ⟨_,absurd,_⟩ := bad.forced ok
    contradiction
  · intro no c mem
    by_cases unmet : ∃ i ∈ c.needs, strongest cs i = true
    · exact .inl unmet
    have fired : Derived cs c.out := .fire c mem fun i hi =>
      justified cs i (Bool.eq_false_iff.mpr fun on => unmet ⟨i,hi,on⟩)
    right
    cases eq : c.out with
    | none => exact False.elim (no (eq ▸ fired))
    | some i =>
      refine ⟨i,rfl,Bool.eq_false_iff.mpr fun on => ?_⟩
      exact (strongest_iff cs i).mp on (eq ▸ fired)

theorem satisfiable :
    (∃ m, ∀ c ∈ cs, Respects m c) ↔ ¬ Derived cs none := by
  constructor
  · rintro ⟨_,ok⟩ bad
    obtain ⟨_,absurd,_⟩ := bad.forced ok
    contradiction
  · exact fun no => ⟨_,consistent.mpr no⟩

#print axioms Derived.least
#print axioms Derived.forced
#print axioms closure_iff
#print axioms strongest_iff
#print axioms maximal
#print axioms consistent
#print axioms satisfiable

variable {s : Source}

-- Include the types of the goal's outer binders, which act as
-- assumptions when the checker enters the body.
def reference (s : Source) := validate s (strongest (rules s))

theorem complete (just : Justified (rules s) m) (closed : ∀ c ∈ rules s, Respects m c)
    (possible : ∃ other, validate s other) : validate s m := by
  obtain ⟨other,works⟩ := possible
  obtain ⟨safe,wanted⟩ := validate_iff.mp works
  exact validate_iff.mpr ⟨closed,terminal_mono (dominates just safe) wanted⟩

theorem reference_iff : reference s = true ↔ ∃ m, validate s m := by
  refine ⟨fun ok => ⟨_,ok⟩,?_⟩
  rintro ⟨m,valid⟩
  have safe := (validate_iff.mp valid).1
  exact complete (justified _) (consistent.mpr (satisfiable.mp ⟨m,safe⟩)) ⟨m,valid⟩

theorem reference_spec : reference s = true ↔
    none ∉ closure (rules s) ∧ terminal (strongest (rules s)) s.goal := by
  rw [reference,validate_iff,consistent,closure_iff]

-- Every valid marking lies below the greatest one, independently of
-- how any particular bounded proposal was produced.
theorem greatest (valid : validate s m) :
    reference s ∧ ∀ i, m i → strongest (rules s) i :=
  ⟨reference_iff.mpr ⟨m,valid⟩,maximal (validate_iff.mp valid).1⟩

theorem reference_reject {src : String} (parsed : parse src = some s)
    (ok : reference s) (dag : String) : verify src dag = false := by
  obtain ⟨safe,no⟩ := Bool.and_eq_true_iff.mp ok
  exact Absence.reject parsed (List.all_eq_true.mp safe) no dag

-- The outer ticket argument makes both the ticket and its
-- consequence available to the body.
#guard Id.run do
  let base := "ticket : type\nreceipt : type\npay : ticket -o receipt\n"
  let some closed := parse (base ++ "%synth go : receipt\n") | return false
  let some opened := parse (base ++ "%synth go : ticket -o receipt\n") | return false
  let some blocked := parse (base ++ "bad : void\n%synth go : receipt\n") | return false
  return reference closed && !reference opened && !reference blocked &&
    !(strongest (rules opened) 0) && !(strongest (rules opened) 1) &&
    (closure (rules blocked)).contains none

-- Cycles, repeated prerequisites, and a conclusion seen before its seed.
#guard Id.run do
  let loop : List Clause := [⟨[1],some 0⟩,⟨[0,0],some 1⟩]
  let seeded := closure (loop ++ [⟨[],some 0⟩])
  return (closure loop).isEmpty && seeded.contains (some 0) && seeded.contains (some 1)

#print axioms complete
#print axioms reference_iff
#print axioms reference_spec
#print axioms greatest
#print axioms reference_reject
end No.LFRelative.Horn

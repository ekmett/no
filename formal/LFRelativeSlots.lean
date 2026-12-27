import LFRelativeSequence

/- Logical variable occurrences follow the source application spine
   from left to right. Repeated named occurrences share a slot and a
   wildcard gets the next fresh slot regardless of earlier names. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Explicit (Raw)
abbrev Visit := String × Nat

inductive Occurrences (names : List String) : Raw → Raw → List Visit → Prop where
  | atom {i} : Occurrences names (.atom i) (.atom i) []
  | num {n} : Occurrences names (.num n) (.num n) []
  | var {i n j} : names[i]? = some n → Occurrences names (.var i) (.var j) [(n,j)]
  | app {f g x y left right} : Occurrences names f g left → Occurrences names x y right →
      Occurrences names (.app f x) (.app g y) (left ++ right)

def SameSlot (x y : Visit) := x.2 = y.2 ↔ x.1 = y.1 ∧ y.1 ≠ "_"

structure Indexed (s : Numbering) (xs : List Visit) : Prop where
  stable : xs.Pairwise SameSlot
  small : ∀ p ∈ xs, p.2 < s.next
  named : ∀ p ∈ xs, p.1 ≠ "_" → s.assigned.lookup p.1 = some p.2
  saved : ∀ name j, s.assigned.lookup name = some j → (name,j) ∈ xs

variable {s t : Numbering} {xs : List Visit} {name : String} {j : Nat}

private theorem Indexed.reused (h : Indexed s xs) (named : name ≠ "_")
    (known : s.assigned.lookup name = some j) (p : Visit) (mem : p ∈ xs) :
    SameSlot p (name,j) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨k,hk,entry⟩ := List.mem_iff_getElem.mp (h.saved _ _ known)
  rcases Nat.lt_trichotomy i k with lt | eq | gt
  · simpa [entry] using (List.pairwise_iff_getElem.mp h.stable i k hi hk lt)
  · subst i
    simp [SameSlot,entry,named]
  · have rev := List.pairwise_iff_getElem.mp h.stable k i hk hi gt
    rw [entry] at rev
    unfold SameSlot at *
    grind

private theorem Indexed.step (h : Indexed s xs) (pick : s.use name = (j,t)) :
    Indexed t (xs ++ [(name,j)]) := by
  have extend (same : ∀ p ∈ xs, SameSlot p (name,j)) :
      (xs ++ [(name,j)]).Pairwise SameSlot :=
    List.pairwise_append.mpr ⟨h.stable,by simp,by simpa using same⟩
  unfold Numbering.use at pick
  split at pick
  · subst name; cases pick
    refine ⟨extend ?_,List.forall_mem_append.mpr ⟨?_,?_⟩,
      List.forall_mem_append.mpr ⟨h.named,by simp⟩,?_⟩
    · exact fun p mem => by simp [SameSlot,Nat.ne_of_lt (h.small p mem)]
    · exact fun p mem => Nat.lt_succ_of_lt (h.small p mem)
    · simp
    · exact fun n i hit => List.mem_append_left _ (h.saved n i hit)
  rename_i named
  split at pick
  · rename_i atName
    cases pick
    have used := h.saved _ _ atName
    refine ⟨extend (h.reused named atName),
      List.forall_mem_append.mpr ⟨h.small,by simpa using h.small _ used⟩,
      List.forall_mem_append.mpr ⟨h.named,by simp [atName]⟩,
      fun n i hit => List.mem_append_left _ (h.saved n i hit)⟩
  rename_i fresh
  cases pick
  have other (p : Visit) (mem : p ∈ xs) : p.1 ≠ name := by
    intro eq
    have old := h.named p mem (by simpa [eq] using named)
    rw [eq,fresh] at old
    contradiction
  refine ⟨extend ?_,List.forall_mem_append.mpr ⟨?_,by simp⟩,
    List.forall_mem_append.mpr ⟨?_,by simp [List.lookup_cons]⟩,?_⟩
  · exact fun p mem => by simp [SameSlot,Nat.ne_of_lt (h.small p mem),other p mem]
  · exact fun p mem => Nat.lt_succ_of_lt (h.small p mem)
  · exact fun p mem ok => by simp [List.lookup_cons,beq_eq_false_iff_ne.mpr (other p mem),h.named p mem ok]
  · intro n i hit
    by_cases eq : n = name
    · simp [eq] at hit; simp [eq,hit]
    · exact List.mem_append_left _ (h.saved n i (by simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] using hit))

variable {names : List String} {a b : Raw}

inductive Numbered : Numbering → List Visit → Numbering → Prop where
  | nil {s} : Numbered s [] s
  | cons {s t u name i rest} : Numbering.use s name = (i,t) → Numbered t rest u →
      Numbered s ((name,i)::rest) u

theorem Numbered.append {ys : List Visit} {u : Numbering}
    (h : Numbered s xs t) (g : Numbered t ys u) : Numbered s (xs ++ ys) u := by
  induction h with
  | nil => exact g
  | cons first _ ih => exact .cons first (ih g)

theorem allocation (ok : allocate names a s = some (b,t)) :
    ∃ vs, Occurrences names a b vs ∧ Numbered s vs t := by
  induction a generalizing s b t with
  | atom => cases ok; exact ⟨[],.atom,.nil⟩
  | num => cases ok; exact ⟨[],.num,.nil⟩
  | var i =>
    rw [allocate] at ok
    obtain ⟨n,atName,rest⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at rest
    cases picked : s.use n with
    | mk j r =>
      rw [picked] at rest
      cases rest
      exact ⟨_,.var atName,.cons picked .nil⟩
  | app f x hf hx =>
    simp [allocate,Option.bind_eq_some_iff] at ok
    obtain ⟨g,u,first,y,last,rfl⟩ := ok
    obtain ⟨left,fn,middle⟩ := hf first
    obtain ⟨right,arg,done⟩ := hx last
    exact ⟨_,.app fn arg,middle.append done⟩
  | _ => contradiction

def Full (s : Numbering) (xs : List Visit) :=
  ∀ i, i < s.next ↔ ∃ n, (n,i) ∈ xs

private theorem Numbered.index {ys : List Visit} (h : Numbered s ys t)
    (prior : Indexed s xs) (full : Full s xs) :
    Indexed t (xs ++ ys) ∧ Full t (xs ++ ys) := by
  induction h generalizing xs with
  | nil => simpa using And.intro prior full
  | @cons s t u n j ys step _ ih =>
    have fresh := prior.step step
    have complete : Full t (xs ++ [(n,j)]) := by
      intro i
      constructor
      · intro lt
        have size : i < s.next ∨ i = j := by
          unfold Numbering.use at step
          split at step
          · cases step; dsimp at lt; omega
          split at step <;> cases step <;> try dsimp at lt
          all_goals omega
        rcases size with old|rfl
        · obtain ⟨m,mem⟩ := (full i).mp old
          exact ⟨m,List.mem_append_left _ mem⟩
        exact ⟨n,by simp⟩
      · rintro ⟨m,mem⟩
        exact fresh.small _ mem
    simpa [List.append_assoc] using ih fresh complete

private theorem Numbered.from_empty (h : Numbered {} xs t) : Indexed t xs ∧ Full t xs :=
  h.index (xs:=[]) ⟨by simp,by simp,by simp,by simp⟩ (by simp [Full])

private theorem Numbered.split {tail : List Visit}
    (h : Numbered s (xs ++ tail) t) :
    ∃ mid, Numbered s xs mid ∧ Numbered mid tail t := by
  induction xs generalizing s with
  | nil => exact ⟨s,.nil,h⟩
  | cons x xs ih =>
    cases h with
    | cons first rest =>
      obtain ⟨mid,pre,post⟩ := ih rest
      exact ⟨mid,.cons first pre,post⟩

-- The first mention of a name and every wildcard take the first
-- unoccupied position. All earlier positions have actually been used.
theorem Numbered.first {tail : List Visit}
    (h : Numbered {} (xs ++ (name,j)::tail) t)
    (fresh : name = "_" ∨ ∀ i, (name,i) ∉ xs) :
    ∀ i, i < j ↔ ∃ other, (other,i) ∈ xs := by
  obtain ⟨mid,first,rest⟩ := h.split
  obtain ⟨state,full⟩ := first.from_empty
  cases rest with
  | cons step _ =>
    unfold Numbering.use at step
    split at step
    · cases step; exact full
    rename_i named
    split at step
    · rename_i hit
      exact False.elim ((fresh.resolve_left named) _ (state.saved _ _ hit))
    cases step; exact full

theorem stable_slots (ok : allocate names a {} = some (b,t)) :
    ∃ vs, Occurrences names a b vs ∧ Numbered {} vs t ∧
      vs.Pairwise SameSlot ∧ Full t vs := by
  obtain ⟨vs,visits,state⟩ := allocation ok
  exact ⟨vs,visits,state,state.from_empty.1.stable,state.from_empty.2⟩

-- Recover the actual source row, lexical parse, pattern slots and
-- canonical annotation for any open query in the completed context.
theorem Requested.slots {c : Context} {fields : List (List String)} {left : Nat}
    {qs : List Query} {q : Query} (h : Requested c fields left qs) (row : qs[j]? = some q)
    (openQuery : q.arity ≠ 0) :
    ∃ fs localNames, ∃ term : Syntax.Term, ∃ pat visits, ∃ final : Numbering,
      fields[j]? = some fs ∧ variables fs = some localNames ∧
      Syntax.query c.names (localNames.map (·,[])) 257 (fs ++ [";"]) = some (term,[";"]) ∧
      pattern c q.goal [] = some pat ∧ q.pattern = "query " ++ pat ∧
      Occurrences localNames term.raw q.goal visits ∧ Numbered {} visits final ∧
      visits.Pairwise SameSlot ∧ Full final visits ∧ q.arity = final.next := by
  induction h generalizing j with
  | done => contradiction
  | @ask fs rest n names term goal slots pat more _ localNames written _ allocated _ raw _ ih =>
    cases j with
    | succ k => exact ih (j:=k) row
    | zero =>
      cases row
      have family := (registration_cases raw).resolve_right (fun h => openQuery h.1)
      unfold instantiateSlots at allocated
      split at allocated
      · cases allocated; exact False.elim (openQuery rfl)
      obtain ⟨vs,occ,trace,stable,full⟩ := stable_slots allocated
      exact ⟨_,_,_,_,_,_,rfl,localNames,written,family,rfl,occ,trace,stable,full,rfl⟩

#print axioms allocation
#print axioms Numbered.first
#print axioms stable_slots
#print axioms Requested.slots
end No.LFRelative.Sequence

namespace No.LFRelative.Syntax
set_option autoImplicit false

-- Reading a literal in source and reading a numeral leaf from the
-- public graph agree exactly, including every rejection.
theorem natural_graph (nodes : Array Explicit.Entry) (tags : Array EventText.Subject.Tags)
    (token : String) :
    EventText.Subject.ordinary nodes tags ["num",token] =
      (natural token).map (fun n => (⟨.num n,1,1⟩,id,[])) := by
  by_cases short : token.length ≤ 78
  · have width : token.length ≤ 4096 := by omega
    cases hit : token.toNat? with
    | none => simp [EventText.Subject.ordinary,natural,short,guard,hit]
    | some n =>
      by_cases valid : token = toString n ∧ n < 2^256
      · obtain ⟨rfl,small⟩ := valid
        simp [EventText.Subject.ordinary,natural,short,guard,hit,small,Explicit.node,width]; rfl
      · simp [EventText.Subject.ordinary,natural,short,guard,hit,valid]; rfl
  · simp [EventText.Subject.ordinary,natural,guard,short]; rfl

#print axioms natural_graph
end No.LFRelative.Syntax

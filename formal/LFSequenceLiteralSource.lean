import LFSequenceRowsSound

/- A selected numeral has a concrete origin in the type of an earlier
   declaration. No later premise or proposed proof can supply it. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative (Entry InScope arrayPrefix)
open Explicit (Raw)
open LFRelative.Sequence (Schedule)

namespace Numerals

inductive Tree : Raw → Prop where
  | name (i : Nat) : Tree (.atom (i+3))
  | literal {n : Nat} : n < 2^256 → Tree (.num n)
  | app {f x : Raw} : Tree f → Tree x → Tree (.app f x)

inductive Occurs (n : Nat) : Raw → Prop where
  | here : Occurs n (.num n)
  | left {f x : Raw} : Occurs n f → Occurs n (.app f x)
  | right {f x : Raw} : Occurs n x → Occurs n (.app f x)

def Observed (t : Raw) (n : Nat) :=
  (∃ f x, t = .app f x) ∧ Tree t ∧ Occurs n t

private theorem scanned {t : Raw} {acc ns : List Nat} (hit : operands t acc = some ns) :
    Tree t ∧ ∀ n ∈ ns, Occurs n t ∨ n ∈ acc := by
  induction t,acc using operands.induct generalizing ns with
  | case1 i => cases hit; exact ⟨.name i,fun _ h => .inr h⟩
  | case2 n tail bound =>
    simp [operands,bound] at hit
    subst ns
    refine ⟨.literal bound,?_⟩
    intro k h
    rcases List.mem_cons.mp h with rfl|mem
    · exact .inl .here
    exact .inr mem
  | case3 _ _ big => simp [operands,big] at hit
  | case4 f x tail right left =>
    rw [operands] at hit
    obtain ⟨xs,hx,hf⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨a,first⟩ := left xs hf
    obtain ⟨b,last⟩ := right hx
    refine ⟨.app a b,?_⟩
    intro n h
    rcases first n h with seen|rest
    · exact .inl (.left seen)
    exact (last n rest).imp_left Occurs.right
  | case5 _ _ a b c => rw [operands.eq_4 _ _ a b c] at hit; contradiction

theorem source {ds : Array Entry} {n j : Nat} (h : (n,j) ∈ facts ds) :
    ∃ d, ds[j]? = some d ∧ Observed d.ty n := by
  obtain ⟨⟨d,i⟩,row,mem⟩ := List.mem_flatMap.mp h
  dsimp only at mem
  split at mem <;> try contradiction
  rename_i f x eq
  cases seen : operands d.ty [] with
  | none => simp [seen] at mem
  | some ns =>
    obtain ⟨tree,occ⟩ := scanned seen
    simp [seen] at mem
    obtain ⟨_,present,rfl,rfl⟩ := mem
    exact ⟨d,by simpa using List.mem_zipIdx_iff_getElem?.mp row,
      ⟨_,_,eq⟩,tree,(occ _ present).resolve_right (by simp)⟩

private theorem indexed {entries : List (Nat × Nat)} {m : Std.HashMap Nat Nat} {n j : Nat}
    (h : (index entries m)[n]? = some j) : (n,j) ∈ entries ∨ m[n]? = some j := by
  unfold index at h
  induction entries generalizing m with
  | nil => exact .inr h
  | cons p es ih =>
    rcases ih h with rest|inserted
    · exact .inl (List.mem_cons_of_mem _ rest)
    rw [Std.HashMap.getElem?_insertIfNew] at inserted
    split at inserted
    · rename_i fresh
      exact .inl (List.mem_cons.mpr (.inl (Prod.ext (beq_iff_eq.mp fresh.1).symm
        (Option.some.inj inserted).symm)))
    exact .inr inserted
end Numerals

theorem Problem.prior_num {s : Schedule} (p : Problem s) {i n : Nat} {row : Row} {c : Candidate}
    (atRow : p.rows[i]? = some row) (mem : c ∈ row) (eq : c.term = .num n) :
    i < s.targets.length ∧ ∃ j d, j < p.start+i ∧ s.decls[j]? = some d ∧ InScope j d.ty ∧
      (∃ k, (arrayPrefix s.decls.toArray j).formed d.ty = some k) ∧ Numerals.Observed d.ty n := by
  have observed := List.all_eq_true.mp (List.all_eq_true.mp p.observed (row,i)
    (List.mem_zipIdx_iff_getElem?.mpr atRow)) c mem
  simp only [eq,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at observed
  obtain ⟨before,j,hit,lt⟩ := observed
  split at hit
  · have seen := (Numerals.indexed hit).resolve_right (by simp)
    obtain ⟨d,slot,occ⟩ := Numerals.source seen
    rw [List.getElem?_toArray] at slot
    obtain ⟨_,formed⟩ := Option.isSome_iff_exists.mp p.formed
    have checked := LFRelative.all_formed formed slot
    rw [Nat.zero_add] at checked
    exact ⟨before,j,d,lt,slot,checked.1,checked.2,occ⟩
  · simp at hit

#print axioms Numerals.source
#print axioms Problem.prior_num
end No.LFSequencePlan

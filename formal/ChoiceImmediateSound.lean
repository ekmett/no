import ChoiceImmediate
import ChoiceResolvedArcs

/- A requested immediate name can itself refer to an earlier binding.
   The selected occurrence and the requested key then resolve through
   precisely the same chain, with no change in the candidate ordinal. -/
namespace No.ChoiceRelation.Immediate
set_option autoImplicit false
open Resolved (Data Requests sane widths grouped axes link)
open Partial (Reduction)

variable {base : Nat} {rows : List Data} {js full : List Nat} {r : Reduction}

theorem consistent_iff {xs : Requests} :
    consistent xs ↔ ∀ x ∈ xs, xs.lookup x.1 = some x.2 := by
  simp only [consistent,List.all_eq_true,Permutation.mem_eraseDups,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq]
  constructor
  · rintro h ⟨i,v⟩ mem
    exact (h i (List.mem_map.mpr ⟨(i,v),mem,rfl⟩) _ mem).resolve_left (by simp)
  · rintro h i _ ⟨j,v⟩ mem
    by_cases eq : i = j
    · subst j; exact .inr (h _ mem)
    exact .inl eq

theorem valid (ok : Valid base rows js) : Resolved.Valid base rows js := by
  obtain ⟨shape,consistent,within,tests⟩ := ok
  have sane := Resolved.sane_ok shape
  have known := Resolved.computes sane.prior within
  refine ⟨_,within,known.1,known.2,?_⟩
  rintro i r j xs row digit needs ⟨x,v⟩ ask
  have nd := List.all_eq_true.mp (List.all_eq_true.mp consistent _ (List.mem_of_getElem? row))
    xs (List.mem_of_getElem? needs)
  have expected : xs.lookup x = some v := consistent_iff.mp nd _ ask
  have used : x ∈ axes r := Permutation.mem_eraseDups.mpr <|
    List.mem_flatMap.mpr ⟨xs,List.mem_of_getElem? needs,List.mem_map.mpr ⟨_,ask,rfl⟩⟩
  obtain ⟨k,a,pos,label,next⟩ := tests (link rows.toArray r i x) (List.mem_flatMap.mpr
    ⟨(r,i),List.mem_zipIdx_iff_getElem?.mpr row,List.mem_map.mpr ⟨_,used,rfl⟩⟩)
  cases Option.some.inj (digit.symm.trans pos)
  simp [link,needs,expected] at label
  have eq := next v label.symm
  obtain ⟨lt,positive,_⟩ := (sane.needs i r row).2 xs (List.mem_of_getElem? needs) (x,v) ask
  obtain ⟨prior,z,w,slot,choice,read⟩ :=
    Resolved.selected within (i:=x) (Nat.lt_trans lt (List.getElem?_eq_some_iff.mp row).choose)
  simp [link,Endpoint.lookup,slot,choice,read] at eq
  subst w
  simpa [Resolved.result,Nat.ne_of_gt (show 0 < v from positive)]
    using known.2 x prior z v slot choice read

theorem lowered (hit : lower base rows = some r) :
    sane base rows ∧ (rows.all fun d => d.needs.all consistent) ∧
    Partial.lower (widths rows) (grouped rows) = some r := by
  simp [lower,guard,Option.bind_eq_some_iff] at hit
  exact ⟨hit.1,by simpa [List.all_eq_true] using hit.2.2⟩

theorem lower_prefix (hit : lower base rows = some r) (len : js.length = rows.length) :
    (r.lift js).take rows.length = js := by
  obtain ⟨_,rfl⟩ := Partial.lowered (lowered hit).2.2
  rw [← len]; simp [Partial.reduce]

theorem lower_complete (hit : lower base rows = some r) (ok : Valid base rows js) :
    ChoiceRelation.Valid r.sizes r.tests (r.lift js) ∧ (r.lift js).take rows.length = js := by
  simpa [widths] using Partial.lower_complete (lowered hit).2.2 ok.2.2

theorem lower_exact (hit : lower base rows = some r) :
    ChoiceRelation.Valid r.sizes r.tests full ↔
      Valid base rows (full.take rows.length) ∧ r.lift (full.take rows.length) = full := by
  obtain ⟨s,c,built⟩ := lowered hit
  simpa only [Valid,s,c,true_and,widths,List.length_map] using
    (Partial.lower_exact (full:=full) built)

#print axioms consistent_iff
#print axioms valid
#print axioms lower_prefix
#print axioms lower_complete
#print axioms lower_exact
end No.ChoiceRelation.Immediate

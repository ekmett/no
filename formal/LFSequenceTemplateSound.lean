import LFSequenceTemplate
import ChoiceTape

/- Each distinct operand fixes the position in a port even when different
   declarations have identical labels. Peeling the exact number of
   applications preserves every fixed operand of the head. -/
namespace No.LFSequencePlan.Template
set_option autoImplicit false
open Explicit (Raw)

variable {t u : Template} {term head : Raw} {args : List (List Raw)}
  {js ks : List Nat} {xs : List Raw} {i : Raw} {j n : Nat}

private theorem fresh {seen : Std.HashSet Raw} (nd : xs.Nodup)
    (absent : ∀ x ∈ xs, x ∉ seen) : RawDistinct.fresh xs seen := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨new,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp absent
    simp only [RawDistinct.fresh,Std.HashSet.containsThenInsert_fst,
      Std.HashSet.containsThenInsert_snd,Bool.and_eq_true,Bool.not_eq_true']
    constructor
    · exact Bool.eq_false_iff.mpr fun h => first (Std.HashSet.contains_iff_mem.mp h)
    · apply ih tail
      intro a ha
      simp [Std.HashSet.mem_insert,rest a ha]
      rintro rfl
      contradiction

theorem valid_iff : t.valid = true ↔ t.Valid := by
  simp only [valid,Valid,List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    List.isEmpty_eq_false_iff]
  constructor
  · intro h ys mem
    exact ⟨(h ys mem).1,(RawDistinct.nodup (h ys mem).2).1⟩
  · intro h ys mem
    exact ⟨(h ys mem).1,fresh (h ys mem).2 (by simp)⟩

private theorem index_iff (nd : xs.Nodup) :
    xs.idxOf? i = some j ↔ xs[j]? = some i := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨new,tail⟩ := List.nodup_cons.mp nd
    rw [List.idxOf?_cons]
    by_cases same : x = i
    · subst x
      cases j with
      | zero => simp
      | succ j =>
        simp only [beq_self_eq_true,ite_true,List.getElem?_cons_succ]
        exact iff_of_false (by simp) fun h => new (List.mem_of_getElem? h)
    cases j <;> simp [same,Option.map_eq_some_iff,ih tail]

theorem indices_iff (ok : ∀ ys ∈ args, ys.Nodup) :
    indices args xs = some js ↔ select args js = some xs := by
  induction args generalizing xs js with
  | nil => cases xs <;> cases js <;> simp [indices,select]
  | cons ys args ih =>
    obtain ⟨nd,tail⟩ := List.forall_mem_cons.mp ok
    cases xs <;> cases js <;> simp [indices,select,Option.bind_eq_some_iff,index_iff nd,ih tail]

theorem selected (ok : select args js = some xs) :
    ChoiceTape.Within (args.map List.length) js ∧ xs.length = args.length := by
  induction args generalizing xs js with
  | nil => cases js <;> cases ok; exact ⟨.nil,rfl⟩
  | cons ys rest ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      simp [select,Option.bind_eq_some_iff] at ok
      obtain ⟨x,atX,tail,read,rfl⟩ := ok
      obtain ⟨bounded,len⟩ := ih read
      exact ⟨.cons (List.getElem?_eq_some_iff.mp atX).choose bounded,by simp [len]⟩

theorem within (hit : t.render js = some term) : ChoiceTape.Within t.sizes js := by
  obtain ⟨_,read,_⟩ := Option.map_eq_some_iff.mp hit
  exact (selected read).1

theorem can_select (bounded : ChoiceTape.Within (args.map List.length) js) :
    ∃ xs, select args js = some xs := by
  induction args generalizing js with
  | nil => cases bounded; exact ⟨[],rfl⟩
  | cons ys rest ih =>
    cases bounded with
    | cons lt tail =>
      obtain ⟨xs,get⟩ := ih tail
      simp [select,List.getElem?_eq_getElem lt,get]

theorem can_render (bounded : ChoiceTape.Within t.sizes js) :
    ∃ term, t.render js = some term := by
  obtain ⟨xs,get⟩ := can_select (args:=t.args) bounded
  exact ⟨_,by rw [render,get]; rfl⟩

theorem anchor_eq (t : Template) :
    t.anchor = t.render (List.replicate t.args.length 0) := rfl

theorem anchor_some (ok : t.Valid) : ∃ term, t.anchor = some term := by
  apply can_render
  unfold sizes
  unfold Valid at ok
  generalize t.args = rows at *
  induction rows with
  | nil => exact .nil
  | cons row rows ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    rw [List.length_cons,List.replicate_succ,List.map_cons]
    exact .cons (List.length_pos_iff.mpr first.1) (ih rest)

@[simp] theorem fixed_render (term : Raw) : (fixed term).render [] = some term := rfl
@[simp] theorem fixed_valid (term : Raw) : (fixed term).Valid := by simp [Valid,fixed]

theorem peel_plug (head : Raw) (xs tail : List Raw) (n : Nat) :
    peel (xs.length+n) (plug head xs) tail = peel n head (xs ++ tail) := by
  induction xs generalizing head n with
  | nil => simp [plug]
  | cons x xs ih =>
    have eq : plug head (x::xs) = plug (.app head x) xs := rfl
    rw [List.length_cons,Nat.succ_add,← Nat.add_succ,eq]
    exact ih _ (n+1)

private theorem peeled (tail : List Raw) (hit : peel n term tail = some (head,xs)) :
    ∃ args, args.length = n ∧ term = plug head args ∧ xs = args ++ tail := by
  induction n,term,tail using peel.induct with
  | case1 t acc =>
    cases hit
    exact ⟨[],rfl,rfl,rfl⟩
  | case2 n f i acc ih =>
    obtain ⟨args,rfl,rfl,rfl⟩ := ih hit
    exact ⟨args ++ [i],by simp,by simp [plug],by simp⟩
  | case3 n f acc nz no =>
    rw [peel.eq_def] at hit
    split at hit
    · contradiction
    · exact False.elim (no _ _ _ rfl rfl)
    · contradiction

theorem locate_iff (ok : t.Valid) :
    t.locate term = some js ↔ t.render js = some term := by
  have distinct : ∀ ys ∈ t.args, ys.Nodup := fun ys h => (ok ys h).2
  constructor
  · intro hit
    simp [locate,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨a,xs,cut,rfl,idx⟩ := hit
    obtain ⟨args,_,eq,same⟩ := peeled [] cut
    simp at same
    subst xs
    exact Option.map_eq_some_iff.mpr ⟨args,(indices_iff distinct).mp idx,eq.symm⟩
  · intro hit
    obtain ⟨xs,chosen,rfl⟩ := Option.map_eq_some_iff.mp hit
    have pos := (indices_iff distinct).mpr chosen
    have stop : peel t.args.length (plug t.head xs) [] = some (t.head,xs) := by
      simpa [peel,(selected chosen).2] using peel_plug t.head xs [] 0
    simp [locate,stop,guard,pos]

theorem unique (ok : t.Valid) (a : t.render js = some term) (b : t.render ks = some term) :
    js = ks :=
  Option.some.inj (((locate_iff ok).mpr a).symm.trans ((locate_iff ok).mpr b))

private theorem split_append (head : Raw) (first rest : List Raw) :
    split head (first ++ rest) = ((split head first).1, (split head first).2 ++ rest) := by
  induction head,first using split.induct with
  | case1 f i xs ih => exact ih
  | case2 h xs blocked => simp [split.eq_2 _ _ blocked]

private theorem split_plug (head : Raw) (xs rest : List Raw) :
    split (plug head xs) rest = split head (xs ++ rest) := by
  induction xs generalizing head with
  | nil => rfl
  | cons x xs ih => exact ih (.app head x)

private theorem prepend (first : List Raw) (picked : select args js = some xs) :
    select (first.map (fun i => [i]) ++ args) (List.replicate first.length 0 ++ js) =
      some (first ++ xs) := by
  induction first with
  | nil => exact picked
  | cons x ys ih => simp [select,List.replicate_succ,ih]

private theorem split_render (hit : t.render js = some term) :
    (split term []).1 = t.domains.1 ∧
      ∃ is, select t.domains.2 is = some (split term []).2 := by
  obtain ⟨xs,picked,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [split_plug,List.append_nil]
  have h := split_append t.head [] xs
  rw [List.nil_append] at h
  rw [h]
  exact ⟨rfl,_,prepend _ picked⟩

private theorem not_apart {bs : List (List Raw)}
    (left : select args js = some xs) (right : select bs ks = some xs) :
    apart args bs = false := by
  induction args generalizing xs bs js ks with
  | nil =>
    cases js <;> cases left
    cases bs <;> cases ks <;> simp [apart,select,Option.bind_eq_some_iff] at right ⊢
  | cons a as ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      simp [select,Option.bind_eq_some_iff] at left
      obtain ⟨x,ax,xs,tail,rfl⟩ := left
      cases bs with
      | nil => cases ks <;> simp [select] at right
      | cons b bs =>
        cases ks with
        | nil => contradiction
        | cons k ks =>
          simp [select,Option.bind_eq_some_iff] at right
          have hit : (Std.HashSet.ofList b).contains x = true :=
            Std.HashSet.contains_iff_mem.mpr (Std.HashSet.mem_ofList.mpr
              (List.contains_iff_mem.mpr (List.mem_of_getElem? right.1)))
          rw [apart]
          simp only [ih tail right.2,Bool.or_false,List.all_eq_false]
          exact ⟨x,List.mem_of_getElem? ax,by simp [hit]⟩

theorem disjoint_sound (apart : t.disjoint u) (left : t.render js = some term)
    (right : u.render ks = some term) : False := by
  obtain ⟨a,_,l⟩ := split_render left
  obtain ⟨b,_,r⟩ := split_render right
  simp [disjoint,a.symm.trans b,not_apart l r] at apart

#print axioms valid_iff
#print axioms locate_iff
#print axioms disjoint_sound
#print axioms can_render
end No.LFSequencePlan.Template

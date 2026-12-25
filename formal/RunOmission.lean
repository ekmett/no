import RankedRuns

/- Omit sorted ordinal positions from sparse support. Both cursors
   refer to the original runs. Removing a value shifts later output
   ranks but never changes which input a subsequent omission names. -/
namespace No.RankedRuns
namespace Omission

private def emit (lo hi : Int) (tail : List Span) :=
  if lo ≤ hi then Span.mk lo hi :: tail else tail

private def walk (rs : List Span) (holes : List Nat) (base : Nat) (rev : List Span) :
    Option (List Span) :=
  match rs,holes with
  | [],[] => some rev.reverse
  | [],_::_ => none
  | s::ss,[] => some (rev.reverseAux (s::ss))
  | s::ss,h::hs =>
    if h < base then none
    else if base + s.width ≤ h then walk ss (h::hs) (base+s.width) (s::rev)
    else
      let x := s.low + (h-base : Nat)
      walk (emit (x+1) s.high ss) hs (h+1) (emit s.low (x-1) rev)
termination_by rs.length + holes.length
decreasing_by
  all_goals simp [emit] <;> split <;> first | omega | simp only [List.length_cons]; omega

def Legal (base n : Nat) (holes : List Nat) :=
  holes.Pairwise (· < ·) ∧ ∀ h ∈ holes, base ≤ h ∧ h < base+n

def before (holes : List Nat) (i : Nat) := (holes.filter (· < i)).length

end Omission

def omitRanks (rs : List Span) (holes : List Nat) := Omission.walk rs holes 0 []

namespace Omission

private inductive Scan : Nat → List Nat → List Int → List Int → Prop where
  | done : Scan b [] xs xs
  | keep (later : ∀ j ∈ hs, b < j) : Scan (b+1) hs xs ys → Scan b hs (x::xs) (x::ys)
  | skip : Scan (b+1) hs xs ys → Scan b (b::hs) (x::xs) ys

private theorem Scan.prefix {b hs xs ys} (as : List Int)
    (later : ∀ j ∈ hs, b + as.length ≤ j)
    (next : Scan (b+as.length) hs xs ys) :
    Scan b hs (as ++ xs) (as ++ ys) := by
  induction as generalizing b with
  | nil => exact next
  | cons a as ih =>
    simp only [List.length_cons, ← Nat.add_assoc] at later next
    refine .keep (fun j h => by have := later j h; omega) (ih (b:=b+1) ?_ ?_)
    · intro j h
      have := later j h
      omega
    · rwa [show b+1+as.length = b+as.length+1 by omega]

private theorem Scan.subset {b hs xs ys} (scan : Scan b hs xs ys) : ys ⊆ xs := by
  have : ys.Sublist xs := by
    induction scan with
    | done => exact List.Sublist.refl _
    | keep _ _ ih => exact List.Sublist.cons₂ _ ih
    | skip _ ih => exact List.Sublist.cons _ ih
  exact this.subset

-- Replaying a surviving rank may yield any number of witnesses.
-- Removing only empty branches preserves order and multiplicity.
private theorem Scan.replay {α : Type} {b hs xs ys} (scan : Scan b hs xs ys)
    (emit : Int → List α) (empty : ∀ i x, b+i ∈ hs → xs[i]? = some x → emit x = []) :
    ys.flatMap emit = xs.flatMap emit := by
  induction scan with
  | done => rfl
  | @keep hs b xs ys x _ _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons,ih]
    intro j y cut read
    exact empty (j+1) y (by rwa [show b+(j+1) = b+1+j by omega]) read
  | @skip b hs xs ys x _ ih =>
    rw [List.flatMap_cons,empty 0 _ (by simp) rfl,List.nil_append]
    exact ih fun j y cut read => empty (j+1) y
      (by rw [show b+(j+1) = b+1+j by omega]; exact List.mem_cons_of_mem _ cut) read

private theorem Scan.lengths {b hs xs ys} (scan : Scan b hs xs ys) :
    ys.length + hs.length = xs.length := by
  induction scan <;> simp_all <;> omega

private theorem Scan.lookup {b hs xs ys} (scan : Scan b hs xs ys) (nd : xs.Nodup)
    {i : Nat} {x : Int} (found : xs[i]? = some x) :
    if b+i ∈ hs then x ∉ ys
    else ∃ j, j + before hs (b+i) = i ∧ ys[j]? = some x := by
  induction scan generalizing i with
  | done => simpa [before] using found
  | @keep hs b xs ys a later next ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    cases i with
    | zero =>
      have absent : b ∉ hs := fun hit => Nat.lt_irrefl _ (later b hit)
      have low : before hs b = 0 := by
        simp only [before,List.length_eq_zero_iff,List.filter_eq_nil_iff,decide_eq_true_eq]
        exact fun j h => Nat.not_lt.mpr (Nat.le_of_lt (later j h))
      simpa [absent,low] using found
    | succ i =>
      have old : xs[i]? = some x := found
      have ne : x ≠ a := by
        rintro rfl
        exact fresh (List.mem_of_getElem? old)
      specialize ih distinct old
      rw [show b+(i+1) = b+1+i by omega]
      split <;> rename_i h
      · rw [if_pos h] at ih
        simp [ne,ih]
      · rw [if_neg h] at ih
        obtain ⟨j,eq,hit⟩ := ih
        exact ⟨j+1,by omega,hit⟩
  | @skip b hs xs ys a next ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    cases i with
    | zero =>
      have eq : a = x := Option.some.inj found
      subst a
      simp
      exact fun mem => fresh (next.subset mem)
    | succ i =>
      specialize ih distinct (i:=i) found
      have later : b < b+1+i := by omega
      rw [show b+(i+1) = b+1+i by omega]
      simpa [before,later,Nat.ne_of_gt later,← Nat.add_assoc] using ih

private theorem spanLength (s : Span) : s.values.length = s.width := by
  simp [Span.values]

private theorem spanSplit (s : Span) (x : Int) (inside : s.has x) :
    s.values = (Span.mk s.low (x-1)).values ++ x :: (Span.mk (x+1) s.high).values := by
  rcases inside with ⟨lo,hi⟩
  apply List.ext_getElem
  · simp only [List.length_append,List.length_cons,spanLength,Span.width]
    omega
  intro i left right
  rw [List.getElem_append]
  split
  · simp [Span.values]
  · rename_i past
    rw [spanLength] at past
    simp only [spanLength,Span.width] at past right ⊢
    rw [List.getElem_cons]
    split <;> simp [Span.values] <;> omega

private theorem emitValues (l h : Int) (rs : List Span) :
    values (emit l h rs) = (Span.mk l h).values ++ values rs := by
  rw [emit]
  split
  · rfl
  · have empty : (Span.mk l h).values = [] := by
      rw [← List.length_eq_zero_iff,spanLength,Span.width]
      dsimp
      omega
    simp [empty]

private theorem split {s : Span} {x : Int} (rs : List Span) (inside : s.has x) :
    values (s::rs) =
      (Span.mk s.low (x-1)).values ++ x :: values (emit (x+1) s.high rs) := by
  rw [emitValues,values,List.flatMap_cons,spanSplit s x inside,List.append_assoc]
  rfl

private theorem legalCons (b n h : Nat) (hs : List Nat) :
    Legal b n (h::hs) ↔ b ≤ h ∧ h < b+n ∧ Legal (h+1) (b+n-(h+1)) hs := by
  simp only [Legal,List.pairwise_cons,List.forall_mem_cons]
  constructor
  · rintro ⟨⟨later,ok⟩,⟨left,right⟩,all⟩
    refine ⟨left,right,ok,fun i mem => ?_⟩
    have := later i mem
    have := all i mem
    omega
  · rintro ⟨left,right,ok,all⟩
    refine ⟨⟨fun i mem => (all i mem).1,ok⟩,⟨left,right⟩,fun i mem => ?_⟩
    have := all i mem
    omega

private theorem headLength (s : Span) (rs : List Span) :
    (values (s::rs)).length = s.width + (values rs).length := by
  simp [values,spanLength]

private theorem part {b h : Nat} {s : Span} (lo : ¬h < b) (hi : ¬b+s.width ≤ h) :
    let x := s.low + (h-b : Nat)
    s.has x ∧ b + (Span.mk s.low (x-1)).values.length = h := by
  simp only [spanLength,Span.has,Span.width] at *
  omega

private theorem accepted (rs hs b rev) :
    (walk rs hs b rev).isSome ↔ Legal b (values rs).length hs := by
  induction rs,hs,b,rev using walk.induct with
  | case1 | case3 => simp [walk,Legal]
  | case2 b rev h hs => simp [walk,legalCons,values]; omega
  | case4 b rev s ss h hs bad => simp [walk,bad,legalCons,Nat.not_le.mpr bad]
  | case5 b rev s ss h hs lo later ih =>
    rw [walk,if_neg lo,if_pos later,ih,headLength,legalCons,legalCons]
    simp [Nat.add_assoc,later,Nat.le_of_not_gt lo]
  | case6 b rev s ss h hs lo hi x ih =>
    have ⟨within,pre⟩ := part lo hi
    rw [walk,if_neg lo,if_neg hi,ih,legalCons,split ss within,List.length_append,List.length_cons]
    rw [← Nat.add_assoc,pre,Nat.add_comm (List.length _) 1,← Nat.add_assoc,Nat.add_sub_cancel_left]
    simp [Nat.le_of_not_gt lo]
    exact ⟨fun result => ⟨by omega,result⟩,And.right⟩

private theorem tail_ok {s rs} (ok : Normal (s::rs)) : Normal rs :=
  ⟨(List.forall_mem_cons.mp ok.1).2,(List.pairwise_cons.mp ok.2).2⟩

private theorem later {s rs} (ok : Normal (s::rs)) {x} (inside : x ∈ values rs) :
    s.high+1 < x := by
  obtain ⟨t,mem,lo,_⟩ := (mem_values ..).mp inside
  exact Int.lt_of_lt_of_le ((List.pairwise_cons.mp ok.2).1 t mem) lo

private theorem prepend {l h rs} (ok : Normal rs) (gap : ∀ x ∈ values rs, h+1 < x) :
    Normal (emit l h rs) := by
  unfold emit
  split
  · refine ⟨List.forall_mem_cons.mpr ⟨by assumption,ok.1⟩,List.pairwise_cons.mpr ⟨?_,ok.2⟩⟩
    exact fun t mem => gap _ ((mem_values ..).mpr ⟨t,mem,Int.le_refl _,ok.1 t mem⟩)
  exact ok

private theorem correct (rs hs b rev) {result : List Span}
    (good : Normal rs) (hit : walk rs hs b rev = some result) :
    ∃ out, result = rev.reverse ++ out ∧ Normal out ∧ Scan b hs (values rs) (values out) := by
  induction rs,hs,b,rev using walk.induct with
  | case1 b rev =>
    exact ⟨[],by simpa [walk] using hit.symm,by simp [Normal],.done⟩
  | case2 => simp [walk] at hit
  | case3 b rev s ss =>
    exact ⟨s::ss,by simpa [walk,List.reverseAux_eq] using hit.symm,good,.done⟩
  | case4 b rev s ss h hs bad => simp [walk,bad] at hit
  | case5 b rev s ss h hs lo late ih =>
    rw [walk,if_neg lo,if_pos late] at hit
    obtain ⟨out,rfl,ok,semantic⟩ := ih (tail_ok good) hit
    have fixed := ((accepted _ _ _ _).mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)).2
    have valid := good.1 _ List.mem_cons_self
    refine ⟨s::out,by simp,?_,?_⟩
    · have := prepend (l:=s.low) ok (fun t mem => later good (semantic.subset mem))
      simpa [emit,valid] using this
    · change Scan _ _ (s.values ++ values ss) (s.values ++ values out)
      exact Scan.prefix _ (fun i mem => by rw [spanLength]; exact (fixed i mem).1)
        (by rw [spanLength]; exact semantic)
  | case6 b rev s ss h hs lo hi x ih =>
    have ⟨inside,pre⟩ := part lo hi
    have ⟨_,bound⟩ := inside
    have valid := (accepted _ _ _ _).mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)
    rw [walk,if_neg lo,if_neg hi] at hit
    obtain ⟨out,rfl,ok,semantic⟩ := ih
      (prepend (tail_ok good) (fun _ => later good)) hit
    refine ⟨emit s.low (x-1) out,?_,prepend ok ?_,?_⟩
    · unfold x emit
      split <;> simp
    · intro z mem
      have seen := semantic.subset mem
      rw [emitValues,List.mem_append,Span.mem,Span.has] at seen
      rcases seen with lower|last
      · dsimp [x] at *; omega
      · have := later good last
        dsimp [x] at *; omega
    · rw [emitValues,split ss inside]
      apply Scan.prefix
      · intro j mem
        rw [pre]
        rcases List.mem_cons.mp mem with rfl|after
        · exact Nat.le_refl _
        · exact Nat.le_of_lt ((List.pairwise_cons.mp valid.1).1 j after)
      · rw [pre]
        exact .skip semantic

private theorem space (rs hs b rev) {out} (hit : walk rs hs b rev = some out) :
    out.length ≤ rev.length + rs.length + hs.length := by
  have bound (l h : Int) (tail) : (emit l h tail).length ≤ tail.length + 1 := by
    unfold emit
    split <;> simp
  induction rs,hs,b,rev using walk.induct with
  | case1 | case3 => simp [walk,List.reverseAux_eq] at hit; subst out; simp
  | case2 => simp [walk] at hit
  | case4 b rev s ss h hs bad => simp [walk,bad] at hit
  | case5 b rev s ss h hs lo late ih =>
    rw [walk,if_neg lo,if_pos late] at hit
    specialize ih hit
    simp only [List.length_cons] at *
    omega
  | case6 b rev s ss h hs lo hi x ih =>
    rw [walk,if_neg lo,if_neg hi] at hit
    specialize ih hit
    have := bound (x+1) s.high ss
    have := bound s.low (x-1) rev
    simp only [List.length_cons]
    omega

private theorem result {rs hs out} (normal : Normal rs) (hit : omitRanks rs hs = some out) :
    Normal out ∧ Scan 0 hs (values rs) (values out) := by
  obtain ⟨got,eq,ok,proof⟩ := correct _ _ _ _ normal hit
  simpa [eq] using And.intro ok proof

end Omission

variable {rs out : List Span} {hs : List Nat}

theorem omitRanks_nil (rs : List Span) : omitRanks rs [] = some rs := by
  cases rs <;> rw [omitRanks,Omission.walk] <;> rfl

theorem omitRanks_some_iff :
    (omitRanks rs hs).isSome ↔ hs.Pairwise (· < ·) ∧ ∀ h ∈ hs, h < size rs := by
  simp [omitRanks,Omission.accepted,Omission.Legal,length]

theorem omitRanks_ok (normal : Normal rs) (hit : omitRanks rs hs = some out) :
    Normal out ∧ size out + hs.length = size rs := by
  obtain ⟨ok,proof⟩ := Omission.result normal hit
  exact ⟨ok,by simpa only [length] using proof.lengths⟩

theorem omitRanks_subset (normal : Normal rs) (hit : omitRanks rs hs = some out) :
    values out ⊆ values rs :=
  (Omission.result normal hit).2.subset

theorem omitRanks_rank (normal : Normal rs) (hit : omitRanks rs hs = some out)
    {x : Int} {i : Nat} (source : select rs i = some x) :
    rank out x = if i ∈ hs then none else some (i - (hs.filter (· < i)).length) := by
  obtain ⟨ok,proof⟩ := Omission.result normal hit
  rw [select_eq] at source
  have loc := proof.lookup (normal.sorted.imp (fun lt => Int.ne_of_lt lt)) source
  rw [Nat.zero_add] at loc
  split <;> rename_i mem
  · rw [if_pos mem] at loc
    cases found : rank out x with
    | none => rfl
    | some j =>
      have impossible := (ok.rank_iff x j).mp found
      rw [select_eq] at impossible
      exact False.elim (loc (List.mem_of_getElem? impossible))
  · rw [if_neg mem] at loc
    obtain ⟨j,eq,found⟩ := loc
    unfold Omission.before at eq
    rw [ok.rank_iff,select_eq,show i - (hs.filter (· < i)).length = j by omega]
    exact found

theorem omitRanks_select (normal : Normal rs) (hit : omitRanks rs hs = some out)
    {x : Int} {i : Nat} (source : select rs i = some x) (kept : i ∉ hs) :
    select out (i - (hs.filter (· < i)).length) = some x := by
  rw [← (omitRanks_ok normal hit).1.rank_iff,omitRanks_rank normal hit source,if_neg kept]

theorem omitRanks_replay {α : Type} (normal : Normal rs) (hit : omitRanks rs hs = some out)
    (emit : Int → List α) (empty : ∀ i ∈ hs, ∀ x, select rs i = some x → emit x = []) :
    (values out).flatMap emit = (values rs).flatMap emit := by
  apply (Omission.result normal hit).2.replay
  simpa [select_eq] using (show ∀ i x, i ∈ hs → select rs i = some x → emit x = []
    from fun i x h => empty i h x)

-- Debit one step per input span and one per proposed hole, as in
-- the bounded solver. A successful scan requires positive fuel left.
def omitWithin (rs : List Span) (hs : List Nat) (fuel : Nat) :=
  let left := fuel - (rs.length + hs.length)
  (if left = 0 then none else omitRanks rs hs, left)

theorem omitWithin_iff {fuel left} :
    omitWithin rs hs fuel = (some out,left) ↔
      omitRanks rs hs = some out ∧ 0 < left ∧ rs.length + hs.length + left = fuel := by
  simp only [omitWithin,Prod.mk.injEq]
  split <;> simp_all <;> omega

theorem omitRanks_capacity (hit : omitRanks rs hs = some out) :
    out.length ≤ rs.length + hs.length := by
  simpa using Omission.space _ _ _ _ hit

#guard omitRanks [⟨-4,-2⟩,⟨10,15⟩] [0,2,3,5,6] ==
  some [⟨-3,-3⟩,⟨11,11⟩,⟨14,15⟩]
#guard omitWithin [⟨-1,0⟩] [0,1] 4 == (some [],1)
#guard omitWithin [⟨-1,0⟩] [0,1] 3 == (none,0)
#guard (omitRanks [⟨1,10⟩] [3,3]).isNone
#guard (omitRanks [⟨1,10⟩] [5,1]).isNone
#guard (omitRanks [⟨1,10⟩] [10]).isNone

#print axioms omitRanks_capacity
#print axioms omitWithin_iff
#print axioms omitRanks_some_iff
#print axioms omitRanks_ok
#print axioms omitRanks_subset
#print axioms omitRanks_rank
#print axioms omitRanks_replay
#print axioms omitRanks_select

end No.RankedRuns

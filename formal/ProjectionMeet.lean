import ReducedCover

/- The two-cursor sweep used when meeting summaries or restricting a
   replayed conclusion to the union of its branch images. Every comparison
   retires one input run. Tied upper endpoints retire the right run. -/
namespace No.Separator
namespace ProjectionMeet

structure Result where
  spans : List Interval
  visits : Nat

def clip (a b : Interval) : Interval := ⟨max a.lo b.lo, min a.hi b.hi⟩

private def emit (i : Interval) (xs : List Interval) : List Interval :=
  if i.lo ≤ i.hi then i :: xs else xs

private def walk : List Interval → List Interval → List Interval → Nat → Result
  | [], _, rev, k | _, [], rev, k => ⟨rev.reverse,k⟩
  | i::xs, j::ys, rev, k =>
    let next := emit (clip i j) rev
    if i.hi < j.hi then walk xs (j::ys) next (k+1)
    else walk (i::xs) ys next (k+1)
termination_by xs ys _ _ => xs.length + ys.length

def intersect (xs ys : List Interval) : Result := walk xs ys [] 0

abbrev Ordered (xs : List Interval) := xs.Pairwise (fun a b => a.hi < b.lo)

-- Each visit retires one of the two heads. Whenever both are present,
-- one head must still remain after the last visit, even on a tie.
private theorem charge (xs ys rev : List Interval) (seen : Nat) :
    let r := walk xs ys rev seen
    r.spans.length + seen ≤ rev.length + r.visits ∧
      r.visits ≤ seen + (xs.length + ys.length - 1) := by
  have size (i : Interval) (acc : List Interval) : (emit i acc).length ≤ acc.length + 1 := by
    unfold emit
    split <;> simp
  fun_induction walk xs ys rev seen
  · simp
  · simp
  all_goals
    rename_i i xs j ys rev k next _ ih
    have step : next.length ≤ rev.length + 1 := size ..
    simp only [List.length_cons] at ih ⊢
    omega

theorem cost (xs ys : List Interval) :
    (intersect xs ys).spans.length ≤ (intersect xs ys).visits ∧
    (intersect xs ys).visits ≤ xs.length + ys.length - 1 := by
  simpa [intersect] using charge xs ys [] 0

private structure Facts (xs ys out : List Interval) : Prop where
  valid : ∀ i ∈ out, i.lo ≤ i.hi
  order : Ordered out
  source : ∀ t ∈ out, ∃ a ∈ xs, ∃ b ∈ ys, t = clip a b
  exact : ∀ x, covered out x ↔ covered xs x ∧ covered ys x

variable {xs ys out : List Interval} {i j : Interval}

private theorem Facts.flip (h : Facts xs ys out) : Facts ys xs out :=
  ⟨h.valid,h.order,by
    intro t member
    obtain ⟨a,ha,b,hb,rfl⟩ := h.source t member
    exact ⟨b,hb,a,ha,by simp [clip,Nat.max_comm,Nat.min_comm]⟩,
    fun x => (h.exact x).trans and_comm⟩

theorem clip_iff (a b : Interval) (x : Nat) : (clip a b).has x ↔ a.has x ∧ b.has x := by
  simp only [clip,Interval.has]
  omega

private theorem cons_iff (a : Interval) (as : List Interval) (x : Nat) :
    covered (a :: as) x ↔ a.has x ∨ covered as x := by simp [covered]

private theorem emit_iff (a : Interval) (as : List Interval) (x : Nat) :
    covered (emit a as) x ↔ a.has x ∨ covered as x := by
  unfold emit
  split
  · exact cons_iff ..
  · have miss : ¬a.has x := by unfold Interval.has; omega
    simp [miss]

private theorem advance (rest : Facts xs (j::ys) out)
    (past : ∀ a ∈ xs, i.hi < a.lo) (later : ∀ b ∈ ys, j.hi < b.lo)
    (before : i.hi ≤ j.hi) : Facts (i::xs) (j::ys) (emit (clip i j) out) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold emit
    split
    · exact List.forall_mem_cons.mpr ⟨by assumption,rest.valid⟩
    · exact rest.valid
  · unfold emit
    split
    · refine List.pairwise_cons.mpr ⟨fun r hr => ?_,rest.order⟩
      have hit : covered out r.lo := ⟨r,hr,Nat.le_refl _,rest.valid r hr⟩
      obtain ⟨a,ha,lo,_⟩ := ((rest.exact _).mp hit).1
      have := past a ha
      simp only [clip]
      omega
    · exact rest.order
  · intro t member
    have fallback (h : t ∈ out) : ∃ a ∈ i::xs, ∃ b ∈ j::ys, t = clip a b := by
      obtain ⟨a,ha,b,hb,eq⟩ := rest.source t h
      exact ⟨a,List.mem_cons_of_mem _ ha,b,hb,eq⟩
    unfold emit at member
    split at member
    · rcases List.mem_cons.mp member with rfl | old
      · exact ⟨i,List.mem_cons_self,j,List.mem_cons_self,rfl⟩
      · exact fallback old
    · exact fallback member
  · intro x
    rw [emit_iff,clip_iff,rest.exact,cons_iff i,cons_iff j]
    have apart : i.has x → ¬covered ys x := by
      rintro ⟨_,hi⟩ ⟨b,hb,lo,_⟩
      have := later b hb
      omega
    exact ⟨fun h => h.elim (fun z => ⟨Or.inl z.1,Or.inl z.2⟩)
      (fun z => ⟨Or.inr z.1,z.2⟩), fun h => h.1.elim
      (fun hit => Or.inl ⟨hit,h.2.resolve_right (apart hit)⟩)
      (fun hit => Or.inr ⟨hit,h.2⟩)⟩

private theorem sweep (l r rev : List Interval) (seen : Nat) (left : Ordered l)
    (right : Ordered r) : ∃ out, (walk l r rev seen).spans = rev.reverse ++ out ∧
      Facts l r out := by
  fun_induction walk l r rev seen
  · refine ⟨[],by simp,by constructor <;> simp [Ordered,covered]⟩
  · refine ⟨[],by simp,by constructor <;> simp [Ordered,covered]⟩
  · rename_i i xs j ys rev k next before ih
    obtain ⟨out,eq,ok⟩ := ih (List.pairwise_cons.mp left).2 right
    have hit := advance ok (List.pairwise_cons.mp left).1 (List.pairwise_cons.mp right).1
      (Nat.le_of_lt before)
    refine ⟨_,?_,hit⟩
    rw [eq]
    unfold next emit
    split <;> simp
  · rename_i i xs j ys rev k next before ih
    obtain ⟨out,eq,ok⟩ := ih left (List.pairwise_cons.mp right).2
    have hit := (advance ok.flip (List.pairwise_cons.mp right).1
      (List.pairwise_cons.mp left).1 (Nat.le_of_not_lt before)).flip
    have commute : clip j i = clip i j := by simp [clip,Nat.max_comm,Nat.min_comm]
    rw [commute] at hit
    refine ⟨_,?_,hit⟩
    rw [eq]
    unfold next emit
    split <;> simp

private theorem result (left : Ordered xs) (right : Ordered ys) :
    Facts xs ys (intersect xs ys).spans := by
  obtain ⟨out,eq,ok⟩ := sweep xs ys [] 0 left right
  simpa [intersect,eq] using ok

theorem intersect_iff (left : Ordered xs) (right : Ordered ys) (x : Nat) :
    covered (intersect xs ys).spans x ↔ covered xs x ∧ covered ys x :=
  (result left right).exact x

theorem ordered (left : Ordered xs) (right : Ordered ys) :
    (intersect xs ys).spans.Pairwise (fun a b => a.hi < b.lo) := (result left right).order

theorem source (left : Ordered xs) (right : Ordered ys) :
    ∀ t ∈ (intersect xs ys).spans, ∃ a ∈ xs, ∃ b ∈ ys, t = clip a b :=
  (result left right).source

theorem valid (left : Ordered xs) (right : Ordered ys) :
    ∀ i ∈ (intersect xs ys).spans, i.lo ≤ i.hi := (result left right).valid

-- Reversing a tie keeps the same intersection but changes the debit.
#guard Id.run do
  let xs := [Interval.mk 0 2, Interval.mk 3 3]
  let ys := [Interval.mk 2 2]
  let a := intersect xs ys
  let b := intersect ys xs
  let edges := fun (r : Result) => r.spans.map (fun s => (s.lo,s.hi))
  return edges a == [(2,2)] && edges a == edges b && a.visits == 1 && b.visits == 2

end ProjectionMeet
namespace Summary
open ProjectionMeet

def restrictRuns (a : Summary) [DecidablePred a.residues] (m : Nat) (spans : List Interval) :=
  let old : Summary := {a with spans := (intersect a.spans spans).spans}
  letI : DecidablePred old.residues := inferInstanceAs (DecidablePred a.residues)
  old.reduce m

variable {a b : Summary} [DecidablePred a.residues] [DecidablePred b.residues] {m : Nat}

theorem restrictRuns_iff {spans : List Interval} (pos : 0 < m)
    (left : a.spans.Pairwise (fun i j => i.hi < j.lo))
    (right : spans.Pairwise (fun i j => i.hi < j.lo)) (x : Nat) :
    (a.restrictRuns m spans).has m x ↔ a.has m x ∧ covered spans x := by
  simp only [restrictRuns,reduce_iff pos]
  simp only [has,intersect_iff left right]
  exact ⟨fun h => ⟨⟨h.1,h.2.1.1,h.2.2⟩,h.2.1.2⟩,
    fun h => ⟨h.1.1,⟨h.1.2.1,h.2⟩,h.1.2.2⟩⟩

def meet (a b : Summary) [DecidablePred a.residues] [DecidablePred b.residues] (m : Nat) :=
  let c : Summary := ⟨clip a.hull b.hull,(intersect a.spans b.spans).spans,
    fun i => a.residues i ∧ b.residues i⟩
  letI : DecidablePred c.residues :=
    fun i => inferInstanceAs (Decidable (a.residues i ∧ b.residues i))
  c.reduce m

theorem meet_iff (pos : 0 < m)
    (left : a.spans.Pairwise (fun i j => i.hi < j.lo))
    (right : b.spans.Pairwise (fun i j => i.hi < j.lo)) (x : Nat) :
    (a.meet b m).has m x ↔ a.has m x ∧ b.has m x := by
  simp only [meet,reduce_iff pos]
  simp only [has,clip_iff,intersect_iff left right]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1.1,h.2.2.1⟩,h.1.2,h.2.1.2,h.2.2.2⟩,
    fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2.1,h.2.2.1⟩,h.1.2.2,h.2.2.2⟩⟩

theorem restrictRuns_ordered {spans : List Interval}
    (left : Ordered a.spans) (right : Ordered spans) :
    Ordered (a.restrictRuns m spans).spans := by
  unfold restrictRuns
  exact (Summary.ordered _ m (ProjectionMeet.ordered left right)).1

theorem meet_ordered (left : Ordered a.spans) (right : Ordered b.spans) :
    Ordered (a.meet b m).spans := by
  unfold meet
  exact (Summary.ordered _ m (ProjectionMeet.ordered left right)).1

instance (a : Summary) [DecidablePred a.residues] (m : Nat) (spans : List Interval) :
    DecidablePred (a.restrictRuns m spans).residues := by
  unfold restrictRuns
  infer_instance

instance (a b : Summary) [DecidablePred a.residues] [DecidablePred b.residues] (m : Nat) :
    DecidablePred (a.meet b m).residues := by
  unfold meet
  infer_instance

end Summary

theorem Conditional.meetSummary {p g h xs ys i m} {a b : Summary}
    [DecidablePred a.residues] [DecidablePred b.residues] (pos : 0 < m)
    (left : a.spans.Pairwise (fun i j => i.hi < j.lo))
    (right : b.spans.Pairwise (fun i j => i.hi < j.lo))
    (one : Conditional p g xs i (a.has m)) (two : Conditional p h ys i (b.has m)) :
    Conditional p (g ++ h) (xs ++ ys) i ((a.meet b m).has m) :=
  (one.meet two).weaken fun x => (Summary.meet_iff pos left right x).mpr

#print axioms ProjectionMeet.intersect_iff
#print axioms ProjectionMeet.ordered
#print axioms ProjectionMeet.source
#print axioms ProjectionMeet.valid
#print axioms ProjectionMeet.cost
#print axioms Summary.restrictRuns_iff
#print axioms Summary.restrictRuns_ordered
#print axioms Summary.meet_iff
#print axioms Summary.meet_ordered
#print axioms Conditional.meetSummary
end No.Separator

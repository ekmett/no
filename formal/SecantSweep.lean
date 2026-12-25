import SecantHull

/- Sort and coalesce one group before either sweep. At the same offset a
   lower and an upper limit do not constrain the slope against each other.
   At distinct offsets every ordered pair contributes, even if one of
   the observations lacks its other endpoint. -/
namespace No.ProductBounds.Secants

structure Column where
  x : Int
  low : Option Int
  high : Option Int

def combine (f : Int → Int → Int) : Option Int → Option Int → Option Int
  | some a, some b => some (f a b)
  | none, x | x, none => x

private theorem min_iff (a b : Option Int) (s : Int) :
    permits (combine min a b) s ↔ permits a s ∧ permits b s := by
  cases a <;> cases b <;> simp [permits,combine] <;> omega

def Column.merge (a b : Column) : Column :=
  ⟨a.x,combine max a.low b.low,combine min a.high b.high⟩

def Column.flip (a : Column) : Column := { a with x := -a.x }

private def add (a : Column) : List Column → List Column
  | [] => [a]
  | b::cs => if a.x = b.x then a.merge b :: cs else a :: b :: cs

private def joined (cs : List Column) := cs.foldr add []

variable {a b c : Column} {cs : List Column} {s : Int}

private theorem all_joined {P : Column → Prop}
    (merge : ∀ a b : Column, a.x = b.x → (P (a.merge b) ↔ P a ∧ P b)) :
    (∀ c ∈ joined cs, P c) ↔ ∀ c ∈ cs, P c := by
  induction cs with
  | nil => simp [joined]
  | cons x xs ih =>
    change (∀ c ∈ add x (joined xs), P c) ↔ _
    rw [List.forall_mem_cons,← ih]
    cases joined xs with
    | nil => simp [add]
    | cons y ys =>
      rw [add]; split
      · rename_i eq; simp only [List.forall_mem_cons,merge _ _ eq,and_assoc]
      · exact List.forall_mem_cons

private theorem strict (sorted : cs.Pairwise (fun a b => a.x ≤ b.x)) :
    (joined cs).Pairwise (fun a b => a.x < b.x) := by
  induction cs with
  | nil => simp [joined]
  | cons x xs ih =>
    obtain ⟨left,tail⟩ := List.pairwise_cons.mp sorted
    have ordered := ih tail
    have before : ∀ c ∈ joined xs, x.x ≤ c.x := by
      apply (all_joined (P:=fun c => x.x ≤ c.x) ?_).mpr left
      intro a b eq; simp [Column.merge,eq]
    change (add x (joined xs)).Pairwise _
    cases h : joined xs with
    | nil => simp [add]
    | cons y ys =>
      rw [h,List.forall_mem_cons] at before
      rw [h,List.pairwise_cons] at ordered
      rw [add]
      split
      · rename_i eq
        rw [List.pairwise_cons]
        simpa only [Column.merge,eq] using ordered
      · have lt : x.x < y.x := by omega
        rw [List.pairwise_cons,List.forall_mem_cons,List.pairwise_cons]
        exact ⟨⟨lt,fun c hit => Int.lt_trans lt (ordered.1 c hit)⟩,ordered⟩

private def across (s : Int) (a b : Column) :=
  ∀ l ∈ a.low, ∀ h ∈ b.high, l ≤ line s b.x h a.x

private def pair (s : Int) (a b : Column) := a.x < b.x → across s a b

def pairs (cs : List Column) (s : Int) := ∀ a ∈ cs, ∀ b ∈ cs, pair s a b

theorem pairs_iff :
    pairs cs s ↔ ∀ a ∈ cs, ∀ b ∈ cs, a.x < b.x →
      ∀ l ∈ a.low, ∀ h ∈ b.high, s ≤ (h-l)/(b.x-a.x) := by
  constructor
  · intro ok a x b y lt l lo h hi
    have bound := ok a x b y lt l lo h hi
    rw [Int.le_ediv_iff_mul_le (by omega)]
    unfold line at bound
    omega
  · intro ok a x b y lt l lo h hi
    have bound := (Int.le_ediv_iff_mul_le (by omega : 0 < b.x-a.x)).mp
      (ok a x b y lt l lo h hi)
    unfold line
    omega

private theorem merge_left (eq : a.x = b.x) : pair s (a.merge b) c ↔ pair s a c ∧ pair s b c := by
  unfold pair across
  simp only [Column.merge,eq]
  cases a.low <;> cases b.low <;> cases c.high <;> simp [combine] <;> grind

private theorem merge_right (eq : a.x = b.x) : pair s c (a.merge b) ↔ pair s c a ∧ pair s c b := by
  unfold pair across
  simp only [Column.merge,eq,line]
  cases a.high <;> cases b.high <;> cases c.low <;> simp [combine] <;> grind

private theorem preserve (f : Column → Column)
    (same : ∀ a b : Column, a.x = b.x → (f a).x = (f b).x)
    (merge : ∀ a b, f (a.merge b) = (f a).merge (f b)) :
    pairs ((joined cs).map f) s ↔ pairs (cs.map f) s := by
  simp only [pairs,List.forall_mem_map]
  have first (c : Column) :
      (∀ a ∈ joined cs, pair s (f c) (f a)) ↔ ∀ a ∈ cs, pair s (f c) (f a) :=
    all_joined (P:=fun a => pair s (f c) (f a)) fun a b eq => by
      simp only [merge]; exact merge_right (same a b eq)
  simp only [first]
  apply all_joined
  intro a b eq
  rw [merge]
  simp only [merge_left (same _ _ eq)]
  grind

private def bound (a : Hull) (c : Column) := c.high.bind fun h => slope a ⟨c.x,h⟩
private def extend (a : Hull) (c : Column) :=
  match c.low with
  | none => a
  | some l => push a ⟨c.x,l⟩

-- Query before inserting the lower endpoint. This leaves every
-- denominator strictly positive, even for a two-sided observation.
def sweep (a : Hull) (best : Option Int) : List Column → Option Int
  | [] => best
  | c::cs => sweep (extend a c) (combine min best (bound a c)) cs

private def prior (h : Hull) (s : Int) (c : Column) :=
  ∀ y ∈ c.high, Below h s ⟨c.x,y⟩

private theorem bound_iff {h : Hull} (ok : Convex h) (before : Before h c.x) :
    permits (bound h c) s ↔ prior h s c := by
  cases hi : c.high <;> simp [bound,prior,hi]
  · simp [permits]
  · exact slope_iff ok before s

private theorem extend_ok {h : Hull} (ok : Convex h) (before : Before h c.x) :
    Convex (extend h c) ∧ (∀ x, c.x < x → Before (extend h c) x) ∧
    (∀ s d, prior (extend h c) s d ↔ prior h s d ∧ across s c d) := by
  cases lo : c.low with
  | none =>
    rw [extend,lo]
    exact ⟨ok,fun _ lt i hit => Int.lt_trans (before i hit) lt,by simp [across,lo]⟩
  | some y =>
    obtain ⟨shape,sorted,lines⟩ := push_ok (p:=⟨c.x,y⟩) ok before
    rw [extend,lo]
    refine ⟨shape,sorted,?_⟩
    intro s d
    cases hi : d.high <;> simp [prior,across,hi,lo,lines,Under]

private theorem step (lt : ∀ b ∈ cs, c.x < b.x) :
    pairs (c::cs) s ↔ (∀ b ∈ cs, across s c b) ∧ pairs cs s := by
  simp only [pairs,List.forall_mem_cons,pair]
  grind

private theorem swept {h : Hull} (best : Option Int)
    (ok : Convex h) (sorted : cs.Pairwise (fun a b => a.x < b.x))
    (before : ∀ c ∈ cs, Before h c.x) :
    permits (sweep h best cs) s ↔ permits best s ∧ (∀ c ∈ cs, prior h s c) ∧ pairs cs s := by
  induction cs generalizing h best with
  | nil => simp [sweep,pairs]
  | cons c cs ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp sorted
    have first := before _ List.mem_cons_self
    obtain ⟨shape,next,lines⟩ := extend_ok ok first
    rw [sweep,ih _ shape tail (fun b hit => next _ (lt b hit)),min_iff,bound_iff ok first,
      step lt,List.forall_mem_cons]
    simp only [lines]
    grind

private def ordered (cs : List Column) := cs.mergeSort fun a b => decide (a.x ≤ b.x)

private theorem order (cs : List Column) :
    (joined (ordered cs)).Pairwise (fun a b => a.x < b.x) := by
  apply strict
  exact (List.sorted_mergeSort (le:=fun a b : Column => decide (a.x ≤ b.x))
    (by simp; intros; omega) (by simp; intros; omega) cs).imp fun h => of_decide_eq_true h

private theorem one_pass (sorted : cs.Pairwise (fun a b => a.x < b.x)) :
    permits (sweep #[] none cs) s ↔ pairs cs s := by
  rw [swept _ empty sorted (by simp [Before])]
  simp [permits,prior,Below]

open AffineView

def bounds (u : Int) (cs : List Column) : Domain :=
  let ys := joined (ordered cs)
  let lo := sweep #[] none ys
  let hi := sweep #[] none (ys.reverse.map Column.flip)
  ⟨lo.map (u-·),hi.map (u+·),[]⟩

theorem bounds_iff (u r : Int) (cs : List Column) :
    (bounds u cs).allows r ↔ pairs cs (u-r) ∧ pairs (cs.map Column.flip) (r-u) := by
  let ys := joined (ordered cs)
  have forward := order cs
  have back : (ys.reverse.map Column.flip).Pairwise (fun a b => a.x < b.x) := by
    rw [List.pairwise_map,List.pairwise_reverse]
    exact forward.imp fun h => by simp [Column.flip]; exact h
  have fwd : pairs ys (u-r) ↔ pairs cs (u-r) := by
    have keep := preserve (cs:=ordered cs) (s:=u-r) id (by simp) (by simp)
    simpa [ys,ordered,pairs] using keep
  have rev : pairs (ys.reverse.map Column.flip) (r-u) ↔ pairs (cs.map Column.flip) (r-u) := by
    have keep := preserve (cs:=ordered cs) (s:=r-u) Column.flip
      (by simp [Column.flip]) (by intros; rfl)
    simpa [ys,ordered,pairs,List.forall_mem_map] using keep
  rw [← fwd,← rev,← one_pass forward,← one_pass back]
  unfold bounds
  change (Domain.mk ((sweep #[] none ys).map (u-·))
      ((sweep #[] none (ys.reverse.map Column.flip)).map (u+·)) []).allows r ↔ _
  cases sweep #[] none ys <;> cases sweep #[] none (ys.reverse.map Column.flip) <;>
    simp [Domain.allows,permits] <;> omega

#print axioms pairs_iff
#print axioms bounds_iff
end No.ProductBounds.Secants

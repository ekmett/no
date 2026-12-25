import ProjectionUnion
import VariableScale

/- A small checked rectangle bounds the images of a shared coordinate.
   Cartesian points are an enclosure even for repeated inputs. Sorting
   singleton runs removes duplicate candidates without identifying the
   original choices that may realize them. -/
namespace No.Separator.SparseSupport
open ProjectionMeet ProjectionUnion

def width (i : Interval) := i.hi + 1 - i.lo

private def values (i : Interval) := List.range' i.lo (width i)

private theorem value_iff (x : Nat) (i : Interval) : x ∈ values i ↔ i.has x := by
  simp only [values,List.mem_range'_1,width,Interval.has]
  omega

def rectangle (f : Nat → Nat → Nat) (a b : Interval) : List Interval :=
  (values a).flatMap fun x => (values b).map fun y => ⟨f x y,f x y⟩

-- Check cardinality before building either range. In particular a width
-- of zero may not authorize expanding an unbounded opposite axis.
def image (cap : Nat) (f : Nat → Nat → Nat) (a b : Interval) : Option (List Interval) :=
  if 0 < width a ∧ 0 < width b ∧ width a ≤ cap / width b then
    some (unite (rectangle f a b))
  else none

variable {f : Nat → Nat → Nat} {a b : Interval} {cap : Nat} {spans : List Interval}

theorem refused (f : Nat → Nat → Nat) (a b : Interval) (cap : Nat) :
    image cap f a b = none ↔ width a = 0 ∨ width b = 0 ∨ cap < width a * width b := by
  by_cases empty : width b = 0
  · simp [image,empty]
  have pos : 0 < width b := Nat.pos_of_ne_zero empty
  simp only [image,Nat.le_div_iff_mul_le pos]
  split
  · simp; omega
  · simp; omega

private theorem accepted (ok : image cap f a b = some spans) :
    spans = unite (rectangle f a b) ∧ width a * width b ≤ cap := by
  unfold image at ok
  split at ok
  · rename_i h
    exact ⟨(Option.some.inj ok).symm,(Nat.le_div_iff_mul_le h.2.1).mp h.2.2⟩
  · contradiction

theorem cost (ok : image cap f a b = some spans) :
    spans.length ≤ (rectangle f a b).length ∧
      (rectangle f a b).length = width a * width b ∧ width a * width b ≤ cap := by
  obtain ⟨rfl,bound⟩ := accepted ok
  refine ⟨unite_length _,?_,bound⟩
  simp [rectangle,List.length_flatMap,values,List.map_const']

theorem image_iff (ok : image cap f a b = some spans) (z : Nat) :
    covered spans z ↔ ∃ x y, a.has x ∧ b.has y ∧ f x y = z := by
  rw [(accepted ok).1,unite_iff]
  constructor
  · rintro ⟨i,mem,hit⟩
    obtain ⟨x,hx,xs⟩ := List.mem_flatMap.mp mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp xs
    exact ⟨x,y,(value_iff ..).mp hx,(value_iff ..).mp hy,Nat.le_antisymm hit.1 hit.2⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨x,(value_iff ..).mpr hx,
      List.mem_map.mpr ⟨y,(value_iff ..).mpr hy,rfl⟩⟩,Nat.le_refl _,Nat.le_refl _⟩

theorem image_order (ok : image cap f a b = some spans) : Ordered spans :=
  (accepted ok).1.symm ▸ unite_ordered _

theorem image_points (ok : image cap f a b = some spans) : ∀ i ∈ spans, i.lo = i.hi := by
  rw [(accepted ok).1]
  apply unite_points
  intro i mem
  obtain ⟨x,_,xs⟩ := List.mem_flatMap.mp mem
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp xs
  rfl

structure Sparse (m : Nat) (s : Summary) : Prop where
  order : Ordered s.spans
  singleton : ∀ i ∈ s.spans, i.lo = i.hi
  live : ∀ i ∈ s.spans, s.has m i.lo

def keys (s : Summary) := s.spans.map (·.lo)

variable {m : Nat} {s t : Summary}

theorem Sparse.keys_sorted (ok : Sparse m s) : (keys s).Pairwise (· < ·) := by
  apply List.pairwise_map.mpr
  apply ok.order.imp_of_mem
  intro i _ hi _ gap
  rw [ok.singleton i hi]
  exact gap

theorem Sparse.keys_iff (ok : Sparse m s) (x : Nat) : x ∈ keys s ↔ s.has m x := by
  constructor
  · intro hit
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp hit
    exact ok.live i h
  · rintro ⟨_,⟨i,h,lo,hi⟩,_⟩
    exact List.mem_map.mpr ⟨i,h,Nat.le_antisymm lo (by rw [ok.singleton i h]; exact hi)⟩

variable [DecidablePred s.residues]

private theorem reduced (pos : 0 < m) (order : Ordered s.spans)
    (points : ∀ i ∈ s.spans, i.lo = i.hi) : Sparse m (s.reduce m) := by
  refine ⟨(s.ordered m order).1,?_,?_⟩
  · intro i h
    obtain ⟨inside,_,_⟩ := s.run_endpoints m h
    obtain ⟨j,hj,within⟩ := (s.contract m).2.1 i h
    have left := (within _ ⟨Nat.le_refl _,inside⟩).1
    have right := (within _ ⟨inside,Nat.le_refl _⟩).2
    have := points j hj
    omega
  · exact fun i h => (Summary.reduce_iff pos _).mpr (s.run_endpoints m h).2.1

theorem restrict_sparse (pos : 0 < m) (order : Ordered s.spans)
    (ok : image cap f a b = some spans) : Sparse m (s.restrictRuns m spans) := by
  unfold Summary.restrictRuns
  apply reduced pos (ProjectionMeet.ordered order (image_order ok))
  intro i h
  have nonempty := ProjectionMeet.valid order (image_order ok) i h
  obtain ⟨l,_,r,hr,rfl⟩ := ProjectionMeet.source order (image_order ok) i h
  have := image_points ok r hr
  simp only [clip] at nonempty ⊢
  omega

theorem retained [DecidablePred t.residues] (pos : 0 < m) (old : Sparse m s)
    (order : Ordered t.spans) : Sparse m (s.meet t m) := by
  unfold Summary.meet
  apply reduced pos (ProjectionMeet.ordered old.order order)
  intro i h
  have nonempty := ProjectionMeet.valid old.order order i h
  obtain ⟨l,hl,r,_,rfl⟩ := ProjectionMeet.source old.order order i h
  have := old.singleton l hl
  simp only [clip] at nonempty ⊢
  omega

open Record

-- This is an implication from each original assignment. In particular
-- it does not give independent choices of the two rectangle axes.
theorem restrict_checked {p gs pins i j z} (pos : 0 < m) (order : Ordered s.spans)
    (old : Conditional p gs pins z (s.has m))
    (left : Conditional p gs pins i a.has) (right : Conditional p gs pins j b.has)
    (known : ∀ v, Accept gs v → f (v i) (v j) = v z)
    (ok : image cap f a b = some spans) :
    Conditional p gs pins z ((s.restrictRuns m spans).has m) := by
  intro v fits good pinned
  exact (Summary.restrictRuns_iff pos order (image_order ok) _).mpr
    ⟨old v fits good pinned,(image_iff ok _).mpr
      ⟨_,_,left v fits good pinned,right v fits good pinned,known v good⟩⟩

-- The same two old hulls and old target supply both directions.
def narrow (old cofactor target : Interval) :=
  (VariableScale.propose true old cofactor target).getD old

private theorem narrow_ok {x y : Nat} {target : Interval} (left : a.has x) (right : b.has y)
    (result : target.has (x*y)) : (narrow a b target).has x := by
  unfold narrow
  cases h : VariableScale.propose true a b target with
  | none => exact left
  | some r => exact VariableScale.propose_ok left right result h

theorem product {p gs x y t z} (pos : 0 < m) (order : Ordered s.spans)
    (result : Conditional p gs [] z (s.has m))
    (left : Conditional p gs [] x a.has) (right : Conditional p gs [] y b.has)
    (writer : Gate.mul x y t ∈ gs)
    (link : t = z ∨ Gate.eq t z ∈ gs ∨ Gate.eq z t ∈ gs)
    (ok : image cap (· * ·) (narrow a b s.hull) (narrow b a s.hull) = some spans) :
    Sparse m (s.restrictRuns m spans) ∧
    Conditional p gs [] z ((s.restrictRuns m spans).has m) := by
  have eq : ∀ v, Accept gs v → v x * v y = v z := by
    intro v good
    have h : v x * v y = v t := good _ writer
    rcases link with rfl | lt | rt
    · exact h
    · exact h.trans (good _ lt)
    · exact h.trans (Eq.symm (show v z = v t from good _ rt))
  refine ⟨restrict_sparse pos order ok,restrict_checked pos order result ?_ ?_ eq ok⟩
  · intro v fits good pins
    apply narrow_ok (left v fits good pins) (right v fits good pins)
    rw [eq _ good]
    exact (result v fits good pins).1
  · intro v fits good pins
    apply narrow_ok (right v fits good pins) (left v fits good pins)
    rw [Nat.mul_comm,eq _ good]
    exact (result v fits good pins).1

-- Reuse the unpinned summary under later scoped assumptions. The final
-- cursor visits each surviving key once, without traversing the gaps.
theorem after_pins [DecidablePred t.residues] {p gs hs pins z}
    (pos : 0 < m) (base : Sparse m s) (order : Ordered t.spans)
    (old : Conditional p gs [] z (s.has m)) (now : Conditional p hs pins z (t.has m)) :
    (keys (s.meet t m)).Pairwise (· < ·) ∧
    (∀ x, x ∈ keys (s.meet t m) ↔ s.has m x ∧ t.has m x) ∧
    Conditional p (gs ++ hs) pins z (fun x => x ∈ keys (s.meet t m)) := by
  have sparse := retained pos base order
  refine ⟨sparse.keys_sorted,fun x =>
    (sparse.keys_iff x).trans (Summary.meet_iff pos base.order order x),?_⟩
  exact (Conditional.meetSummary pos base.order order old now).weaken fun x =>
    (sparse.keys_iff x).mpr

-- A repeated input can realize 4 and 9 but cannot realize 6.
-- The enclosure keeps 6, once, until the original gate is checked.
#guard Id.run do
  let some rows := image 4 (· * ·) ⟨2,3⟩ ⟨2,3⟩ | return false
  return rows.map (fun i => (i.lo,i.hi)) == [(4,4),(6,6),(9,9)] &&
    (image 3 (· * ·) ⟨2,3⟩ ⟨2,3⟩).isNone &&
    (image 4096 (· * ·) ⟨0,2^512⟩ ⟨1,0⟩).isNone

#print axioms refused
#print axioms cost
#print axioms image_iff
#print axioms image_points
#print axioms restrict_checked
#print axioms product
#print axioms after_pins
end No.Separator.SparseSupport

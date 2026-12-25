import QuadraticRegion
import SecantSweep
import Grouped

/- Grounding a factor changes its role. A literal k is the scale 0−(−k)
   on the remaining representative. Its zero peer is a mathematical
   constant and never a witness coordinate. -/
namespace No.QuadraticBounds.Grounded
open AffineView ProductBounds.Secants

theorem ground (r u k : Int) : sample r u 0 (-k) = (r-u)*k := by simp [sample]

-- With the peer fixed at zero we can negate its offset and the output
-- interval together to put both target signs into the same group.
theorem orient (d : Domain) (reflect : Bool) (bias r u k t : Int) :
    (d.pull ⟨reflect,bias⟩).allows (sample r u 0 (if reflect then k else -k) - t) ↔
      d.allows (bias + ((r-u)*k + if reflect then t else -t)) := by
  rw [Domain.transport]
  apply iff_of_eq
  congr 1
  cases reflect <;> simp [View.eval,sample,Int.mul_neg] <;> omega

private def allows (c : Column) (z : Int) :=
  (∀ l ∈ c.low, l ≤ z) ∧ (∀ h ∈ c.high, z ≤ h)

-- Every pairwise bound follows by subtraction along one common line.
private theorem line_ok {cs : List Column} {s b : Int}
    (hit : ∀ c ∈ cs, allows c (s*c.x+b)) : ProductBounds.Secants.pairs cs s := by
  rw [ProductBounds.Secants.pairs_iff]
  intro v hv w hw order l lo h hi
  have := (hit v hv).1 _ lo
  have := (hit w hw).2 _ hi
  rw [Int.le_ediv_iff_mul_le (by omega),Int.mul_sub]
  omega

private theorem bounds_ok {cs : List Column} {r t : Int}
    (hit : ∀ c ∈ cs, allows c (sample r 0 0 c.x - t)) : (bounds 0 cs).allows r := by
  rw [bounds_iff]
  constructor
  · apply line_ok (b:=-t)
    intro c mem
    simpa [sample,Int.neg_mul,Int.mul_neg,Int.sub_eq_add_neg] using hit _ mem
  · apply line_ok (b:=-t)
    rw [List.forall_mem_map]
    intro c mem
    simpa [allows,Column.flip,sample,Int.mul_neg,Int.sub_eq_add_neg] using hit _ mem

private abbrev Note := (Nat × Nat) × Column
private def valid (w : Assignment) (n : Note) :=
  allows n.2 (sample (w n.1.1) 0 0 n.2.x - w n.1.2)

private def note (out : Domain) (b : Int) (r t : Entry) : Option Note := do
  guard (t.linear = 1 ∨ t.linear = -1)
  let reflect := decide (t.linear = 1)
  let d := out.pull ⟨reflect,b⟩
  return ((r.root,t.root),⟨if reflect then r.linear else -r.linear,d.low,d.high⟩)

private theorem note_ok {w out b r t n}
    (ok : Domain.allows out (b + (w r.root * r.linear + w t.root * t.linear)))
    (hit : note out b r t = some n) : valid w n := by
  simp [note,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨signs,rfl⟩ := hit
  have h := (orient out (decide (t.linear=1)) b (w r.root) 0 r.linear (w t.root)).mpr (by
    by_cases pos : t.linear = 1
    · simpa [pos] using ok
    · simpa [signs pos] using ok)
  simp only [decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1⟩

private def notes (o : Observation) : List Note :=
  let s := o.body
  match s.entries with
  | [x,y] =>
    if x.square = 0 ∧ y.square = 0 then
      [note o.out s.bias x y,note o.out s.bias y x].filterMap id
    else []
  | _ => []

private theorem notes_ok {w : Assignment} {o : Observation} {n}
    (ok : o.valid w) (hit : n ∈ notes o) : valid w n := by
  rw [Observation.valid] at ok
  simp only [notes] at hit
  generalize o.body = s at hit ok
  split at hit <;> try contradiction
  next x y entries =>
    split at hit <;> try contradiction
    next linear =>
      have val : o.out.allows (s.bias + (w x.root * x.linear + w y.root * y.linear)) := by
        simpa [Form.eval,entries,total,Entry.eval,term,linear.1,linear.2,Int.mul_comm] using ok
      simp at hit
      rcases hit with left|right
      · exact note_ok val left.symm
      · rw [Int.add_comm (_ * _) (_ * _)] at val
        exact note_ok val right.symm

private def publish (group : (Nat × Nat) × List Note) : Option (Nat × Window) :=
  match group.2 with
  | _ :: _ :: _ =>
    let d := bounds 0 (group.2.map Prod.snd)
    if d.low.isSome || d.high.isSome then some (group.1.1,⟨d.low,d.high,.none⟩) else none
  | _ => none

def derive (rows : List Observation) :=
  let groups := (rows.flatMap notes).groupByKey Prod.fst
  groups.toList.filterMap publish

theorem derive_ok {w : Assignment} {rows : List Observation} {hint}
    (ok : ∀ r ∈ rows, r.valid w)
    (hit : hint ∈ derive rows) : hint.2.allows (w hint.1) := by
  obtain ⟨⟨⟨i,j⟩,xs⟩,found,emit⟩ := List.mem_filterMap.mp hit
  have members := Grouped.lookup Prod.fst (rows.flatMap notes) (i,j)
  rw [Std.HashMap.mem_toList_iff_getElem?_eq_some.mp found,Option.getD_some] at members
  have h : (bounds 0 (xs.map Prod.snd)).allows (w i) := by
    apply bounds_ok (t:=w j)
    rw [List.forall_mem_map,members]
    intro pair member
    obtain ⟨source,key⟩ := List.mem_filter.mp member
    obtain ⟨o,row,used⟩ := List.mem_flatMap.mp source
    have value := notes_ok (ok _ row) used
    rw [valid,beq_iff_eq.mp key] at value
    exact value
  simp only [publish] at emit
  split at emit <;> try contradiction
  split at emit <;> try contradiction
  cases emit
  exact ⟨⟨h.1,h.2.1,by simp [Window.hull]⟩,Gap.none_allows _⟩

#print axioms ground
#print axioms orient
#print axioms derive_ok
end No.QuadraticBounds.Grounded

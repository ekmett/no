import RangeEmission
import FrontierCut

/- A preferred terminal callback removes its displayed half-open
   interval. Compare it with a sibling at the depth of the tested
   address, so the two branches can normalize different numbers of times. -/
namespace No.RangeBound.Preference
set_option autoImplicit false
open Window (Bits)
open FrontierCut (Leaves visits inside remove)
open DyadicExposure (units digits aligned)

variable {w v : Window} {n i j d : Nat} {bits data pref x : Bits}
  {past : List Request} {s : Cursor}

def scaled (d : Nat) (w : Window) (bits : Bits) (x : Nat) :=
  (w.origin bits + x) * 2^(d-w.depth)

-- Low and high are independent of the success or failure label.
def display (w : Window) (bits : Bits) := w.observe bits (none : Option Unit)

private theorem ends (stored : Stored pref past w bits) (c : Covered pref past w) :
    let event := display w bits
    digits event ≤ w.depth ∧ units w.depth event.low = w.origin bits + w.low ∧
      units w.depth event.high = w.origin bits + w.high := by
  have bound := c.bounds
  unfold Bounds at bound
  have proof := RangeBound.coordinates (lo:=w.low) (hi:=w.high) (by omega) bound.2.2.2
    (bits.take w.emitted) w.deferred (none : Option Unit)
  rw [List.length_take,Nat.min_eq_left stored.enough] at proof
  exact proof

private theorem raiseUnits {e : DyadicExposure.Endpoint}
    (len : DyadicExposure.places e ≤ w.depth) (le : w.depth ≤ d)
    (eq : units w.depth e = w.origin bits + i) :
    units d e = scaled d w bits i := by
  have up := DyadicExposure.at_more len (d-w.depth)
  rwa [Nat.add_sub_of_le le,eq] at up

theorem inside_iff (stored : Stored pref past w bits) (c : Covered pref past w)
    (le : w.depth ≤ x.length) :
    inside (display w bits).low (display w bits).high x ↔
      scaled x.length w bits w.low ≤ BitTape.number x ∧
      BitTape.number x < scaled x.length w bits w.high := by
  obtain ⟨fit,l,r⟩ := ends stored c
  rw [FrontierCut.owned (Nat.le_trans fit le),Exposure.owns,decide_eq_true_eq,aligned]
  exact by simp only [raiseUnits (Nat.max_le.mp fit).1 le l,raiseUnits (Nat.max_le.mp fit).2 le r]

theorem removed (stored : Stored pref past w bits) (c : Covered pref past w)
    (le : w.depth ≤ x.length) (keys : Leaves) :
    visits x (remove (display w bits).low (display w bits).high keys) =
      if scaled x.length w bits w.low ≤ BitTape.number x ∧
        BitTape.number x < scaled x.length w bits w.high then 0 else visits x keys := by
  obtain ⟨l,r⟩ := Nat.max_le.mp (Nat.le_trans (ends stored c).1 le)
  rw [FrontierCut.removed l r]
  simp only [inside_iff stored c le]

private theorem scaled_eq (before : w.depth ≤ v.depth) (afterward : v.depth ≤ d)
    (loc : v.origin data + i = (w.origin bits + j) * 2^(v.depth-w.depth)) :
    scaled d v data i = scaled d w bits j := by
  simp only [scaled,loc,Nat.mul_assoc,← Nat.pow_add,
    show v.depth-w.depth+(d-v.depth) = d-w.depth by omega]

private theorem step (stored : Stored pref past w bits) (many : 1 < n)
    (c : Covered pref (past ++ [request n i]) (descend w n i)) :
    let u := descend w n i
    let out := buffer w bits n i
    w.depth ≤ u.depth ∧ ∀ d, u.depth ≤ d →
      scaled d u out u.low = scaled d w bits (cell w n i) ∧
      scaled d u out u.high = scaled d w bits (cell w n (i+1)) := by
  have h := stored.interval many c
  exact ⟨h.finer,fun _ le =>
    ⟨scaled_eq h.finer le h.low,scaled_eq h.finer le h.high⟩⟩

private theorem mono {i j : Nat} (le : i ≤ j) :
    scaled d w bits i ≤ scaled d w bits j :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_left le _)

private theorem ordered (part : Partition n w.low w.high (cell w n))
    (ij : i ≤ j) (bound : j ≤ n) :
    scaled d w bits (cell w n i) ≤ scaled d w bits (cell w n j) := by
  apply mono
  rcases Nat.eq_or_lt_of_le ij with rfl|lt
  · exact Nat.le_refl _
  exact Nat.le_of_lt (part.strict lt bound)

private theorem nested (stored : Stored pref past w bits) (c : Covered pref past w)
    (hs : List Hint) :
    let last := (follow w hs).2
    let out := written w bits hs
    w.depth ≤ last.depth ∧ ∀ d, last.depth ≤ d →
      scaled d w bits w.low ≤ scaled d last out last.low ∧
      scaled d last out last.high ≤ scaled d w bits w.high := by
  induction hs generalizing past w bits with
  | nil => simp [follow,written]
  | cons h hs ih =>
    let i := prefer w h.arity h.index
    have room : w.low+h.arity ≤ w.high := by have := c.room; have := h.limit; omega
    have part : Partition h.arity w.low w.high (cell w h.arity) :=
      even (Nat.zero_lt_of_lt h.many) room
    have live : Live w h.arity i := (chosen c.bounds h.inside room).1
    have child := c.child h.many h.limit live
    obtain ⟨a,move⟩ := step stored h.many child
    obtain ⟨b,last⟩ := ih (stored.child h.many i) child
    refine ⟨Nat.le_trans a b,?_⟩
    intro d le
    obtain ⟨l,r⟩ := last _ le
    obtain ⟨u,v⟩ := move d (Nat.le_trans b le)
    rw [u] at l
    rw [v] at r
    have first := ordered (d:=d) (bits:=bits) part (Nat.zero_le i) (Nat.le_of_lt live.1)
    have final := ordered (d:=d) (bits:=bits) part live.1 (Nat.le_refl _)
    rw [part.first] at first
    rw [part.last] at final
    exact ⟨Nat.le_trans first l,Nat.le_trans r final⟩

-- A terminal callback in child i preserves the entire displayed
-- interval of j, for every sufficiently deep key of any frontier.
theorem sibling_survives (stored : Stored pref past w bits)
    (many : 1 < n) (room : w.low+n ≤ w.high)
    (left : Live w n i) (right : Live w n j) (diff : i ≠ j)
    (ci : Covered pref (past ++ [request n i]) (descend w n i))
    (cj : Covered pref (past ++ [request n j]) (descend w n j))
    (hs : List Hint) (keys : Leaves) :
    let last := (follow (descend w n i) hs).2
    let out := written (descend w n i) (buffer w bits n i) hs
    let terminal := display last out
    let other := display (descend w n j) (buffer w bits n j)
    last.depth ≤ x.length → (descend w n j).depth ≤ x.length →
      inside other.low other.high x →
      visits x (remove terminal.low terminal.high keys) = visits x keys := by
  intro last out terminal other deep sibling owns
  have part : Partition n w.low w.high (cell w n) := even (Nat.zero_lt_of_lt many) room
  have si := stored.child many i
  have sj := stored.child many j
  obtain ⟨a,b⟩ := (inside_iff sj cj sibling).mp owns
  obtain ⟨lo,hi⟩ := (step stored many cj).2 _ sibling
  rw [lo] at a
  rw [hi] at b
  obtain ⟨deeper,enclosed⟩ := nested si ci hs
  obtain ⟨start,stop⟩ := enclosed _ deep
  obtain ⟨l,r⟩ := (step stored many ci).2 x.length (Nat.le_trans deeper deep)
  rw [l] at start
  rw [r] at stop
  apply (removed (si.path hs) (ci.followed hs) deep keys).trans
  apply if_neg
  rintro ⟨u,v⟩
  rcases Nat.lt_or_gt_of_ne diff with lt|gt
  · have sep := ordered (d:=x.length) (bits:=bits) part lt (Nat.le_of_lt right.1)
    exact Nat.not_lt_of_ge (Nat.le_trans stop (Nat.le_trans sep a)) v
  · have sep := ordered (d:=x.length) (bits:=bits) part gt (Nat.le_of_lt left.1)
    exact Nat.not_lt_of_ge (Nat.le_trans sep (Nat.le_trans start u)) b


-- Every address replaying the sibling lies in its displayed interval.
-- It can have an arbitrary unused suffix beyond the committed bits.
theorem replay_inside (stored : Stored pref past w bits) (c : Covered pref past w)
    (deep : w.depth ≤ x.length) (pre : pref <+: x) (read : replay x past = some s) :
    inside (display w bits).low (display w bits).high x := by
  obtain ⟨shape,_⟩ := stored.reads _ _ pre read
  obtain ⟨origin,depth⟩ := stored.coordinates pre read
  have valid := replayed read
  have bound := valid.range.bounds
  have left : w.origin bits+w.low ≤ BitTape.number s.used * 2^(w.depth-s.used.length) := by
    rw [shape.1,← origin,← depth,← valid.range.lower]
    omega
  have right : (BitTape.number s.used + 1) * 2^(w.depth-s.used.length) ≤
      w.origin bits+w.high := by
    rw [shape.2.1,← origin,← depth,← valid.range.upper]
    omega
  have l := Nat.mul_le_mul_right (2^(x.length-w.depth)) left
  have r := Nat.mul_le_mul_right (2^(x.length-w.depth)) right
  have size : s.used.length ≤ w.depth := by rw [← depth]; exact valid.range.room
  have len : x.length = s.used.length + s.rest.length :=
    (congrArg List.length valid.same).trans List.length_append
  have eq : w.depth-s.used.length + (x.length-w.depth) = s.rest.length := by omega
  rw [Nat.mul_assoc (BitTape.number s.used),← Nat.pow_add,eq] at l
  rw [Nat.mul_assoc (BitTape.number s.used + 1),← Nat.pow_add,eq,Nat.add_mul,Nat.one_mul] at r
  have exactBits : BitTape.number x = BitTape.number s.used * 2^s.rest.length + BitTape.number s.rest := by
    rw [valid.same,BitTape.number_append]
  rw [inside_iff stored c deep]
  unfold scaled
  have := (BitTape.canonical s.rest).1
  omega

theorem selected_removed (stored : Stored pref past w bits) (c : Covered pref past w)
    (deep : w.depth ≤ x.length) (pre : pref <+: x) (read : replay x past = some s)
    (keys : Leaves) :
    visits x (remove (display w bits).low (display w bits).high keys) = 0 := by
  obtain ⟨l,r⟩ := Nat.max_le.mp (Nat.le_trans (ends stored c).1 deep)
  rw [FrontierCut.removed l r,if_pos (replay_inside stored c deep pre read)]

-- The ordinary walk has just exhausted a supplied live key. All
-- later choices use the actual emitted buffer for the final removal.
theorem pending_survives (start : replay pref past = some s) (h : Hint)
    (wait : (unfinished s h.arity).choice = none) (hs : List Hint) (keys : Leaves) :
    let w := (unfinished s h.arity).known
    let i := prefer w h.arity h.index
    let run := follow w (h::hs)
    let terminal := display run.2 (written w pref (h::hs))
    ∀ j, Live w h.arity j → i ≠ j →
      run.2.depth ≤ x.length → (descend w h.arity j).depth ≤ x.length →
      pref <+: x → ∀ t, replay x (past ++ [request h.arity j]) = some t →
      visits x (remove terminal.low terminal.high keys) = visits x keys := by
  intro w i run terminal j live ne deep sibling pre t read
  have storage := Stored.initial start h.arity
  obtain ⟨selected,all⟩ := resume start h.many h.limit wait h.inside
  have room : w.low + h.arity ≤ w.high := by
    obtain ⟨shape,_⟩ := storage.reads _ _ List.prefix_rfl start
    change Same w s.window at shape
    rw [shape.1,shape.2.1]
    have := (replayed start).room
    have := h.limit
    omega
  exact sibling_survives storage h.many room selected live ne (all _ selected) (all _ live)
    hs keys deep sibling (replay_inside (storage.child h.many j) (all _ live) sibling pre read)

#print axioms inside_iff
#print axioms removed
#print axioms sibling_survives
#print axioms replay_inside
#print axioms selected_removed
#print axioms pending_survives
end No.RangeBound.Preference

import RangeContinuation
import RangeHeight

/- A deterministic client fixes the next menu and its weights from
   the earlier choices. The two probes may read different addresses,
   take different amounts of work and follow different preferences. -/
namespace No.RangeBound.Receipts
set_option autoImplicit false
open DyadicExposure Exposure
open Window (Bits)
open Continuation (region)

inductive Action (σ α : Type) where
  | ask (count : Nat) (weights : List Nat) (child : Nat → σ)
  | stop (answer : Option α)

variable {σ α : Type} {next : σ → Action σ α} {start last : σ}
  {s t u v : Cursor} {x y : Bits} {r : Request} {i d : Nat}

-- A pause may occur even after the last request, before its verdict
-- is known. Only a completed probe has to justify a stop.
def Follows (next : σ → Action σ α) : σ → List Request → σ → Prop
  | a,[],b => a = b
  | a,r::rs,b => ∃ f, next a = .ask r.count r.weights f ∧ Follows next (f r.index) rs b

structure Trace (next : σ → Action σ α) (start : σ) (steps : List Request)
    (last : σ) (e : Observation α) : Prop where
  follows : Follows next start steps last
  receipt : ∃ input t, replay input steps = some t ∧ (t.receipt e.answer).observation = e

-- Renormalization depends only on the arithmetic bounds. The two
-- probes may know different parts of the address inside them.
private theorem settle {a b : Window} (same : Preference.Same a b) (k : Nat) :
    Preference.Same (a.settle k) (b.settle k) := by
  induction k generalizing a b with
  | zero => exact same
  | succ k ih =>
    have eq : a.shift = b.shift := by simp only [Window.shift,same.1,same.2.1]
    rw [Window.settle,Window.settle,eq]
    cases b.shift with
    | none => exact same
    | some n =>
      apply ih
      simp [Window.move,Preference.Same,same.1,same.2.1,same.2.2.1,same.2.2.2]

private theorem cuts (same : Preference.Same s.window u.window) (r : Request) :
    r.boundary s.window = r.boundary u.window := by
  simp only [Request.boundary,same.1,same.2.1]

private theorem shape (same : Preference.Same s.window u.window)
    (l : s.take r = some t) (h : u.take r = some v) :
    Preference.Same t.window v.window := by
  unfold Cursor.take at l h
  split at l <;> try contradiction
  rename_i valid
  rw [if_pos valid] at h
  split at l
  · rename_i one
    rw [if_pos one] at h
    split at l <;> try contradiction
    rename_i zero
    rw [if_pos zero] at h
    cases l; cases h
    exact same
  rename_i many
  rw [if_neg many] at h
  dsimp only at l h
  split at l <;> try contradiction
  split at h <;> try contradiction
  rename_i a b
  cases l; cases h
  simp only [Window.Read.state,a,b]
  apply settle
  have ls := Preference.scan_same r.count (r.boundary s.window) s.window s.rest
  have rs := Preference.scan_same r.count (r.boundary u.window) u.window u.rest
  rw [cuts same] at ls
  simp [Preference.Same,Window.Read.target,← ls.2.2.1,← ls.2.2.2,← rs.2.2.1,
    ← rs.2.2.2,same.2.2.1,same.2.2.2,cuts same]

private structure Agree (s u : Cursor) : Prop where
  same : Preference.Same s.window u.window
  origin : s.window.origin s.used = u.window.origin u.used

private theorem Agree.depth (a : Agree s u) : s.window.depth = u.window.depth := by
  rw [Window.depth,Window.depth,a.same.2.2.1,a.same.2.2.2]

private theorem Agree.step (a : Agree s u) (left : s.Valid x) (right : u.Valid y)
    (l : s.take r = some t) (h : u.take r = some v) : Agree t v := by
  have eq := shape a.same l h
  have depth : t.window.depth = v.window.depth := by
    rw [Window.depth,Window.depth,eq.2.2.1,eq.2.2.2]
  refine ⟨eq,?_⟩
  have move := (left.child l).low
  rw [a.depth,depth,a.origin,cuts a.same,eq.1,← (right.child h).low] at move
  exact Nat.add_right_cancel move

private theorem atCursor (ok : s.Valid x) (size : s.window.depth ≤ d)
    (out : Option α) :
    owns i (region d s out) ↔
      Preference.scaled d s.window s.used s.window.low ≤ i ∧
      i < Preference.scaled d s.window s.used s.window.high := by
  obtain ⟨fit,eq⟩ := ok.range.exact out
  obtain ⟨l,h⟩ := Nat.max_le.mp fit
  have left := at_more l (d-s.window.depth)
  have right := at_more h (d-s.window.depth)
  rw [Nat.add_sub_of_le size] at left right
  have low := left.trans (congrArg (· * 2^(d-s.window.depth)) (congrArg Path.lo eq))
  have high := right.trans (congrArg (· * 2^(d-s.window.depth)) (congrArg Path.hi eq))
  change owns i (aligned d (s.window.observe s.used out)) = true ↔ _
  simp only [owns,decide_eq_true_eq,aligned,low,high,Preference.scaled]

private def edge (d : Nat) (s : Cursor) (r : Request) (j : Nat) :=
  Preference.scaled d s.window s.used (r.boundary s.window j)

private theorem slot (ok : s.Valid x) (hit : s.take r = some t)
    (size : t.window.depth ≤ d) {out : Option α} (here : owns i (region d t out)) :
    edge d s r r.index ≤ i ∧ i < edge d s r (r.index+1) := by
  have c := ok.child hit
  have add : t.window.depth-s.window.depth + (d-t.window.depth) = d-s.window.depth :=
    by have := c.finer; omega
  simpa only [edge,Preference.scaled,c.low,c.high,Nat.mul_assoc,← Nat.pow_add,add] using
    (atCursor (ok.step hit) size out).mp here

private theorem earlier {j k : Nat} (ok : s.Valid x) (valid : r.valid)
    (lt : j < k) (bound : k < r.count) : edge d s r (j+1) ≤ edge d s r k := by
  have ordered : r.boundary s.window (j+1) ≤ r.boundary s.window k := by
    rcases Nat.eq_or_lt_of_le (show j+1 ≤ k by omega) with eq|less
    · rw [eq]; exact Nat.le_refl _
    exact Nat.le_of_lt ((r.partition valid ok.room).strict less (Nat.le_of_lt bound))
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left ordered _)

private theorem sameIndex {q : Request} (a : Agree s u)
    (left : s.Valid x) (right : u.Valid y) (l : s.take r = some t) (h : u.take q = some v)
    (fan : r.count = q.count) (weights : r.weights = q.weights)
    (ls : t.window.depth ≤ d) (rs : v.window.depth ≤ d)
    {before after : Option α}
    (one : owns i (region d t before)) (two : owns i (region d v after)) :
    r.index = q.index := by
  have edgeEq : edge d s r = edge d u q := by
    funext j
    simp only [edge,Preference.scaled,a.origin,a.depth,Request.boundary,a.same.1,
      a.same.2.1,fan,weights]
  obtain ⟨lo,hi⟩ := slot left l ls one
  have here := slot right h rs two
  rw [←edgeEq] at here
  have legal := (left.child l).legal
  rcases Nat.lt_trichotomy r.index q.index with lt|eq|gt
  · have bound := (right.child h).inside
    rw [←fan] at bound
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans (earlier left legal lt bound) here.1)) hi)
  · exact eq
  · exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans
      (earlier left legal gt (left.child l).inside) lo)) here.2)

-- A replayed suffix may consume forced steps only, end at a failed
-- check, or make further splits. All three keep the earlier cell.
private def Reached (x : Bits) (s : Cursor) := ∃ p, replay x p = some s

private theorem Reached.ok (h : Reached x s) : s.Valid x := h.elim fun _ hit => replayed hit

private theorem Reached.step (h : Reached x s) (read : s.take r = some t) : Reached x t := by
  obtain ⟨p,pre⟩ := h
  refine ⟨p ++ [r],?_⟩
  unfold replay at *
  simp [List.foldlM_append,pre,read]

private theorem Reached.suffix (h : Reached x s) {rs : List Request}
    (read : rs.foldlM Cursor.take s = some t) (enough : t.window.depth ≤ d)
    {out : Option α} (here : owns i (region d t out)) :
    s.window.depth ≤ d ∧ owns i (region d s out) := by
  obtain ⟨p,pre⟩ := h
  have all : replay x (p ++ rs) = some t := by
    unfold replay at *
    simp [List.foldlM_append,pre,read]
  have part := Continuation.continuation pre all enough out out
  exact ⟨part.1,part.2.1 _ (mem_cells.mpr here)⟩

variable {p q : List Request} {finish : σ} {before after : Option α}

private theorem prefixAt (one : Follows next start p last)
    (two : Follows next start q finish) (done : next finish = .stop after)
    (left : Reached x s) (right : Reached y u) (agree : Agree s u)
    (l : p.foldlM Cursor.take s = some t) (h : q.foldlM Cursor.take u = some v)
    (ls : t.window.depth ≤ d) (rs : v.window.depth ≤ d)
    (lc : owns i (region d t before)) (rc : owns i (region d v after)) :
    p <+: q ∧ ∀ j, owns j (region d v after) → owns j (region d t before) := by
  induction p generalizing start q s u with
  | nil =>
    cases l
    refine ⟨List.nil_prefix,?_⟩
    intro j cell
    obtain ⟨fit,located⟩ := right.suffix h rs cell
    rw [atCursor left.ok ls]
    rw [atCursor right.ok fit] at located
    simpa only [Preference.scaled,agree.origin,agree.depth,agree.same.1,agree.same.2.1] using located
  | cons r p ih =>
    obtain ⟨f,ask,follow⟩ := one
    cases q with
    | nil =>
      change start = finish at two
      rw [two,done] at ask
      contradiction
    | cons r' q =>
      obtain ⟨g,ask',follow'⟩ := two
      obtain ⟨fan,weights,rfl⟩ := Action.ask.inj (ask.symm.trans ask')
      obtain ⟨a,read,more⟩ := Option.bind_eq_some_iff.mp l
      obtain ⟨b,read',more'⟩ := Option.bind_eq_some_iff.mp h
      have la := left.step read
      have rb := right.step read'
      obtain ⟨asize,ac⟩ := la.suffix more ls lc
      obtain ⟨bsize,bc⟩ := rb.suffix more' rs rc
      have idx := sameIndex agree left.ok right.ok read read' fan weights asize bsize ac bc
      have eq : r = r' := by cases r; cases r'; simp_all only
      subst r'
      obtain ⟨same,sub⟩ := ih follow follow' la rb (agree.step left.ok right.ok read read') more more'
      exact ⟨List.cons_prefix_cons.mpr ⟨rfl,same⟩,sub⟩

-- Displayed endpoints may be shorter than either decoder's window.
-- Use a common finer grid inside the proof and return to the caller's
-- grid with no additional precision requirement.
private theorem raise {e : Observation α} (size : digits e ≤ d) (k : Nat) :
    owns (i * 2^k) (aligned (d+k) e) ↔ owns i (aligned d e) := by
  obtain ⟨l,r⟩ := Nat.max_le.mp size
  have pos := Nat.two_pow_pos k
  simp only [owns,decide_eq_true_eq,aligned,at_more l,at_more r,
    ← Nat.not_le,Nat.mul_le_mul_right_iff pos]

variable {e e' : Observation α}

-- The parked receipt need not be labelled by the eventual verdict.
-- Only the second trace is required to be terminal.
theorem Trace.nested (one : Trace next start p last e)
    (two : Trace next start q finish e') (done : next finish = .stop e'.answer)
    (ls : digits e ≤ d) (rs : digits e' ≤ d)
    (l : owns i (aligned d e)) (r : owns i (aligned d e')) :
    p <+: q ∧ ∀ j, owns j (aligned d e') → owns j (aligned d e) := by
  obtain ⟨x,t,pre,left⟩ := one.receipt
  obtain ⟨y,v,full,right⟩ := two.receipt
  let k := t.window.depth + v.window.depth
  let D := d + k
  have lt : t.window.depth ≤ D := by unfold D k; omega
  have rt : v.window.depth ≤ D := by unfold D k; omega
  have a : region D t e.answer = aligned D e := congrArg (aligned D) left
  have b : region D v e'.answer = aligned D e' := congrArg (aligned D) right
  obtain ⟨sub,covered⟩ := prefixAt one.follows two.follows done
    (x:=x) (y:=y) (s:=Cursor.start x) (u:=Cursor.start y)
    ⟨[],rfl⟩ ⟨[],rfl⟩ ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩ pre full lt rt
    (before:=e.answer) (i:=i*2^k) (by rw [a]; exact (raise ls k).mpr l)
    (by rw [b]; exact (raise rs k).mpr r)
  rw [a,b] at covered
  exact ⟨sub,fun j h => (raise ls k).mp (covered _ ((raise rs k).mpr h))⟩

theorem Trace.of_replay (path : Follows next start p last) (read : replay x p = some s)
    (label : Option α) : Trace next start p last (s.receipt label).observation :=
  ⟨path,x,s,read,rfl⟩

-- The ordinary walk may write a buffer too short to force the
-- path. Use its replay extension, which has identical endpoints.
theorem Trace.preferred {key bits : Bits} {w : Window}
    (path : Follows next start p last) (stored : Preference.Stored key p w bits)
    (covered : Preference.Covered key p w) (label : Option α) :
    Trace next start p last (w.observe bits label) := by
  obtain ⟨input,v,sub,_,hit,_⟩ := covered.terminal label
  have eq := stored.display sub hit label
  simp [receive,hit] at eq
  exact ⟨path,input,_,hit,congrArg PathMass.Callback.observation eq⟩

private theorem Follows.unique (l : Follows next start p last)
    (r : Follows next start p finish) : last = finish := by
  induction p generalizing start with
  | nil => exact Eq.trans (Eq.symm l) r
  | cons a p ih =>
    obtain ⟨f,ask,left⟩ := l
    obtain ⟨g,ask',right⟩ := r
    cases (Action.ask.inj (ask.symm.trans ask')).2.2
    exact ih left right

theorem Trace.terminal (one : Trace next start p last e) (two : Trace next start q finish e')
    (stop : next last = .stop e.answer) (done : next finish = .stop e'.answer)
    (ls : digits e ≤ d) (rs : digits e' ≤ d)
    (l : owns i (aligned d e)) (r : owns i (aligned d e')) :
    p = q ∧ e.answer = e'.answer := by
  have a := (one.nested two done ls rs l r).1
  have b := (two.nested one stop rs ls r l).1
  have same := a.eq_of_length (Nat.le_antisymm a.length_le b.length_le)
  subst q
  have endEq := one.follows.unique two.follows
  rw [endEq,done] at stop
  exact ⟨rfl,(Action.stop.inj stop).symm⟩

-- This discharges the agreement clause of the height scheduler.
-- Metering, liveness and independent checking remain obligations.
theorem height_terminal {g : Witness.Goal α} {h : Height.Schedule} {state : Height.State α}
    {meter : FrontierCut.Retry.Meter} {bonus : Bool}
    (witness : Follows next start g.path last) (stop : next last = .stop (some g.value))
    (probe : Trace next start q finish e) (done : next finish = .stop e.answer)
    (paid : Witness.Probe g state.toWitness meter e bonus)
    (checked : ∀ a, e.answer = some a → g.checked a) (left : 0 < meter.left) :
    Height.Legal g h state (.terminal bonus meter e) := by
  refine ⟨paid,checked,?_,left⟩
  rintro ⟨i,l,r⟩
  have target := Trace.of_replay witness g.replayed (some g.value)
  exact (target.terminal probe stop done g.precision paid.size l r).2.symm

-- Two addresses in the same weighted child. A forced step leaves
-- the interval unchanged, while a final split can reject on a
-- strictly smaller interval. Both fit a three-bit reporting grid.
#guard Id.run do
  let first : Request := ⟨2,[1,3],1⟩
  let forced := [first,Preference.request 1 0]
  let some a := replay [false,true] [first] | return false
  let some b := replay [true] forced | return false
  let some c := replay [true,true] (forced ++ [Preference.request 2 1]) | return false
  let prior := region 3 a (some 7)
  let unchanged := region 3 b (none : Option Nat)
  let failed := region 3 c (none : Option Nat)
  return cells prior == [2,3,4,5,6,7] && cells unchanged == cells prior &&
    cells failed == [5,6,7] && failed.answer.isNone

-- Equal ordinals alone are insufficient. Changing the weights at
-- the root gives two overlapping intervals with neither containment.
#guard Id.run do
  let some a := replay [false,true] [⟨3,[1,2,1],1⟩] | return false
  let some b := replay [true,false] [⟨3,[4,3,1],1⟩] | return false
  return cells (region 3 a (some 0)) == [2,3,4,5] && cells (region 3 b (some 1)) == [4,5,6]

#print axioms Trace.nested
#print axioms Trace.of_replay
#print axioms Trace.preferred
#print axioms Trace.terminal
#print axioms height_terminal
end No.RangeBound.Receipts

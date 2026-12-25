import RangeSelect
import StoredWatch

/- Each request carries the original fanout, optional weights and the
   chosen ordinal. Replay consumes a single address in order. No
   intermediate window or emitted count comes from the certificate. -/
namespace No.RangeBound
open Window (Bits scan)

structure Request where
  count : Nat
  weights : List Nat
  index : Nat

def Request.valid (r : Request) :=
  decide (0 < r.count ∧ r.count ≤ 2^30) &&
    (r.weights.isEmpty ||
      (decide (r.weights.length = r.count ∧ 0 < r.weights.sum) &&
        r.weights.all (· < 2^32)))

def Request.boundary (r : Request) (w : Window) :=
  if r.weights.isEmpty then uniform r.count w.low w.high else weighted w.low w.high r.weights

theorem Request.partition {r : Request} (ok : r.valid) {w : Window}
    (room : 2^30 < w.high-w.low) : Partition r.count w.low w.high (r.boundary w) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ok
  unfold boundary
  split
  next => exact even ok.1.1 (by omega)
  next full =>
    obtain ⟨len,total⟩ := (ok.2.resolve_left full).1
    rw [←len]
    exact reserved total (by omega)

-- A full local width still fits the uniform product in one word.
-- The weighted prefix fits a word and its product fits a double word.
theorem Request.products {r : Request} (ok : r.valid) {width : Nat}
    (room : width ≤ 2^32) {i} (slot : i ≤ r.count) :
    width*i < 2^64 ∧ r.weights.sum < 2^64 ∧ width*r.weights.sum < 2^128 := by
  have total {xs : List Nat} (fit : xs.all (· < 2^32)) : xs.sum ≤ xs.length*2^32 := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at fit
      specialize ih fit.2
      rw [List.sum_cons,List.length_cons]
      omega
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.isEmpty_iff] at ok
  have sum : r.weights.sum ≤ 2^62 := by
    rcases ok.2 with none | ⟨⟨len,_⟩,fit⟩
    · simp [none]
    · have := total fit
      omega
  have wide := Nat.mul_le_mul room sum
  have narrow := Nat.mul_le_mul room (Nat.le_trans slot ok.1.2)
  omega

structure Cursor where
  window : Window
  used : Bits
  rest : Bits

def Cursor.start (input : Bits) : Cursor := ⟨Window.root,[],input⟩

structure Cursor.Valid (s : Cursor) (input : Bits) : Prop where
  same : input = s.used ++ s.rest
  range : s.window.Valid s.used
  room : 2^30 < s.window.high-s.window.low

def Cursor.take (s : Cursor) (r : Request) : Option Cursor :=
  if r.valid then
    if r.count = 1 then
      if r.index = 0 then some s else none
    else
      let cut := r.boundary s.window
      let step := scan r.count cut s.window s.rest
      if step.choice = some r.index then
        let prefixBits := s.rest.take (s.rest.length-step.unused.length)
        some ⟨step.state cut,s.used ++ prefixBits,step.unused⟩
      else none
  else none

variable {s t : Cursor} {input : Bits} {r : Request}

theorem Cursor.Valid.step (ok : s.Valid input) (hit : s.take r = some t) :
    t.Valid input := by
  rw [take] at hit
  split at hit
  next legal =>
    split at hit
    · split at hit
      · cases hit; exact ok
      · contradiction
    let cut := r.boundary s.window
    let probe := scan r.count cut s.window s.rest
    have part := r.partition legal ok.room
    obtain ⟨used,words,fit⟩ := Window.scanned ok.range part s.rest
    change (if probe.choice = some r.index then some ⟨probe.state cut,
      s.used ++ s.rest.take (s.rest.length-probe.unused.length),probe.unused⟩ else none) = some t at hit
    split at hit
    next chosen =>
      have active := (fit.selected part ok.range.bounds.2.2.2 chosen).2.2
      have left : s.rest.take (s.rest.length-probe.unused.length) = used := by
        have size : s.rest.length = used.length + probe.unused.length :=
          (congrArg List.length words).trans List.length_append
        rw [size,Nat.add_sub_cancel]
        conv => lhs; rw [words,List.take_left]
      rw [left] at hit
      cases hit
      exact ⟨by simpa [probe,cut,List.append_assoc] using ok.same.trans (congrArg (s.used ++ ·) words),
        active.valid,active.width⟩
    next => contradiction
  next => contradiction

def replay (input : Bits) (steps : List Request) := steps.foldlM Cursor.take (.start input)

theorem replayed {steps} (done : replay input steps = some t) : t.Valid input := by
  have follow (xs : List Request) (u : Cursor) (good : u.Valid input)
      (ok : xs.foldlM Cursor.take u = some t) : t.Valid input := by
    induction xs generalizing u with
    | nil => cases ok;exact good
    | cons x xs ih =>
      obtain ⟨v,first,next⟩ := Option.bind_eq_some_iff.mp ok
      exact ih v (good.step first) next
  exact follow steps (.start input) ⟨rfl,Window.start,by change 2^30 < 2^32-(0:Nat);decide⟩ done

open PathMass (Callback collect frames isOne)

def Cursor.receipt {α : Type} (s : Cursor) (answer : Option α) : Callback α :=
  ⟨s.used.take s.window.emitted,s.window.deferred,s.window.low,s.window.high,answer⟩

variable {α : Type}

theorem Cursor.Valid.interval (ok : s.Valid input) (label : Option α) :
    let event := s.receipt label
    let p := DyadicExposure.aligned event.depth event.observation
    let unit := 2^(event.depth-s.used.length)
    event.ok ∧ s.used.length ≤ event.depth ∧
      p.lo ≤ BitTape.number s.used * unit ∧ (BitTape.number s.used+1)*unit ≤ p.hi := by
  have capacity := ok.range.committed
  have room := ok.range.room
  have fits := ok.range.bounds
  have length : (s.receipt label).depth = s.window.depth := by
    rw [Callback.depth,receipt,Window.depth]
    simp [Nat.min_eq_left (by omega : s.window.emitted ≤ s.used.length)]
  dsimp only
  rw [length,←ok.range.lower,←ok.range.upper]
  change (s.receipt label).ok ∧ _ ∧
    (DyadicExposure.aligned _ (s.window.observe s.used label)).lo ≤ _ ∧
    _ ≤ (DyadicExposure.aligned _ (s.window.observe s.used label)).hi
  rw [(ok.range.exact label).2]
  simp only [Callback.ok,receipt]
  omega

def receive (arg : Bits × List Request × Option α) : Option (Callback α) := do
  let t ← replay arg.1 arg.2.1
  return t.receipt arg.2.2

theorem accepted {traces : List (Bits × List Request × Option α)} {xs}
    (got : traces.mapM receive = some xs) : ∀ c ∈ xs, c.ok := by
  induction traces generalizing xs with
  | nil => cases got;simp
  | cons arg more ih =>
    rw [List.mapM_cons] at got
    obtain ⟨c,first,rest⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨later,data,eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨cursor,checked,hit⟩ := Option.bind_eq_some_iff.mp first
    cases eq
    cases hit
    exact List.forall_mem_cons.mpr
      ⟨((replayed checked).interval arg.2.2).1,ih data⟩

-- For a delivered trace batch, endpoint coverage comes from the
-- persistent frontier and the carry loop. Original row support is an
-- independent condition, and payloads remain caller supplied.
theorem published {traces : List (Bits × List Request × Option α)} {xs}
    {watch : FrontierCut.Watch FrontierCut.Store} {d row t}
    (got : traces.mapM receive = some xs) (state : watch.Stored (frames xs)) :
    DyadicExposure.release d row (frames xs) = some t ↔
      (watch.persistent.live.isEmpty && (collect (fun _ => true) xs).any isOne) ∧
      (∃ base, WeightedTable.census d = some base ∧
        ∀ v, v ∈ WeightedTable.rows row (DyadicExposure.normalize (frames xs)) ↔ v ∈ base) ∧
      WeightedTable.table d row (DyadicExposure.normalize (frames xs)) = t := by
  rw [FrontierCut.table_iff state.valid (accepted got),FrontierCut.Watch.ready,
    FrontierCut.Watch.keys,Std.TreeMap.isEmpty_keys]

#guard Id.run do
  let left : Request := ⟨2,[],0⟩
  let right : Request := ⟨2,[1,1],1⟩
  let some a := receive ([false,true],[left],some [(0:Int)]) | return false
  let some b := receive ([true,false],[right],some [(1:Int)]) | return false
  let some s := FrontierCut.Watch.root.commit a.observation | return false
  let some t := s.commit b.observation | return false
  let some d := SignedText.Application.parse "p : nat -> type = x => lt x 2. %query p _." true
    | return false
  return (replay [] [left]).isNone && (replay [true] [left]).isNone &&
    (replay [false] [⟨2^30+1,[],0⟩]).isNone && !s.persistent.live.isEmpty &&
    t.persistent.live.isEmpty && (DyadicExposure.release d id (frames [a,b])).isSome

#print axioms Request.products
#print axioms Request.partition
#print axioms Cursor.Valid.step
#print axioms replayed
#print axioms Cursor.Valid.interval
#print axioms accepted
#print axioms published
end No.RangeBound

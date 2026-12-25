import ComponentRows
import AffineView

/- Local finite traversal at a fixed separator. Each DFS split pins one
   original wire and retains the remaining offsets. A successful return
   exhausts every pending offset, even if the resulting table is empty. -/
namespace No.Separator
open Record

variable {p : Plan} {n : Nat} (d : Cut p n) (j : Fin n)

namespace Local
open AffineView

-- The local solver knows literals, inactive wires and supplied pins.
-- Repeated inconsistent assignments are rejected by checking every pin.
private def known (ps : Pins) (i : Nat) : Option Nat :=
  if p.slots[i]? ≠ some none then some (p.slots[i]?.join.getD 0)
  else if d.owner i = j ∨ i = d.wire then
    (ps.find? (fun q => q.1 == i)).map Prod.snd
  else some 0

private theorem known_ok {ps v i k} (h : Row d j ps v)
    (hit : known d j ps i = some k) : v i = k := by
  obtain ⟨⟨fits,_,_,inside⟩,fixed⟩ := h
  unfold known at hit
  split at hit
  · cases hit; exact (fits i).2 ‹_›
  next slot =>
    split at hit
    · obtain ⟨q,member,rfl⟩ := Option.map_eq_some_iff.mp hit
      have same : q.1 = i := by simpa using List.find?_some member
      exact same ▸ fixed q (List.mem_of_find?_eq_some member)
    next foreign =>
      cases hit
      rw [← congrFun inside i]
      unfold restrict
      exact if_neg (by grind)

-- A known sum gives a reflection. A known summand gives a translation.
-- Keep every gate in the final replay, including the aliasing gates.
private def link (get : Nat → Option Nat) : Gate → Option Equation
  | .eq x y => some ⟨x,y,⟨false,0⟩⟩
  | .add x y z =>
    match get z, get x, get y with
    | some k, _, _ => some ⟨x,y,⟨true,k⟩⟩
    | _, some k, _ => some ⟨z,y,⟨false,k⟩⟩
    | _, _, some k => some ⟨z,x,⟨false,k⟩⟩
    | _, _, _ => none
  | _ => none

private theorem link_ok {g e} {v : Values} {get : Nat → Option Nat}
    (known : ∀ i k, get i = some k → v i = k)
    (valid : g.holds v) (hit : link get g = some e) :
    e.holds (fun i => v i) := by
  cases g <;> simp [link,Gate.holds] at valid hit
  · split at hit <;> cases hit <;> simp only [Equation.holds,View.eval] <;> grind
  · cases hit; simp [Equation.holds,View.eval,valid]

private def forest (ps : Pins) :=
  let edges := (d.part j).filterMap (link (known d j ps))
  (edges.map fun e => (e,false)).foldl insert start

private theorem represents {ps v} (h : Row d j ps v) :
    (forest d j ps).represents (fun i => v i) := by
  apply (build_iff _ _ _).mpr
  refine ⟨⟨fun i => v i,trivial,?_⟩,?_⟩
  · funext; simp [start,Forest.lift,View.eval]
  · intro a mem
    obtain ⟨e,inEdges,rfl⟩ := List.mem_map.mp mem
    obtain ⟨g,hg,eq⟩ := List.mem_filterMap.mp inEdges
    exact link_ok (fun _ _ => known_ok d j h) (h.1.2.2.1 g hg) eq

-- A pin can be on any original member of a class. Transport it to
-- the representative and back out to the requested coordinate.
private def read (ps : Pins) : Nat → Option Int :=
  let f := forest d j ps
  fun i => (List.range p.slots.length).findSome? fun k => do
    guard (f.root i = f.root k)
    let x ← known d j ps k
    return (f.view i).eval ((f.view k).inverse.eval x)

private theorem read_ok {ps v i x} (h : Row d j ps v)
    (hit : read d j ps i = some x) : (v i : Int) = x := by
  obtain ⟨r,_,eq⟩ := represents d j h
  obtain ⟨_,k,_,_,got,_⟩ := List.findSome?_eq_some_iff.mp hit
  simp [guard,Option.bind_eq_some_iff] at got
  obtain ⟨same,_,found,rfl⟩ := got
  have lift (i) : (v i : Int) = ((forest d j ps).view i).eval (r ((forest d j ps).root i)) :=
    (congrFun eq i).symm
  rw [← known_ok d j h found,lift i,lift k,View.cancel,same]

-- The upper endpoint is exclusive. Offsets remain lazy, including for
-- a width whose unconstrained domain would be too large to materialize.
private structure Window where
  lo : Nat
  stop : Nat
  holes : List Nat

private def Window.has (a : Window) (x : Nat) :=
  a.lo ≤ x ∧ x < a.stop ∧ x ∉ a.holes

private def Window.compare (a : Window) (get : Nat → Option Nat) (i x y gap : Nat) :=
  if i = x then
    match get y with
    | some k => { a with stop := min a.stop (k+1-gap) }
    | none => a
  else if i = y then
    match get x with
    | some k => { a with lo := max a.lo (k+gap) }
    | none => a
  else a

private def narrow (get : Nat → Option Nat) (i : Nat) (a : Window) : Gate → Window
  | .lt x y => a.compare get i x y 1
  | .le x y => a.compare get i x y 0
  | .ne x y =>
    match (if i = x then get y else if i = y then get x else none) with
    | some k => { a with holes := k :: a.holes }
    | none => a
  | .mul x y z =>
    match get x, get y with
    | some l, some r =>
      if i = z then { a with lo := max a.lo (l*r), stop := min a.stop (l*r+1) } else a
    | _, _ => a
  | _ => a

private theorem compare_ok {v : Values} {get : Nat → Option Nat} {i x y gap a}
    (known : ∀ i k, get i = some k → v i = k)
    (inside : Window.has a (v i)) (ok : v x + gap ≤ v y) :
    (a.compare get i x y gap).has (v i) := by
  unfold Window.compare
  split
  · split <;> simp [Window.has] at * <;> grind
  · split
    · split <;> simp [Window.has] at * <;> grind
    · exact inside

private theorem narrow_ok {v : Values} {get : Nat → Option Nat} {i a g}
    (known : ∀ i k, get i = some k → v i = k)
    (inside : Window.has a (v i)) (ok : g.holds v) :
    (narrow get i a g).has (v i) := by
  cases g <;> simp only [Gate.holds] at ok
  · exact inside
  · simp only [narrow]
    split
    · split <;> simp [Window.has] at * <;> grind
    · exact inside
  · exact inside
  · simp only [narrow]
    split <;> simp [Window.has] at * <;> grind
  · exact compare_ok known inside ok
  · exact compare_ok known inside ok

private def bounds (ps : Pins) (i : Nat) :=
  let atWire := read d j ps
  (d.part j).foldl (narrow (fun k => (atWire k).map Int.toNat) i) ⟨0,2^p.width,[]⟩

private theorem bounded {ps v} (h : Row d j ps v) (i : Nat) :
    (bounds d j ps i).has (v i) := by
  have known (k x) (hit : (read d j ps k).map Int.toNat = some x) : v k = x := by
    obtain ⟨y,eq,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [← read_ok d j h eq,Int.toNat_natCast]
  have ok := h.1.2.2.1
  unfold bounds
  generalize d.part j = gs at ok ⊢
  suffices ∀ a : Window, a.has (v i) →
      (gs.foldl (narrow (fun k => (read d j ps k).map Int.toNat) i) a).has (v i) from
    this _ ⟨Nat.zero_le _,(h.1.1 i).1,by simp⟩
  induction gs with
  | nil => exact fun _ ha => ha
  | cons g gs ih =>
    intro a ha
    exact ih (fun _ hg => ok _ (List.mem_cons_of_mem _ hg)) _
      (narrow_ok known ha (ok g List.mem_cons_self))

private def ready (ps : Pins) :=
  let get := read d j ps
  (List.range p.slots.length).all fun i => (get i).isSome

private def cells (ps : Pins) : List Nat :=
  let get := read d j ps
  (List.range p.slots.length).map fun i => ((get i).getD 0).toNat

private abbrev restore (ps : Pins) := values (cells d j ps)

private theorem restore_eq (ps : Pins) (i : Nat) :
    restore d j ps i = if i < p.slots.length then ((read d j ps i).getD 0).toNat else 0 := by
  by_cases h : i < p.slots.length <;> simp [restore,cells,values,h]

-- Check the signed read before accepting its conversion to a natural.
-- The last check uses the original gates and every supplied pin.
private def checkRow (ps : Pins) (v : Values) :=
  let get := read d j ps
  ((List.range p.slots.length).all fun i => decide (
    get i = some (v i : Int) ∧ v i < 2^p.width ∧
    (p.slots[i]? ≠ some none → v i = p.slots[i]?.join.getD 0) ∧
    restrict d v j i = v i)) &&
  (d.part j).all (test v) && ps.all fun q => v q.1 == q.2

private theorem restored {ps v} (all : ready d j ps) (h : Row d j ps v) :
    restore d j ps = v := by
  funext i
  by_cases lt : i < p.slots.length
  · obtain ⟨x,got⟩ := Option.isSome_iff_exists.mp
      (List.all_eq_true.mp all i (List.mem_range.mpr lt))
    simp [restore_eq,lt,got,← read_ok d j h got]
  · have miss := List.getElem?_eq_none (l := p.slots) (Nat.le_of_not_lt lt)
    simpa [restore_eq,lt,miss] using ((h.1.1 i).2 (by simp [miss])).symm

private theorem checked {ps v} (all : ready d j ps) :
    checkRow d j ps (restore d j ps) = true ∧ restore d j ps = v ↔ Row d j ps v := by
  simp only [checkRow,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    test_iff,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨ok,valid⟩,fixed⟩,rfl⟩
    refine ⟨⟨?_,rfl,valid,?_⟩,fixed⟩
    · intro i
      by_cases lt : i < p.slots.length
      · exact ⟨(ok i lt).2.1,(ok i lt).2.2.1⟩
      · simp [restore_eq,lt,Nat.two_pow_pos]
    · funext i
      by_cases lt : i < p.slots.length
      · exact (ok i lt).2.2.2
      · simp [restrict,restore_eq,lt]
  · intro h
    rw [restored d j all h]
    refine ⟨⟨⟨?_,h.1.2.2.1⟩,h.2⟩,rfl⟩
    intro i lt
    obtain ⟨x,got⟩ := Option.isSome_iff_exists.mp
      (List.all_eq_true.mp all i (List.mem_range.mpr lt))
    exact ⟨by rw [read_ok d j h got,got],(h.1.1 i).1,(h.1.1 i).2,congrFun h.1.2.2.2 i⟩

private inductive Task where
  | visit (ps : Pins)
  | more (ps : Pins) (i : Nat) (a : Window)

-- Try a small interval before a wide alias of the same wire. The
-- supplied order breaks ties. Only membership matters for correctness.
private def shortest : List (Nat × Window) → Option (Nat × Window)
  | [] => none
  | x::xs =>
    match shortest xs with
    | none => some x
    | some y => if x.2.stop - x.2.lo ≤ y.2.stop - y.2.lo then some x else some y

private theorem shortest_mem {xs y} (hit : shortest xs = some y) : y ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [shortest] at hit
    split at hit
    · cases hit; exact List.mem_cons_self
    next z rest =>
      split at hit
      · cases hit; exact List.mem_cons_self
      · cases hit; exact List.mem_cons_of_mem _ (ih rest)

private theorem shortest_none {xs} (h : shortest xs = none) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons =>
    rw [shortest] at h
    split at h
    · contradiction
    · split at h <;> contradiction

private def pick (ps : Pins) (order : List Nat) :=
  let get := read d j ps
  let eligible := order.filter fun i => i < p.slots.length && (get i).isNone
  shortest (eligible.map fun i => (i,bounds d j ps i))

private theorem picked {ps order i a} (found : pick d j ps order = some (i,a)) :
    i ∈ order ∧ i < p.slots.length ∧ read d j ps i = none ∧ a = bounds d j ps i := by
  obtain ⟨k,ok,eq⟩ := List.mem_map.mp (shortest_mem found)
  cases eq
  simpa using List.mem_filter.mp ok

-- A missing scheduled choice suspends the traversal. Only a checked
-- ground state can emit a row.
private def step (order : List Nat) : Task → Option (List Values × List Task)
  | .visit ps =>
    if ready d j ps then
      let xs := cells d j ps
      let v := values xs
      some (if checkRow d j ps v then [v] else [],[])
    else do
      let (i,a) ← pick d j ps order
      return ([],[.more ps i a])
  | .more ps i a =>
    if a.lo < a.stop then
      let rest := Task.more ps i { a with lo := a.lo+1 }
      if a.lo ∈ a.holes then some ([],[rest])
      else some ([],[.visit ((i,a.lo)::ps),rest])
    else some ([],[])

-- Keep a single continuation for each suspended interval. Accumulating
-- rows in reverse leaves the call stack independent of the search width.
private def run (order : List Nat) : Nat → List Task → List Values → Option (List Values)
  | _, [], acc => some acc.reverse
  | 0, _::_, _ => none
  | fuel+1, t::ts, acc => do
    let (out,next) ← step d j order t
    run order fuel (next ++ ts) (out ++ acc)

end Local

def traversePart (order : List Nat) (pins : Pins) (fuel : Nat) :=
  Local.run d j order fuel [.visit pins] []

namespace Local
open scoped Classical

private def possible (v : Values) : Task → Prop
  | .visit ps => Row d j ps v
  | .more ps i a => Row d j ps v ∧ a.has (v i)

-- Count the occurrences of one *full* row. Its contribution either
-- moves to the output, stays pending in one child, or was already zero.
private theorem step_count {order t out next}
    (h : step d j order t = some (out,next)) (v : Values) :
    out.count v + next.countP (fun u => decide (possible d j v u)) =
      if possible d j v t then 1 else 0 := by
  cases t with
  | visit ps =>
    rw [step] at h
    split at h
    next all =>
      cases h
      simp only [possible,List.countP_nil,Nat.add_zero]
      have leaf := checked (v := v) d j all
      simp only [restore] at leaf
      simp only [← leaf]
      split <;> simp_all [List.count_singleton]
    next missing =>
      obtain ⟨⟨i,a⟩,hit,eq⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,_,rfl⟩ := picked d j hit
      cases eq
      by_cases here : Row d j ps v
      · simp [possible,here,bounded d j here i]
      · simp [possible,here]
  | more ps i a =>
    rw [step] at h
    split at h
    · split at h
      · cases h
        simp [List.countP_cons,possible,Window.has]
        grind
      · cases h
        simp [List.countP_cons,possible,Window.has,Row,Pinned.cons]
        grind
    · cases h
      simp [possible,Window.has]
      omega

private theorem run_count {order fuel ts xs acc}
    (h : run d j order fuel ts acc = some xs) (v : Values) :
    xs.count v = acc.count v + ts.countP (fun t => decide (possible d j v t)) := by
  induction fuel generalizing ts acc with
  | zero =>
    cases ts <;> simp [run] at h
    simp [← h]
  | succ fuel ih =>
    cases ts with
    | nil => simp [run] at h; simp [← h]
    | cons t ts =>
      simp [run,Option.bind_eq_some_iff] at h
      obtain ⟨out,next,worked,more⟩ := h
      rw [ih more,List.count_append,List.countP_append,List.countP_cons]
      simp only [decide_eq_true_eq]
      have := step_count d j worked v
      omega

private theorem run_more {order fuel ts xs acc}
    (h : run d j order fuel ts acc = some xs) (extra : Nat) :
    run d j order (fuel+extra) ts acc = some xs := by
  induction fuel generalizing ts acc with
  | zero =>
    cases ts with
    | nil => simpa [run] using h
    | cons => contradiction
  | succ fuel ih =>
    cases ts with
    | nil => simpa [run] using h
    | cons t ts =>
      simp [Nat.succ_add,run,Option.bind_eq_some_iff] at h ⊢
      obtain ⟨out,next,ok,tail⟩ := h
      exact ⟨out,next,ok,ih tail⟩

end Local

private theorem get_injective {xs : List α} (nd : xs.Nodup) : Function.Injective xs.get := by
  intro i k h
  have ne := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp nd)
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val k.val with lt|eq|gt
  · exact (ne _ _ i.isLt k.isLt lt h).elim
  · exact eq
  · exact (ne _ _ k.isLt i.isLt gt h.symm).elim

variable {d j} {order ps fuel rows}

open scoped Classical in
private theorem traversal_count (done : traversePart d j order ps fuel = some rows) (v : Values) :
    rows.count v = if Row d j ps v then 1 else 0 := by
  unfold traversePart at done
  simpa [Local.possible,List.countP_cons] using Local.run_count d j done v

theorem traversePart_exact (done : traversePart d j order ps fuel = some rows) :
    Exact (Row d j ps) rows.get := by
  classical
  have mem (v : Values) : v ∈ rows ↔ Row d j ps v := by
    rw [← List.count_pos_iff,traversal_count done]
    split <;> simp_all
  refine ⟨fun i => (mem _).mp (rows.get_mem i),fun v ok =>
    List.mem_iff_get.mp ((mem v).mpr ok),get_injective (List.nodup_iff_count.mpr ?_)⟩
  intro v
  rw [traversal_count done]
  split <;> omega

theorem traversal_more {more} (done : traversePart d j order ps fuel = some rows)
    (enough : fuel ≤ more) : traversePart d j order ps more = some rows := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le enough
  exact Local.run_more d j done extra

-- Completed schedules can differ in order only. In particular there
-- is no extensional distinction between alternative alias representatives.
theorem traversal_perm {order' fuel' rows'}
    (first : traversePart d j order ps fuel = some rows)
    (second : traversePart d j order' ps fuel' = some rows') :
    rows.Perm rows' := by
  classical
  exact List.perm_iff_count.mpr fun v => (traversal_count first v).trans (traversal_count second v).symm

theorem traversal_empty (done : traversePart d j order ps fuel = some []) :
    ¬ ∃ v, Row d j ps v := by
  rintro ⟨v,h⟩
  obtain ⟨i,_⟩ := (traversePart_exact done).complete v h
  exact Fin.elim0 i

-- Only original choice columns are needed in the private table.
theorem traversal_stored {s pins allIds}
    (done : traversePart d j order (inputs d j s pins) fuel = some rows)
    (layout : Reconstructible p allIds) (ids : List Nat)
    (keep : ∀ i ∈ allIds, d.owner i = j → i ≠ d.wire → i ∉ pins.map Prod.fst → i ∈ ids) :
    Exact (fun data => ∃ v, Row d j (inputs d j s pins) v ∧ ids.map v = data)
      (fun i => ids.map (rows.get i)) :=
  (traversePart_exact done).store_part layout ids keep

namespace Local
variable (d j)

private theorem fresh {ps i} (inside : i < p.slots.length)
    (missing : read d j ps i = none) :
    p.slots[i]? = some none ∧ (d.owner i = j ∨ i = d.wire) ∧ i ∉ ps.map Prod.fst := by
  have absent := List.findSome?_eq_none_iff.mp missing i (List.mem_range.mpr inside)
  have unknown : known d j ps i = none := by
    cases hit : known d j ps i
    · rfl
    · simp [guard,hit] at absent
  unfold known at unknown
  split at unknown
  · contradiction
  next slot =>
    split at unknown
    next port =>
      refine ⟨by grind,port,?_⟩
      simp [List.find?_eq_none,List.mem_map] at unknown ⊢
      exact fun x h => unknown _ _ h rfl
    · contradiction

-- A visit strictly reduces the number of unpinned addresses upon
-- splitting. A suspended interval consumes one offset at a time.
private def remaining (order keys : List Nat) :=
  order.countP (fun k => decide (k ∉ keys))

private theorem smaller {i : Nat} {order keys : List Nat}
    (inside : i ∈ order) (new : i ∉ keys) :
    remaining order (i::keys) < remaining order keys := by
  suffices ∀ xs, remaining xs (i::keys) + (if i ∈ xs then 1 else 0) ≤ remaining xs keys by
    simpa [inside] using this order
  intro xs
  induction xs with
  | nil => simp [remaining]
  | cons x xs ih =>
    simp only [remaining,List.countP_cons,decide_eq_true_eq,List.mem_cons] at ih ⊢
    grind

private def rank (order : List Nat) : Task → Nat × Nat
  | .visit ps => (remaining order (ps.map Prod.fst),0)
  | .more ps i a => (remaining order (i::ps.map Prod.fst),a.stop-a.lo+1)

private def Finishes (order : List Nat) (ts : List Task) :=
  ∀ acc, ∃ fuel xs, run d j order fuel ts acc = some xs

private theorem advance {order t ts out next}
    (ok : step d j order t = some (out,next))
    (done : Finishes d j order (next ++ ts)) :
    Finishes d j order (t :: ts) := by
  intro acc
  obtain ⟨fuel,xs,h⟩ := done (out ++ acc)
  exact ⟨fuel+1,xs,by simp [run,ok,h]⟩

private def Task.pins : Task → Pins
  | .visit ps | .more ps _ _ => ps

private theorem finish {order : List Nat} (t : Task)
    (covers : ∀ i, p.slots[i]? = some none → (d.owner i = j ∨ i = d.wire) →
      i ∉ t.pins.map Prod.fst → i ∈ order)
    (ts : List Task) (done : Finishes d j order ts) :
    Finishes d j order (t::ts) := by
  cases ht : t with
  | visit ps =>
    rw [ht] at covers
    by_cases all : ready d j ps
    · apply advance d j (out:=if checkRow d j ps (restore d j ps) then [restore d j ps] else [])
        (next:=[]) (by simp [step,all,restore])
      exact done
    · cases eq : pick d j ps order with
      | none =>
        have absent := shortest_none eq
        simp only [List.map_eq_nil_iff,List.filter_eq_nil_iff] at absent
        apply False.elim
        apply all
        apply List.all_eq_true.mpr
        intro i hi
        apply Option.isSome_iff_ne_none.mpr
        intro missing
        have lt := List.mem_range.mp hi
        obtain ⟨slot,port,new⟩ := fresh d j lt missing
        exact absent i (covers i slot port new) (by simp [lt,missing])
      | some c =>
        obtain ⟨i,a⟩ := c
        obtain ⟨inside,lt,miss,rfl⟩ := picked d j eq
        have lower := smaller inside (fresh d j lt miss).2.2
        have child := finish (.more ps i (bounds d j ps i)) covers ts done
        exact advance d j (out:=[]) (next:=[.more ps i (bounds d j ps i)])
          (by simp [step,all,eq]) child
  | more ps i a =>
    rw [ht] at covers
    by_cases left : a.lo < a.stop
    · let rest := Task.more ps i { a with lo := a.lo+1 }
      have tail := finish rest covers ts done
      by_cases skip : a.lo ∈ a.holes
      · exact advance d j (out:=[]) (next:=[rest]) (by simp [step,left,skip,rest]) tail
      · have head := finish (.visit ((i,a.lo)::ps))
          (fun k slot port new => covers k slot port (fun h => new (List.mem_cons_of_mem _ h))) _ tail
        exact advance d j (out:=[]) (next:=[.visit ((i,a.lo)::ps),rest])
          (by simp [step,left,skip,rest]) head
    · exact advance d j (out:=[]) (next:=[]) (by simp [step,left]) done
termination_by rank order t
decreasing_by
  all_goals subst t
  · exact Prod.Lex.left _ _ lower
  · exact Prod.Lex.right _ (by dsimp; omega)
  · exact Prod.Lex.right _ (by omega)

end Local

-- The schedule only needs to cover active variable slots without a
-- supplied value. An even shorter schedule still yields an exact table
-- whenever the search can recover every unscheduled value.
theorem traversal_finite (d : Cut p n) (j : Fin n) (pins : Pins) {order : List Nat}
    (covers : ∀ i, p.slots[i]? = some none → (d.owner i = j ∨ i = d.wire) →
      i ∉ pins.map Prod.fst → i ∈ order) :
    ∃ fuel rows, traversePart d j order pins fuel = some rows :=
  Local.finish d j (.visit pins) covers [] (fun acc => ⟨0,acc.reverse,rfl⟩) []

-- With the separator fixed, a component needs only its own unpinned
-- variables, including the hidden and computed ones in the local query.
theorem piece_finite (d : Cut p n) (j : Fin n) (s : Nat) (pins : Pins) {order : List Nat}
    (covers : ∀ i, p.slots[i]? = some none → d.owner i = j → i ≠ d.wire →
      i ∉ pins.map Prod.fst → i ∈ order) :
    ∃ limit, ∃ rows : List Values, Exact (Row d j (inputs d j s pins)) rows.get ∧
      ∀ fuel ≥ limit, traversePart d j order (inputs d j s pins) fuel = some rows := by
  obtain ⟨limit,rows,done⟩ := traversal_finite d j (inputs d j s pins) (order:=order) (by
    intro i slot port absent
    have ne : i ≠ d.wire := by rintro rfl; simp [inputs] at absent
    have own := port.resolve_right ne
    apply covers i slot own ne
    intro hit
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp hit
    apply absent
    exact List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr own⟩)))
  exact ⟨limit,rows,traversePart_exact done,fun _ => traversal_more done⟩

namespace Local
variable (d)

-- A cheap projection uses just the local intervals and exclusions.
-- It can admit spurious keys. Those still need full component tables.
private def meet (a b : Window) : Window :=
  ⟨max a.lo b.lo,min a.stop b.stop,a.holes ++ b.holes⟩

private theorem meet_has {a b : Window} {x} (l : a.has x) (r : b.has x) :
    (meet a b).has x := by
  simp [meet,Window.has] at *
  grind

private def projection (pins : Pins) : Window :=
  (List.finRange n).foldr (fun j acc =>
    meet (bounds d j (pins.filter fun q => d.owner q.1 == j) d.wire) acc)
    ⟨0,2^p.width,[]⟩

private theorem project (scope : Scoped p) {pins v} (valid : Checked p pins v) :
    (projection d pins).has (v d.wire) := by
  obtain ⟨fits,ok⟩ := (checked_iff scope _).mp valid.1
  have localRow (j : Fin n) :
      Row d j (pins.filter fun q => d.owner q.1 == j) (restrict d v j) := by
    obtain ⟨fit,_,gates,inside⟩ := split d fits ok j
    refine ⟨⟨fit,rfl,gates,inside⟩,?_⟩
    intro q h
    obtain ⟨mem,owner⟩ := List.mem_filter.mp h
    simpa [restrict,beq_iff_eq.mp owner] using valid.2 q mem
  unfold projection
  induction List.finRange n with
  | nil => exact ⟨Nat.zero_le _,(fits d.wire).1,by simp⟩
  | cons j js ih =>
    apply meet_has _ ih
    simpa only [restrict,or_true,true_or,if_true] using bounded d j (localRow j) d.wire

end Local

def scanKeys (d : Cut p n) (pins : Pins) (budget : Nat) : Option (List Nat) := do
  let a := Local.projection d pins
  let width := a.stop - a.lo
  guard (width ≤ budget)
  return (List.range' a.lo width).filter fun i => i ∉ a.holes

variable {keys pins budget}

theorem scanKeys_cover (scope : Scoped p) (done : scanKeys d pins budget = some keys) :
    Function.Injective keys.get ∧ ∀ v, Checked p pins v → ∃ k, keys.get k = v d.wire := by
  simp [scanKeys,guard,Option.bind_eq_some_iff] at done
  obtain ⟨_,rfl⟩ := done
  constructor
  · apply get_injective
    exact List.Pairwise.filter _ (List.nodup_range' 1)
  · intro v h
    obtain ⟨lo,hi,kept⟩ := Local.project d scope h
    apply List.mem_iff_get.mp
    simp only [List.mem_filter,List.mem_range'_1]
    exact ⟨⟨lo,by omega⟩,by simpa using kept⟩

-- No oracle for the cut support or for table completeness is required.
-- Each completed row is indexed by its actual position in the list.
theorem traversal_exact (scope : Scoped p) (scan : scanKeys d pins budget = some keys)
    {orders : Fin keys.length → Fin n → List Nat}
    {limits : Fin keys.length → Fin n → Nat}
    {tables : Fin keys.length → Fin n → List Values}
    (done : ∀ k j, traversePart d j (orders k j) (inputs d j (keys.get k) pins) (limits k j)
      = some (tables k j)) :
    Exact (Checked p pins)
      (fun c : (k : Fin keys.length) × Cursor (fun j => (tables k j).length) =>
        join d fun j => (tables c.1 j).get (c.2 j)) := by
  obtain ⟨nd,cover⟩ := scanKeys_cover scope scan
  exact enumerate_exact d scope keys.get nd cover (fun k j => (tables k j).get)
    (fun k j => traversePart_exact (done k j))

#print axioms traversePart_exact
#print axioms traversal_perm
#print axioms traversal_empty
#print axioms traversal_more
#print axioms traversal_stored
#print axioms traversal_finite
#print axioms piece_finite
#print axioms scanKeys_cover
#print axioms traversal_exact

-- Opposite members of a reflected class must recover the same four
-- witnesses. Omitting a live axis or interrupting the scan cannot
-- certify absence. A fixed row can have no stored columns at all.
#guard
  let p : Plan := ⟨3,[none,none,none,none],[.eq 1 2,.add 2 3 0]⟩
  let d : Cut p 1 := ⟨0,fun _ => 0,fun _ => p.gates,by simp [List.finRange],
    by intro j _ _ _ _; exact .inl (Subsingleton.elim ..)⟩
  let collect order pins fuel (ids : List Nat) :=
    (traversePart d 0 order ((0,3)::pins) fuel).map (·.map fun v => ids.map v)
  let expected := (List.range 4).map fun i => [i,i,3-i]
  [[1],[3]].all (fun order => match collect order [] 100 [1,2,3] with
    | none => false
    | some rows => decide (rows.Perm expected)) &&
  (collect [] [] 100 []).isNone && (collect [1] [] 4 []).isNone &&
  collect [] [(2,1)] 100 [] == some [[]] && collect [] [(2,4)] 100 [] == some []

end No.Separator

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
def link (get : Nat → Option Nat) : Gate → Option Equation
  | .eq x y => some ⟨x,y,⟨false,0⟩⟩
  | .add x y z =>
    match get z, get x, get y with
    | some k, _, _ => some ⟨x,y,⟨true,k⟩⟩
    | _, some k, _ => some ⟨z,y,⟨false,k⟩⟩
    | _, _, some k => some ⟨z,x,⟨false,k⟩⟩
    | _, _, _ => none
  | _ => none

theorem link_ok {g e} {v : Values} {get : Nat → Option Nat}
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

-- Keep every witness at the rank given by the actual candidate schedule.
-- Distinct ranks need no child order. A tie names a smaller subproblem,
-- even when the corresponding values are reversed or have gaps.
def atRank (rank : α → Nat) (k : Nat) (xs : List α) :=
  xs.filter fun x => rank x == k

private theorem group_cons {rank : α → Nat} {x : α} {xs : List α} {keys : List Nat}
    (sorted : keys.Pairwise (· < ·)) (hit : rank x ∈ keys)
    (first : ∀ y ∈ xs, rank x ≤ rank y) :
    keys.flatMap (fun k => atRank rank k (x::xs)) =
      x :: keys.flatMap (fun k => atRank rank k xs) := by
  induction keys with
  | nil => contradiction
  | cons k ks ih =>
    obtain ⟨smaller,rest⟩ := List.pairwise_cons.mp sorted
    rw [List.flatMap_cons,List.flatMap_cons]
    rcases List.mem_cons.mp hit with rfl|later
    · have same : ks.flatMap (fun k => atRank rank k (x::xs)) =
          ks.flatMap (fun k => atRank rank k xs) := by
        rw [List.flatMap_def,List.flatMap_def]
        apply congrArg List.flatten
        apply List.map_inj_left.mpr
        intro i hi
        simp [atRank,Nat.ne_of_lt (smaller i hi)]
      rw [same]
      simp [atRank]
    · have lt := smaller _ later
      have none : atRank rank k xs = [] := List.filter_eq_nil_iff.mpr
        fun y hy h => Nat.ne_of_gt (Nat.lt_of_lt_of_le lt (first y hy)) (beq_iff_eq.mp h)
      have skip : atRank rank k (x::xs) = [] := by
        simp [atRank,Nat.ne_of_gt lt] at none ⊢
        exact none
      rw [skip,none,List.nil_append,List.nil_append]
      exact ih rest later

theorem group_ranks {rank : α → Nat} {xs : List α} {keys : List Nat}
    (sorted : keys.Pairwise (· < ·))
    (cover : ∀ x ∈ xs, rank x ∈ keys)
    (ordered : xs.Pairwise (fun x y => rank x ≤ rank y)) :
    keys.flatMap (fun k => atRank rank k xs) = xs := by
  induction xs with
  | nil => simp [atRank]
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    obtain ⟨hit,later⟩ := List.forall_mem_cons.mp cover
    rw [group_cons sorted hit first,ih later rest]

theorem Exact.group {xs : List α} {P : α → Prop} (t : Exact P xs.get)
    (rank : α → Nat) (k : Nat) :
    Exact (fun x => P x ∧ rank x = k) (atRank rank k xs).get := by
  have mem (x : α) : x ∈ xs ↔ P x := by
    rw [List.mem_iff_get]
    exact ⟨by rintro ⟨i,rfl⟩; exact t.sound i,t.complete x⟩
  have hits (x : α) : x ∈ atRank rank k xs ↔ P x ∧ rank x = k := by
    simp [atRank,mem]
  refine ⟨fun i => (hits _).mp (List.get_mem ..),
    fun v ok => List.mem_iff_get.mp ((hits _).mpr ok),get_injective ?_⟩
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.Pairwise.filter
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt same
  have eq : (⟨i,hi⟩ : Fin xs.length) = ⟨j,hj⟩ := t.unique same
  exact Nat.ne_of_lt lt (congrArg Fin.val eq)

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


namespace Local
variable (d j)

-- A completed work stack prepends exactly its output to the reverse
-- accumulator, independently of what was already collected.
private theorem run_acc {order fuel ts acc rows}
    (done : run d j order fuel ts acc = some rows) :
    ∃ out, rows = acc.reverse ++ out ∧
      ∀ prior, run d j order fuel ts prior = some (prior.reverse ++ out) := by
  induction fuel generalizing ts acc with
  | zero =>
    cases ts with
    | cons => contradiction
    | nil => cases done; exact ⟨[],by simp,by simp [run]⟩
  | succ fuel ih =>
    cases ts with
    | nil => cases done; exact ⟨[],by simp,by simp [run]⟩
    | cons t ts =>
      simp [run,Option.bind_eq_some_iff] at done
      obtain ⟨out,next,first,more⟩ := done
      obtain ⟨tail,eq,advance⟩ := ih more
      refine ⟨out.reverse ++ tail,by simpa using eq,?_⟩
      intro prior
      rw [run,first]
      simpa using advance (out ++ prior)

-- Split a completed DFS at the end of a pending subtree. Each side
-- completes on its own within the available budget. In particular no
-- continuation output can precede a row from that subtree.
private theorem run_append {order fuel pre post acc rows}
    (done : run d j order fuel (pre ++ post) acc = some rows) :
    ∃ left right, run d j order fuel pre [] = some left ∧
      run d j order fuel post [] = some right ∧ rows = acc.reverse ++ left ++ right := by
  induction fuel generalizing pre acc with
  | zero =>
    cases pre with
    | cons => contradiction
    | nil =>
      obtain ⟨out,eq,same⟩ := run_acc d j done
      exact ⟨[],out,rfl,same [],by simpa using eq⟩
  | succ fuel ih =>
    cases pre with
    | nil =>
      obtain ⟨out,eq,same⟩ := run_acc d j done
      exact ⟨[],out,rfl,same [],by simpa using eq⟩
    | cons t ts =>
      simp [run,Option.bind_eq_some_iff] at done
      obtain ⟨out,next,first,more⟩ := done
      rw [← List.append_assoc] at more
      obtain ⟨l,r,child,later,eq⟩ := ih more
      obtain ⟨u,assign,prior⟩ := run_acc d j child
      simp at assign
      subst u
      refine ⟨out.reverse ++ l,r,?_,run_more d j later 1,by simpa using eq⟩
      rw [run,first]
      simpa using prior out

private def Window.keys (a : Window) :=
  (List.range' a.lo (a.stop-a.lo)).filter fun i => i ∉ a.holes

private theorem Window.keys_cons {a : Window} (hit : a.lo < a.stop) :
    a.keys = (if a.lo ∈ a.holes then [] else [a.lo]) ++
      (Window.mk (a.lo+1) a.stop a.holes).keys := by
  unfold keys
  rw [show a.stop-a.lo = a.stop-(a.lo+1)+1 by omega,List.range'_succ,List.filter_cons]
  split <;> simp_all

private theorem Window.keys_mem {a : Window} {i : Nat} : i ∈ a.keys ↔ a.has i := by
  simp only [keys,has,List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
  by_cases gap : a.lo ≤ a.stop
  · rw [Nat.add_sub_of_le gap,and_assoc]
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge gap)]
    omega

private theorem Window.sorted (a : Window) : a.keys.Pairwise (· < ·) :=
  List.Pairwise.filter _ (List.pairwise_lt_range' 1)

-- Exhausting the offset continuation yields one subtree per eligible
-- value. Empty subtrees remain in the decomposition, and holes have no
-- subtree. The parent traversal itself never constructs this list.
private theorem branches {order ps i a fuel rows}
    (done : run d j order fuel [.more ps i a] [] = some rows) :
    ∃ chunks : List (Nat × List Values),
      chunks.map Prod.fst = a.keys ∧ chunks.flatMap Prod.snd = rows ∧
      ∀ part ∈ chunks, traversePart d j order ((i,part.1)::ps) fuel = some part.2 := by
  induction fuel generalizing a rows with
  | zero => contradiction
  | succ fuel ih =>
    by_cases left : a.lo < a.stop
    · let later : Window := {a with lo := a.lo+1}
      rw [Window.keys_cons left]
      by_cases skip : a.lo ∈ a.holes
      · rw [if_pos skip,List.nil_append]
        have step : run d j order fuel [.more ps i later] [] = some rows := by
          simpa [run,Local.step,left,skip,later] using done
        obtain ⟨parts,keys,seq,all⟩ := ih step
        exact ⟨parts,keys,seq,fun b hb => traversal_more (all b hb) (Nat.le_succ _)⟩
      · rw [if_neg skip]
        have step : run d j order fuel
            ([.visit ((i,a.lo)::ps)] ++ [.more ps i later]) [] = some rows := by
          simpa [run,Local.step,left,skip,later] using done
        obtain ⟨l,r,child,rest,rfl⟩ := run_append d j step
        obtain ⟨parts,keys,seq,all⟩ := ih rest
        refine ⟨(a.lo,l)::parts,by simp [keys,later],by simp [seq],?_⟩
        exact List.forall_mem_cons.mpr ⟨run_more d j child 1,
          fun b hb => traversal_more (all b hb) (Nat.le_succ _)⟩
    · have none : rows = [] := by
        cases fuel <;> simpa [run,step,left,eq_comm] using done
      exact ⟨[],by simp [Window.keys,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt left)],
        none.symm,by simp⟩


private theorem partition {order ps i a fuel rows}
    (done : traversePart d j order ps fuel = some rows)
    (missing : ¬ ready d j ps) (hit : pick d j ps order = some (i,a)) :
    ∃ chunks : List (Nat × List Values),
      chunks.map Prod.fst = a.keys ∧ chunks.flatMap Prod.snd = rows ∧
      ∀ part ∈ chunks, traversePart d j order ((i,part.1)::ps) fuel = some part.2 := by
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    have more : run d j order fuel [.more ps i a] [] = some rows := by
      simpa [traversePart,run,step,missing,hit] using done
    obtain ⟨parts,keys,seq,all⟩ := branches d j more
    exact ⟨parts,keys,seq,fun b hb => traversal_more (all b hb) (Nat.le_succ _)⟩

-- Detect a real split without materializing the entire interval.
-- Skip holes and stop as soon as two candidates have been seen.
private def peek (holes : List Nat) : Nat → Nat → Nat → List Nat
  | 0,_,_ | _,0,_ => []
  | width+1,n+1,x =>
    if x ∈ holes then peek holes width (n+1) (x+1)
    else x :: peek holes width n (x+1)

private theorem peek_take (holes : List Nat) (width n x : Nat) :
    peek holes width n x = ((List.range' x width).filter fun i => i ∉ holes).take n := by
  induction width generalizing n x with
  | zero => simp [peek]
  | succ width ih =>
    cases n with
    | zero => simp [peek]
    | succ n =>
      by_cases skip : x ∈ holes <;> simp [peek,skip,List.range'_succ,ih]

private def preview (order : List Nat) : Nat → Pins → Option Nat
  | 0,_ => none
  | depth+1,pins =>
    if ready d j pins then none else do
      let (i,a) ← pick d j pins order
      match peek a.holes (a.stop-a.lo) 2 a.lo with
      | [] => none
      | [x] => preview order depth ((i,x)::pins)
      | _::_::_ => some i

private theorem pin {ps i x} :
    Row d j ((i,x)::ps) = fun v => Row d j ps v ∧ v i = x := by
  funext v
  simp only [Row,Pinned.cons]
  grind

private theorem single_part {chunks : List (Nat × List Values)} {x}
    (one : (chunks.map Prod.fst).take 2 = [x]) : ∃ vs, chunks = [(x,vs)] := by
  cases chunks with
  | nil => contradiction
  | cons first rest =>
    obtain ⟨a,b⟩ := first
    cases rest <;> simp_all

private theorem first {order ps fuel rows i depth}
    (done : traversePart d j order ps fuel = some rows)
    (split : preview d j order depth ps = some i) :
    ∃ chunks : List (Nat × List Values),
      chunks.flatMap Prod.snd = rows ∧ (chunks.map Prod.fst).Pairwise (· < ·) ∧
      (∀ v, Row d j ps v → v i ∈ chunks.map Prod.fst) ∧
      ∀ b ∈ chunks, Exact (fun v => Row d j ps v ∧ v i = b.1) b.2.get := by
  induction depth generalizing ps with
  | zero => contradiction
  | succ depth ih =>
    rw [preview] at split
    split at split <;> try contradiction
    rename_i missing
    obtain ⟨⟨wire,a⟩,hit,branch⟩ := Option.bind_eq_some_iff.mp split
    obtain ⟨chunks,keys,seq,children⟩ := partition d j done missing hit
    have coverage (v) (valid : Row d j ps v) : v wire ∈ chunks.map Prod.fst := by
      rw [keys,Window.keys_mem,(picked d j hit).2.2.2]
      exact bounded d j valid wire
    dsimp only at branch
    rw [peek_take,← Window.keys,← keys] at branch
    split at branch <;> try contradiction
    · rename_i x one
      obtain ⟨vs,rfl⟩ := single_part one
      simp only [List.flatMap_singleton] at seq
      have fixed : Row d j ((wire,x)::ps) = Row d j ps := by
        rw [pin]
        funext v
        exact propext (and_iff_left_of_imp (fun h => by simpa using coverage v h))
      have next : traversePart d j order ((wire,x)::ps) fuel = some rows :=
        seq ▸ children _ List.mem_cons_self
      have facts := ih next branch
      rwa [fixed] at facts
    · obtain rfl := Option.some.inj branch
      refine ⟨chunks,seq,by rw [keys]; exact Window.sorted _,coverage,?_⟩
      intro b hb
      have typed := traversePart_exact (children b hb)
      rwa [pin] at typed

end Local

-- The splitter may ask for a computed field instead of a stored choice.
-- Keep the operation orientation from the actual defining gate. A
-- subtraction z = x-y is represented by z+y = x.
namespace Column

structure Step where
  op : Op
  x : Nat
  y : Nat
  z : Nat

def Step.gate (d : Step) := d.op.gate d.x d.y d.z

abbrev Read := Nat → Option Nat

def Step.eval (d : Step) (read : Read) : Option Nat := do
  let x ← read d.x
  let y ← read d.y
  match d.op with
  | .add => return x + y
  | .sub => if y ≤ x then some (x - y) else none
  | .mul => return x * y

theorem Step.result {d : Step} {v : Values} {read : Read}
    (left : read d.x = some (v d.x)) (right : read d.y = some (v d.y)) :
    d.eval read = some (v d.z) ↔ d.gate.holds v := by
  cases op : d.op with
  | sub =>
    by_cases le : v d.y ≤ v d.x <;>
      simp [eval,op,left,right,le,gate,Op.gate,Gate.holds] <;> omega
  | add | mul => simp [eval,gate,Op.gate,Gate.holds,op,left,right]

def Step.write (read : Read) (d : Step) : Read :=
  fun i => if i = d.z then d.eval read else read i

-- Collect dependencies backwards, once per declaration. Already
-- available addresses (including fresh pins) remain external reads.
def select (available : Nat → Bool) (wanted : Nat) :
    List Step → List Nat × List Step
  | [] => ([wanted],[])
  | d::ds =>
    let (needs,steps) := select available wanted ds
    if d.z ∈ needs ∧ available d.z = false then
      (d.x :: d.y :: needs.filter (· != d.z), d :: steps)
    else (needs,steps)

theorem selected_sublist (available wanted ds) :
    (select available wanted ds).2.Sublist ds := by
  induction ds with
  | nil => exact .slnil
  | cons d ds ih =>
    simp only [select]
    split
    · exact .cons₂ d ih
    · exact .cons d ih

theorem selected {ds : List Step} {v : Values} {read : Read}
    {available : Nat → Bool} {wanted : Nat}
    (ok : ∀ d ∈ (select available wanted ds).2, d.gate.holds v)
    (supplied : ∀ i ∈ (select available wanted ds).1, read i = some (v i)) :
    (select available wanted ds).2.foldl Step.write read wanted = some (v wanted) := by
  induction ds generalizing read with
  | nil => exact supplied wanted List.mem_cons_self
  | cons d ds ih =>
    simp only [select] at supplied ok ⊢
    split <;> rename_i branch
    · rw [if_pos branch] at supplied ok
      obtain ⟨head,rest⟩ := List.forall_mem_cons.mp ok
      apply ih rest
      intro i hi
      unfold Step.write
      split
      · next eq =>
        subst i
        exact (Step.result (supplied _ List.mem_cons_self)
          (supplied _ (List.mem_cons_of_mem _ List.mem_cons_self))).mpr head
      · next ne => exact supplied i (by simp [hi,ne])
    · rw [if_neg branch] at supplied ok
      exact ih ok supplied

end Column

-- Any exact local table can use this computed read in place of the
-- full witness address, with no assumption about unrelated fields.
theorem Exact.recovered {ι : Type} {row : ι → Values} (table : Exact (Row d j ps) row)
    (wire : Nat) (available : Nat → Bool) (read : ι → Column.Read) {ds : List Column.Step}
    (declared : ∀ step ∈ ds, step.gate ∈ d.part j)
    (supplied : ∀ r i, i ∈ (Column.select available wire ds).1 → read r i = some (row r i)) :
    ∀ r, (Column.select available wire ds).2.foldl Column.Step.write (read r) wire =
      some (row r wire) := by
  intro r
  have sub := Column.selected_sublist available wire ds
  exact Column.selected (fun step h => (table.sound r).1.2.2.1 _
    (declared step (sub.subset h))) (supplied r)

#print axioms Column.selected
#print axioms Exact.recovered

-- An edited comparison bound cannot be an operand or destination of
-- an arithmetic definition in this component. Any old pin on a gate's
-- ports therefore survives, including transitive edits.
private theorem Narrower.keeps_definition {before after : Pins} {step : Column.Step}
    (edit : Narrower d j before after) (declared : step.gate ∈ d.part j)
    {q : Nat × Nat} (reads : q.1 ∈ step.gate.reads) (old : q ∈ before) : q ∈ after := by
  induction edit with
  | extend add => exact add old
  | trans _ _ a b => exact b (a old)
  | checked _ _ _ review =>
    cases review _ declared with
    | unchanged fixed => exact fixed q old reads
    | compare binary _ _ _ =>
      cases op : step.op <;> simp [Column.Step.gate,Op.gate,op,Gate.reads] at binary
  | bound _ _ _ _ _ bounds =>
    rcases List.mem_cons.mp old with rfl|kept
    · obtain ⟨_,_,facts⟩ := bounds _ declared reads
      cases op : step.op <;> simp [Column.Step.gate,Op.gate,op] at facts
    · exact List.mem_cons_of_mem _ kept

-- For a candidate row, a computed guard can be read before knowing
-- whether the row passes the new comparisons. The cut and unchanged
-- ports come from this row, the edited pins from the current binding.
def Column.forEntry (wire key : Nat) (pins : Pins) (now : Values) (stored : Read) : Read :=
  fun i => if i = wire then some key
    else if i ∈ pins.map Prod.fst then some (now i) else stored i

theorem Narrower.recovered_guard {before after : Pins} {now v : Values} {key : Nat}
    (edit : Narrower d j before after) (same : after.map Prod.fst ⊆ before.map Prod.fst)
    (fixed : Pinned after now) (old : Row d j before v)
    (entry : (d.wire,key) ∈ after)
    (available : Nat → Bool) (stored : Column.Read) {ds : List Column.Step}
    (declared : ∀ step ∈ ds, step.gate ∈ d.part j)
    (supplied : ∀ g ∈ d.part j, (∃ i ∈ g.reads, revise after now v i ≠ v i) →
      ∀ i ∈ g.reads, ∀ k ∈ (Column.select available i ds).1,
        k ∉ after.map Prod.fst → stored k = some (v k)) :
    let read := Column.forEntry d.wire key after now stored
    passes (d.part j) after now v ↔
      ∀ g ∈ d.part j, (∃ i ∈ g.reads, revise after now v i ≠ v i) →
        ∃ cells : Values, (∀ i ∈ g.reads,
          (Column.select available i ds).2.foldl Column.Step.write read i = some (cells i)) ∧
          g.holds cells := by
  intro read
  have stable (step : Column.Step) (member : step ∈ ds) :
      step.gate.holds (revise after now v) := by
    have gate := declared step member
    apply (congr_gate _ ?_).mpr (old.1.2.2.1 _ gate)
    intro i port
    unfold revise
    split
    · next hit =>
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (same hit)
      exact (fixed q (edit.keeps_definition gate port hq)).trans (old.2 q hq).symm
    · rfl
  have recovered (g) (hg : g ∈ d.part j)
      (changed : ∃ i ∈ g.reads, revise after now v i ≠ v i)
      (i) (hi : i ∈ g.reads) :
      (Column.select available i ds).2.foldl Column.Step.write read i =
        some (revise after now v i) := by
    apply Column.selected (fun step h => stable step
      ((Column.selected_sublist available i ds).subset h))
    intro k needed
    have bound : d.wire ∈ after.map Prod.fst := List.mem_map_of_mem entry
    by_cases boundary : k = d.wire
    · subst k
      have live : now d.wire = key := fixed _ entry
      simp [read,Column.forEntry,revise,bound,live]
    by_cases pinned : k ∈ after.map Prod.fst
    · simp [read,Column.forEntry,revise,boundary,pinned]
    · simpa [read,Column.forEntry,revise,boundary,pinned] using supplied g hg changed i hi k needed pinned
  constructor
  · exact fun ok g hg changed => ⟨_,recovered g hg changed,ok g hg changed⟩
  · intro ok g hg changed
    obtain ⟨cells,found,holds⟩ := ok g hg changed
    exact (congr_gate _ (fun i hi =>
      Option.some.inj ((found i hi).symm.trans (recovered g hg changed i hi)))).mp holds

#print axioms Narrower.recovered_guard

-- A replay need not commit to reuse everywhere. A tied block may be
-- searched afresh if the next decision reads a missing computed field.
-- A deterministic step carries all witnesses to its only live child.
def nextWire (d : Cut p n) (j : Fin n) (order : List Nat) (ps : Pins) :=
  if Local.ready d j ps then none else (Local.pick d j ps order).map Prod.fst

inductive ReplayOrder (d : Cut p n) (j : Fin n) (order : List Nat) :
    Pins → List Values → Prop
  | small {ps xs} : xs.length ≤ 1 → ReplayOrder d j order ps xs
  | search {ps xs fuel} : traversePart d j order ps fuel = some xs →
      ReplayOrder d j order ps xs
  | split {ps xs i} : nextWire d j order ps = some i →
      xs.Pairwise (fun x y => x i ≤ y i) →
      (∀ k, 1 < (atRank (· i) k xs).length →
        ReplayOrder d j order ((i,k)::ps) (atRank (· i) k xs)) →
      ReplayOrder d j order ps xs

private theorem exact_small {P : α → Prop} {xs ys : List α}
    (t : Exact P xs.get) (u : Exact P ys.get) (small : xs.length ≤ 1) : xs = ys := by
  have eq (zs : List α) : List.ofFn zs.get = zs := by
    apply List.ext_getElem <;> simp
  simpa only [eq] using t.order (fun i j => Fin.ext (by omega)) t u

theorem ReplayOrder.same {xs}
    (proof : ReplayOrder d j order ps xs) (table : Exact (Row d j ps) xs.get)
    (done : traversePart d j order ps fuel = some rows) : xs = rows := by
  induction proof generalizing rows fuel with
  | small short => exact exact_small table (traversePart_exact done) short
  | @search _ _ steps fresh =>
    exact Option.some.inj ((traversal_more fresh (Nat.le_max_left steps fuel)).symm.trans
      (traversal_more done (Nat.le_max_right steps fuel)))
  | @split pins xs i next ordered _ ih =>
    unfold nextWire at next
    split at next <;> try contradiction
    rename_i missing
    obtain ⟨⟨i,w⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp next
    obtain ⟨parts,keys,seq,children⟩ := Local.partition d j done missing hit
    have sorted : (parts.map Prod.fst).Pairwise (· < ·) := keys.symm ▸ w.sorted
    have cover (v) (hv : v ∈ xs) : v i ∈ parts.map Prod.fst := by
      obtain ⟨c,rfl⟩ := List.mem_iff_get.mp hv
      rw [keys,Local.Window.keys_mem,(Local.picked d j hit).2.2.2]
      exact Local.bounded d j (table.sound c) i
    refine (group_ranks sorted cover ordered).symm.trans (Eq.trans ?_ seq)
    rw [List.flatMap_map,List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_inj_left.mpr
    intro b hb
    have sub : Exact (Row d j ((i,b.1)::pins)) (atRank (· i) b.1 xs).get := by
      rw [Local.pin]
      exact table.group (· i) b.1
    by_cases tie : 1 < (atRank (· i) b.1 xs).length
    · exact ih b.1 tie sub (children b hb)
    · exact exact_small sub (traversePart_exact (children b hb)) (Nat.le_of_not_gt tie)

#print axioms group_ranks
#print axioms ReplayOrder.same

-- One successful choice pins a previously unassigned wire, so the
-- order length bounds how many singleton choices can precede a split.
def firstWire (d : Cut p n) (j : Fin n) (order : List Nat) (pins : Pins) : Option Nat :=
  Local.preview d j order order.length pins

theorem traversal_first {i} (done : traversePart d j order ps fuel = some rows)
    (split : firstWire d j order ps = some i) :
    ∃ chunks : List (Nat × List Values),
      chunks.flatMap Prod.snd = rows ∧ (chunks.map Prod.fst).Pairwise (· < ·) ∧
      (∀ v, Row d j ps v → v i ∈ chunks.map Prod.fst) ∧
      ∀ b ∈ chunks, Exact (fun v => Row d j ps v ∧ v i = b.1) b.2.get :=
  Local.first d j done split

-- Local intervals enumerate in ascending order, so a wire value itself
-- is an order-preserving rank, even when holes leave gaps.
theorem traversal_reuse {ι : Type} {row : ι → Values} {ids orderBy : List ι} {i}
    (done : traversePart d j order ps fuel = some rows)
    (split : firstWire d j order ps = some i)
    (table : Exact (Row d j ps) row) (all : ∀ id, id ∈ ids)
    (ok : certifyOrder (fun k => some (row k i)) ids = some orderBy) :
    orderBy.map row = rows := by
  obtain ⟨parts,seq,ordered,cover,children⟩ := traversal_first done split
  rw [← seq]
  exact table.firstSplit all ok (fun v => v i) (fun _ _ hit => Option.some.inj hit)
    ordered cover children

#print axioms traversal_first
#print axioms traversal_reuse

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


-- The first divergent observation names an unpinned original wire.
-- An earlier singleton can only add a pin, never remove a live one.
private theorem Local.preview_fresh {order ps depth i}
    (hit : Local.preview d j order depth ps = some i) :
    i ∈ order ∧ i ∉ ps.map Prod.fst := by
  induction depth generalizing ps with
  | zero => contradiction
  | succ depth ih =>
    rw [Local.preview] at hit
    split at hit <;> try contradiction
    obtain ⟨⟨wire,a⟩,chosen,branch⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at branch
    split at branch <;> try contradiction
    · obtain ⟨listed,fresh⟩ := ih branch
      exact ⟨listed,fun h => fresh (List.mem_cons_of_mem _ h)⟩
    · obtain rfl := Option.some.inj branch
      obtain ⟨listed,inside,missing,_⟩ := Local.picked d j chosen
      exact ⟨listed,(Local.fresh d j inside missing).2.2⟩

-- Read ranks from the old stored witnesses. The returned rows still
-- carry the new pin values. This equality requires enough fuel for a
-- fresh traversal and makes no claim about an interrupted search.
theorem Exact.filtered_order {ι : Type} {row : ι → Values}
    {before after : Pins} {now : Values} {i : Nat}
    (old : Exact (Row d j before) row) (edit : Narrower d j before after)
    (same : after.map Prod.fst ⊆ before.map Prod.fst) (fixed : Pinned after now)
    (owned : ∀ k ∈ after.map Prod.fst,
      (d.owner k = j ∨ k = d.wire) ∧ p.slots[k]? = some none ∧ now k < 2^p.width)
    (covers : ∀ k, p.slots[k]? = some none → (d.owner k = j ∨ k = d.wire) →
      k ∉ after.map Prod.fst → k ∈ order)
    (split : firstWire d j order after = some i)
    {ids sorted : List {id // passes (d.part j) after now (row id)}} (all : ∀ id, id ∈ ids)
    (ok : certifyOrder (fun id => some (row id.val i)) ids = some sorted) :
    ∃ limit, ∀ fuel ≥ limit, traversePart d j order after fuel =
      some (sorted.map fun id => revise after now (row id.val)) := by
  obtain ⟨limit,rows,done⟩ := traversal_finite d j after covers
  have fresh := (Local.preview_fresh split).2
  have table := old.filter edit same fixed owned
  have picked := traversal_reuse (ids:=ids) (orderBy:=sorted) done split table all
    (by simpa [revise,fresh] using ok)
  rw [picked]
  exact ⟨limit,fun _ more => traversal_more done more⟩

#print axioms Exact.filtered_order

-- Choose a permutation of the surviving cursors after any exact
-- filtering step, including Exact.fix for newly pinned columns.
theorem Exact.replay {ι : Type} {row : ι → Values} {xs : List Values}
    (table : Exact (Row d j ps) row) (cursor : Fin xs.length → ι)
    (unique : Function.Injective cursor) (all : ∀ c, ∃ i, cursor i = c)
    (fields : ∀ i, xs.get i = row (cursor i))
    (replay : ReplayOrder d j order ps xs)
    (done : traversePart d j order ps fuel = some rows) : xs = rows := by
  apply replay.same _ done
  refine ⟨fun i => by rw [fields]; exact table.sound (cursor i),?_,?_⟩
  · intro v valid
    obtain ⟨c,hit⟩ := table.complete v valid
    obtain ⟨i,rfl⟩ := all c
    exact ⟨i,(fields i).trans hit⟩
  · intro i k eq
    exact unique (table.unique ((fields i).symm.trans (eq.trans (fields k))))

-- Choose a permutation of the filtered cursors. Coordinates are the
-- original witness coordinates, including any private choices. A local
-- fresh search may replace a whole block provided it enumerates those
-- same witnesses. Only the final order needs a replay certificate.
theorem Exact.filtered_replay {ι : Type} {row : ι → Values}
    {before after : Pins} {now : Values} {xs : List Values}
    (old : Exact (Row d j before) row) (edit : Narrower d j before after)
    (same : after.map Prod.fst ⊆ before.map Prod.fst) (fixed : Pinned after now)
    (owned : ∀ k ∈ after.map Prod.fst,
      (d.owner k = j ∨ k = d.wire) ∧ p.slots[k]? = some none ∧ now k < 2^p.width)
    (cursor : Fin xs.length → {id // passes (d.part j) after now (row id)})
    (unique : Function.Injective cursor) (all : ∀ c, ∃ i, cursor i = c)
    (fields : ∀ i, xs.get i = revise after now (row (cursor i).val))
    (replay : ReplayOrder d j order after xs)
    (done : traversePart d j order after fuel = some rows) : xs = rows := by
  exact (old.filter edit same fixed owned).replay cursor unique all fields replay done

#print axioms Exact.replay
#print axioms Exact.filtered_replay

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

-- Wire 3 has a single legal value. After fixing it, the two schedules
-- split opposite coordinates of x + y = 3. The first skips a hole
-- at x = 2. Both visit larger candidates with empty fibers.
#guard
  let p : Plan := ⟨3,[none,none,none,none,some 2],[.add 1 2 0,.le 4 3,.le 3 4,.ne 1 4]⟩
  let d : Cut p 1 := ⟨0,fun _ => 0,fun _ => p.gates,by simp [List.finRange],
    by intro j _ _ _ _; exact .inl (Subsingleton.elim ..)⟩
  let pins := [(0,3)]
  let warm := traversePart d 0 [3,1,2] pins 100
  let cold := traversePart d 0 [3,2,1] pins 100
  let view := fun xs : List Values => xs.map fun v => [v 1,v 2,v 3]
  match warm,cold,firstWire d 0 [3,2,1] pins with
  | some a,some b,some i =>
    i == 2 && view a == [[0,3,2],[1,2,2],[3,0,2]] && view b == (view a).reverse &&
    (certifyOrder (fun v : Values => some (v i)) a).map view == some (view b)
  | _,_,_ => false

-- Hiding the second coordinate leaves two witnesses per visible value.
-- Both survive in the table and the first split cannot settle their order.
#guard
  let p : Plan := ⟨1,[none,none,none],[]⟩
  let d : Cut p 1 := ⟨0,fun _ => 0,fun _ => p.gates,by simp [List.finRange],
    by intro j _ _ _ _; exact .inl (Subsingleton.elim ..)⟩
  match traversePart d 0 [1,2] [(0,0)] 100,firstWire d 0 [1,2] [(0,0)] with
  | some rows,some i =>
    rows.map (· i) == [0,0,1,1] && (certifyOrder (fun v : Values => some (v i)) rows).isNone
  | _,_ => false

-- A missing candidate is different from a valid empty table.
#guard (certifyOrder (fun i => if i = 1 then none else some i) [2,1,3]).isNone
#guard certifyOrder (fun _ : Nat => none) [] == some []

-- Discovering a split does not require expanding the whole domain.
#guard
  let p : Plan := ⟨256,[none,none],[]⟩
  let d : Cut p 1 := ⟨0,fun _ => 0,fun _ => p.gates,by simp [List.finRange],
    by intro j _ _ _ _; exact .inl (Subsingleton.elim ..)⟩
  firstWire d 0 [1] [(0,0)] == some 1

end No.Separator

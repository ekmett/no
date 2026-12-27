import RangeTraversal

/- A checked prefix can still have remaining requests. Establish the
   geometry directly from replay before asking which receipts belong
   to the finite terminal partition. -/
namespace No.RangeBound.Continuation
set_option autoImplicit false
open Window (Bits)
open DyadicExposure Exposure FrontierCut

variable {α β : Type} {d : Nat} {s t : Cursor} {input : Bits} {r : Request}
  {past rest : List Request}

def region (d : Nat) (s : Cursor) (out : Option α) :=
  aligned d (s.receipt out).observation

private def point (d : Nat) (s : Cursor) (x : Nat) :=
  Preference.scaled d s.window s.used x

private theorem coordinates (ok : s.Valid input) (enough : s.window.depth ≤ d)
    (out : Option α) :
    (region d s out).lo = point d s s.window.low ∧
    (region d s out).hi = point d s s.window.high := by
  obtain ⟨size,eq⟩ := ok.range.exact out
  obtain ⟨l,r⟩ := Nat.max_le.mp size
  have lo := at_more l (d-s.window.depth)
  have hi := at_more r (d-s.window.depth)
  rw [Nat.add_sub_of_le enough] at lo hi
  change units d _ = _ ∧ units d _ = _
  exact ⟨lo.trans (congrArg (· * 2^(d-s.window.depth)) (congrArg Path.lo eq)),
    hi.trans (congrArg (· * 2^(d-s.window.depth)) (congrArg Path.hi eq))⟩

private theorem finer (valid : s.Valid input) (read : rest.foldlM Cursor.take s = some t) :
    s.window.depth ≤ t.window.depth ∧ t.Valid input := by
  induction rest generalizing s with
  | nil => cases read; exact ⟨Nat.le_refl _,valid⟩
  | cons r rs ih =>
    obtain ⟨v,h,next⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨le,last⟩ := ih (valid.step h) next
    exact ⟨Nat.le_trans (valid.child h).finer le,last⟩

private theorem child (ok : s.Valid input) (read : s.take r = some t)
    (enough : t.window.depth ≤ d) (split : 1 < r.count) :
    point d s s.window.low ≤ point d t t.window.low ∧
    point d t t.window.high ≤ point d s s.window.high ∧
    (point d s s.window.low < point d t t.window.low ∨
      point d t t.window.high < point d s s.window.high) := by
  have step := ok.child read
  have part := r.partition step.legal ok.room
  have delta : t.window.depth-s.window.depth + (d-t.window.depth) = d-s.window.depth :=
    by have := step.finer; omega
  let f := fun i => point d s (r.boundary s.window i)
  have increasing {i j} (lt : i < j) (bound : j ≤ r.count) : f i < f j :=
    Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left (part.strict lt bound) _)
      (Nat.pow_pos (by decide))
  have lo : point d t t.window.low = f r.index := by
    simp only [f,point,Preference.scaled,step.low,Nat.mul_assoc,← Nat.pow_add,delta]
  have hi : point d t t.window.high = f (r.index+1) := by
    simp only [f,point,Preference.scaled,step.high,Nat.mul_assoc,← Nat.pow_add,delta]
  rw [lo,hi,← part.first,← part.last]
  change f 0 ≤ f r.index ∧ f (r.index+1) ≤ f r.count ∧ _
  have idx := step.inside
  by_cases first : r.index = 0
  · rw [first]
    have h := increasing split (Nat.le_refl _)
    exact ⟨Nat.le_refl _,Nat.le_of_lt h,Or.inr h⟩
  have h := increasing (show 0 < r.index by omega) (by omega)
  refine ⟨Nat.le_of_lt h,?_,Or.inl h⟩
  rcases Nat.eq_or_lt_of_le idx with last|before
  · exact Nat.le_of_eq (congrArg f last)
  exact Nat.le_of_lt (increasing before (Nat.le_refl _))


def Splits (rest : List Request) := ∃ r ∈ rest, 1 < r.count

private theorem span (ok : s.Valid input) (read : rest.foldlM Cursor.take s = some t)
    (enough : t.window.depth ≤ d) :
    s = t ∧ ¬ Splits rest ∨
      Splits rest ∧ point d s s.window.low ≤ point d t t.window.low ∧
      point d t t.window.high ≤ point d s s.window.high ∧
      (point d s s.window.low < point d t t.window.low ∨
        point d t t.window.high < point d s s.window.high) := by
  induction rest generalizing s with
  | nil => cases read; exact .inl ⟨rfl,by simp [Splits]⟩
  | cons r rs ih =>
    obtain ⟨v,h,next⟩ := Option.bind_eq_some_iff.mp read
    have good := ok.step h
    have below := Nat.le_trans (finer good next).1 enough
    have tail := ih good next
    by_cases one : r.count = 1
    · cases (ok.child h).forced one
      simpa [Splits,one] using tail
    have many : 1 < r.count := by have := (ok.child h).inside; omega
    obtain ⟨l,u,lt⟩ := child ok h below many
    refine .inr ⟨⟨r,List.mem_cons_self,many⟩,?_⟩
    rcases tail with ⟨rfl,_⟩|⟨_,hl,hu,_⟩
    · exact ⟨l,u,lt⟩
    omega

-- This statement uses only two replays on the same input. In
-- particular it assumes neither a terminal receipt nor a scheduler.
theorem continuation (pre : replay input past = some s)
    (done : replay input (past ++ rest) = some t) (enough : t.window.depth ≤ d)
    (before after : Option α) :
    let p := region d s before
    let q := region d t after
    s.window.depth ≤ d ∧ (∀ i ∈ cells q, owns i p) ∧
      (p = q ↔ ¬ Splits rest ∧ before = after) := by
  have read : rest.foldlM Cursor.take s = some t := by
    rw [replay,List.foldlM_append] at done
    unfold replay at pre
    simpa only [pre,Option.bind_eq_bind,Option.bind_some] using done
  have ok := replayed pre
  have prior := Nat.le_trans (finer ok read).1 enough
  intro p q
  refine ⟨prior,?_,?_⟩
  · intro i cell
    have inside := of_decide_eq_true (mem_cells.mp cell)
    rw [owns,decide_eq_true_eq]
    have left := coordinates ok prior before
    have right := coordinates (replayed done) enough after
    dsimp only [p,q] at *
    rcases span ok read enough with ⟨rfl,_⟩|⟨_,_,_,_⟩ <;> omega
  constructor
  · intro eq
    refine ⟨?_,congrArg Path.answer eq⟩
    obtain ⟨l,r⟩ := coordinates ok prior before
    obtain ⟨lo,hi⟩ := coordinates (replayed done) enough after
    change region d s before = region d t after at eq
    rw [eq] at l r
    rcases span ok read enough with ⟨_,empty⟩|⟨_,_,_,_⟩
    · exact empty
    omega
  · rintro ⟨none,rfl⟩
    rcases span ok read enough with ⟨rfl,_⟩|⟨split,_⟩
    · rfl
    exact False.elim (none split)


-- An unfinished uniform request has no child receipt at the current
-- key. Complete it and any further preferred requests before considering
-- membership in a scheduler tree.
theorem pending (pre : replay input past = some s) (h : Preference.Hint)
    (wait : (Preference.unfinished s h.arity).choice = none)
    (hs : List Preference.Hint) (before after : Option α) :
    let w := (Preference.unfinished s h.arity).known
    let run := Preference.follow w (h::hs)
    let saved := Preference.written w input (h::hs)
    let event := run.2.observe saved after
    (∀ j, s.take (Preference.request h.arity j) = none) ∧
    (∃ x t, input <+: x ∧ replay x (past ++ run.1) = some t ∧
      (t.receipt after).observation = event) ∧
    (run.2.depth ≤ d →
      s.window.depth ≤ d ∧ region d s before ≠ aligned d event ∧
      ∀ i ∈ cells (aligned d event), owns i (region d s before)) := by
  intro w run saved event
  constructor
  · intro j
    have many := h.many
    have limit := h.limit
    have valid : (Preference.request h.arity j).valid := by
      simp [Preference.request,Request.valid,limit]; omega
    rw [Cursor.take,if_pos valid,if_neg (by change h.arity ≠ 1; omega)]
    change (if (Preference.unfinished s h.arity).choice = some j then _ else none) = none
    rw [wait]; rfl
  have record := (Preference.recorded pre h hs wait).1
  obtain ⟨x,v,sub,shape,hit,_⟩ := (Preference.completion pre h hs wait).terminal after
  have eq := record.display sub hit after
  simp [receive,hit] at eq
  have same : (Cursor.receipt ⟨v,x,[]⟩ after).observation = event :=
    congrArg PathMass.Callback.observation eq
  refine ⟨⟨x,_,sub,hit,same⟩,?_⟩
  intro enough
  obtain ⟨more,rfl⟩ := sub
  have depth : v.depth ≤ d := by
    change Preference.Same run.2 v at shape
    simpa only [Window.depth,shape.2.2.1,shape.2.2.2] using enough
  obtain ⟨le,contained,strict⟩ :=
    continuation (Preference.replay_more pre more) hit depth before after
  rw [← same]
  refine ⟨le,fun equality => (strict.mp equality).1 ?_,contained⟩
  exact ⟨_,List.mem_cons_self,h.many⟩

variable {tree : Retry.Tree α} {p q : Path α} {first budget n r rounds : Nat}
  {state : Retry.State α} {meter : Retry.Meter} {e : Observation α}

-- A covering region can be parked temporarily. Committing it as a
-- terminal would double-count a cell in the downstream receipt.
theorem not_terminal (terminal : q ∈ tree.paths) (different : p ≠ q)
    (contains : ∀ i ∈ cells q, owns i p) : p ∉ tree.paths := by
  intro bad
  have here : owns q.lo q := by simp [owns,(bounds tree.full terminal).1]
  have member := List.mem_filter.mpr ⟨bad,contains _ (mem_cells.mpr here)⟩
  rw [receipt tree.full terminal here,List.mem_singleton] at member
  exact different member

-- A forced continuation can change the verdict without consuming
-- a bit. Its earlier provisional answer still cannot be committed.
theorem forced_rejection (pre : replay input past = some s) (enough : s.window.depth ≤ tree.depth)
    (x : α) (check : α → Option α) (reject : check x = none)
    (terminal : region tree.depth s (check x) ∈ tree.paths) :
    replay input (past ++ [⟨1,[],0⟩]) = some s ∧
    region tree.depth s (some x) ∉ tree.paths := by
  have read : replay input (past ++ [⟨1,[],0⟩]) = some s := by
    rw [replay,List.foldlM_append]
    unfold replay at pre
    simp [pre,Cursor.singleton]
  obtain ⟨_,contained,same⟩ := continuation pre read enough (some x) (check x)
  exact ⟨read,not_terminal terminal (fun eq => by have := (same.mp eq).2; simp_all) contained⟩


-- The scheduler may time out before later requests are made. Use a
-- replay through those requests to justify the whole-path park. Every
-- cell of that continuation is restored on retry.
theorem interrupted (funded : Retry.Enough tree first budget rounds)
    (run : Retry.Trace tree first budget state n r)
    (paid : Retry.Paid state.budget tree.cost meter)
    (expired : Retry.Expired state.budget
      (Retry.advance tree.cap state.clock.quantum meter.decisions) tree.cost meter)
    (kept : input ∈ state.watch.active) (pre : replay input past = some s)
    {more : Bits} (done : replay (input ++ more) (past ++ rest) = some t)
    (fits : (input ++ more).length ≤ tree.depth)
    (enough : t.window.depth ≤ tree.depth) (out : Option α)
    (known : region tree.depth t out ∈ tree.paths) :
    let event := (s.receipt (none : Option α)).observation
    let next := Retry.timeout tree state meter event
    Retry.Trace tree first budget next (n+1) r ∧
    ∀ i ∈ cells (region tree.depth t out),
      visits (BitTape.encode tree.depth i) next.watch.active = 0 ∧
      0 < visits (BitTape.encode tree.depth i) next.watch.retry.active := by
  intro event next
  obtain ⟨le,contains,_⟩ := continuation (Preference.replay_more pre more) done enough none out
  have size : digits event ≤ tree.depth :=
    Nat.le_trans ((replayed pre).range.exact (none : Option α)).1 le
  have live := (Traversal.replay_live kept (List.prefix_append _ _) done fits enough out).2
  have park := Retry.Trace.park run meter event paid expired size known live contains
  have before := (Retry.progress funded run).2.2.1
  have unpaid : region tree.depth t out ∉ Retry.paid tree state := by
    obtain ⟨i,cell,yes⟩ := List.any_eq_true.mp live
    exact (Retry.retained funded run known i cell).mp
      (Nat.lt_of_lt_of_le (of_decide_eq_true yes) (before.2 _))
  refine ⟨park,fun i cell => ⟨?_,?_⟩⟩
  · exact Retry.cut (ks := state.watch.active) size known contains i cell
  · exact (Retry.retained funded park known i cell).mpr unpaid

-- Only a total decision on a completed occurrence can reject it.
-- Pass the full path to the checker so equal text can still carry
-- distinct obligations. No deduplication happens after projection.
def accepted (check : Path α → Option β) (paths : List (Path α)) :=
  paths.filterMap check

theorem filtered (funded : Retry.Enough tree first budget rounds)
    (run : Retry.Trace tree first budget state n r)
    (stop : Retry.Stopped tree state) (check : Path α → Option β) :
    (accepted check (Retry.paid tree state)).Perm (accepted check tree.paths) :=
  (Retry.saturation funded run stop).2.1.filterMap check

-- At an arbitrary funded prefix, a completion accepted by the later
-- check has already been kept or remains available at restart.
theorem available (funded : Retry.Enough tree first budget rounds)
    (run : Retry.Trace tree first budget state n r)
    (known : q ∈ tree.paths) {check : Path α → Option β} {witness : β}
    (pass : check q = some witness) :
    (q ∈ Retry.paid tree state ∧ witness ∈ accepted check (Retry.paid tree state)) ∨
    Retry.live tree.depth state.watch.retry.active q := by
  by_cases done : q ∈ Retry.paid tree state
  · exact .inl ⟨done,List.mem_filterMap.mpr ⟨q,done,pass⟩⟩
  exact .inr ((Traversal.retry_live funded run known).mpr done)

-- A completed rejection of one occurrence never debits a different
-- occurrence needed by the continuation.
theorem rejected (step : Traversal.Progress tree first budget n r state meter e)
    (known : q ∈ tree.paths) {check : Path α → Option β} {witness : β}
    (fail : check (aligned tree.depth e) = none) (pass : check q = some witness) :
    ∀ i ∈ cells q, visits (BitTape.encode tree.depth i) (debit state.watch.persistent e) =
      visits (BitTape.encode tree.depth i) state.watch.persistent := by
  have different : q ≠ aligned tree.depth e := by
    intro eq
    rw [eq,fail] at pass
    contradiction
  exact fun i cell => (step.retained q known different i cell).2


-- Charging the intermediate callback would erase every cell of the
-- later witness. The same fact rules it out as a genuine terminal.
theorem premature (pre : replay input past = some s) {more : Bits}
    (done : replay (input ++ more) (past ++ rest) = some t)
    (enough : t.window.depth ≤ tree.depth) {before after : Option α}
    (changed : Splits rest ∨ before ≠ after)
    (known : region tree.depth t after ∈ tree.paths) :
    let event := (s.receipt before).observation
    aligned tree.depth event ∉ tree.paths ∧
      ∀ ks i, i ∈ cells (region tree.depth t after) →
        visits (BitTape.encode tree.depth i) (debit ks event) = 0 := by
  obtain ⟨le,contains,eq⟩ := continuation (Preference.replay_more pre more) done enough before after
  intro event
  have size : digits event ≤ tree.depth := Nat.le_trans ((replayed pre).range.exact before).1 le
  refine ⟨not_terminal known ?_ contains,fun ks => Retry.cut (ks:=ks) size known contains⟩
  intro same
  obtain ⟨single,result⟩ := eq.mp same
  exact changed.elim single (fun h => h result)

-- A forced follow-up request takes no new bit. The left fill
-- fails its later check and the right one remains replayable.
#guard Id.run do
  let trace := fun i => [Preference.request 2 i,Preference.request 1 0]
  let some left := replay [false] (trace 0) | return false
  let e := (left.receipt (none : Option Nat)).observation
  let [key] := (Watch.initial.finish e).active | return false
  let some right := replay key (trace 1) | return false
  let other := (right.receipt (some 7)).observation
  let rows := [aligned 33 e,aligned 33 other]
  return left.used == [false] && right.used == [true] && closed 33 rows &&
    accepted (fun p => p.answer) rows == [7]

#print axioms continuation
#print axioms pending
#print axioms not_terminal
#print axioms premature
#print axioms forced_rejection
#print axioms interrupted
#print axioms filtered
#print axioms available
#print axioms rejected
end No.RangeBound.Continuation

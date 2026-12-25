import AnswerShuffle

/- Deterministic accounting for Draws::next in src/solver/ambient.rs.
   A supplied slot transcript fixes the draw choices. The branch
   evaluator, including its checker, supplies one reply per attempt. -/
namespace No.DrawCursor
open AnswerShuffle

structure Cursor where
  rank : Nat
  branch : Nat
  row : Nat
  deriving BEq, Repr

inductive Reply where
  | mismatch  -- public tuple fails to bind, skip this branch
  | miss      -- this private row fails a guard
  | hit       -- successful checked answer
  | error     -- evaluation or checking failed
  deriving BEq, Repr

structure Plan where
  widths : Nat → Array Nat
  inspect : Cursor → Reply

def Plan.fixed (widths : Array Nat) (inspect : Cursor → Reply) : Plan :=
  ⟨fun _ => widths,inspect⟩

structure State where
  deck : Deck
  slots : List Nat
  pending : Option Cursor
  -- A reverse trace instruments the loop without affecting its choices.
  events : List (Cursor × Reply)

def start (size : Nat) (slots : List Nat) : State := ⟨AnswerShuffle.start size,slots,none,[]⟩

def finished (s : State) := s.pending.isNone && s.deck.left == 0

-- The remaining choices and shrinking deck no longer contain the
-- reserved rank, even if checking its very first row raises an error.
def select (s : State) : Option (Cursor × State) := do
  match s.pending with
  | some c => return (c,s)
  | none =>
    let slot :: tail := s.slots | failure
    let (rank,deck) ← s.deck.remove slot
    let c := Cursor.mk rank 0 0
    return (c,⟨deck,tail,some c,s.events⟩)

def following (p : Plan) (c : Cursor) (width : Nat) (skip : Bool) : Option Cursor :=
  if !skip && c.row + 1 < width then some {c with row := c.row + 1}
  else if c.branch + 1 < (p.widths c.rank).size then some ⟨c.rank,c.branch+1,0⟩
  else none

inductive Status where
  | done | pause | found (c : Cursor) | error (c : Cursor)
  | badSlot | badCursor
  deriving BEq, Repr

structure Result where
  status : Status
  state : State

def inspect (p : Plan) (c : Cursor) (s : State) : Result :=
  match (p.widths c.rank)[c.branch]? with
  | none => ⟨.badCursor,s⟩
  | some width =>
    if c.row < width then
      let reply := p.inspect c
      let charged := {s with events := (c,reply) :: s.events}
      match reply with
      | .error => ⟨.error c,charged⟩
      | .hit => ⟨.found c,{charged with pending := none}⟩
      | .miss => ⟨.pause,{charged with pending := following p c width false}⟩
      | .mismatch => ⟨.pause,{charged with pending := following p c width true}⟩
    else ⟨.badCursor,s⟩

-- Exhaustion precedes the fuel check. An exhausted last rejection
-- returns done even when it spent the final unit of the allowance.
def next (p : Plan) (s : State) : Nat → Result
  | 0 => ⟨if finished s then .done else .pause,s⟩
  | n+1 =>
    if finished s then ⟨.done,s⟩ else
    match select s with
    | none => ⟨.badSlot,s⟩
    | some (c,t) =>
      match inspect p c t with
      | ⟨.pause,u⟩ => next p u n
      | ⟨.badCursor,_⟩ => ⟨.badCursor,s⟩
      | out => out

def resume (p : Plan) (n : Nat) (out : Result) :=
  match out.status with
  | .pause => next p out.state n
  | _ => out

theorem next_add (p : Plan) (s : State) (n extra : Nat) :
    next p s (n+extra) = resume p extra (next p s n) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.zero_add]
    conv => rhs; rw [next]
    cases h : finished s with
    | false => rfl
    | true => cases extra <;> simp [next,h,resume]
  | succ n ih =>
    rw [Nat.succ_add]
    conv => lhs; rw [next]
    conv => rhs; rw [next]
    split
    · rfl
    split
    · rfl
    split
    · apply ih
    · rfl
    · generalize result : inspect _ _ _ = out at *
      cases out with
      | mk status u => cases status <;> simp_all [resume]

-- Every attempt costs one row. A new reservation costs one public
-- choice, and the untouched suffix of choices is kept in exact order.
structure Cost (s t : State) (rows : Nat) : Prop where
  prior : s.events <:+ t.events
  used : t.events.length = s.events.length + rows
  left : t.deck.left ≤ s.deck.left
  picks : s.deck.left ≤ t.deck.left + rows
  count : s.slots.length + t.deck.left = t.slots.length + s.deck.left
  suffix : t.slots = s.slots.drop (s.deck.left - t.deck.left)

private theorem Cost.zero (s : State) : Cost s s 0 := by
  exact ⟨by simp,rfl,Nat.le_refl _,Nat.le_refl _,rfl,by simp⟩

private theorem Cost.trans {s t u a b} (first : Cost s t a) (last : Cost t u b) :
    Cost s u (a+b) := by
  obtain ⟨old,_,_,_,_,xs⟩ := first
  obtain ⟨more,_,_,_,_,ys⟩ := last
  refine ⟨old.trans more,by omega,by omega,by omega,by omega,?_⟩
  rw [ys,xs,List.drop_drop]
  congr 1
  omega

private theorem charge {s t c} (ok : select s = some (c,t)) :
    t.pending = some c ∧ t.events = s.events ∧
      ∀ event pending, Cost s {t with events := event :: t.events,pending} 1 := by
  simp only [select] at ok
  split at ok
  · cases ok
    exact ⟨by assumption,rfl,fun event pending => ⟨by simp,rfl,by simp,by simp,rfl,by simp⟩⟩
  split at ok
  · rename_i slot tail eq
    obtain ⟨⟨rank,deck⟩,picked,rest⟩ := Option.bind_eq_some_iff.mp ok
    cases rest
    have step := (remove_perm picked).1
    refine ⟨rfl,rfl,fun event pending => ⟨by simp,rfl,?_,?_,?_,?_⟩⟩ <;>
      simp [eq,← step] <;> omega
  · contradiction

def Inside (p : Plan) (c : Cursor) :=
  ∃ w, (p.widths c.rank)[c.branch]? = some w ∧ c.row < w

-- A retryable error has a real in-range cursor and has not committed
-- the speculative branch/row increment.
def Failed (p : Plan) (s : State) (c : Cursor) :=
  s.pending = some c ∧ p.inspect c = .error ∧ Inside p c

def Accounted (p : Plan) (s : State) (fuel : Nat) (r : Result) :=
  ∃ used ≤ fuel, Cost s r.state used ∧
    match r.status with
    | .pause => used = fuel ∧ finished r.state = false
    | .done => finished r.state = true
    | .error c => r.state.events.head? = some (c,.error) ∧ Failed p r.state c
    | .found c => r.state.events.head? = some (c,.hit) ∧ r.state.pending = none ∧
        p.inspect c = .hit ∧ Inside p c
    | .badSlot => select r.state = none
    | .badCursor => True

private theorem Accounted.step {p s t n r} (paid : Cost s t 1)
    (later : Accounted p t n r) : Accounted p s (n+1) r := by
  obtain ⟨used,limit,cost,stop⟩ := later
  refine ⟨1+used,by omega,paid.trans cost,?_⟩
  cases h : r.status <;> rw [h] at stop <;> try exact stop
  exact ⟨by omega,stop.2⟩

theorem accounted (p : Plan) (s : State) (fuel : Nat) :
    Accounted p s fuel (next p s fuel) := by
  induction fuel generalizing s with
  | zero =>
    rw [next]
    split
    · exact ⟨0,Nat.le_refl _,Cost.zero _,by assumption⟩
    · exact ⟨0,Nat.le_refl _,Cost.zero _,rfl,by simpa using ‹¬finished s = true›⟩
  | succ n ih =>
    rw [next]
    split
    · exact ⟨0,Nat.zero_le _,Cost.zero _,by assumption⟩
    split
    · exact ⟨0,Nat.zero_le _,Cost.zero _,by assumption⟩
    next c t selected =>
      obtain ⟨pending,_,paid⟩ := charge selected
      cases present : (p.widths c.rank)[c.branch]? with
      | none =>
        simp only [inspect,present]
        exact ⟨0,Nat.zero_le _,Cost.zero _,trivial⟩
      | some width =>
        by_cases inside : c.row < width
        · simp only [inspect,present,if_pos inside]
          cases h : p.inspect c with
          | mismatch => exact Accounted.step (paid _ _) (ih _)
          | miss => exact Accounted.step (paid _ _) (ih _)
          | hit => exact ⟨1,by omega,paid _ _,rfl,rfl,h,width,present,inside⟩
          | error => exact ⟨1,by omega,paid _ _,rfl,pending,h,width,present,inside⟩
        · simp only [inspect,present,if_neg inside]
          exact ⟨0,Nat.zero_le _,Cost.zero _,trivial⟩

theorem retry {p s fuel c t} (err : next p s fuel = ⟨.error c,t⟩) (extra : Nat) :
    next p t (extra+1) = ⟨.error c,{t with events := (c,.error)::t.events}⟩ := by
  have ok := accounted p s fuel
  rw [err] at ok
  dsimp [Accounted,Failed] at ok
  obtain ⟨_,_,_,_,held,reply,width,read,inside⟩ := ok
  simp [next,finished,select,held,inspect,read,inside,reply]

-- Count all remaining private positions, including branches a public
-- mismatch can skip in one inspection. A reserved rank contributes
-- only the suffix beginning at the saved cursor.
private def pendingRows (p : Plan) : Option Cursor → Nat
  | none => 0
  | some c => ((p.widths c.rank).toList.drop c.branch).sum - c.row

def Plan.extent (p : Plan) (rank : Nat) := (p.widths rank).toList.sum

def Plan.total (p : Plan) (size : Nat) := ((List.range size).map p.extent).sum

theorem Plan.total_fixed (widths inspect size) :
    (Plan.fixed widths inspect).total size = size * widths.toList.sum := by
  change ((List.range size).map (fun _ => widths.toList.sum)).sum = _
  simp [List.map_const',List.sum_replicate_nat]

def budget (p : Plan) (s : State) :=
  (s.deck.live.map p.extent).sum + pendingRows p s.pending

theorem budget_start (p size slots) :
    budget p (start size slots) = p.total size := by
  simp [budget,pendingRows,start,Deck.live,Deck.rank,AnswerShuffle.start,Plan.total,Function.comp_def]

def Ready (p : Plan) (rank : Nat) :=
  0 < p.extent rank ∧ ∀ w ∈ (p.widths rank).toList, 0 < w

def Positive (p : Plan) (size : Nat) := ∀ i < size, Ready p i

-- Require positive widths only at ranks that can still be visited.
-- In particular, an absent key needs no synthetic private row.
structure Available (p : Plan) (s : State) : Prop where
  live : ∀ i ∈ s.deck.live, Ready p i
  held : ∀ c, s.pending = some c → Ready p c.rank

theorem available_start {p size} (ok : Positive p size) (slots) :
    Available p (start size slots) := by
  refine ⟨?_,by simp [start]⟩
  simpa [start,Deck.live,Deck.rank,AnswerShuffle.start] using ok

private theorem available_after {p s t c} (ready : Available p s)
    (ok : select s = some (c,t)) : Available p t := by
  unfold select at ok
  split at ok
  · cases ok
    exact ready
  split at ok
  · obtain ⟨⟨rank,deck⟩,picked,rest⟩ := Option.bind_eq_some_iff.mp ok
    cases rest
    have perm := (remove_perm picked).2
    refine ⟨fun i hi => ready.live i (perm.mem_iff.mp (List.mem_cons_of_mem rank hi)),?_⟩
    intro u held
    cases held
    exact ready.live rank (perm.mem_iff.mp List.mem_cons_self)
  · contradiction

private theorem follow_ready {p t c} (ready : Available p t)
    (held : t.pending = some c) (w skip events) :
    Available p {t with pending := following p c w skip,events} := by
  refine ⟨ready.live,?_⟩
  intro u eq
  simp only [following] at eq
  split at eq
  · cases eq; exact ready.held c held
  split at eq
  · cases eq; exact ready.held c held
  · contradiction

private theorem active {p s} (ready : Available p s) (left : 0 < s.deck.left) :
    0 < (s.deck.live.map p.extent).sum := by
  cases eq : s.deck.live with
  | nil =>
    have len := congrArg List.length eq
    simp [Deck.live] at len
    omega
  | cons i is =>
    exact Nat.add_pos_left (ready.live i (by simp [eq])).1 _

private theorem reserved {s t c} (p : Plan) (ok : select s = some (c,t)) :
    budget p s = (t.deck.live.map p.extent).sum + pendingRows p (some c) := by
  unfold select at ok
  split at ok
  · cases ok
    simp [budget,‹s.pending = _›]
  split at ok
  · obtain ⟨⟨rank,deck⟩,picked,rest⟩ := Option.bind_eq_some_iff.mp ok
    cases rest
    have same := ((remove_perm picked).2.map p.extent).sum_nat
    simp [budget,‹s.pending = none›,pendingRows,←same,Plan.extent,Nat.add_comm]
  · contradiction

private theorem advance {p} {c : Cursor} {w}
    (present : (p.widths c.rank)[c.branch]? = some w) (inside : c.row < w) (skip) :
    let u := following p c w skip
    pendingRows p (some c) = pendingRows p u + (if skip then w - c.row else 1) ∧
      (Ready p c.rank → u = none ∨ 0 < pendingRows p u) := by
  rw [← Array.getElem?_toList] at present
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp present
  have remaining := List.drop_eq_getElem_cons lt
  rw [eq] at remaining
  unfold following
  split
  · next active =>
    simp at active
    simp [pendingRows,remaining,active.1]
    omega
  next moved =>
    split
    · next shorter =>
      have nextPos : c.branch+1 < (p.widths c.rank).toList.length := by simpa using shorter
      constructor
      · cases skip <;> simp [pendingRows,remaining] at moved ⊢ <;> omega
      · intro ok
        have pos := ok.2 _ (List.getElem_mem nextPos)
        simp only [Array.getElem_toList] at pos
        simp [pendingRows,List.drop_eq_getElem_cons nextPos]
        omega
    · next last =>
      have stop : (p.widths c.rank).toList.length ≤ c.branch+1 := by simpa using last
      cases skip <;> simp [pendingRows,remaining,List.drop_eq_nil_of_le stop] at moved ⊢ <;> omega

private theorem debit {p s t c w} (ok : Available p s) (selected : select s = some (c,t))
    (present : (p.widths c.rank)[c.branch]? = some w) (inside : c.row < w) (skip events) :
    let u := {t with pending := following p c w skip,events}
    Available p u ∧ budget p u < budget p s ∧ (finished u = false → 0 < budget p u) := by
  have ready := available_after ok selected
  have held := (charge selected).1
  obtain ⟨spent,progress⟩ := advance (c:=c) present inside skip
  have less : pendingRows p (following p c w skip) < pendingRows p (some c) := by
    split at spent <;> omega
  have live := progress (ready.held c held)
  rw [reserved p selected]
  refine ⟨follow_ready ready held ..,Nat.add_lt_add_left less _,?_⟩
  intro more
  rcases live with empty | positive
  · have left : 0 < t.deck.left := by simpa [finished,empty,Nat.pos_iff_ne_zero] using more
    exact Nat.add_pos_left (active ready left) _
  · exact Nat.add_pos_right _ positive

-- Misses consume only the current position. A public mismatch also
-- discharges the current branch's suffix. A hit discharges every
-- remaining position of the reserved rank.
private def skippedAt (p : Plan) : Cursor × Reply → Nat
  | (c,.mismatch) => ((p.widths c.rank)[c.branch]?.getD 0) - c.row - 1
  | (c,.hit) => pendingRows p (some c) - 1
  | _ => 0

def faults (s : State) := s.events.countP (fun e => match e.2 with | .error => true | _ => false)

def skipped (p : Plan) (s : State) := (s.events.map (skippedAt p)).sum

-- Every inspection appears in events. Faults are paid without advancing
-- the pending position and therefore do not reduce the remaining work.
def Balanced (p : Plan) (s t : State) :=
  budget p t + t.events.length + skipped p t + faults s =
    budget p s + s.events.length + skipped p s + faults t

theorem Balanced.trans {p s t u} (l : Balanced p s t) (r : Balanced p t u) :
    Balanced p s u := by unfold Balanced at *; omega

private theorem spent {p s t c w} (selected : select s = some (c,t))
    (present : (p.widths c.rank)[c.branch]? = some w) (inside : c.row < w) :
    Balanced p s (inspect p c t).state := by
  obtain ⟨held,history,_⟩ := charge selected
  have one := (advance (c:=c) present inside false).1
  have rest := (advance (c:=c) present inside true).1
  simp only [Bool.false_eq_true,if_false,if_true] at one rest
  unfold Balanced
  rw [reserved p selected]
  have empty : pendingRows p none = 0 := rfl
  cases verdict : p.inspect c <;>
    simp [inspect,present,inside,verdict,budget,skipped,skippedAt,faults,history,held,empty] <;>
    omega

theorem balance (p s fuel) : Balanced p s (next p s fuel).state := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [next]
    split
    · rfl
    split
    · rfl
    next c t selected =>
      cases present : (p.widths c.rank)[c.branch]? with
      | none => simp only [inspect,present]; rfl
      | some w =>
        by_cases valid : c.row < w
        · have charged := spent selected present valid
          cases verdict : p.inspect c <;> simp only [inspect,present,if_pos valid,verdict] at charged ⊢
          · exact charged.trans (ih _)
          · exact charged.trans (ih _)
          · exact charged
          · exact charged
        · simp only [inspect,present,if_neg valid]; rfl

theorem Balanced.replan {p q : Plan} {s t} (l : Balanced p s t)
    (same : q.widths = p.widths) : Balanced q s t := by
  cases p
  cases q
  dsimp only at same
  cases same
  exact l

#print axioms balance

theorem paused {p s fuel} (ok : Available p s) (hold : (next p s fuel).status = .pause) :
    finished s = false ∧ (0 < budget p s → fuel < budget p s) := by
  induction fuel generalizing s with
  | zero =>
    rw [next] at hold
    split at hold
    · contradiction
    · exact ⟨by simpa using ‹¬finished s = true›,id⟩
  | succ n ih =>
    rw [next] at hold
    split at hold
    · contradiction
    refine ⟨by simpa using ‹¬finished s = true›,fun _ => ?_⟩
    split at hold
    · contradiction
    next c t selected =>
      cases present : (p.widths c.rank)[c.branch]? with
      | none => simp [inspect,present] at hold
      | some w =>
        by_cases inside : c.row < w
        · have follow (skip events)
              (passed : (next p {t with pending := following p c w skip,events} n).status = .pause) :
              n+1 < budget p s := by
            obtain ⟨ready,less,live⟩ := debit ok selected present inside skip events
            obtain ⟨active,bound⟩ := ih ready passed
            exact Nat.lt_of_le_of_lt (bound (live active)) less
          cases reply : p.inspect c <;> simp [inspect,present,inside,reply] at hold
          · exact follow true _ hold
          · exact follow false _ hold
        · simp [inspect,present,inside] at hold

-- Enough for one invocation to answer, finish or report a failure.
-- Successful early hits can leave other ranks in the deck.
theorem sufficient {p size slots fuel}
    (shape : Positive p size) (large : p.total size ≤ fuel) :
    (next p (start size slots) fuel).status ≠ .pause := by
  intro h
  have ready := available_start shape slots
  obtain ⟨unfinished,bound⟩ := paused ready h
  have pos : 0 < (start size slots).deck.left := by
    simpa [finished,start,AnswerShuffle.start,Nat.pos_iff_ne_zero] using unfinished
  have short := bound (Nat.add_pos_left (active ready pos) _)
  rw [budget_start] at short
  omega

structure Live (p : Plan) (s : State) : Prop where
  choices : s.slots ∈ transcripts s.deck.left
  cursor : ∀ c, s.pending = some c → Inside p c
  ready : Available p s

theorem Live.initial {p size slots} (ok : Positive p size)
    (choices : slots ∈ transcripts size) : Live p (start size slots) :=
  ⟨choices,by simp [start],available_start ok slots⟩

private theorem firstRow {p b rank} (ok : Ready p rank) (lt : b < (p.widths rank).size) :
    Inside p ⟨rank,b,0⟩ := by
  have valid := ok.2 _ (List.getElem_mem (l:=(p.widths rank).toList) (n:=b) (by simpa using lt))
  exact ⟨(p.widths rank)[b],Array.getElem?_eq_getElem lt,by simpa using valid⟩

private theorem reserved_live {p s} (live : Live p s)
    (active : ¬finished s = true) :
    ∃ c t, select s = some (c,t) ∧ t.pending = some c ∧ Live p t := by
  cases held : s.pending with
  | some c => exact ⟨c,s,by simp [select,held],held,live⟩
  | none =>
    have slots := live.choices
    cases size : s.deck.left with
    | zero => simp [finished,held,size] at active
    | succ n =>
      rw [size,transcripts] at slots
      obtain ⟨slot,inside,tails⟩ := List.mem_flatMap.mp slots
      obtain ⟨tail,valid,eq⟩ := List.mem_map.mp tails
      have fits : slot < s.deck.left := by rw [size]; exact List.mem_range.mp inside
      obtain ⟨⟨rank,deck⟩,taken⟩ := Option.isSome_iff_exists.mp
        (show (s.deck.remove slot).isSome = true by simp [Deck.remove,guard,fits])
      have left := Nat.succ.inj ((remove_perm taken).1.trans size)
      let c := Cursor.mk rank 0 0
      let t : State := ⟨deck,tail,some c,s.events⟩
      have pick : select s = some (c,t) := by simp [select,held,← eq,taken,c,t]
      have ready := available_after live.ready pick
      have permitted := ready.held c rfl
      have nonempty : 0 < (p.widths c.rank).size := by
        have full := permitted.1
        have ne : (p.widths c.rank).toList ≠ [] := by intro e; simp [Plan.extent,e] at full
        simpa using List.length_pos_iff.mpr ne
      refine ⟨c,t,pick,rfl,by simpa [t,left] using valid,?_,ready⟩
      intro u same
      cases same
      exact firstRow permitted nonempty

private theorem updated {p t c w} (live : Live p t) (held : t.pending = some c)
    (present : (p.widths c.rank)[c.branch]? = some w) (skip events) :
    Live p {t with pending := following p c w skip,events} := by
  refine ⟨live.choices,?_,follow_ready live.ready held ..⟩
  intro u equal
  simp only [following] at equal
  split at equal
  · next more =>
    cases equal
    exact ⟨w,present,by simpa using (Bool.and_eq_true_iff.mp more).2⟩
  split at equal
  · next valid => cases equal; exact firstRow (live.ready.held _ held) valid
  · contradiction

theorem safe {p s} (live : Live p s) (fuel) :
    let out := next p s fuel
    Live p out.state ∧ out.status ≠ .badSlot ∧ out.status ≠ .badCursor := by
  induction fuel generalizing s with
  | zero => rw [next]; split <;> exact ⟨live,by simp⟩
  | succ n ih =>
    rw [next]
    split
    · exact ⟨live,by simp⟩
    next active =>
      obtain ⟨c,t,selected,held,valid⟩ := reserved_live live active
      obtain ⟨w,present,inside⟩ := valid.cursor c held
      simp only [selected,inspect,present,if_pos inside]
      cases h : p.inspect c with
      | mismatch => exact ih (updated valid held present true _)
      | miss => exact ih (updated valid held present false _)
      | hit => exact ⟨⟨valid.choices,by simp,valid.ready.live,by simp⟩,by simp⟩
      | error => exact ⟨⟨valid.choices,valid.cursor,valid.ready.live,valid.ready.held⟩,by simp⟩

theorem outcome {p size slots fuel} (shape : Positive p size)
    (choices : slots ∈ transcripts size) (large : p.total size ≤ fuel) :
    let out := next p (start size slots) fuel
    Live p out.state ∧ (out.status = .done ∨ ∃ c, out.status = .found c ∨ out.status = .error c) := by
  obtain ⟨after,slot,cursor⟩ := safe (Live.initial shape choices) fuel
  have run := sufficient shape (slots:=slots) large
  refine ⟨after,?_⟩
  cases h : (next p (start size slots) fuel).status <;> simp_all

#print axioms Plan.total_fixed
#print axioms budget_start
#print axioms next_add
#print axioms accounted
#print axioms retry
#print axioms paused
#print axioms sufficient
#print axioms safe
#print axioms outcome
end No.DrawCursor

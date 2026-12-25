import WriterPlan

/- Compulsory producers run immediately. When a class has competing
   offers the ready queue stores its best normalized result. Ties go
   to the first offer. A stale entry cannot change the chosen writer. -/
namespace No.WriterPlan

structure Bid where
  target : Nat
  position : Nat
  proposal : Option Cell

def Bid.rank (b : Bid) := grade b.proposal

-- A ticket is issued only when both inputs are available. An absent
-- polynomial is a lower-priority offer, never a proof of emptiness.
def Program.bid (p : Program) (t : Table) (j : Nat) : Option Bid := do
  let e ← WriterBounds.writer p.source j
  let k := p.forest.root e.z
  guard (p.source.literals[e.z]?.isNone && t[k]?.isNone)
  let l ← p.read t e.x
  let r ← p.read t e.y
  let output := (p.forest.view e.z).inverse
  return ⟨k,j,(combine e.op l r).map (·.view output)⟩

def Extends (t u : Table) := ∀ (i : Nat) (c : Cell), t[i]? = some c → u[i]? = some c

private theorem read_later {t u : Table} {p : Program} {i c}
    (more : Extends t u) (read : p.read t i = some c) : p.read u i = some c := by
  unfold Program.read at *
  split at read
  · next => simp [read]
  · next hit =>
    obtain ⟨a,get,rfl⟩ := Option.map_eq_some_iff.mp read
    simp [more _ _ get]

-- New offers may arrive between preparation and dispatch. On a
-- still-unoccupied root, a stored polynomial equals the same original
-- definition executed at that later stage.
theorem commit_later {p : Program} {t u : Table} {b : Bid} {j c}
    (seen : p.bid t j = some b) (polynomial : b.proposal = some c)
    (more : Extends t u) (fresh : u[b.target]? = none) :
    p.step u (.write b.position) = some (u.insert b.target c) := by
  simp [Program.bid,guard,Option.bind_eq_some_iff] at seen
  obtain ⟨e,slot,⟨pin,_⟩,l,left,r,right,rfl⟩ := seen
  obtain ⟨f,value,rfl⟩ := Option.map_eq_some_iff.mp polynomial
  simp at fresh
  simp [Program.step,Program.offer,slot,read_later more left,read_later more right,
    value,guard,pin,fresh]

-- Histories are newest first. The fold inspects older offers first,
-- retaining the first one at the best priority of a live class.
def beats (old : Option Bid) (b : Bid) :=
  old.any fun c => decide (c.rank ≤ b.rank)

def pick (live : Nat → Bool) : List Bid → Option Bid
  | [] => none
  | b::xs =>
    let old := pick live xs
    if live b.target && !beats old b then some b else old

private def only (i : Nat) := fun j => j == i

structure Ready where
  byRoot : Std.HashMap Nat Bid := ∅
  tickets : List Bid := []

def Ready.offer (q : Ready) (b : Bid) :=
  if beats q.byRoot[b.target]? b then q
  else Ready.mk (q.byRoot.insert b.target b) (b::q.tickets)

def readyAt : List Bid → Ready
  | [] => {}
  | b::xs => (readyAt xs).offer b

theorem best (xs : List Bid) (i : Nat) :
    (readyAt xs).byRoot[i]? = pick (only i) xs := by
  induction xs with
  | nil => simp [readyAt,pick]
  | cons b xs ih =>
    by_cases same : b.target = i
    · subst i
      rw [readyAt,Ready.offer,pick,ih]
      have yes : only b.target b.target = true := by simp [only]
      cases h : beats (pick (only b.target) xs) b <;> simp [yes,ih]
    · rw [readyAt,Ready.offer,pick]
      split <;> simp [only,same,Std.HashMap.getElem?_insert,ih]

private theorem occurs {xs : List Bid} {b : Bid} {live}
    (found : pick live xs = some b) : b ∈ xs ∧ live b.target = true := by
  induction xs with
  | nil => contradiction
  | cons c xs ih =>
    rw [pick] at found
    split at found
    · next h => cases found; exact ⟨List.mem_cons_self,(Bool.and_eq_true_iff.mp h).1⟩
    · exact ⟨List.mem_cons_of_mem _ (ih found).1,(ih found).2⟩

private theorem dominates {xs : List Bid} {b : Bid} {live : Nat → Bool}
    (hit : b ∈ xs) (alive : live b.target = true) : beats (pick live xs) b = true := by
  induction xs with
  | nil => contradiction
  | cons c xs ih =>
    rw [pick]
    rcases List.mem_cons.mp hit with rfl|later
    · split
      · simp [beats]
      · next h => simpa [alive] using h
    · have old := ih later
      split
      · next better =>
        obtain ⟨d,found,le⟩ := (Option.any_eq_true ..).mp old
        simp [beats,found] at better ⊢
        have := of_decide_eq_true le
        omega
      · exact old

-- If the stored offer at one root beats a newcomer, so does the
-- global winner whenever that root is still active.
private theorem redundant {xs : List Bid} {b : Bid} {live : Nat → Bool}
    (kept : beats (pick (only b.target) xs) b = true) (alive : live b.target = true) :
    beats (pick live xs) b = true := by
  obtain ⟨c,found,prior⟩ := (Option.any_eq_true ..).mp kept
  obtain ⟨mem,same⟩ := occurs found
  have key : c.target = b.target := beq_iff_eq.mp same
  have old := dominates mem (by rwa [key] : live c.target = true)
  obtain ⟨d,hit,le⟩ := (Option.any_eq_true ..).mp old
  exact (Option.any_eq_true ..).mpr ⟨d,hit,decide_eq_true (Nat.le_trans (of_decide_eq_true le) (of_decide_eq_true prior))⟩

theorem queued (xs) (live : Nat → Bool) :
    pick live (readyAt xs).tickets = pick live xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [readyAt,Ready.offer,best]
    split
    · next kept =>
      cases alive : live b.target with
      | false => simp [pick,alive,ih]
      | true => simp [pick,alive,ih,redundant kept alive]
    · simp [pick,ih]

private theorem winner {xs : List Bid} {live : Nat → Bool} {b : Bid}
    (found : pick live xs = some b) : pick (only b.target) xs = some b := by
  induction xs with
  | nil => contradiction
  | cons c xs ih =>
    rw [pick] at found
    split at found
    · next fresh =>
      cases found
      have notKept : beats (pick (only b.target) xs) b = false := by
        cases h : beats (pick (only b.target) xs) b with
        | false => rfl
        | true =>
          have := redundant h (Bool.and_eq_true_iff.mp fresh).1
          simp [this] at fresh
      simp [pick,show only b.target b.target = true by simp [only],notKept]
    · next skip =>
      have old := ih found
      have alive := (occurs found).2
      by_cases same : c.target = b.target
      · simp [same,alive,found] at skip
        simp [pick,old,same,skip]
      · simp [pick,show only b.target c.target = false by simp [only,same]]
        exact old

-- Popping takes a queued id and looks up its latest proposal.
def Ready.pop (q : Ready) (live : Nat → Bool) :=
  (pick live q.tickets).bind fun b => q.byRoot[b.target]?

theorem dispatch (xs live) : (readyAt xs).pop live = pick live xs := by
  rw [Ready.pop,queued]
  cases hit : pick live xs with
  | none => rfl
  | some b => exact (best xs b.target).trans (winner hit)

private theorem earliest {live} {xs : List Bid} {b : Bid} (found : pick live xs = some b) :
    ∃ newer older, xs = newer ++ b::older ∧
      ∀ c ∈ older, live c.target = true → b.rank < c.rank := by
  induction xs with
  | nil => contradiction
  | cons q qs ih =>
    rw [pick] at found
    split at found
    · next improved =>
      cases found
      refine ⟨[],qs,rfl,?_⟩
      intro c mem active
      obtain ⟨y,seen,le⟩ := (Option.any_eq_true ..).mp (dominates mem active)
      have lower := of_decide_eq_true le
      simp [beats,seen] at improved
      omega
    · obtain ⟨newer,older,rfl,better⟩ := ih found
      exact ⟨q::newer,older,rfl,better⟩

theorem dispatch_order {live xs b} (selected : (readyAt xs).pop live = some b) :
    b ∈ xs ∧ live b.target = true ∧
    (∀ c ∈ xs, live c.target = true → b.rank ≤ c.rank) ∧
    ∃ newer older, xs = newer ++ b::older ∧
      ∀ c ∈ older, live c.target = true → b.rank < c.rank := by
  rw [dispatch] at selected
  obtain ⟨issued,active⟩ := occurs selected
  refine ⟨issued,active,?_,earliest selected⟩
  intro c mem active
  simpa [beats,selected] using dominates mem active

private def room : Option Bid → Nat
  | none => 4
  | some b => b.rank

private theorem cheaper {prior b} (fresh : beats prior b = false) :
    b.rank < room prior := by
  cases prior with
  | some p => simpa [beats,room] using fresh
  | none =>
    unfold Bid.rank
    cases b.proposal with
    | none => decide
    | some c =>
      have h := (ready (some c)).mpr rfl
      exact Nat.lt.step h

-- Every strict improvement adds one ticket and reduces the remaining
-- rank. Obsolete tickets need no extra credit beyond those four posts.
private theorem capacity (xs : List Bid) (i : Nat) :
    ((readyAt xs).tickets.filter (only i ∘ Bid.target)).length +
      room (readyAt xs).byRoot[i]? ≤ 4 := by
  induction xs with
  | nil => simp [readyAt,room]
  | cons b xs ih =>
    rw [readyAt,Ready.offer]
    split
    · exact ih
    next changed =>
      by_cases same : b.target = i
      · subst i
        have less := cheaper (Bool.eq_false_iff.mpr changed)
        simp [only,room] at ih less ⊢
        omega
      · simpa [only,same,Std.HashMap.getElem?_insert] using ih

theorem ticket_bound (xs : List Bid) (i : Nat) :
    ((readyAt xs).tickets.filter (fun b => b.target == i)).length ≤ 4 :=
  Nat.le_trans (Nat.le_add_right _ _) (capacity xs i)

theorem execute {xs live b p u c}
    (history : ∀ q ∈ xs, ∃ t j, Extends t u ∧ Program.bid p t j = some q)
    (chosen : (readyAt xs).pop live = some b) (vacant : u[b.target]? = none)
    (localForm : b.proposal = some c) :
    p.step u (.write b.position) = some (u.insert b.target c) := by
  obtain ⟨_,_,more,offer⟩ := history b (dispatch_order chosen).1
  exact commit_later offer localForm more vacant

-- The newest entry is at the head. A tie keeps its older peer,
-- changing the live set skips both its ticket and stale predecessors.
#guard Id.run do
  let cell := fun b a => some (Cell.mk (some 0) ⟨b,a,0⟩)
  let q := readyAt [⟨1,7,cell 2 0⟩,⟨2,6,cell 1 0⟩,⟨1,5,cell 1 0⟩,
                    ⟨1,4,cell 0 1⟩,⟨1,3,none⟩]
  let pickAt := fun live => (q.pop live).map Bid.position
  return q.tickets.length == 4 && pickAt (fun _ => true) == some 5 &&
    pickAt (· != 1) == some 6 && pickAt (fun _ => false) == none

#print axioms dispatch_order
#print axioms ticket_bound
#print axioms execute
#print axioms commit_later
#print axioms queued
#print axioms dispatch
end No.WriterPlan

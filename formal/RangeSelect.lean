import RangeWindow

/- Uniform boundaries use the local width. Weighted cuts reserve one
   slot per remaining child even if rounding would collapse a child. -/
namespace No.RangeBound

structure Partition (n low high : Nat) (cut : Nat → Nat) : Prop where
  first : cut 0 = low
  last : cut n = high
  rises : ∀ i < n, cut i < cut (i+1)

variable {n low high a j : Nat} {cut : Nat → Nat}

def uniform (n low high i : Nat) := low + (high-low)*i/n

theorem even (pos : 0 < n) (room : low + n ≤ high) :
    Partition n low high (uniform n low high) := by
  refine ⟨by simp [uniform],?_,?_⟩
  · rw [uniform,Nat.mul_div_cancel _ pos];omega
  · intro i _
    have rise : ((high-low)*i+n)/n ≤ (high-low)*(i+1)/n := Nat.div_le_div_right
      (show (high-low)*i+n ≤ (high-low)*(i+1) by rw [Nat.mul_succ];omega)
    rw [Nat.add_div_right _ pos] at rise
    unfold uniform
    omega

private def marks (low high total prev seen : Nat) : List Nat → List Nat
  | [] => [prev]
  | w::ws =>
    let rounded := low + (high-low)*(seen+w)/total
    let next := min (max rounded (prev+1)) (high-ws.length)
    prev :: marks low high total next (seen+w) ws

private def edges (low high total prev seen : Nat) (ws : List Nat) (i : Nat) :=
  (marks low high total prev seen ws)[i]?.getD high

def weighted (low high : Nat) (ws : List Nat) := edges low high ws.sum low 0 ws

private theorem packed {total} (legal : 0 < total) {prev seen} {ws : List Nat}
    (paid : seen + ws.sum = total) (origin : low ≤ prev)
    (room : prev+ws.length ≤ high) (endPt : ws = [] → prev = high) :
    Partition ws.length prev high (edges low high total prev seen ws) := by
  induction ws generalizing seen prev with
  | nil =>
    have done := endPt rfl
    constructor <;> simp [edges,marks,done]
  | cons w ws ih =>
    rw [List.length_cons] at room
    rw [List.sum_cons] at paid
    let rounded := low+(high-low)*(seen+w)/total
    let next := min (max rounded (prev+1)) (high-ws.length)
    have fit : prev < next ∧ next+ws.length ≤ high := by unfold next;omega
    have last : ws = [] → next = high := by
      intro none
      have full : seen+w = total := by simp [none] at paid;exact paid
      unfold next rounded
      rw [none,full,Nat.mul_div_cancel _ legal,List.length_nil]
      omega
    have tail := ih (prev:=next) (seen:=seen+w) (by omega) (by omega) fit.2 last
    have shift (i) : edges low high total prev seen (w::ws) (i+1) =
        edges low high total next (seen+w) ws i := rfl
    refine ⟨rfl,tail.last,?_⟩
    intro i inside
    cases i with
    | zero =>
      rw [shift,tail.first]
      exact fit.1
    | succ i =>
      exact tail.rises i (Nat.lt_of_succ_lt_succ inside)

theorem reserved {ws : List Nat} (total : 0 < ws.sum)
    (room : low+ws.length ≤ high) : Partition ws.length low high (weighted low high ws) :=
  packed total (by simp) (Nat.le_refl _) room (by intro h; simp [h] at total)

theorem Partition.strict (valid : Partition n low high cut) {i j}
    (lt : i < j) (bound : j ≤ n) : cut i < cut j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := valid.rises j (by omega)
    by_cases last : i = j
    · exact last ▸ step
    · exact Nat.lt_trans (ih (by omega) (by omega)) step

-- Search from the left boundary. At equality the address belongs to
-- the child on the right.
private def search (cut : Nat → Nat) (a l r : Nat) : Nat :=
  if _h : l + 1 < r then
    let m := (l+r)/2
    if cut m ≤ a then search cut a m r else search cut a l m
  else l
termination_by r - l
decreasing_by all_goals omega

def locate (n : Nat) (cut : Nat → Nat) (a : Nat) := search cut a 0 n

private theorem found {l r} (left : cut l ≤ a) (right : a < cut r) (inside : l < r) :
    let j := search cut a l r
    l ≤ j ∧ j < r ∧ cut j ≤ a ∧ a < cut (j+1) := by
  rw [search]
  split
  next h =>
    let m := (l+r)/2
    by_cases mid : cut m ≤ a
    · rw [if_pos mid]
      have hit := found (l:=m) mid right (by unfold m;omega)
      unfold m at *
      omega
    · rw [if_neg mid]
      have hit := found left (Nat.lt_of_not_ge mid) (by unfold m;omega)
      unfold m at *
      omega
  next h => dsimp only;rw [show l+1 = r by omega];omega
termination_by r - l
decreasing_by all_goals omega

theorem Partition.located (valid : Partition n low high cut) (left : low ≤ a) (right : a < high) :
    let i := locate n cut a
    i < n ∧ cut i ≤ a ∧ a < cut (i+1) := by
  have pos : 0 < n := by
    by_cases hit : n = 0
    · have same := valid.last
      rw [hit,valid.first] at same
      omega
    · omega
  exact (found (cut:=cut) (a:=a) (by rwa [valid.first]) (by rwa [valid.last]) pos).2

#print axioms even
#print axioms reserved
#print axioms Partition.strict
#print axioms Partition.located
end No.RangeBound

/- The binary search decides a branch only when one child contains
   every completion of the known prefix. On a miss, advance the known
   window by one bit. If no bit remains the decoder stays pending. -/
namespace No.RangeBound.Window
open BitTape

def halve (w : Window) (bit : Bool) : Window :=
  if bit then {w with a := (w.a+w.b)/2}
  else {w with b := (w.a+w.b)/2}

variable {w : Window} {bs : Bits} {n : Nat} {cut : Nat → Nat}

theorem extended (ok : w.Valid bs) (room : 1 < w.b-w.a) (bit : Bool) :
    (w.halve bit).Valid (bs ++ [bit]) := by
  have enough : bs.length < w.depth := by
    by_cases h : w.depth ≤ bs.length
    · rw [ok.width,Nat.sub_eq_zero_of_le h] at room
      contradiction
    · omega
  have bound := ok.bounds
  have used : w.emitted ≤ bs.length := by have := ok.committed; omega
  have more : w.depth-bs.length = w.depth-(bs.length+1)+1 := by omega
  have lo := ok.lower
  have hi := ok.upper
  rw [more,Nat.pow_succ,←Nat.mul_assoc] at lo
  rw [more,Nat.pow_succ,←Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at hi
  have len : (w.halve bit).depth = w.depth := by cases bit <;> rfl
  have origin : (w.halve bit).origin (bs ++ [bit]) = w.origin bs := by
    cases bit <;> simp [halve,Window.origin,List.take_append_of_le_length used]
  constructor
  · cases bit <;> simp [halve] <;> omega
  · rw [len,List.length_append,List.length_singleton];omega
  · rw [len,origin,number_snoc,List.length_append,List.length_singleton,Nat.add_mul,Nat.mul_assoc]
    cases bit <;> simp [halve] <;> omega
  · rw [len,origin,number_snoc,List.length_append,List.length_singleton,
      Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
    cases bit <;> simp [halve] <;> omega

def offer (w : Window) (n : Nat) (cut : Nat → Nat) :=
  let i := locate n cut w.a
  if w.b ≤ cut (i+1) then some i else none

private theorem agreed (ok : w.Valid bs) (part : Partition n w.low w.high cut) (j : Nat) :
    w.offer n cut = some j ↔ j < n ∧ cut j ≤ w.a ∧ w.b ≤ cut (j+1) := by
  have bounds := ok.bounds
  let i := locate n cut w.a
  obtain ⟨lt,lo,hi⟩ := part.located (a:=w.a) bounds.1 (by omega)
  have le {a b} (l : a ≤ b) (r : b ≤ n) : cut a ≤ cut b := by
    by_cases eq : a = b
    · rw [eq]; omega
    · exact Nat.le_of_lt (part.strict (by omega) r)
  change (if w.b ≤ cut (i+1) then some i else none) = some j ↔ _
  constructor
  · split
    next yes =>
      intro eq
      rw [←Option.some.inj eq]
      exact ⟨lt,lo,yes⟩
    next => simp
  · rintro ⟨good,left,right⟩
    have same : i = j := by
      rcases Nat.lt_trichotomy i j with before|eq|after
      · have := le (a:=i+1) (b:=j) (by omega) (by omega)
        unfold i at *
        omega
      · exact eq
      · have := le (a:=j+1) (b:=i) (by omega) (by unfold i;omega)
        unfold i at *
        omega
    rw [same,if_pos right]

private theorem space (ok : w.Valid bs) (part : Partition n w.low w.high cut)
    (pending : w.offer n cut = none) : 1 < w.b-w.a := by
  have bounds := ok.bounds
  obtain ⟨_,_,hi⟩ := part.located (a:=w.a) bounds.1 (by omega)
  simp only [offer] at pending
  split at pending
  · contradiction
  · omega

structure Read where
  known : Window
  choice : Option Nat
  unused : Bits

def scan (n : Nat) (cut : Nat → Nat) (w : Window) (data : Bits) : Read :=
  match w.offer n cut, data with
  | some i,_ => ⟨w,some i,data⟩
  | none,[] => ⟨w,none,[]⟩
  | none,b::bits => scan n cut (w.halve b) bits

def Read.target (r : Read) (cut : Nat → Nat) (i : Nat) :=
  {r.known with low := cut i, high := cut (i+1)}

def Read.state (r : Read) (cut : Nat → Nat) :=
  match r.choice with
  | none => r.known
  | some i => (r.target cut i).renormalize

structure Read.Fits (r : Read) (w : Window) (cut : Nat → Nat) (n : Nat) (bs : Bits) : Prop where
  valid : r.known.Valid bs
  same : r.known.depth = w.depth
  first : r.known.emitted = w.emitted
  delayed : r.known.deferred = w.deferred
  pending : r.choice = none → r.unused = []
  exact : ∀ i, r.choice = some i ↔ i < n ∧ cut i ≤ r.known.a ∧ r.known.b ≤ cut (i+1)

theorem scanned (ok : w.Valid bs) (part : Partition n w.low w.high cut) (data : Bits) :
    let r := scan n cut w data
    ∃ used, data = used ++ r.unused ∧ r.Fits w cut n (bs ++ used) := by
  induction data generalizing w bs with
  | nil =>
    rw [scan.eq_def]
    cases hit : w.offer n cut <;>
      exact ⟨[],rfl,by simpa using ok,rfl,rfl,rfl,fun _ => rfl,
        fun i => by simpa [hit] using agreed ok part i⟩
  | cons b tail ih =>
    rw [scan.eq_def]
    cases chosen : w.offer n cut with
    | some i =>
      exact ⟨[],rfl,by simpa using ok,rfl,rfl,rfl,by simp,
        fun j => by simpa [chosen] using agreed ok part j⟩
    | none =>
      have valid := extended ok (space ok part chosen) b
      have current : Partition n (w.halve b).low (w.halve b).high cut := by
        cases b <;> exact part
      obtain ⟨used,eq,fit⟩ := ih valid current
      refine ⟨b::used,congrArg (b::·) eq,?_⟩
      have more : bs ++ b::used = (bs ++ [b]) ++ used := by simp
      rw [more]
      cases b <;> exact ⟨fit.valid,fit.same,fit.first,fit.delayed,fit.pending,fit.exact⟩

variable {r : Read}

theorem Read.Fits.selected (ok : r.Fits w cut n bs)
    (part : Partition n w.low w.high cut) (bounded : w.high ≤ 2^32) {i} (choice : r.choice = some i) :
    i < n ∧ (r.target cut i).Valid bs ∧
      Normalized (r.target cut i) (r.state cut) bs := by
  obtain ⟨valid,left,right⟩ := (ok.exact i).mp choice
  have good : (r.target cut i).Valid bs := by
    have room := ok.valid.bounds
    refine ⟨⟨left,room.2.1,right,?_⟩,ok.valid.room,ok.valid.lower,ok.valid.upper⟩
    change cut (i+1) ≤ 2^32
    by_cases last : i+1 = n
    · rwa [last,part.last]
    · exact Nat.le_trans (Nat.le_of_lt (part.strict (by omega : i+1 < n) (Nat.le_refl _)))
        (part.last.symm ▸ bounded)
  exact ⟨valid,good,by rw [Read.state,choice]; exact normalized good⟩

theorem Read.Fits.refused (ok : r.Fits w cut n bs) (none : r.choice = none) :
    r.unused = [] ∧ r.state cut = r.known ∧
      ∀ i < n, ¬ (cut i ≤ r.known.a ∧ r.known.b ≤ cut (i+1)) := by
  refine ⟨ok.pending none,by simp [Read.state,none],?_⟩
  intro i bound fits
  have contradiction := (ok.exact i).mpr ⟨bound,fits⟩
  rw [none] at contradiction
  contradiction

-- After a successful refinement the two displayed endpoints, at
-- the new depth, are exactly those of the chosen child before any
-- output bits were flushed.
theorem Read.Fits.preserved {α : Type} (ok : r.Fits w cut n bs)
    (part : Partition n w.low w.high cut) (bounded : w.high ≤ 2^32) {i}
    (choice : r.choice = some i) (out : Option α) :
    let t := r.state cut
    DyadicExposure.aligned t.depth (t.observe bs out) =
      DyadicExposure.aligned t.depth ((r.target cut i).observe bs out) := by
  obtain ⟨_,good,_⟩ := ok.selected part bounded choice
  rw [Read.state,choice]
  exact good.preserved out

#print axioms Read.Fits.refused
#print axioms Read.Fits.preserved
-- Extending an accepted address only extends its unused suffix.
-- An unresolved request resumes from its exact known window.
theorem append (w : Window) (n cut) (data more : Bits) :
    let r := scan n cut w data
    scan n cut w (data ++ more) =
      if r.choice.isSome then {r with unused := r.unused ++ more} else scan n cut r.known more := by
  induction data generalizing w with
  | nil =>
    simp only [List.nil_append]
    rw [scan.eq_def n cut w []]
    cases hit : w.offer n cut with
    | none => rfl
    | some =>
      rw [scan.eq_def n cut w more,hit]
      rfl
  | cons b data ih =>
    rw [List.cons_append,scan.eq_def n cut w (b::data),scan.eq_def n cut w (b::(data ++ more))]
    cases w.offer n cut with
    | some => rfl
    | none => exact ih _

#print axioms append
#print axioms scanned
#print axioms extended
#print axioms Read.Fits.selected
end No.RangeBound.Window

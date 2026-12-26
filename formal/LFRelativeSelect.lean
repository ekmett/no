import LFRelativeChoices

/- Use the same activation wire for every occurrence of a linear
   read. Each resource column must sum to the pinned unit, including
   columns with no candidates. The only fresh arithmetic is addition. -/
namespace No.LFRelative.Select
set_option autoImplicit false
open Record (Plan)

-- Index every occurrence, including several reads of the same position
-- by one alternative. Never iterate the table to determine wire order.
private abbrev Columns := Std.HashMap Nat (List Nat)

private def mark (wire : Nat) (t : Columns) (i : Nat) : Columns :=
  t.insert i (wire :: t.getD i [])

private def note (t : Columns) (e : List Nat × Nat) :=
  e.1.foldl (mark e.2) t

private def charges (n : Nat) (es : List (List Nat × Nat)) : Marginal.Banks :=
  let t := es.foldl note ∅
  (List.range n).map fun i => [[0],(t.getD i []).reverse]

def allBanks (n : Nat) (l : Layout) := choices l ++ charges n (events l)

theorem choices_subset (n : Nat) (l : Layout) : choices l ⊆ allBanks n l :=
  List.subset_append_left ..

structure Tape where
  plan : Plan
  decode : Values → Pick
  encode : Pick → Option (List Nat)

def tape (l : Layout) (m : Marginal.Block) : Tape :=
  ⟨⟨256,slots l ++ m.slots,m.gates⟩,decode l,fun p => do
    let ws ← encode l p
    return ws ++ m.inputs (Record.values (1::ws))⟩

-- Before flattening, count all branch and port wires and all read
-- occurrences. Every occurrence needs a summand in the emitted plan.
private def fits (n : Nat) (l : Layout) : Bool :=
  n ≤ 4096 && l.length ≤ 4096 &&
    l.foldl (fun s ps => s + ps.length) 0 ≤ 4096 &&
    l.foldl (fun s ps => ps.foldl (fun k p => k+p.length) s) (l.length+1) ≤ 4096 &&
    l.foldl (fun s ps => ps.foldl
      (fun k p => p.foldl (fun u xs => u+xs.length) k) s) 0 ≤ 16384

def build (n : Nat) (l : Layout) : Option Tape := do
  guard (fits n l)
  guard ((events l).all fun e => e.1.all fun k => decide (k < n))
  return tape l (← Marginal.build (allBanks n l) (1+wireCount l))

variable {n : Nat} {l : Layout} {b : Tape}

theorem built (ok : build n l = some b) :
    ∃ m, Marginal.build (allBanks n l) (1+wireCount l) = some m ∧ b = tape l m := by
  simp [build,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,m,ready,rfl⟩ := ok
  exact ⟨m,ready,rfl⟩

theorem below (ok : build n l = some b) :
    ∀ e ∈ events l, ∀ k ∈ e.1, k < n := by
  simp [build,guard,Option.bind_eq_some_iff,List.all_eq_true] at ok
  exact fun ⟨xs,i⟩ => ok.2.1 xs i

theorem width (ok : build n l = some b) : b.plan.width = 256 := by
  obtain ⟨_,_,rfl⟩ := built ok
  rfl

theorem limits (ok : build n l = some b) :
    b.plan.slots.length ≤ 4096 ∧ b.plan.gates.length ≤ 16384 ∧
    ∀ g ∈ b.plan.gates, ∀ i ∈ g.reads, i < b.plan.slots.length := by
  obtain ⟨m,ready,rfl⟩ := built ok
  simpa only [tape,List.length_append,slots,List.length_cons,List.length_replicate,Nat.add_comm 1]
    using Marginal.limits ready

theorem literals (ok : build n l = some b) :
    ∀ i k : Nat, b.plan.slots[i]? = some (some k) → k = 1 := by
  obtain ⟨m,ready,rfl⟩ := built ok
  intro i k hit
  change (slots l ++ m.slots)[i]? = some (some k) at hit
  have mem := List.mem_of_getElem? hit
  rw [Marginal.slots ready,slots] at mem
  simpa using mem

private theorem marked (t : Columns) (rs : List Nat) (v : Values) (wire k : Nat) :
    (((rs.foldl (mark wire) t).getD k []).map v).sum =
      ((t.getD k []).map v).sum + rs.count k * v wire := by
  induction rs generalizing t with
  | nil => simp
  | cons i rs ih =>
    rw [List.foldl_cons,ih]
    by_cases eq : i = k
    · subst i
      simp [mark,Nat.add_mul]
      omega
    · simp [mark,Std.HashMap.getD_insert,eq]

private theorem charged (t : Columns) (es : List (List Nat × Nat)) (v : Values) (k : Nat)
    (bits : ∀ e ∈ es, v e.2 ≤ 1) :
    (((es.foldl note t).getD k []).map v).sum =
      ((t.getD k []).map v).sum +
        (es.flatMap fun e => if v e.2 = 1 then e.1 else []).count k := by
  induction es generalizing t with
  | nil => simp
  | cons e es ih =>
    obtain ⟨bit,rest⟩ := List.forall_mem_cons.mp bits
    rw [List.foldl_cons,ih _ rest,note,marked,List.flatMap_cons,List.count_append]
    have split : v e.2 = 0 ∨ v e.2 = 1 := by omega
    rcases split with zero|one <;> simp [*,Nat.add_assoc]

private theorem row {es : List (List Nat × Nat)} {v : Values} (k : Nat)
    (bits : ∀ e ∈ es, v e.2 ≤ 1) :
    ((((es.foldl note ∅).getD k []).reverse).map v).sum =
      (es.flatMap fun e => if v e.2 = 1 then e.1 else []).count k := by
  rw [List.map_reverse,List.sum_reverse_nat,charged _ _ _ _ bits]
  simp

private theorem consume {v : Values}
    (one : v 0 = 1) (bits : ∀ e ∈ events l, v e.2 ≤ 1)
    (authorized : ∀ e ∈ events l, ∀ k ∈ e.1, k < n)
    (aligned : Marginal.Aligned (charges n (events l)) v) :
    (footprint l v).Perm (List.range n) := by
  rw [List.perm_iff_count]
  intro k
  rw [List.count_range]
  split
  · rename_i lt
    have bank := List.mem_map_of_mem
      (f:=fun i => [[0],(((events l).foldl note (∅ : Columns)).getD i []).reverse]) (List.mem_range.mpr lt)
    have eq := aligned _ bank _ (List.mem_cons_of_mem _ List.mem_cons_self) _ List.mem_cons_self
    rw [row k bits] at eq
    simpa [footprint,one] using eq
  · rename_i outside
    apply List.count_eq_zero_of_not_mem
    intro mem
    obtain ⟨e,hit,atKey⟩ := List.mem_flatMap.mp mem
    split at atKey <;> try contradiction
    exact outside (authorized e hit _ atKey)

private theorem consumed {v : Values}
    (one : v 0 = 1) (bits : ∀ e ∈ events l, v e.2 ≤ 1)
    (perm : (footprint l v).Perm (List.range n)) :
    Marginal.Aligned (charges n (events l)) v ∧ Marginal.Small (charges n (events l)) v := by
  have eq (bs) (hb : bs ∈ charges n (events l)) (a) (ha : a ∈ bs) : (a.map v).sum = 1 := by
    obtain ⟨k,mem,rfl⟩ := List.mem_map.mp hb
    rcases List.mem_cons.mp ha with rfl|tail
    · simp [one]
    cases List.mem_singleton.mp tail
    rw [row k bits]
    exact (List.perm_iff_count.mp perm k).trans
      (List.count_range.trans (if_pos (List.mem_range.mp mem)))
  exact ⟨fun bs hb a ha b hh => (eq bs hb a ha).trans (eq bs hb b hh).symm,
    fun bs hb a ha => Nat.le_of_eq (eq bs hb a ha)⟩

private theorem event_bits {v : Values}
    (small : ∀ i, i < 1+wireCount l → v i ≤ 1) :
    ∀ e ∈ events l, v e.2 ≤ 1 := by
  rintro ⟨rs,j⟩ mem
  obtain ⟨lo,hit⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp mem
  have hi := (List.getElem?_eq_some_iff.mp hit).choose
  apply small
  simp only [wireCount,first] at *
  omega

theorem charged_once {v : Values} (ok : build n l = some b) (one : v 0 = 1)
    (small : ∀ i, i < 1+wireCount l → v i ≤ 1)
    (aligned : Marginal.Aligned (allBanks n l) v) :
    (footprint l v).Perm (List.range n) :=
  consume one (event_bits small) (below ok)
    (fun _ hit => aligned _ (List.mem_append_right _ hit))

theorem charge {v : Values} (one : v 0 = 1)
    (small : ∀ i, i < 1+wireCount l → v i ≤ 1)
    (active : Marginal.Aligned (choices l) v) (unit : Marginal.Small (choices l) v)
    (perm : (footprint l v).Perm (List.range n)) :
    Marginal.Aligned (allBanks n l) v ∧ Marginal.Small (allBanks n l) v := by
  obtain ⟨same,tiny⟩ := consumed one (event_bits small) perm
  exact ⟨fun bs hit => (List.mem_append.mp hit).elim (active bs) (same bs),
    fun bs hit => (List.mem_append.mp hit).elim (unit bs) (tiny bs)⟩

-- Two ports can take different representatives of the same two
-- resources. The second branch can instead consume both at once.
-- All inactive and auxiliary words are fixed by the chosen row.
#guard Id.run do
  let l : Layout := [[[[0],[1]],[[0],[1]]],[[[1,0],[0,1,1]]],[]]
  let some b := build 2 l | return false
  let good : List Pick := [⟨0,[0,1]⟩,⟨0,[1,0]⟩,⟨1,[0]⟩]
  for p in good do
    let some ws := b.encode p | return false
    let some cells := Record.prepare b.plan ws | return false
    unless b.decode (Record.values cells) == p && Record.check b.plan ws do return false
    for i in [:ws.length] do
      if Record.check b.plan (ws.set i (1-ws[i]!)) then return false
      if Record.check b.plan (ws.set i 2) then return false
  let bad : List Pick := [⟨0,[0,0]⟩,⟨0,[1,1]⟩,⟨1,[1]⟩,⟨2,[]⟩]
  for p in bad do
    if (b.encode p).any (Record.check b.plan) then return false
  let some bare := build 0 [[]] | return false
  unless (bare.encode ⟨0,[]⟩).any (Record.check bare.plan) do return false
  return (build 2 [[[[2]]]]).isNone

#print axioms charged_once
#print axioms charge
#print axioms build
#print axioms choices_subset
#print axioms built
#print axioms below
#print axioms width
#print axioms limits
#print axioms literals
end No.LFRelative.Select

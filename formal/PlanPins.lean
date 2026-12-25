import PlanOrder
import PlanUniform
import PlanConnection

/- Each row ranges over placements of the same names. Once the
   slot masks are disjoint the choices can be pinned together. -/
namespace No.Pattern.PinRows
open OrderCode (Pins Bijective Placed pin)

structure Entry where
  pins : Pins
  mask : Nat
  exactness : mask = Permutation.mask (pins.map Prod.fst)
  deriving DecidableEq

def entry (pins : Pins) : Entry := ⟨pins,_,rfl⟩

abbrev Rows := List (List Entry)

def separate (p q : Entry) := (p.mask &&& q.mask) == 0

def marks (row : List Entry) := (row.headD (entry [])).pins.map Prod.snd

def joined (ps : List Entry) := ps.flatMap Entry.pins

private abbrev Checked (profile : Nat → List Nat) (xs : List Nat) (rows : Rows) :=
  ∀ r ∈ rows, ∀ p ∈ r, (Bijective p.pins ∧ (pin profile xs p.pins).isSome) ∧
    p.pins.map Prod.snd = marks r

abbrev Ready (profile : Nat → List Nat) (xs : List Nat) (rows : Rows) (ranked : Prop) :=
  xs.Nodup ∧ ranked ∧ (rows.flatMap marks).Nodup ∧
    Checked profile xs rows

abbrev Valid (profile : Nat → List Nat) (xs : List Nat) (rows : Rows) :=
  Ready profile xs rows (Uniform.Valid separate rows)

private def positions (names ys : List Nat) : Option Pins :=
  names.mapM fun x => do return (← ys.idxOf? x,x)

def locate (rows : Rows) (ys : List Nat) : Option (List Entry) :=
  rows.mapM fun r => do return entry (← positions (marks r) ys)

variable {ranked : Prop} {profile : Nat → List Nat} {xs ys : List Nat} {rows : Rows} {ps : List Entry}

private theorem separate_iff (p q : Entry) :
    separate p q = true ↔ ∀ i ∈ p.pins.map Prod.fst, ∀ j ∈ q.pins.map Prod.fst, i ≠ j := by
  rw [separate,beq_iff_eq,p.exactness,q.exactness]
  constructor
  · intro apart i left j right eq
    subst j
    have bit := congrArg (fun n : Nat => n.testBit i) apart
    simp [Nat.testBit_and,(Permutation.lookup _ _).mpr left,(Permutation.lookup _ _).mpr right] at bit
  · intro apart
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.zero_testBit,Bool.eq_false_iff]
    intro h
    rw [Bool.and_eq_true_iff,Permutation.lookup,Permutation.lookup] at h
    exact apart i h.1 i h.2 rfl

-- Disjoint masks account for precisely the cross-row part of uniqueness.
private theorem slots :
    ((joined ps).map Prod.fst).Nodup ↔
      (∀ p ∈ ps, (p.pins.map Prod.fst).Nodup) ∧ ps.Pairwise (fun p q => separate p q = true) := by
  simp only [joined,List.map_flatMap,List.Nodup,List.pairwise_flatMap,separate_iff]

private abbrev Members (rows : Rows) (ps : List Entry) :=
  rows.length = ps.length ∧ ∀ e ∈ rows.zip ps, e.2 ∈ e.1

private theorem chosen {P : Entry → Prop}
    (good : ∀ r ∈ rows, ∀ p ∈ r, P p ∧ p.pins.map Prod.snd = marks r)
    (choice : Members rows ps) :
    (∀ p ∈ ps, P p) ∧
    (joined ps).map Prod.snd = rows.flatMap marks := by
  induction rows generalizing ps with
  | nil =>
    have : ps = [] := List.length_eq_zero_iff.mp choice.1.symm
    simp [this,joined]
  | cons r rows ih =>
    cases ps with
    | nil => exact False.elim (Nat.succ_ne_zero _ choice.1)
    | cons p ps =>
      obtain ⟨mem,later⟩ := List.forall_mem_cons.mp choice.2
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp good
      obtain ⟨spec,same⟩ := first p mem
      obtain ⟨each,eq⟩ := ih rest ⟨Nat.succ.inj choice.1,later⟩
      refine ⟨List.forall_mem_cons.mpr ⟨spec,each⟩,?_⟩
      rw [joined,List.flatMap_cons,List.map_append,same,List.flatMap_cons,← eq]
      rfl

theorem joined_ok (ok : Ready profile xs rows ranked) (choice : Uniform.Allowed separate rows ps) :
    Bijective (joined ps) ∧ (pin profile xs (joined ps)).isSome ∧
      (joined ps).map Prod.snd = rows.flatMap marks := by
  obtain ⟨each,same⟩ := chosen ok.2.2.2 ⟨choice.1,choice.2.1⟩
  exact ⟨⟨slots.mpr ⟨fun p h => (each p h).1.1,choice.2.2⟩,same.symm ▸ ok.2.2.1⟩,
    OrderCode.pin_all Entry.pins ok.1 each,same⟩

private theorem placed (rows : Rows) :
    (∀ r ∈ rows, ∃ p ∈ r, Placed p.pins ys) ↔
      ∃ ps, Members rows ps ∧ Placed (joined ps) ys := by
  induction rows with
  | nil => exact ⟨fun _ => ⟨[],by simp [Members,Placed,joined]⟩,by simp⟩
  | cons r rows ih =>
    rw [List.forall_mem_cons,ih]
    constructor
    · rintro ⟨⟨p,mem,hit⟩,ps,choice,rest⟩
      exact ⟨p::ps,⟨congrArg Nat.succ choice.1,List.forall_mem_cons.mpr ⟨mem,choice.2⟩⟩,
        List.forall_mem_append.mpr ⟨hit,rest⟩⟩
    · rintro ⟨_|⟨p,ps⟩,choice,all⟩
      · exact False.elim (Nat.succ_ne_zero _ choice.1)
      obtain ⟨mem,later⟩ := List.forall_mem_cons.mp choice.2
      obtain ⟨hit,rest⟩ := List.forall_mem_append.mp all
      exact ⟨⟨p,mem,hit⟩,ps,⟨Nat.succ.inj choice.1,later⟩,rest⟩

abbrev Named (rows : Rows) :=
  (rows.flatMap marks).Nodup ∧ ∀ r ∈ rows, ∀ p ∈ r, p.pins.map Prod.snd = marks r

-- Distinct names already placed in one assignment cannot share a slot.
private theorem named_iff (ok : Named rows) :
    (∀ r ∈ rows, ∃ p ∈ r, Placed p.pins ys) ↔
      ∃ ps, Uniform.Allowed separate rows ps ∧ Placed (joined ps) ys := by
  rw [placed]
  constructor
  · rintro ⟨ps,choice,all⟩
    have names := (chosen (P := fun _ => True)
      (fun r h p hp => ⟨trivial,ok.2 r h p hp⟩) choice).2
    have nd := Connection.unique_slots (names.symm ▸ ok.1) all
    exact ⟨ps,⟨choice.1,choice.2,(slots.mp nd).2⟩,all⟩
  · rintro ⟨ps,choice,all⟩
    exact ⟨ps,⟨choice.1,choice.2.1⟩,all⟩

theorem placed_iff (ok : Ready profile xs rows ranked) :
    (∀ r ∈ rows, ∃ p ∈ r, Placed p.pins ys) ↔
      ∃ ps, Uniform.Allowed separate rows ps ∧ Placed (joined ps) ys :=
  named_iff ⟨ok.2.2.1,fun r h p hp => (ok.2.2.2 r h p hp).2⟩

theorem supported_iff (names : Named rows)
    (valid : Ready profile xs (Uniform.supported separate rows) ranked) :
    (∀ r ∈ Uniform.supported separate rows, ∃ p ∈ r, Placed p.pins ys) ↔
      ∀ r ∈ rows, ∃ p ∈ r, Placed p.pins ys := by
  simp only [placed_iff valid,named_iff names,Uniform.supported_iff]

private theorem positions_of_placed {pins : Pins} (nd : ys.Nodup) (hit : Placed pins ys) :
    positions (pins.map Prod.snd) ys = some pins := by
  induction pins with
  | nil => rfl
  | cons t pins ih =>
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp hit
    unfold positions at *
    rw [List.map_cons,List.mapM_cons,ChoiceTape.rank nd first,ih later]
    rfl

theorem restored (ok : Ready profile xs rows ranked) (choice : Uniform.Allowed separate rows ps)
    (nd : ys.Nodup) (placed : Placed (joined ps) ys) : locate rows ys = some ps := by
  have good := ok.2.2.2
  clear ok
  induction rows generalizing ps with
  | nil =>
    have : ps = [] := List.length_eq_zero_iff.mp choice.1.symm
    subst ps
    rfl
  | cons r rows ih =>
    cases ps with
    | nil => exact False.elim (Nat.succ_ne_zero _ choice.1)
    | cons p ps =>
      obtain ⟨mem,later⟩ := List.forall_mem_cons.mp choice.2.1
      obtain ⟨hit,rest⟩ := List.forall_mem_append.mp placed
      obtain ⟨first,more⟩ := List.forall_mem_cons.mp good
      have names := (first p mem).2
      have tail := ih ⟨Nat.succ.inj choice.1,later,(List.pairwise_cons.mp choice.2.2).2⟩ rest more
      have back : entry p.pins = p := by
        obtain ⟨pins,mask,eq⟩ := p
        subst mask
        rfl
      unfold locate at *
      rw [List.mapM_cons,← names,positions_of_placed nd hit,tail]
      simp [back]

#print axioms joined_ok
#print axioms placed_iff
#print axioms supported_iff
#print axioms restored

#guard Id.run do
  let profile := fun _ : Nat => ([] : List Nat)
  let row := fun x => [entry [(0,x)],entry [(1,x)]]
  let rows := [row 3,row 4]
  return decide (Valid profile [3,4,5] rows) &&
    !decide (Valid profile [3,4,5] [row 3,row 3]) &&
    locate rows [4,3,5] == some [entry [(1,3)],entry [(0,4)]] &&
    (Uniform.rank separate rows [entry [(0,3)],entry [(0,4)]]).isNone

end No.Pattern.PinRows

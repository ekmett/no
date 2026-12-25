import PlanPins
import PlanFanout
import PlanExchange

/- Rank compatible placements of the observed lexical names.
   Insert their digits at the first reference slot and keep the
   remaining free positions on the same relative order tape. -/
namespace No.Pattern.Layouts
open OrderCode (Pins Placed Bijective pin color)
open PinRows (Rows Entry separate joined)
open ChoiceTape (Within)

-- The digit block at the first pinned position may be one ordinal
-- for the whole placement. The surrounding free tape is unchanged.
inductive Schedule where
  | fixed (rows : Rows)
  | counted (rows : Rows) (table : Fanout.Table separate rows)
  deriving DecidableEq

namespace Schedule

def source : Schedule → Rows
  | .fixed rows | .counted rows _ => rows

def Ranked : Schedule → Prop
  | .fixed rows => Uniform.Valid separate rows
  | .counted rows t => 0 < t.count ∧ ∀ r ∈ rows, r.Nodup

instance (s : Schedule) : Decidable s.Ranked := by
  cases s <;> unfold Ranked <;> infer_instance

def bases : Schedule → List Nat
  | .fixed rows => Uniform.bases separate rows
  | .counted _ t => [t.count]

def digits : Schedule → Nat
  | .fixed rows => rows.length
  | .counted .. => 1

def select : Schedule → List Nat → List Entry
  | .fixed rows => Uniform.select separate rows
  | .counted _ t => fun cs => t.select (cs.headD 0)

def rank : Schedule → List Entry → Option (List Nat)
  | .fixed rows => Uniform.rank separate rows
  | .counted _ t => fun ps => (t.rank ps).map (fun i => [i])

variable {s : Schedule} {ps : List Entry} {cs : List Nat}

theorem length (ok : s.Ranked) : s.bases.length = s.digits := by
  cases s with
  | fixed => exact Uniform.length ok
  | counted => rfl

theorem initial (ok : s.Ranked) :
    Uniform.Allowed separate s.source (s.select (List.replicate s.digits 0)) := by
  cases s with
  | fixed => exact Uniform.initial ok
  | counted rows t => exact (Fanout.run t ok.2 ok.1).1

theorem run (ok : s.Ranked) (paid : Within s.bases cs) :
    Uniform.Allowed separate s.source (s.select cs) ∧ s.rank (s.select cs) = some cs := by
  cases s with
  | fixed => exact Uniform.run ok paid
  | counted rows t =>
    cases paid with
    | cons lt tail =>
      cases tail
      obtain ⟨allowed,back⟩ := Fanout.run t ok.2 lt
      exact ⟨allowed,by simp [select,rank,back]⟩

theorem complete (ok : s.Ranked) (legal : Uniform.Allowed separate s.source ps) :
    ∃ cs, Within s.bases cs ∧ s.select cs = ps := by
  cases s with
  | fixed => exact Uniform.complete ok legal
  | counted rows t =>
    obtain ⟨i,lt,hit⟩ := Fanout.complete t ok.2 legal
    exact ⟨[i],.cons lt .nil,hit⟩

theorem rankable (ok : s.Ranked) :
    (s.rank ps).isSome ↔ Uniform.Allowed separate s.source ps := by
  cases s with
  | fixed => exact Uniform.rankable ok
  | counted rows t => simpa only [rank,source,Option.isSome_map] using
      (Fanout.rankable t ok.2 (ys:=ps))

end Schedule

abbrev Valid (profile : Nat → List Nat) (xs : List Nat) (s : Schedule) :=
  PinRows.Ready profile xs s.source s.Ranked

abbrev Allowed (profile : Nat → List Nat) (xs : List Nat) (s : Schedule) (ys : List Nat) :=
  xs.Perm ys ∧ xs.map profile = ys.map profile ∧
    ∀ row ∈ s.source, ∃ p ∈ row, Placed p.pins ys

private def first (s : Schedule) :=
  s.select (List.replicate s.digits 0)

private def reference (s : Schedule) := joined (first s)

private def seed (profile : Nat → List Nat) (xs : List Nat) (s : Schedule) (p : Pins) :=
  let root := (pin profile xs (reference s)).getD xs
  if p = reference s then root else (pin profile root p).getD root

def root (profile : Nat → List Nat) (xs : List Nat) (s : Schedule) :=
  seed profile xs s (reference s)

private def radix (profile : Nat → List Nat) (xs : List Nat) (s : Schedule) :=
  OrderCode.bases (color profile (reference s)) (root profile xs s)

-- Exchange slots exactly as the reference assignment does. This moves
-- all free digits together and never fixes a free name to its seed.
private def route (profile : Nat → List Nat) (xs : List Nat) (s : Schedule) (p : Pins) :=
  if p = reference s then []
  else (Exchange.align (root profile xs s) (seed profile xs s p)).getD []

private def slot (xs : List Nat) (s : Schedule) :=
  min xs.length (((reference s).map Prod.fst).min?.getD 0)

private def insert (i : Nat) (digits free : List Nat) :=
  free.take i ++ (digits ++ free.drop i)

private def split (i n : Nat) (cs : List Nat) :=
  ((cs.drop i).take n,cs.take i ++ (cs.drop i).drop n)

def bases (profile : Nat → List Nat) (xs : List Nat) (s : Schedule) :=
  insert (slot xs s) (s.bases) (radix profile xs s)

def select (profile : Nat → List Nat) (xs : List Nat) (s : Schedule) (cs : List Nat) :=
  let (digits,free) := split (slot xs s) s.digits cs
  let chosen := s.select digits
  let ys := OrderCode.select (color profile (reference s)) (root profile xs s) free
  Exchange.move (route profile xs s (joined chosen)) ys

def rank (profile : Nat → List Nat) (xs : List Nat) (s : Schedule) (ys : List Nat) :
    Option (List Nat) := do
  let picks ← PinRows.locate s.source ys
  let digits ← s.rank picks
  let free ← OrderCode.rank (color profile (reference s)) (root profile xs s)
    (Exchange.undo (route profile xs s (joined picks)) ys)
  return insert (slot xs s) digits free

variable {profile : Nat → List Nat} {xs ys cs : List Nat} {s : Schedule} {ps : List Entry}

private theorem split_insert {i : Nat} {digits free : List Nat} (bound : i ≤ free.length) :
    split i digits.length (insert i digits free) = (digits,free) := by
  have len : (free.take i).length = i := by simp [List.length_take,bound]
  conv => lhs; arg 1; rw [← len]
  unfold insert split
  rw [List.take_left,List.drop_left,List.take_left,List.drop_left,List.take_append_drop]

private theorem splice {i : Nat} {ds bs : List Nat} (bound : i ≤ bs.length) :
    Within (insert i ds bs) cs ↔
      ∃ digits free, Within ds digits ∧ Within bs free ∧ cs = insert i digits free := by
  constructor
  · intro ok
    obtain ⟨front,last,rfl,prior,next⟩ := Within.append_iff.mp ok
    obtain ⟨digits,back,rfl,paid,rest⟩ := Within.append_iff.mp next
    have len : front.length = i := by rw [prior.length_eq]; simp [List.length_take,bound]
    refine ⟨digits,front ++ back,paid,by simpa using prior.append rest,?_⟩
    rw [insert,← len,List.take_left,List.drop_left]
  · rintro ⟨digits,free,paid,valid,rfl⟩
    have parts : Within (bs.take i ++ bs.drop i) free := by simpa using valid
    obtain ⟨front,back,rfl,prior,rest⟩ := Within.append_iff.mp parts
    have len : front.length = i := by rw [prior.length_eq]; simp [List.length_take,bound]
    unfold insert
    rw [← len,List.take_left,List.drop_left,len]
    exact prior.append (paid.append rest)

private theorem installed (ok : Valid profile xs s)
    (choice : Uniform.Allowed separate s.source ps) :
    let ys := seed profile xs s (joined ps)
    xs.Perm ys ∧ xs.map profile = ys.map profile ∧ Placed (joined ps) ys := by
  have hd := PinRows.joined_ok ok (Schedule.initial ok.2.1)
  obtain ⟨base,hit⟩ := Option.isSome_iff_exists.mp hd.2.1
  have facts := OrderCode.pin_sound ok.1 hd.1 hit
  change pin profile xs (reference s) = some base at hit
  simp only [seed,hit,Option.getD_some]
  split
  · next eq => rw [eq]; exact facts
  obtain ⟨perm,same,_⟩ := facts
  have spec := PinRows.joined_ok ok choice
  obtain ⟨zs,move,labels,done⟩ := (OrderCode.pin_iff ok.1 spec.1).mp spec.2.1
  have nd := perm.nodup ok.1
  have possible := (OrderCode.pin_iff nd spec.1).mpr
    ⟨zs,perm.symm.trans move,same.symm.trans labels,done⟩
  obtain ⟨ys,found⟩ := Option.isSome_iff_exists.mp possible
  obtain ⟨rest,after,placed⟩ := OrderCode.pin_sound nd spec.1 found
  rw [found,Option.getD_some]
  exact ⟨perm.trans rest,same.trans after,placed⟩

theorem initial (ok : Valid profile xs s) :
    Allowed profile xs s (root profile xs s) := by
  have choice := Schedule.initial ok.2.1
  obtain ⟨perm,same,done⟩ := installed ok choice
  exact ⟨perm,same,(PinRows.placed_iff ok).mpr ⟨_,choice,done⟩⟩

private theorem carried (ok : Valid profile xs s)
    (choice : Uniform.Allowed separate s.source ps) :
    Exchange.move (route profile xs s (joined ps)) (root profile xs s) =
      seed profile xs s (joined ps) := by
  unfold route
  split
  · next same => rw [same]; rfl
  have order := (initial ok).1.symm.trans (installed ok choice).1
  obtain ⟨ns,hit⟩ := Option.isSome_iff_exists.mp (Exchange.align_iff.mpr order)
  rw [hit,Option.getD_some]
  exact Exchange.aligned hit

private theorem piece (ok : Valid profile xs s) (choice : Uniform.Allowed separate s.source ps) :
    (root profile xs s).Nodup ∧
      ((OrderCode.rank (color profile (reference s)) (root profile xs s)
          (Exchange.undo (route profile xs s (joined ps)) ys)).isSome ↔
        xs.Perm ys ∧ xs.map profile = ys.map profile ∧ Placed (joined ps) ys) := by
  obtain ⟨base,_,_⟩ := initial ok
  obtain ⟨perm,same,start⟩ := installed ok choice
  have nd := base.nodup ok.1
  refine ⟨nd,?_⟩
  rw [OrderCode.rankable nd]
  let ns := route profile xs s (joined ps)
  have undo := Exchange.perm ns (Exchange.undo ns ys)
  rw [Exchange.move_undo] at undo
  have mark : color profile (joined ps) = color profile (reference s) := by
    change color profile (joined ps) = color profile (joined (first s))
    simp only [color,(PinRows.joined_ok ok choice).2.2,
      (PinRows.joined_ok ok (show Uniform.Allowed separate s.source (first s)
        from Schedule.initial ok.2.1)).2.2]
  have eq : Exchange.move ns (root profile xs s) =
      seed profile xs s (joined ps) := carried ok choice
  constructor
  · rintro ⟨move,colors⟩
    have shifted := congrArg (Exchange.move ns) colors
    rw [Exchange.move_map,Exchange.move_map,Exchange.move_undo,eq,← mark] at shifted
    have after := base.trans (move.trans undo)
    obtain ⟨labels,done⟩ := (OrderCode.color_iff (perm.nodup ok.1)
      (perm.symm.trans after) start).mp shifted
    exact ⟨after,same.trans labels,done⟩
  · rintro ⟨move,labels,done⟩
    refine ⟨base.symm.trans (move.trans undo.symm),?_⟩
    have colors := (OrderCode.color_iff (perm.nodup ok.1) (perm.symm.trans move) start).mpr
      ⟨same.symm.trans labels,done⟩
    have forward : Exchange.move ns ((root profile xs s).map (color profile (reference s))) =
        Exchange.move ns ((Exchange.undo ns ys).map (color profile (reference s))) := by
      rw [Exchange.move_map,Exchange.move_map,Exchange.move_undo,eq,← mark]
      exact colors
    simpa only [Exchange.undo_move] using congrArg (Exchange.undo ns) forward

private theorem room (ok : Valid profile xs s) :
    slot xs s ≤ (radix profile xs s).length := by
  rw [radix,OrderCode.length,← (initial ok).1.length_eq]
  exact Nat.min_le_left ..

private theorem picks (ok : Valid profile xs s) {digits free}
    (valid : Within (s.bases) digits)
    (paid : Within (radix profile xs s) free) :
    select profile xs s (insert (slot xs s) digits free) =
      Exchange.move (route profile xs s (joined (s.select digits)))
        (OrderCode.select (color profile (reference s)) (root profile xs s) free) := by
  have fit := room ok
  rw [← paid.length_eq] at fit
  have back := split_insert (digits:=digits) fit
  rw [valid.length_eq,Schedule.length ok.2.1] at back
  rw [select,back]

theorem run (ok : Valid profile xs s) (valid : Within (bases profile xs s) cs) :
    Allowed profile xs s (select profile xs s cs) ∧
      rank profile xs s (select profile xs s cs) = some cs := by
  obtain ⟨digits,free,take,more,rfl⟩ := (splice (room ok)).mp valid
  obtain ⟨picked,paid⟩ := Schedule.run ok.2.1 take
  let selected := OrderCode.select (color profile (reference s)) (root profile xs s) free
  let chosen := Exchange.move (route profile xs s (joined (s.select digits))) selected
  have part := piece (ys:=chosen) ok picked
  have back := (OrderCode.run part.1 more).2
  have read := part.2
  unfold chosen at read
  rw [Exchange.undo_move] at read
  obtain ⟨perm,same,done⟩ := read.mp (Option.isSome_iff_exists.mpr ⟨free,back⟩)
  have pins := PinRows.restored ok picked (perm.nodup ok.1) done
  rw [picks ok take more]
  refine ⟨⟨perm,same,(PinRows.placed_iff ok).mpr ⟨_,picked,done⟩⟩,?_⟩
  rw [rank,pins]
  simp only [bind,Option.bind_some,paid,Exchange.undo_move,back]; rfl

theorem complete (ok : Valid profile xs s) (admitted : Allowed profile xs s ys) :
    ∃ cs, Within (bases profile xs s) cs ∧ select profile xs s cs = ys := by
  obtain ⟨perm,labels,done⟩ := admitted
  obtain ⟨picked,legal,placed⟩ := (PinRows.placed_iff ok).mp done
  have part := piece (ys:=ys) ok legal
  obtain ⟨cs,hit⟩ := Option.isSome_iff_exists.mp (part.2.mpr ⟨perm,labels,placed⟩)
  obtain ⟨paid,restore⟩ := (OrderCode.rank_iff part.1).mp hit
  obtain ⟨digits,valid,chosen⟩ := Schedule.complete ok.2.1 legal
  refine ⟨insert (slot xs s) digits cs,?_,?_⟩
  · exact (splice (room ok)).mpr ⟨digits,cs,valid,paid,rfl⟩
  rw [picks ok valid paid,chosen,restore,Exchange.move_undo]

theorem rankable (ok : Valid profile xs s) :
    (rank profile xs s ys).isSome ↔ Allowed profile xs s ys := by
  constructor
  · intro hit
    obtain ⟨cs,read⟩ := Option.isSome_iff_exists.mp hit
    simp only [rank,bind,Option.bind_eq_some_iff] at read
    obtain ⟨p,_,ds,found,rest,back,_⟩ := read
    have mem := (Schedule.rankable ok.2.1).mp (Option.isSome_iff_exists.mpr ⟨_,found⟩)
    obtain ⟨perm,same,done⟩ := (piece (ys:=ys) ok mem).2.mp
      (Option.isSome_iff_exists.mpr ⟨rest,back⟩)
    exact ⟨perm,same,(PinRows.placed_iff ok).mpr ⟨p,mem,done⟩⟩
  · intro allowed
    obtain ⟨cs,picks,rfl⟩ := complete ok allowed
    exact Option.isSome_iff_exists.mpr ⟨cs,(run ok picks).2⟩

theorem rank_iff (ok : Valid profile xs s) :
    rank profile xs s ys = some cs ↔ Within (bases profile xs s) cs ∧
      select profile xs s cs = ys := by
  constructor
  · intro hit
    have has := (rankable ok).mp (Option.isSome_iff_exists.mpr ⟨cs,hit⟩)
    obtain ⟨digits,valid,rfl⟩ := complete ok has
    cases (run ok valid).2.symm.trans hit
    exact ⟨valid,rfl⟩
  · rintro ⟨valid,rfl⟩
    exact (run ok valid).2

#print axioms initial
#print axioms run
#print axioms complete
#print axioms rankable
#print axioms rank_iff

-- The first free position precedes the orientation decision. The same
-- two names can change places while all other names remain available.
#guard Id.run do
  let labels := fun _ : Nat => ([] : List Nat)
  let xs := [9,8,10,7,6]
  let a := [(1,8),(3,7)]
  let b := [(3,8),(1,7)]
  let ps := Schedule.fixed [[a,b].map PinRows.entry]
  let unplaced := [9,10,8,6,7]
  let read := fun ys => (rank labels xs ps ys).any fun cs => select labels xs ps cs == ys
  return decide (Valid labels xs ps) && !decide (Valid labels xs (.fixed [[a,a].map PinRows.entry])) &&
    !decide (Valid labels xs (.fixed [[a,b.reverse].map PinRows.entry])) &&
    (bases labels xs ps).filter (1 < ·) == [3,2,2] &&
    rank labels unplaced ps [10,7,6,8,9] == rank labels xs ps [10,7,6,8,9] &&
    read [6,8,9,7,10] && read [10,7,6,8,9] && !read [8,9,10,7,6]

-- Move one observed name into the previous name's position and
-- another into a formerly free position. All six free orders survive.
#guard Id.run do
  let labels := fun _ : Nat => ([] : List Nat)
  let xs := [0,7,4,5,8]
  let ps := Schedule.fixed [[[(0,0),(2,4)],[(2,0),(3,4)]].map PinRows.entry]
  let read := fun ys => (rank labels xs ps ys).any fun cs => select labels xs ps cs == ys
  return decide (Valid labels xs ps) && ChoiceTape.count (bases labels xs ps) == 12 &&
    read [0,5,4,8,7] && read [7,8,0,4,5] && !read [0,4,7,5,8]

-- The first start leaves one continuation and the other leaves two.
-- The leading free digit stays before the placement, and the three
-- unused names still have all six relative orders.
#guard Id.run do
  let labels := fun _ : Nat => ([] : List Nat)
  let xs := List.range 5
  let row := fun x (slots : List Nat) => slots.map fun i => PinRows.entry [(i,x)]
  let rows := [row 1 [1,3],row 2 [1,2]]
  let s := Schedule.counted rows (Fanout.prepare separate rows)
  let sizes := bases labels xs s
  return !decide (Valid labels xs (.fixed rows)) && decide (Valid labels xs s) &&
    sizes.take 2 == [3,3] && ChoiceTape.count sizes == 18 &&
    (List.range 18).all fun i =>
      let cs := ChoiceTape.unpack sizes i
      rank labels xs s (select labels xs s cs) == some cs

end No.Pattern.Layouts

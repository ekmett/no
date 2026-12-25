import PlanPins
import PlanExchange

/- Each row ranks one compatible placement of its lexical names.
   Insert these digits at the first reference slot and keep the
   remaining free positions on the same relative order tape. -/
namespace No.Pattern.Layouts
open OrderCode (Pins Placed Bijective pin color)
open PinRows (Rows Entry separate joined)
open ChoiceTape (Within)

abbrev Valid := PinRows.Valid

abbrev Allowed (profile : Nat → List Nat) (xs : List Nat) (rows : Rows) (ys : List Nat) :=
  xs.Perm ys ∧ xs.map profile = ys.map profile ∧
    ∀ row ∈ rows, ∃ p ∈ row, Placed p.pins ys

private def first (rows : Rows) :=
  Uniform.select separate rows (List.replicate rows.length 0)

private def reference (rows : Rows) := joined (first rows)

private def seed (profile : Nat → List Nat) (xs : List Nat) (rows : Rows) (p : Pins) :=
  let root := (pin profile xs (reference rows)).getD xs
  if p = reference rows then root else (pin profile root p).getD root

def root (profile : Nat → List Nat) (xs : List Nat) (rows : Rows) :=
  seed profile xs rows (reference rows)

private def radix (profile : Nat → List Nat) (xs : List Nat) (rows : Rows) :=
  OrderCode.bases (color profile (reference rows)) (root profile xs rows)

-- Exchange slots exactly as the reference assignment does. This moves
-- all free digits together and never fixes a free name to its seed.
private def route (profile : Nat → List Nat) (xs : List Nat) (rows : Rows) (p : Pins) :=
  if p = reference rows then []
  else (Exchange.align (root profile xs rows) (seed profile xs rows p)).getD []

private def slot (xs : List Nat) (rows : Rows) :=
  min xs.length (((reference rows).map Prod.fst).min?.getD 0)

private def insert (i : Nat) (digits free : List Nat) :=
  free.take i ++ (digits ++ free.drop i)

private def split (i n : Nat) (cs : List Nat) :=
  ((cs.drop i).take n,cs.take i ++ (cs.drop i).drop n)

def bases (profile : Nat → List Nat) (xs : List Nat) (rows : Rows) :=
  insert (slot xs rows) (Uniform.bases separate rows) (radix profile xs rows)

def select (profile : Nat → List Nat) (xs : List Nat) (rows : Rows) (cs : List Nat) :=
  let (digits,free) := split (slot xs rows) rows.length cs
  let chosen := Uniform.select separate rows digits
  let ys := OrderCode.select (color profile (reference rows)) (root profile xs rows) free
  Exchange.move (route profile xs rows (joined chosen)) ys

def rank (profile : Nat → List Nat) (xs : List Nat) (rows : Rows) (ys : List Nat) :
    Option (List Nat) := do
  let picks ← PinRows.locate rows ys
  let digits ← Uniform.rank separate rows picks
  let free ← OrderCode.rank (color profile (reference rows)) (root profile xs rows)
    (Exchange.undo (route profile xs rows (joined picks)) ys)
  return insert (slot xs rows) digits free

variable {profile : Nat → List Nat} {xs ys cs : List Nat} {rows : Rows} {ps : List Entry}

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

private theorem installed (ok : Valid profile xs rows)
    (choice : Uniform.Allowed separate rows ps) :
    let ys := seed profile xs rows (joined ps)
    xs.Perm ys ∧ xs.map profile = ys.map profile ∧ Placed (joined ps) ys := by
  have hd := PinRows.joined_ok ok (Uniform.initial ok.2.1)
  obtain ⟨base,hit⟩ := Option.isSome_iff_exists.mp hd.2.1
  have facts := OrderCode.pin_sound ok.1 hd.1 hit
  change pin profile xs (reference rows) = some base at hit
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

theorem initial (ok : Valid profile xs rows) :
    Allowed profile xs rows (root profile xs rows) := by
  have choice := Uniform.initial ok.2.1
  obtain ⟨perm,same,done⟩ := installed ok choice
  exact ⟨perm,same,(PinRows.placed_iff ok).mpr ⟨_,choice,done⟩⟩

private theorem carried (ok : Valid profile xs rows)
    (choice : Uniform.Allowed separate rows ps) :
    Exchange.move (route profile xs rows (joined ps)) (root profile xs rows) =
      seed profile xs rows (joined ps) := by
  unfold route
  split
  · next same => rw [same]; rfl
  have order := (initial ok).1.symm.trans (installed ok choice).1
  obtain ⟨ns,hit⟩ := Option.isSome_iff_exists.mp (Exchange.align_iff.mpr order)
  rw [hit,Option.getD_some]
  exact Exchange.aligned hit

private theorem piece (ok : Valid profile xs rows) (choice : Uniform.Allowed separate rows ps) :
    (root profile xs rows).Nodup ∧
      ((OrderCode.rank (color profile (reference rows)) (root profile xs rows)
          (Exchange.undo (route profile xs rows (joined ps)) ys)).isSome ↔
        xs.Perm ys ∧ xs.map profile = ys.map profile ∧ Placed (joined ps) ys) := by
  obtain ⟨base,_,_⟩ := initial ok
  obtain ⟨perm,same,start⟩ := installed ok choice
  have nd := base.nodup ok.1
  refine ⟨nd,?_⟩
  rw [OrderCode.rankable nd]
  let ns := route profile xs rows (joined ps)
  have undo := Exchange.perm ns (Exchange.undo ns ys)
  rw [Exchange.move_undo] at undo
  have mark : color profile (joined ps) = color profile (reference rows) := by
    change color profile (joined ps) = color profile (joined (first rows))
    simp only [color,(PinRows.joined_ok ok choice).2.2,
      (PinRows.joined_ok ok (show Uniform.Allowed separate rows (first rows)
        from Uniform.initial ok.2.1)).2.2]
  have eq : Exchange.move ns (root profile xs rows) =
      seed profile xs rows (joined ps) := carried ok choice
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
    have forward : Exchange.move ns ((root profile xs rows).map (color profile (reference rows))) =
        Exchange.move ns ((Exchange.undo ns ys).map (color profile (reference rows))) := by
      rw [Exchange.move_map,Exchange.move_map,Exchange.move_undo,eq,← mark]
      exact colors
    simpa only [Exchange.undo_move] using congrArg (Exchange.undo ns) forward

private theorem room (ok : Valid profile xs rows) :
    slot xs rows ≤ (radix profile xs rows).length := by
  rw [radix,OrderCode.length,← (initial ok).1.length_eq]
  exact Nat.min_le_left ..

private theorem picks (ok : Valid profile xs rows) {digits free}
    (valid : Within (Uniform.bases separate rows) digits)
    (paid : Within (radix profile xs rows) free) :
    select profile xs rows (insert (slot xs rows) digits free) =
      Exchange.move (route profile xs rows (joined (Uniform.select separate rows digits)))
        (OrderCode.select (color profile (reference rows)) (root profile xs rows) free) := by
  have fit := room ok
  rw [← paid.length_eq] at fit
  have back := split_insert (digits:=digits) fit
  rw [valid.length_eq,Uniform.length ok.2.1] at back
  rw [select,back]

theorem run (ok : Valid profile xs rows) (valid : Within (bases profile xs rows) cs) :
    Allowed profile xs rows (select profile xs rows cs) ∧
      rank profile xs rows (select profile xs rows cs) = some cs := by
  obtain ⟨digits,free,take,more,rfl⟩ := (splice (room ok)).mp valid
  obtain ⟨picked,paid⟩ := Uniform.run ok.2.1 take
  let selected := OrderCode.select (color profile (reference rows)) (root profile xs rows) free
  let chosen := Exchange.move (route profile xs rows (joined (Uniform.select separate rows digits))) selected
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

theorem complete (ok : Valid profile xs rows) (admitted : Allowed profile xs rows ys) :
    ∃ cs, Within (bases profile xs rows) cs ∧ select profile xs rows cs = ys := by
  obtain ⟨perm,labels,done⟩ := admitted
  obtain ⟨picked,legal,placed⟩ := (PinRows.placed_iff ok).mp done
  have part := piece (ys:=ys) ok legal
  obtain ⟨cs,hit⟩ := Option.isSome_iff_exists.mp (part.2.mpr ⟨perm,labels,placed⟩)
  obtain ⟨paid,restore⟩ := (OrderCode.rank_iff part.1).mp hit
  obtain ⟨digits,valid,chosen⟩ := Uniform.complete ok.2.1 legal
  refine ⟨insert (slot xs rows) digits cs,?_,?_⟩
  · exact (splice (room ok)).mpr ⟨digits,cs,valid,paid,rfl⟩
  rw [picks ok valid paid,chosen,restore,Exchange.move_undo]

theorem rankable (ok : Valid profile xs rows) :
    (rank profile xs rows ys).isSome ↔ Allowed profile xs rows ys := by
  constructor
  · intro hit
    obtain ⟨cs,read⟩ := Option.isSome_iff_exists.mp hit
    simp only [rank,bind,Option.bind_eq_some_iff] at read
    obtain ⟨p,_,ds,found,rest,back,_⟩ := read
    have mem := (Uniform.rankable ok.2.1).mp (Option.isSome_iff_exists.mpr ⟨_,found⟩)
    obtain ⟨perm,same,done⟩ := (piece (ys:=ys) ok mem).2.mp
      (Option.isSome_iff_exists.mpr ⟨rest,back⟩)
    exact ⟨perm,same,(PinRows.placed_iff ok).mpr ⟨p,mem,done⟩⟩
  · intro allowed
    obtain ⟨cs,picks,rfl⟩ := complete ok allowed
    exact Option.isSome_iff_exists.mpr ⟨cs,(run ok picks).2⟩

theorem rank_iff (ok : Valid profile xs rows) :
    rank profile xs rows ys = some cs ↔ Within (bases profile xs rows) cs ∧
      select profile xs rows cs = ys := by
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
  let ps := [[a,b].map PinRows.entry]
  let unplaced := [9,10,8,6,7]
  let read := fun ys => (rank labels xs ps ys).any fun cs => select labels xs ps cs == ys
  return decide (Valid labels xs ps) && !decide (Valid labels xs [[a,a].map PinRows.entry]) &&
    !decide (Valid labels xs [[a,b.reverse].map PinRows.entry]) &&
    (bases labels xs ps).filter (1 < ·) == [3,2,2] &&
    rank labels unplaced ps [10,7,6,8,9] == rank labels xs ps [10,7,6,8,9] &&
    read [6,8,9,7,10] && read [10,7,6,8,9] && !read [8,9,10,7,6]

-- Move one observed name into the previous name's position and
-- another into a formerly free position. All six free orders survive.
#guard Id.run do
  let labels := fun _ : Nat => ([] : List Nat)
  let xs := [0,7,4,5,8]
  let ps := [[[(0,0),(2,4)],[(2,0),(3,4)]].map PinRows.entry]
  let read := fun ys => (rank labels xs ps ys).any fun cs => select labels xs ps cs == ys
  return decide (Valid labels xs ps) && ChoiceTape.count (bases labels xs ps) == 12 &&
    read [0,5,4,8,7] && read [7,8,0,4,5] && !read [0,4,7,5,8]
end No.Pattern.Layouts

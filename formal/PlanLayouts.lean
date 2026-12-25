import PlanOrder

/- One choice resolves the imposed positions. Every layout keeps the
   remaining names of each marker class available to the same tape. -/
namespace No.Pattern.Layouts
open OrderCode (Pins Placed Bijective pin color)
open ChoiceTape (Within)

abbrev Valid (profile : Nat → List Nat) (xs : List Nat) (ps : List Pins) :=
  xs.Nodup ∧ ps ≠ [] ∧ ps.Nodup ∧
    ∀ p ∈ ps, Bijective p ∧ (pin profile xs p).isSome ∧
      p.map Prod.snd = (ps.headD []).map Prod.snd ∧
      (p.map Prod.fst).Perm ((ps.headD []).map Prod.fst)

abbrev Allowed (profile : Nat → List Nat) (xs : List Nat) (ps : List Pins) (ys : List Nat) :=
  xs.Perm ys ∧ xs.map profile = ys.map profile ∧ ∃ p ∈ ps, Placed p ys

-- Place the first layout once. Every later orientation moves only
-- these forced names, so its free slots start in the same order.
private def seed (profile : Nat → List Nat) (xs : List Nat) (ps : List Pins) (p : Pins) :=
  let first := ps.headD []
  let root := (pin profile xs first).getD xs
  if p = first then root else (pin profile root p).getD root

private def radix (profile : Nat → List Nat) (xs : List Nat) (ps : List Pins) (p : Pins) :=
  OrderCode.bases (color profile p) (seed profile xs ps p)

private def locate (names : List Nat) (ys : List Nat) : Option Pins :=
  names.mapM fun x => do return (← ys.idxOf? x,x)

-- Keep earlier free digits first. The original two-way exchange
-- contributed its digit at the first of the two imposed positions.
private def slot (xs : List Nat) (ps : List Pins) :=
  min xs.length (((ps.headD []).map Prod.fst).min?.getD 0)

def bases (profile : Nat → List Nat) (xs : List Nat) (ps : List Pins) :=
  (radix profile xs ps (ps.headD [])).insertIdx (slot xs ps) ps.length

def select (profile : Nat → List Nat) (xs : List Nat) (ps : List Pins) (cs : List Nat) :=
  let i := slot xs ps
  let p := ps[cs[i]?.getD 0]?.getD []
  OrderCode.select (color profile p) (seed profile xs ps p) (cs.eraseIdx i)

def rank (profile : Nat → List Nat) (xs : List Nat) (ps : List Pins) (ys : List Nat) :
    Option (List Nat) := do
  let p ← locate ((ps.headD []).map Prod.snd) ys
  let j ← ps.findIdx? fun q => decide (q = p)
  let rest ← OrderCode.rank (color profile p) (seed profile xs ps p) ys
  return rest.insertIdx (slot xs ps) j

variable {profile : Nat → List Nat} {xs ys cs : List Nat} {ps : List Pins} {p : Pins}

private theorem restored (nd : ys.Nodup) (ok : Placed p ys) :
    locate (p.map Prod.snd) ys = some p := by
  induction p with
  | nil => rfl
  | cons q ps ih =>
    obtain ⟨one,more⟩ := List.forall_mem_cons.mp ok
    unfold locate at *
    rw [List.map_cons,List.mapM_cons,ChoiceTape.rank nd one,ih more]
    rfl

private theorem first (ok : Valid profile xs ps) : ps.headD [] ∈ ps := by
  cases ps with
  | nil => exact False.elim (ok.2.1 rfl)
  | cons => exact List.mem_cons_self

private theorem installed (ok : Valid profile xs ps) (mem : p ∈ ps) :
    let ys := seed profile xs ps p
    xs.Perm ys ∧ xs.map profile = ys.map profile ∧ Placed p ys := by
  have hd := ok.2.2.2 _ (first ok)
  obtain ⟨root,hit⟩ := Option.isSome_iff_exists.mp hd.2.1
  have base := OrderCode.pin_sound ok.1 hd.1 hit
  simp only [seed,hit,Option.getD_some]
  split
  · next eq => rw [eq]; exact base
  obtain ⟨perm,same,_⟩ := base
  have spec := ok.2.2.2 p mem
  obtain ⟨zs,move,labels,done⟩ := (OrderCode.pin_iff ok.1 spec.1).mp spec.2.1
  have nd := perm.nodup ok.1
  have possible := (OrderCode.pin_iff nd spec.1).mpr
    ⟨zs,perm.symm.trans move,same.symm.trans labels,done⟩
  obtain ⟨ys,found⟩ := Option.isSome_iff_exists.mp possible
  obtain ⟨rest,after,placed⟩ := OrderCode.pin_sound nd spec.1 found
  rw [found,Option.getD_some]
  exact ⟨perm.trans rest,same.trans after,placed⟩

-- The forced names can differ at each slot between layouts. Marking
-- those slots gives exactly the same remaining tape in every case.
private theorem common (ok : Valid profile xs ps) (mem : p ∈ ps) :
    radix profile xs ps p = radix profile xs ps (ps.headD []) := by
  have hd := first ok
  obtain ⟨move,labels,placed⟩ := installed ok mem
  obtain ⟨base,same,start⟩ := installed ok hd
  rw [radix,radix,OrderCode.bases,OrderCode.bases,
    OrderCode.color_congr (move.nodup ok.1) (move.symm.trans base) placed start
      (ok.2.2.2 p mem).2.2.2 (labels.symm.trans same)]

private theorem piece (ok : Valid profile xs ps) (mem : p ∈ ps) :
    (seed profile xs ps p).Nodup ∧
      ((OrderCode.rank (color profile p) (seed profile xs ps p) ys).isSome ↔
        xs.Perm ys ∧ xs.map profile = ys.map profile ∧ Placed p ys) := by
  obtain ⟨perm,same,start⟩ := installed ok mem
  have nd := perm.nodup ok.1
  refine ⟨nd,?_⟩
  rw [OrderCode.rankable nd]
  constructor
  · rintro ⟨move,colors⟩
    obtain ⟨labels,done⟩ := (OrderCode.color_iff nd move start).mp colors
    exact ⟨perm.trans move,same.trans labels,done⟩
  · rintro ⟨move,labels,done⟩
    have next := perm.symm.trans move
    exact ⟨next,(OrderCode.color_iff nd next start).mpr ⟨same.symm.trans labels,done⟩⟩

private theorem splice {i n : Nat} {bs : List Nat} (bound : i ≤ bs.length) :
    Within (bs.insertIdx i n) cs ↔
      ∃ j ds, j < n ∧ Within bs ds ∧ cs = ds.insertIdx i j := by
  induction i generalizing bs cs with
  | zero =>
    rw [List.insertIdx_zero]
    constructor
    · intro h
      cases h with
      | cons top rest => exact ⟨_,_,top,rest,rfl⟩
    · rintro ⟨_,_,top,rest,rfl⟩
      exact .cons top rest
  | succ i ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      have fits := Nat.le_of_succ_le_succ bound
      rw [List.insertIdx_succ_cons]
      constructor
      · intro h
        cases h with
        | @cons x _ _ _ top more =>
          obtain ⟨j,tail,inside,later,rfl⟩ := (ih fits).mp more
          exact ⟨j,x::tail,inside,.cons top later,rfl⟩
      · rintro ⟨j,ds,inside,ok,rfl⟩
        cases ok with
        | cons top more => exact .cons top ((ih fits).mpr ⟨j,_,inside,more,rfl⟩)

private theorem room (ok : Valid profile xs ps) (mem : p ∈ ps) :
    slot xs ps ≤ (radix profile xs ps p).length := by
  have perm := (installed ok mem).1
  rw [radix,OrderCode.length,← perm.length_eq]
  exact Nat.min_le_left ..

private theorem picks (ok : Valid profile xs ps) {j : Nat} (found : ps[j]? = some p)
    (valid : Within (radix profile xs ps p) cs) :
    select profile xs ps (cs.insertIdx (slot xs ps) j) =
      OrderCode.select (color profile p) (seed profile xs ps p) cs := by
  have bound := room ok (List.mem_of_getElem? found)
  rw [← valid.length_eq] at bound
  simp [select,List.getElem?_insertIdx_self,bound,found,List.eraseIdx_insertIdx_self]

theorem run (ok : Valid profile xs ps) (valid : Within (bases profile xs ps) cs) :
    Allowed profile xs ps (select profile xs ps cs) ∧
      rank profile xs ps (select profile xs ps cs) = some cs := by
  rw [bases] at valid
  obtain ⟨j,cs,bound,more,rfl⟩ := (splice (room ok (first ok))).mp valid
  have found := List.getElem?_eq_getElem bound
  have mem := List.mem_of_getElem? found
  rw [← common ok mem] at more
  let chosen := OrderCode.select (color profile ps[j]) (seed profile xs ps ps[j]) cs
  have part := piece (ys:=chosen) ok mem
  have back := (OrderCode.run part.1 more).2
  obtain ⟨perm,same,done⟩ := part.2.mp (Option.isSome_iff_exists.mpr ⟨cs,back⟩)
  have names := (ok.2.2.2 _ mem).2.2.1
  have pins := restored (perm.nodup ok.1) done
  rw [names] at pins
  rw [picks ok found more]
  refine ⟨⟨perm,same,_,mem,done⟩,?_⟩
  have index : ps.findIdx? (fun q => decide (q = ps[j])) = some j :=
    ChoiceTape.rank ok.2.2.1 found
  rw [rank,pins]
  simp [index,back]

theorem complete (ok : Valid profile xs ps) (admitted : Allowed profile xs ps ys) :
    ∃ cs, Within (bases profile xs ps) cs ∧ select profile xs ps cs = ys := by
  obtain ⟨perm,labels,p,mem,done⟩ := admitted
  obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp mem
  have part := piece (ys:=ys) ok mem
  obtain ⟨cs,hit⟩ := Option.isSome_iff_exists.mp (part.2.mpr ⟨perm,labels,done⟩)
  obtain ⟨paid,restore⟩ := (OrderCode.rank_iff part.1).mp hit
  refine ⟨cs.insertIdx (slot xs ps) j,?_,(picks ok found paid).trans restore⟩
  rw [bases,← common ok mem]
  exact (splice (room ok mem)).mpr ⟨j,cs,(List.getElem?_eq_some_iff.mp found).choose,paid,rfl⟩

theorem rankable (ok : Valid profile xs ps) :
    (rank profile xs ps ys).isSome ↔ Allowed profile xs ps ys := by
  constructor
  · intro hit
    obtain ⟨cs,read⟩ := Option.isSome_iff_exists.mp hit
    simp [rank,Option.bind_eq_some_iff] at read
    obtain ⟨p,_,j,found,rest,back,_⟩ := read
    have mem : p ∈ ps := by
      simpa [List.findIdx?_isSome,List.any_eq_true] using Option.isSome_iff_exists.mpr ⟨j,found⟩
    obtain ⟨perm,same,done⟩ := (piece (ys:=ys) ok mem).2.mp
      (Option.isSome_iff_exists.mpr ⟨rest,back⟩)
    exact ⟨perm,same,p,mem,done⟩
  · intro allowed
    obtain ⟨cs,picks,rfl⟩ := complete ok allowed
    exact Option.isSome_iff_exists.mpr ⟨cs,(run ok picks).2⟩

theorem rank_iff (ok : Valid profile xs ps) :
    rank profile xs ps ys = some cs ↔ Within (bases profile xs ps) cs ∧
      select profile xs ps cs = ys := by
  constructor
  · intro hit
    have has := (rankable ok).mp (Option.isSome_iff_exists.mpr ⟨cs,hit⟩)
    obtain ⟨digits,valid,rfl⟩ := complete ok has
    cases (run ok valid).2.symm.trans hit
    exact ⟨valid,rfl⟩
  · rintro ⟨valid,rfl⟩
    exact (run ok valid).2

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
  let ps := [a,b]
  let unplaced := [9,10,8,6,7]
  let read := fun ys => (rank labels xs ps ys).any fun cs => select labels xs ps cs == ys
  return decide (Valid labels xs ps) && !decide (Valid labels xs [a,a]) &&
    !decide (Valid labels xs [a,b.reverse]) &&
    (bases labels xs ps).filter (1 < ·) == [3,2,2] &&
    rank labels unplaced ps [10,7,6,8,9] == rank labels xs ps [10,7,6,8,9] &&
    read [6,8,9,7,10] && read [10,7,6,8,9] && !read [8,9,10,7,6]
end No.Pattern.Layouts

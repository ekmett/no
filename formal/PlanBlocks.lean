import PlanOrder
import PlanExchange

/- Each nonempty lexical path has a distinct head. Exchange only
   heads whose entire paths have the same profile, then restore every
   member at its original (possibly noncontiguous) declaration slot. -/
namespace No.Pattern.Blocks
open ChoiceTape (Within)

abbrev Paths := List (List Nat)

def get (xs : List Nat) (i : Nat) := xs[i]?.getD 0

def lift (ss : Paths) (xs : List Nat) := ss.map (List.map (get xs))

abbrev Valid (profile : Nat → List Nat) (xs : List Nat) (ss ls : Paths) :=
  xs.Nodup ∧ (List.range xs.length).Perm ss.flatten ∧ xs.Perm ls.flatten ∧
    [] ∉ ss ∧ [] ∉ ls ∧ (lift ss xs).map (List.map profile) = ls.map (List.map profile)

abbrev Allowed (profile : Nat → List Nat) (xs : List Nat) (ss ls : Paths) (ys : List Nat) :=
  xs.Perm ys ∧ xs.map profile = ys.map profile ∧ ls.Perm (lift ss ys)

private def head (row : List Nat) := row.headD 0
private def roots (ls : Paths) := ls.map head

private def path (ls : Paths) (k : Nat) :=
  (ls.find? (fun row => head row == k)).getD []

private def color (profile : Nat → List Nat) (ls : Paths) (k : Nat) :=
  (path ls k).map profile

private def route (xs : List Nat) (ss : Paths) :=
  (Exchange.align (List.range xs.length) ss.flatten).getD []

private def scatter (xs : List Nat) (ss ls : Paths) :=
  Exchange.undo (route xs ss) ls.flatten

def seed (_profile : Nat → List Nat) (xs : List Nat) (ss ls : Paths) := scatter xs ss ls

def bases (profile : Nat → List Nat) (_xs : List Nat) (_ss ls : Paths) :=
  OrderCode.bases (color profile ls) (roots ls)

def select (profile : Nat → List Nat) (xs : List Nat) (ss ls : Paths) (cs : List Nat) :=
  let selected := OrderCode.select (color profile ls) (roots ls) cs
  scatter xs ss (selected.map (path ls))

-- A correct permutation of heads alone would accept scrambled tails.
def rank (profile : Nat → List Nat) (xs : List Nat) (ss ls : Paths) (ys : List Nat) :
    Option (List Nat) := do
  guard (ys.length = xs.length)
  let grouped := lift ss ys
  let heads := roots grouped
  guard (heads.map (path ls) = grouped)
  OrderCode.rank (color profile ls) (roots ls) heads

variable {profile : Nat → List Nat} {xs ys cs : List Nat} {ss ls rows : Paths}

theorem lift_flatten (ss : Paths) (ys : List Nat) :
    (lift ss ys).flatten = ss.flatten.map (get ys) := List.map_flatten.symm

private theorem inventory (ys : List Nat) : (List.range ys.length).map (get ys) = ys := by
  apply List.ext_getElem (by simp)
  intro i _ hit
  simp [get,hit]

theorem lift_perm {ss : Paths} {ys : List Nat} (order : (List.range ys.length).Perm ss.flatten) :
    ys.Perm (lift ss ys).flatten := by
  simpa only [inventory,← lift_flatten] using order.map (get ys)

private theorem roots_sublist (live : [] ∉ ls) : (roots ls).Sublist ls.flatten := by
  induction ls with
  | nil => exact .slnil
  | cons row ls ih =>
    cases row with
    | nil => exact False.elim (live List.mem_cons_self)
    | cons x rest =>
      have more := ih (fun h => live (List.mem_cons_of_mem _ h))
      exact .cons₂ x (more.trans (List.sublist_append_right rest _))

private theorem distinct (ok : Valid profile xs ss ls) : (roots ls).Nodup :=
  (ok.2.2.1.nodup ok.1).sublist (roots_sublist ok.2.2.2.2.1)

private theorem found {row : List Nat} (nd : (roots ls).Nodup) (mem : row ∈ ls) :
    path ls (head row) = row := by
  induction ls with
  | nil => contradiction
  | cons r ls ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl|more
    · simp [path]
    · have diff : head r ≠ head row := fun eq => fresh (List.mem_map.mpr ⟨row,more,eq.symm⟩)
      simpa only [path,List.find?_cons,beq_eq_false_iff_ne.mpr diff,Bool.false_eq_true,↓reduceIte]
        using ih tail more

private theorem paths (nd : (roots ls).Nodup) (sub : rows ⊆ ls) :
    (roots rows).map (path ls) = rows := by
  rw [roots,List.map_map]
  exact (List.map_congr_left (g:=id) (fun r h => found nd (sub h))).trans (List.map_id _)

private theorem heads (nd : (roots ls).Nodup) {ks : List Nat} (sub : ks ⊆ roots ls) :
    roots (ks.map (path ls)) = ks := by
  rw [roots,List.map_map]
  refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
  intro k h
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp (sub h)
  simp [found nd mem]

private theorem shapes {a b : Paths} (flat : a.flatten = b.flatten)
    (same : a.map List.length = b.map List.length) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons row more ih =>
    cases b with
    | nil => contradiction
    | cons next tail =>
      have eq := List.cons.inj same
      obtain ⟨rfl,rest⟩ := List.append_inj flat eq.1
      exact congrArg (List.cons row) (ih rest eq.2)

private theorem gather (order : (List.range xs.length).Perm ss.flatten)
    (size : ys.length = xs.length) :
    Exchange.move (route xs ss) ys = (lift ss ys).flatten := by
  obtain ⟨digits,hit⟩ := Option.isSome_iff_exists.mp (Exchange.align_iff.mpr order)
  have full : (List.range xs.length).map (get ys) = ys := by rw [← size,inventory]
  rw [route,hit,Option.getD_some,lift_flatten,← Exchange.aligned hit,← Exchange.move_map,full]

private theorem restore (ok : Valid profile xs ss ls) (size : ys.length = xs.length) :
    scatter xs ss (lift ss ys) = ys := by
  rw [scatter,← gather ok.2.1 size,Exchange.undo_move]

-- Profile equality includes each block's length. Thus equality of
-- the flattened data recovers the exact partition, not just its sum.
private theorem install (ok : Valid profile xs ss ls) (move : ls.Perm rows)
    (same : ls.map (List.map profile) = rows.map (List.map profile)) :
    let ys := scatter xs ss rows
    Allowed profile xs ss ls ys ∧ lift ss ys = rows := by
  intro ys
  have after : ys.Perm rows.flatten := by
    simpa only [ys,scatter,Exchange.move_undo] using Exchange.perm (route xs ss) ys
  have permutation := (ok.2.2.1.trans move.flatten).trans after.symm
  have len := permutation.length_eq.symm
  have full := ok.2.2.2.2.2.trans same
  have grouped : lift ss ys = rows := by
    apply shapes
    · rw [← gather ok.2.1 len]
      exact Exchange.move_undo ..
    · simpa [lift,List.map_map,Function.comp_def] using congrArg (List.map List.length) full
  refine ⟨⟨permutation,?_,by rw [grouped]; exact move⟩,grouped⟩
  have agree := congrArg List.flatten full
  rw [← grouped,← List.map_flatten,← List.map_flatten,
    ← gather ok.2.1 (ys:=xs) rfl,← gather ok.2.1 len,
    ← Exchange.move_map,← Exchange.move_map] at agree
  simpa only [Exchange.undo_move] using congrArg (Exchange.undo (route xs ss)) agree

theorem initial (ok : Valid profile xs ss ls) :
    Allowed profile xs ss ls (seed profile xs ss ls) :=
  (install ok (.refl _) rfl).1

private theorem colors (profile : Nat → List Nat) (nd : (roots ls).Nodup) (sub : rows ⊆ ls) :
    (roots rows).map (color profile ls) = rows.map (List.map profile) := by
  change (roots rows).map (List.map profile ∘ path ls) = _
  rw [← List.map_map,paths nd sub]

theorem run (ok : Valid profile xs ss ls) (valid : Within (bases profile xs ss ls) cs) :
    Allowed profile xs ss ls (select profile xs ss ls cs) ∧
      rank profile xs ss ls (select profile xs ss ls cs) = some cs := by
  have nd := distinct ok
  unfold bases at valid
  obtain ⟨⟨move,shape⟩,back⟩ := OrderCode.run nd valid
  let ks := OrderCode.select (color profile ls) (roots ls) cs
  let chosen := ks.map (path ls)
  have retrace : roots chosen = ks := heads nd move.symm.subset
  have perm := move.map (path ls)
  rw [paths nd (List.Subset.refl _)] at perm
  have order : ls.Perm chosen := perm
  have same : ls.map (List.map profile) = chosen.map (List.map profile) := by
    rw [← colors profile nd (List.Subset.refl ls),← colors profile nd order.symm.subset,retrace]
    exact shape
  obtain ⟨safe,grouped⟩ := install ok order same
  refine ⟨safe,?_⟩
  change rank profile xs ss ls (scatter xs ss chosen) = some cs
  simp only [rank,grouped,retrace,safe.1.length_eq.symm,guard,↓reduceIte,
    if_pos (show ks.map (path ls) = chosen from rfl)]
  exact back

theorem observed (labels : xs.map profile = ys.map profile) (ss : Paths) :
    (lift ss xs).map (List.map profile) = (lift ss ys).map (List.map profile) := by
  have point (i : Nat) : profile (get xs i) = profile (get ys i) := by
    have eq := congrArg (fun vs => vs[i]?.getD (profile 0)) labels
    simp only [List.getElem?_map] at eq
    unfold get
    cases a : xs[i]? <;> cases b : ys[i]? <;> rw [a,b] at eq <;> exact eq
  simp [lift,List.map_map,Function.comp_def,point]

theorem complete (ok : Valid profile xs ss ls) (admitted : Allowed profile xs ss ls ys) :
    ∃ cs, Within (bases profile xs ss ls) cs ∧ select profile xs ss ls cs = ys := by
  obtain ⟨perm,same,move⟩ := admitted
  have nd := distinct ok
  have equal : (roots ls).map (color profile ls) =
      (roots (lift ss ys)).map (color profile ls) := by
    rw [colors profile nd (List.Subset.refl ls),colors profile nd move.symm.subset]
    exact ok.2.2.2.2.2.symm.trans (observed same ss)
  obtain ⟨cs,pick,order⟩ := OrderCode.complete (ys:=roots (lift ss ys)) nd ⟨move.map head,equal⟩
  refine ⟨cs,pick,?_⟩
  rw [select,order,paths nd move.symm.subset,restore ok perm.length_eq.symm]

theorem rank_iff (ok : Valid profile xs ss ls) :
    rank profile xs ss ls ys = some cs ↔ Within (bases profile xs ss ls) cs ∧
      select profile xs ss ls cs = ys := by
  constructor
  · intro hit
    simp [rank,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨size,parts,found⟩ := hit
    obtain ⟨legal,sel⟩ := (OrderCode.rank_iff (distinct ok)).mp found
    exact ⟨legal,by rw [select,sel,parts,restore ok size]⟩
  · rintro ⟨legal,rfl⟩
    exact (run ok legal).2

theorem rankable (ok : Valid profile xs ss ls) :
    (rank profile xs ss ls ys).isSome ↔ Allowed profile xs ss ls ys := by
  simp only [Option.isSome_iff_exists,rank_iff ok]
  constructor
  · rintro ⟨cs,h,rfl⟩
    exact (run ok h).1
  · exact complete ok

-- The generic code uses DecidableEq. Nested lists also have a
-- structural Boolean comparison, with the same equality test.
private theorem comparison {α : Type} [DecidableEq α] [b : BEq α] [LawfulBEq α] :
    (instBEqOfDecidableEq : BEq α) = b := by
  have agree : @BEq.beq α instBEqOfDecidableEq = @BEq.beq α b := by
    funext i j
    exact Bool.eq_iff_iff.mpr ((@beq_iff_eq α instBEqOfDecidableEq _ i j).trans beq_iff_eq.symm)
  cases b
  exact congrArg BEq.mk agree

-- Each distinct ordered sequence of profiles forces one final
-- choice, including a signature occurring just once.
theorem variables (ok : Valid profile xs ss ls) :
    ChoiceTape.variableCount (bases profile xs ss ls) =
      ls.length - (ls.map (List.map profile)).eraseDups.length := by
  rw [bases,OrderCode.variables,colors profile (distinct ok) (List.Subset.refl ls)]
  rw [comparison (α:=List (List Nat))]
  simp [roots]

#print axioms initial
#print axioms run
#print axioms complete
#print axioms rankable
#print axioms rank_iff
#print axioms variables

-- The first and third blocks can trade places. The last shares
-- their head profile and length, but its second marker differs.
#guard Id.run do
  let profile := fun x : Nat => if x == 1 then [2] else if x == 42 || x == 3 then [4,4] else [7]
  let xs := [9,42,70,1,8,3,0]
  let ss := [[4,1],[6],[0,5],[2,3]]
  let ls := [[9,42],[70],[8,3],[0,1]]
  let start := seed profile xs ss ls
  let pick := [1,0,0,0]
  return decide (Valid profile xs ss ls) && bases profile xs ss ls == [2,1,1,1] &&
    start == [8,42,0,1,9,3,70] && rank profile xs ss ls xs == none &&
    select profile xs ss ls pick == [9,3,0,1,8,42,70] &&
    rank profile xs ss ls [9,3,0,1,8,42,70] == some pick
end No.Pattern.Blocks

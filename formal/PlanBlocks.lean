import PlanOrder
import PlanExchange
import PlanSpan

/- First exchange whole rows with equal profiles. Then read one
   rotation digit per original lexical row, independently of the
   exchange. Open paths have just one orientation. -/
namespace No.Pattern.Blocks
open ChoiceTape (Within)

abbrev Paths := List Span

def get (xs : List Nat) (i : Nat) := xs[i]?.getD 0

def lift (ss : Paths) (xs : List Nat) := ss.map (Span.map (get xs))

abbrev Valid (profile : Nat → List Nat) (xs : List Nat) (ss ls : Paths) :=
  xs.Nodup ∧ (List.range xs.length).Perm (ss.flatMap Span.names) ∧
    xs.Perm (ls.flatMap Span.names) ∧ (∀ s ∈ ss, s.names ≠ []) ∧
    (∀ s ∈ ls, s.names ≠ []) ∧ (lift ss xs).map (Span.label profile) = ls.map (Span.label profile)

abbrev Turns (profile : Nat → List Nat) (us rows : Paths) :=
  us.length = rows.length ∧ ∀ e ∈ us.zip rows, e.2 ∈ Span.choices profile e.1

abbrev Allowed (profile : Nat → List Nat) (xs : List Nat) (ss ls : Paths) (ys : List Nat) :=
  xs.Perm ys ∧ xs.map profile = ys.map profile ∧ ∃ us, ls.Perm us ∧ Turns profile us (lift ss ys)

private def head (row : Span) := row.names.headD 0
private def roots (ls : Paths) := ls.map head

-- The first name identifies its owner even if the row was rotated.
private def owner (ls : Paths) (k : Nat) :=
  (ls.find? (fun row => row.names.contains k)).getD ⟨false,[]⟩

private def color (profile : Nat → List Nat) (ls : Paths) (k : Nat) :=
  (owner ls k).label profile

private def route (xs : List Nat) (ss : Paths) :=
  (Exchange.align (List.range xs.length) (ss.flatMap Span.names)).getD []

private def scatter (xs : List Nat) (ss ls : Paths) :=
  Exchange.undo (route xs ss) (ls.flatMap Span.names)

private def exchange (ls : Paths) (ks : List Nat) :=
  (Exchange.align (roots ls) ks).getD []

private def rotations (profile : Nat → List Nat) (ls : Paths) :=
  ls.map fun row => (row.choices profile).length

private def turn (profile : Nat → List Nat) : Paths → List Nat → Paths
  | r::rs,i::is => (r.choices profile)[i]?.getD r :: turn profile rs is
  | _,_ => []

private def unturn (profile : Nat → List Nat) : Paths → Paths → Option (List Nat)
  | [],[] => some []
  | r::rs,t::ts => return (← (r.choices profile).idxOf? t) :: (← unturn profile rs ts)
  | _,_ => none

def seed (_profile : Nat → List Nat) (xs : List Nat) (ss ls : Paths) := scatter xs ss ls

def bases (profile : Nat → List Nat) (_xs : List Nat) (_ss ls : Paths) :=
  OrderCode.bases (color profile ls) (roots ls) ++ rotations profile ls

def select (profile : Nat → List Nat) (xs : List Nat) (ss ls : Paths) (cs : List Nat) :=
  let ks := OrderCode.select (color profile ls) (roots ls) (cs.take ls.length)
  scatter xs ss (Exchange.move (exchange ls ks) (turn profile ls (cs.drop ls.length)))

-- Rank the complete rows in lexical order. An unrelated tail or a
-- reversed directed cycle cannot borrow the code of a valid head.
def rank (profile : Nat → List Nat) (xs : List Nat) (ss ls : Paths) (ys : List Nat) :
    Option (List Nat) := do
  guard (ys.length = xs.length)
  let grouped := lift ss ys
  let ks := roots ((roots grouped).map (owner ls))
  let cs ← OrderCode.rank (color profile ls) (roots ls) ks
  let ds ← unturn profile ls (Exchange.undo (exchange ls ks) grouped)
  return cs ++ ds

variable {profile : Nat → List Nat} {xs ys cs ds : List Nat} {ss ls rows us : Paths}

theorem lift_flatten (ss : Paths) (ys : List Nat) :
    (lift ss ys).flatMap Span.names = (ss.flatMap Span.names).map (get ys) := by
  simp [lift,Span.map,List.map_flatMap,List.flatMap_map]

private theorem inventory (ys : List Nat) : (List.range ys.length).map (get ys) = ys := by
  apply List.ext_getElem (by simp)
  intro i _ hit
  simp [get,hit]

theorem lift_perm {ss : Paths} {ys : List Nat}
    (order : (List.range ys.length).Perm (ss.flatMap Span.names)) :
    ys.Perm ((lift ss ys).flatMap Span.names) := by
  simpa only [inventory,← lift_flatten] using order.map (get ys)

theorem observed (labels : xs.map profile = ys.map profile) (ss : Paths) :
    (lift ss xs).map (Span.label profile) = (lift ss ys).map (Span.label profile) := by
  have point (i : Nat) : profile (get xs i) = profile (get ys i) := by
    have eq := congrArg (fun vs => vs[i]?.getD (profile 0)) labels
    simp only [List.getElem?_map] at eq
    unfold get
    cases a : xs[i]? <;> cases b : ys[i]? <;> rw [a,b] at eq <;> exact eq
  simp [lift,Span.map,Span.label,List.map_map,Function.comp_def,point]

private theorem roots_sublist (live : ∀ r ∈ ls, r.names ≠ []) :
    (roots ls).Sublist (ls.flatMap Span.names) := by
  induction ls with
  | nil => exact .slnil
  | cons r ls ih =>
    obtain ⟨present,tail⟩ := List.forall_mem_cons.mp live
    rw [roots,List.map_cons,List.flatMap_cons,head]
    cases eq : r.names with
    | nil => contradiction
    | cons x rest => exact .cons₂ x ((ih tail).trans (List.sublist_append_right rest _))

private theorem distinct (ok : Valid profile xs ss ls) : (roots ls).Nodup :=
  (ok.2.2.1.nodup ok.1).sublist (roots_sublist ok.2.2.2.2.1)

private theorem found {r : Span} {k : Nat} (nd : (ls.flatMap Span.names).Nodup)
    (mem : r ∈ ls) (name : k ∈ r.names) : owner ls k = r := by
  induction ls with
  | nil => contradiction
  | cons row ls ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    rcases List.mem_cons.mp mem with rfl|more
    · simp [owner,name]
    · have miss : k ∉ row.names := fun hit =>
        nd.2.2 _ hit _ (List.mem_flatMap.mpr ⟨_,more,name⟩) rfl
      simpa [owner,miss] using ih nd.2.1 more

private theorem root_mem {r : Span} (live : r.names ≠ []) : head r ∈ r.names :=
  by unfold head; cases h : r.names <;> first | contradiction | exact List.mem_cons_self

private theorem paths (ok : Valid profile xs ss ls) (sub : rows ⊆ ls) :
    (roots rows).map (owner ls) = rows := by
  rw [roots,List.map_map]
  refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
  intro r mem
  exact found (ok.2.2.1.nodup ok.1) (sub mem) (root_mem (ok.2.2.2.2.1 _ (sub mem)))

private theorem colors (ok : Valid profile xs ss ls) (sub : rows ⊆ ls) :
    (roots rows).map (color profile ls) = rows.map (Span.label profile) := by
  change (roots rows).map (Span.label profile ∘ owner ls) = _
  rw [← List.map_map,paths ok sub]

private theorem reordered {ks : List Nat} (move : (roots ls).Perm ks) :
    roots (Exchange.move (exchange ls ks) ls) = ks := by
  obtain ⟨ns,hit⟩ := Option.isSome_iff_exists.mp (Exchange.align_iff.mpr move)
  rw [exchange,hit,Option.getD_some,roots,← Exchange.move_map]
  exact Exchange.aligned hit

private theorem recover (ok : Valid profile xs ss ls) (perm : ls.Perm us) :
    Exchange.move (exchange ls (roots us)) ls = us := by
  have sub := (Exchange.perm (exchange ls (roots us)) ls).symm.subset
  exact (paths ok sub).symm.trans ((congrArg (List.map (owner ls))
    (reordered (ls:=ls) (ks:=roots us) (perm.map head))).trans (paths ok perm.symm.subset))

private theorem cons_turn {r t : Span} :
    Turns profile (r::us) (t::rows) ↔ t ∈ r.choices profile ∧ Turns profile us rows := by
  simp [Turns,List.zip,and_left_comm]

private theorem unchanged (profile : Nat → List Nat) (ls : Paths) : Turns profile ls ls := by
  induction ls with
  | nil => simp [Turns]
  | cons r ls ih => exact cons_turn.mpr ⟨Span.choices_self ..,ih⟩

theorem rotated (h : Turns profile us rows) :
    (us.flatMap Span.names).Perm (rows.flatMap Span.names) ∧
      us.map (Span.label profile) = rows.map (Span.label profile) := by
  induction us generalizing rows with
  | nil => cases rows <;> simp_all [Turns]
  | cons r us ih =>
    cases rows with
    | nil => cases h.1
    | cons t rows =>
      obtain ⟨one,more⟩ := cons_turn.mp h
      obtain ⟨p,q⟩ := ih more
      exact ⟨(Span.choices_perm one).append p,by rw [List.map_cons,List.map_cons,Span.choices_label one,q]⟩

private theorem owners (ok : Valid profile xs ss ls) (perm : ls.Perm us)
    (h : Turns profile us rows) : (roots rows).map (owner ls) = us := by
  have sub := perm.symm.subset
  clear perm
  induction us generalizing rows with
  | nil => cases rows <;> simp_all [Turns,roots]
  | cons r us ih =>
    cases rows with
    | nil => cases h.1
    | cons t rows =>
      obtain ⟨one,more⟩ := cons_turn.mp h
      have mem := sub List.mem_cons_self
      have live := ok.2.2.2.2.1 _ mem
      have order := Span.choices_perm one
      have next : t.names ≠ [] := by
        intro blank
        have len := order.length_eq
        rw [blank,List.length_nil] at len
        exact live (List.length_eq_zero_iff.mp len)
      have same := found (ok.2.2.1.nodup ok.1) mem (order.mem_iff.mpr (root_mem next))
      rw [roots,List.map_cons,List.map_cons,same]
      exact congrArg (List.cons r) (ih more (fun _ hit => sub (List.mem_cons_of_mem _ hit)))

-- Exchange each original row together with its chosen rotation.
private theorem paired (h : Turns profile us rows) {ps : List (Span × Span)}
    (p : (us.zip rows).Perm ps) : Turns profile (ps.map Prod.fst) (ps.map Prod.snd) := by
  refine ⟨by simp,?_⟩
  rw [← List.zip_of_prod (xs:=ps) rfl rfl]
  exact fun e hit => h.2 e (p.mem_iff.mpr hit)

private theorem Turns.move (h : Turns profile us rows) (ns) :
    Turns profile (Exchange.move ns us) (Exchange.move ns rows) := by
  have both := paired h (Exchange.perm ns _)
  rw [← Exchange.move_map,← Exchange.move_map,
    List.map_fst_zip (Nat.le_of_eq h.1),List.map_snd_zip (Nat.le_of_eq h.1.symm)] at both
  exact both

private theorem unmap {α β : Type} (ns) (as : List α) (f : α → β) :
    (Exchange.undo ns as).map f = Exchange.undo ns (as.map f) := by
  rw [← Exchange.undo_move ns ((Exchange.undo ns as).map f),Exchange.move_map,Exchange.move_undo]

private theorem Turns.undo (h : Turns profile us rows) (ns) :
    Turns profile (Exchange.undo ns us) (Exchange.undo ns rows) := by
  have p := (Exchange.perm ns (Exchange.undo ns (us.zip rows))).symm
  rw [Exchange.move_undo] at p
  have both := paired h p
  rw [unmap,unmap,List.map_fst_zip (Nat.le_of_eq h.1),List.map_snd_zip (Nat.le_of_eq h.1.symm)] at both
  exact both

private theorem turn_run (valid : Within (rotations profile ls) ds) :
    Turns profile ls (turn profile ls ds) ∧ unturn profile ls (turn profile ls ds) = some ds := by
  induction ls generalizing ds with
  | nil => cases valid; exact ⟨unchanged ..,rfl⟩
  | cons r ls ih =>
    cases valid with
    | @cons i _ _ _ inside more =>
      have hit : i < (r.choices profile).length := inside
      have found := List.getElem?_eq_getElem hit
      obtain ⟨legal,back⟩ := ih more
      rw [turn,found,Option.getD_some]
      refine ⟨cons_turn.mpr ⟨List.mem_of_getElem? found,legal⟩,?_⟩
      simp [unturn,ChoiceTape.rank (Span.choices_nodup ..) found,back]

private theorem turn_complete (ok : Turns profile ls rows) :
    ∃ ds, Within (rotations profile ls) ds ∧ turn profile ls ds = rows := by
  induction ls generalizing rows with
  | nil => cases rows <;> first | exact ⟨[],.nil,rfl⟩ | cases ok.1
  | cons r ls ih =>
    cases rows with
    | nil => cases ok.1
    | cons t rows =>
      obtain ⟨first,more⟩ := cons_turn.mp ok
      obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp first
      obtain ⟨is,rest,rfl⟩ := ih more
      exact ⟨j::is,.cons (List.getElem?_eq_some_iff.mp hit).choose rest,by simp [turn,hit]⟩

private theorem turn_read (hit : unturn profile ls rows = some ds) :
    Within (rotations profile ls) ds ∧ turn profile ls ds = rows := by
  have valid : Turns profile ls rows := by
    induction ls generalizing rows ds with
    | nil => cases rows <;> first | exact unchanged .. | contradiction
    | cons r ls ih =>
      cases rows with
      | nil => contradiction
      | cons t rows =>
        rw [unturn] at hit
        obtain ⟨j,read,next⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨is,more,_⟩ := Option.bind_eq_some_iff.mp next
        exact cons_turn.mpr ⟨List.isSome_idxOf?.mp (Option.isSome_iff_exists.mpr ⟨j,read⟩),ih more⟩
  obtain ⟨is,paid,rfl⟩ := turn_complete valid
  cases (turn_run paid).2.symm.trans hit
  exact ⟨paid,rfl⟩

private def dims (r : Span) := (r.closed,r.names.length)

private theorem shapes {a b : Paths} (flat : a.flatMap Span.names = b.flatMap Span.names)
    (same : a.map dims = b.map dims) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons row more ih =>
    cases b with
    | nil => contradiction
    | cons next tail =>
      obtain ⟨size,rest⟩ := List.cons.inj same
      obtain ⟨tag,len⟩ := Prod.mk.inj size
      obtain ⟨names,after⟩ := List.append_inj flat len
      have eq : row = next := by cases row; cases next; simp_all
      rw [eq,ih after rest]

private theorem gather (order : (List.range xs.length).Perm (ss.flatMap Span.names))
    (size : ys.length = xs.length) :
    Exchange.move (route xs ss) ys = (lift ss ys).flatMap Span.names := by
  obtain ⟨digits,hit⟩ := Option.isSome_iff_exists.mp (Exchange.align_iff.mpr order)
  have full : (List.range xs.length).map (get ys) = ys := by rw [← size,inventory]
  rw [route,hit,Option.getD_some,lift_flatten,← Exchange.aligned hit,← Exchange.move_map,full]

private theorem restore (ok : Valid profile xs ss ls) (size : ys.length = xs.length) :
    scatter xs ss (lift ss ys) = ys := by
  rw [scatter,← gather ok.2.1 size,Exchange.undo_move]

private theorem flatten_labels (profile : Nat → List Nat) (ls : Paths) :
    (ls.map (Span.label profile)).flatMap Prod.snd = (ls.flatMap Span.names).map profile := by
  simp [Span.label,List.flatMap_map,List.map_flatMap]

-- Equal labels preserve the open/closed bit and the length of each
-- row. Scattering followed by lifting therefore recovers every cut.
private theorem install (ok : Valid profile xs ss ls) (move : ls.Perm us)
    (same : ls.map (Span.label profile) = us.map (Span.label profile)) (legal : Turns profile us rows) :
    let ys := scatter xs ss rows
    Allowed profile xs ss ls ys ∧ lift ss ys = rows := by
  intro ys
  obtain ⟨order,colored⟩ := rotated legal
  have after : ys.Perm (rows.flatMap Span.names) := by
    simpa only [ys,scatter,Exchange.move_undo] using Exchange.perm (route xs ss) ys
  have permutation := ((ok.2.2.1.trans (move.flatMap_right Span.names)).trans order).trans after.symm
  have len := permutation.length_eq.symm
  have full := ok.2.2.2.2.2.trans (same.trans colored)
  have grouped : lift ss ys = rows := by
    apply shapes
    · rw [← gather ok.2.1 len]
      exact Exchange.move_undo ..
    · have sizes := congrArg (List.map (fun e => (e.1,e.2.length))) full
      simpa [lift,dims,Span.label,Span.map,List.map_map,Function.comp_def] using sizes
  refine ⟨⟨permutation,?_,us,move,by rw [grouped]; exact legal⟩,grouped⟩
  have agree := congrArg (List.flatMap Prod.snd) full
  rw [← grouped,flatten_labels,flatten_labels,
    ← gather ok.2.1 (ys:=xs) rfl,← gather ok.2.1 len,
    ← Exchange.move_map,← Exchange.move_map] at agree
  simpa only [Exchange.undo_move] using congrArg (Exchange.undo (route xs ss)) agree

theorem initial (ok : Valid profile xs ss ls) :
    Allowed profile xs ss ls (seed profile xs ss ls) :=
  (install ok (.refl _) rfl (unchanged ..)).1

private theorem pick (xs ss) (valid : Within (OrderCode.bases (color profile ls) (roots ls)) cs)
    (ds : List Nat) :
    select profile xs ss ls (cs ++ ds) =
      let keys := OrderCode.select (color profile ls) (roots ls) cs
      scatter xs ss (Exchange.move (exchange ls keys) (turn profile ls ds)) := by
  have len : cs.length = ls.length := by rw [valid.length_eq,OrderCode.length]; simp [roots]
  rw [select,← len,List.take_left,List.drop_left]

theorem run (ok : Valid profile xs ss ls) (valid : Within (bases profile xs ss ls) cs) :
    Allowed profile xs ss ls (select profile xs ss ls cs) ∧
      rank profile xs ss ls (select profile xs ss ls cs) = some cs := by
  unfold bases at valid
  obtain ⟨cs,ds,rfl,first,rest⟩ := Within.append_iff.mp valid
  obtain ⟨⟨move,shape⟩,back⟩ := OrderCode.run (distinct ok) first
  let ks := OrderCode.select (color profile ls) (roots ls) cs
  let ns := exchange ls ks
  let chosen := Exchange.move ns ls
  let final := Exchange.move ns (turn profile ls ds)
  have order : ls.Perm chosen := Exchange.perm ns _
  have tags : roots chosen = ks := reordered move
  have same : ls.map (Span.label profile) = chosen.map (Span.label profile) := by
    rw [← colors ok (List.Subset.refl ls),← colors ok order.symm.subset,tags]
    exact shape
  obtain ⟨yes,ranked⟩ := turn_run rest
  have legal : Turns profile chosen final := yes.move ns
  obtain ⟨safe,grouped⟩ := install ok order same legal
  rw [pick xs ss first]
  refine ⟨safe,?_⟩
  change rank profile xs ss ls (scatter xs ss final) = some (cs ++ ds)
  simp only [rank,grouped,owners ok order legal,tags,safe.1.length_eq.symm,guard,↓reduceIte]
  change OrderCode.rank _ _ _ >>= _ = _
  rw [back]
  simp [ns,ks,final,ranked]

theorem complete (ok : Valid profile xs ss ls) (admitted : Allowed profile xs ss ls ys) :
    ∃ cs, Within (bases profile xs ss ls) cs ∧ select profile xs ss ls cs = ys := by
  obtain ⟨perm,same,us,move,legal⟩ := admitted
  have equal : (roots ls).map (color profile ls) = (roots us).map (color profile ls) := by
    rw [colors ok (List.Subset.refl ls),colors ok move.symm.subset]
    exact ok.2.2.2.2.2.symm.trans ((observed same ss).trans (rotated legal).2.symm)
  obtain ⟨cs,pickRoots,order⟩ := OrderCode.complete (ys:=roots us) (distinct ok) ⟨move.map head,equal⟩
  let ns := exchange ls (roots us)
  have placed : Exchange.undo ns us = ls := by
    conv => lhs; rhs; rw [← recover ok move]
    exact Exchange.undo_move ..
  have rotatedRows := legal.undo ns
  rw [placed] at rotatedRows
  obtain ⟨ds,valid,decoded⟩ := turn_complete rotatedRows
  refine ⟨cs ++ ds,pickRoots.append valid,?_⟩
  rw [pick xs ss pickRoots,order,decoded]
  simpa only [ns,Exchange.move_undo] using restore ok perm.length_eq.symm

theorem rank_iff (ok : Valid profile xs ss ls) :
    rank profile xs ss ls ys = some cs ↔ Within (bases profile xs ss ls) cs ∧
      select profile xs ss ls cs = ys := by
  constructor
  · intro hit
    simp [rank,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨size,ds,found,ts,turns,rfl⟩ := hit
    obtain ⟨legal,sel⟩ := (OrderCode.rank_iff (distinct ok)).mp found
    obtain ⟨valid,chosen⟩ := turn_read turns
    refine ⟨legal.append valid,?_⟩
    rw [pick xs ss legal,sel,chosen]
    simpa only [Exchange.move_undo] using restore ok size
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

-- One forced final choice per distinct path signature. Every row
-- with a nontrivial stabilizer contributes one extra rotation digit.
theorem variables (ok : Valid profile xs ss ls) :
    ChoiceTape.variableCount (bases profile xs ss ls) =
      ls.length - (ls.map (Span.label profile)).eraseDups.length +
      ls.countP (fun r => decide (1 < (r.choices profile).length)) := by
  have count := OrderCode.variables (color profile ls) (roots ls)
  rw [colors ok (List.Subset.refl ls),comparison (α:=Bool × List (List Nat))] at count
  simp only [ChoiceTape.variableCount,roots,List.length_map] at count
  rw [bases,ChoiceTape.variableCount,List.countP_append,roots,count]
  simp [rotations,List.countP_map,Function.comp_def]

#print axioms initial
#print axioms run
#print axioms complete
#print axioms rankable
#print axioms rank_iff
#print axioms variables

-- Exchange two cycles and rotate only the first lexical cycle.
-- The interspersed open path has the same length, but cannot rotate.
#guard Id.run do
  let profile := fun _ : Nat => ([] : List Nat)
  let xs := [9,0,54,7,3,15]
  let ss : Paths := [⟨true,[4,1]⟩,⟨false,[0,2]⟩,⟨true,[3,5]⟩]
  let ls : Paths := [⟨true,[9,0]⟩,⟨false,[54,7]⟩,⟨true,[3,15]⟩]
  let pick := [1,0,0,1,0,0]
  let selected := [54,15,7,0,3,9]
  return decide (Valid profile xs ss ls) && bases profile xs ss ls == [2,1,1,2,1,2] &&
    select profile xs ss ls pick == selected && rank profile xs ss ls selected == some pick &&
    (rank profile xs ss ls [7,15,54,0,3,9]).isNone
end No.Pattern.Blocks

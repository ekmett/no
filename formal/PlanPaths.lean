import PlanPlacement
import PlanCover
import PlanEvidence

/- Full edge observations determine the action on names, but can leave
   independent paths interchangeable. Check both path covers against
   the original edges and let one digit move a whole path. -/
namespace No.Pattern.Paths
open Index
open Action (Edges edges move)
open OrderCode (Bijective)
open Blocks (lift get)
open Cover (graph)

private def follow (es : Edges) (root : Nat) : Nat → Nat → List Nat
  | 0, x => [x]
  | n+1, x => x :: ((es.lookup x).filter (· != root)).elim [] (follow es root n)

-- A partial bijection has at most one successor and predecessor
-- per vertex. Start at an endpoint if possible, or cut a cycle.
def connected (es : Edges) (width : Nat) : Bool :=
  let targets := es.map Prod.snd
  let sources := es.map Prod.fst
  let root := (sources.find? fun i => !targets.contains i).getD (sources.headD 0)
  (follow es root es.length root).length == width

-- Open paths start at precisely the vertices with no predecessor.
-- The remaining vertices are cycles. Cut once, then orient by the
-- role word. We check the resulting partition against every edge.
private def paths (profile : Nat → List Nat) (xs : List Nat) (es : Edges) :
    Blocks.Paths := Id.run do
  let targets := es.map Prod.snd
  let roots := xs.filter fun x => !targets.contains x
  let rows : Blocks.Paths := roots.map fun x => ⟨false,follow es x es.length x⟩
  let mut seen := rows.flatMap Span.names
  let mut cycles := []
  for x in xs do
    if seen.contains x then continue
    let row := follow es x es.length x
    seen := row ++ seen
    cycles := Span.orient profile ⟨true,row⟩ :: cycles
  return rows ++ cycles.reverse

abbrev Fits (es : Edges) (p q : Ty) :=
  ren (move es) id p = q ∨ ren (move (es.map Prod.swap)) id q = p

private abbrev Covering (xs : List Nat) (es : Edges) (ss : Blocks.Paths) :=
  xs.Perm (ss.flatMap Span.names) ∧ (∀ r ∈ ss, r.names ≠ []) ∧ es.Perm (graph ss)

private def labels (profile : Nat → List Nat) (ss : Blocks.Paths) :=
  ss.map (Span.label profile)

private def place (profile : Nat → List Nat) (xs : List Nat)
    (ss ls : Blocks.Paths) : Placement :=
  match Exchange.align (labels profile ls) (labels profile (lift ss xs)) with
  | some ord => .paths ss (Exchange.move ord ls)
  | none => .pinned (.fixed [[]])

def search (profile : Nat → List Nat) (xs : List Nat) (src needs : Edges) (p q : Ty) :
    Option Placement := do
  guard (src.length = needs.length ∧ Bijective src ∧ Bijective needs)
  let slots := List.range xs.length
  let ss := paths (profile ∘ get xs) slots src
  let ls := paths profile xs needs
  guard (Covering slots src ss ∧ Covering xs needs ls)
  guard ((∀ l ∈ labels profile (lift ss xs), Span.Minimal l) ∧
    (∀ l ∈ labels profile ls, Span.Minimal l))
  return if Fits needs p q then place profile xs ss ls else .pinned (.fixed [[]])

variable {src needs : Edges} {profile : Nat → List Nat} {xs a b ys : List Nat}
  {ss ls : Blocks.Paths} {p q : Ty} {result : Placement}

private theorem lookup (perm : needs.Perm src) (nd : (needs.map Prod.fst).Nodup) (x : Nat) :
    needs.lookup x = src.lookup x := by
  induction perm with
  | nil => rfl
  | cons e _ ih =>
    obtain ⟨i,j⟩ := e
    rw [List.lookup_cons,List.lookup_cons,ih (List.nodup_cons.mp nd).2]
  | swap e f more =>
    obtain ⟨i,j⟩ := e
    obtain ⟨u,v⟩ := f
    have diff : u ≠ i := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
    by_cases same : x = u
    · subst x; simp [List.lookup_cons,beq_eq_false_iff_ne.mpr diff]
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr same]
  | trans left _ ih jh => exact (ih nd).trans (jh ((left.map _).nodup nd))

private theorem congruent (valid : Bijective needs) (order : needs.Perm src) :
    Fits needs p q ↔ Fits src p q := by
  have rev : ((needs.map Prod.swap).map Prod.fst).Nodup := by
    simpa [Function.comp_def] using valid.2
  have fw : move needs = move src := by funext x; rw [move,move,lookup order valid.1]
  have bw : move (needs.map Prod.swap) = move (src.map Prod.swap) := by
    funext x; rw [move,move,lookup (order.map _) rev]
  rw [Fits,Fits,fw,bw]

private theorem complete (nd : (needs.map Prod.fst).Nodup) (sub : needs ⊆ src)
    (size : needs.length = src.length) : needs.Perm src := by
  induction needs generalizing src with
  | nil => cases src <;> simp_all
  | cons e es ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨mem,more⟩ := List.cons_subset.mp sub
    have order := List.perm_cons_erase mem
    refine (List.Perm.cons e (ih rest ?_ (Nat.succ.inj (size.trans order.length_eq)))).trans order.symm
    intro t h
    have ne : t ≠ e := by rintro rfl; exact fresh (List.mem_map_of_mem h)
    exact (List.mem_erase_of_ne ne).mpr (more h)

private theorem applied (ok : Action.Valid a b ys) :
    Action.project (edges a b) ys = (edges a b).map (Prod.map (get ys) (get ys)) := by
  have bound (t : Nat × Nat) (hit : t ∈ edges a b) : t.1 < ys.length ∧ t.2 < ys.length := by
    obtain ⟨i,j⟩ := t
    obtain ⟨l,r⟩ := List.of_mem_zip (List.mem_filter.mp hit).1
    exact ⟨ok.2.2.2.1 _ l,ok.2.2.2.2.1 _ r⟩
  generalize edges a b = es at bound ⊢
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    obtain ⟨⟨hi,hj⟩,more⟩ := List.forall_mem_cons.mp bound
    unfold Action.project at *
    simp only [List.filterMap_cons,ih more,List.map_cons]
    simp [Blocks.get,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]

private abbrev Matches (profile : Nat → List Nat) (ls rows : Blocks.Paths) :=
  ∃ us, ls.Perm us ∧ Blocks.Turns profile us rows

private theorem lift_iff (ok : Action.Valid a b ys) (perm : xs.Perm ys)
    (same : xs.map profile = ys.map profile)
    (slots : Covering (List.range xs.length) (edges a b) ss)
    (names : Covering xs needs ls)
    (left : ∀ l ∈ labels profile (lift ss xs), Span.Minimal l)
    (right : ∀ l ∈ labels profile ls, Span.Minimal l) :
    Matches profile ls (lift ss ys) ↔ needs.Perm (Action.project (edges a b) ys) := by
  have align : (Action.project (edges a b) ys).Perm (graph (lift ss ys)) := by
    rw [applied ok,Blocks.lift,Cover.graph_map]
    exact slots.2.2.map _
  constructor
  · rintro ⟨us,reorder,len,both⟩
    have rotated := Cover.aligned len (fun e hit => (Span.choices_iff.mp (both e hit)).1)
    exact names.2.2.trans ((Cover.graph_perm reorder).trans (rotated.trans align.symm))
  · intro order
    have indices := slots.1
    rw [perm.length_eq] at indices
    have rows := (names.1.symm.trans perm).trans (Blocks.lift_perm indices)
    have live : ∀ r ∈ lift ss ys, r.names ≠ [] := by
      intro r mem
      obtain ⟨s,found,rfl⟩ := List.mem_map.mp mem
      simpa [Span.map] using slots.2.1 s found
    have uniq := names.1.nodup (perm.symm.nodup ok.2.2.2.2.2)
    obtain ⟨us,shift,len,all⟩ := Cover.unique names.2.1 live uniq rows
      (names.2.2.symm.trans (order.trans align))
    refine ⟨us,shift,len,?_⟩
    intro x hit
    obtain ⟨u,v⟩ := x
    obtain ⟨hu,hv⟩ := List.of_mem_zip hit
    unfold labels at left
    rw [Blocks.observed same ss] at left
    exact Span.choices_of_minimal (all _ hit)
      (right _ (List.mem_map_of_mem (f:=Span.label profile) (shift.mem_iff.mpr hu)))
      (left _ (List.mem_map_of_mem hv))

private theorem impossible (profile : Nat → List Nat) (xs ys : List Nat) :
    ¬ Placement.Allowed profile xs (.pinned (.fixed [[]])) ys := by
  rintro ⟨_,_,all⟩
  obtain ⟨_,hit,_⟩ := all [] List.mem_cons_self
  contradiction

private theorem place_iff (perm : xs.Perm ys) (same : xs.map profile = ys.map profile) :
    Placement.Allowed profile xs (place profile xs ss ls) ys ↔ Matches profile ls (lift ss ys) := by
  unfold place
  split
  · next ns hit =>
    change Blocks.Allowed profile xs ss (Exchange.move ns ls) ys ↔ _
    have order := Exchange.perm ns ls
    constructor
    · rintro ⟨_,_,us,arranged,rotations⟩
      exact ⟨us,order.trans arranged,rotations⟩
    · rintro ⟨us,arranged,rotations⟩
      exact ⟨perm,same,us,order.symm.trans arranged,rotations⟩
  · next miss =>
    refine iff_of_false (impossible profile xs ys) ?_
    rintro ⟨us,order,rotations⟩
    have feasible : (labels profile ls).Perm (labels profile (lift ss xs)) := by
      unfold labels
      rw [Blocks.observed same ss,← (Blocks.rotated rotations).2]
      exact order.map _
    have h := Exchange.align_iff.mpr feasible
    simp [miss] at h

private theorem passed {h : Prop} [Decidable h] {k : Unit → Option Placement}
    (ok : (guard h >>= k) = some result) : h ∧ k () = some result := by
  by_cases found : h
  · exact ⟨found,by simpa [guard,found] using ok⟩
  · simp [guard,found] at ok; cases ok

theorem allowed_iff (ok : Action.Valid a b ys)
    (built : search profile xs (edges a b) needs p q = some result)
    (perm : xs.Perm ys) (same : xs.map profile = ys.map profile) :
    Placement.Allowed profile xs result ys ↔
      needs ⊆ Action.project (edges a b) ys ∧ Fits (Action.project (edges a b) ys) p q := by
  unfold search at built
  obtain ⟨⟨size,_,spec⟩,next⟩ := passed built
  obtain ⟨⟨slots,names⟩,rest⟩ := passed next
  obtain ⟨⟨lo,hi⟩,done⟩ := passed rest
  cases done
  have size' : needs.length = (Action.project (edges a b) ys).length := by
    rw [applied ok,List.length_map,size]
  have eq := lift_iff ok perm same slots names lo hi
  split
  · next typed =>
    rw [place_iff perm same,eq]
    constructor
    · intro order
      exact ⟨order.subset,(congruent spec order).mp typed⟩
    · exact fun h => complete spec.1 h.1 size'
  · next mismatch =>
    refine iff_of_false (impossible profile xs ys) fun hit => ?_
    exact mismatch ((congruent spec (complete spec.1 hit.1 size')).mpr hit.2)

-- All six names occur, but the middle edge of the first path
-- is invisible. Counting vertices alone would break that path.
#guard (search (fun _ => []) [0,1,2,3,4,5]
  [(0,1),(1,2),(2,3),(4,5)] [(0,1),(2,3),(4,5)]
  (.motive 0 [.var 0,.var 2,.var 4]) (.motive 0 [.var 1,.var 3,.var 5])).isNone

#print axioms allowed_iff
end No.Pattern.Paths

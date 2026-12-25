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

private def follow (es : Edges) : Nat → Nat → List Nat
  | 0, x => [x]
  | n+1, x => x :: ((es.lookup x).elim [] (follow es n))

private def paths (xs : List Nat) (es : Edges) : Blocks.Paths :=
  let targets := es.map Prod.snd
  (xs.filter fun x => !targets.contains x).map (follow es es.length)

abbrev Fits (es : Edges) (p q : Ty) :=
  ren (move es) id p = q ∨ ren (move (es.map Prod.swap)) id q = p

private abbrev Covering (xs : List Nat) (es : Edges) (ss : Blocks.Paths) :=
  xs.Perm ss.flatten ∧ [] ∉ ss ∧ es.Perm (graph ss)

private def labels (profile : Nat → List Nat) (ss : Blocks.Paths) :=
  ss.map (List.map profile)

private def place (profile : Nat → List Nat) (xs : List Nat)
    (ss ls : Blocks.Paths) : Placement :=
  match Exchange.align (labels profile ls) (labels profile (lift ss xs)) with
  | some ord => .paths ss (Exchange.move ord ls)
  | none => .pinned []

def search (profile : Nat → List Nat) (xs : List Nat) (src needs : Edges) (p q : Ty) :
    Option Placement := do
  guard (src.length = needs.length ∧ Bijective src ∧ Bijective needs)
  let slots := List.range xs.length
  let ss := paths slots src
  let ls := paths xs needs
  guard (Covering slots src ss ∧ Covering xs needs ls)
  return if Fits needs p q then place profile xs ss ls else .pinned []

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

private theorem lift_iff (ok : Action.Valid a b ys) (perm : xs.Perm ys)
    (slots : Covering (List.range xs.length) (edges a b) ss)
    (names : Covering xs needs ls) :
    ls.Perm (lift ss ys) ↔ needs.Perm (Action.project (edges a b) ys) := by
  have align : (Action.project (edges a b) ys).Perm (graph (lift ss ys)) := by
    rw [applied ok,Blocks.lift,Cover.graph_map]
    exact slots.2.2.map _
  constructor
  · exact fun h => names.2.2.trans ((Cover.graph_perm h).trans align.symm)
  · intro same
    have order := slots.1
    rw [perm.length_eq] at order
    have both := (names.1.symm.trans perm).trans (Blocks.lift_perm order)
    apply Cover.unique names.2.1 _ (both.symm.nodup ((Blocks.lift_perm order).nodup ok.2.2.2.2.2))
      both (names.2.2.symm.trans (same.trans align))
    simpa [Blocks.lift] using slots.2.1

private theorem impossible (profile : Nat → List Nat) (xs ys : List Nat) :
    ¬ Placement.Allowed profile xs (.pinned []) ys := by
  rintro ⟨_,_,_,hit,_⟩
  contradiction

private theorem place_iff (perm : xs.Perm ys) (same : xs.map profile = ys.map profile) :
    Placement.Allowed profile xs (place profile xs ss ls) ys ↔ ls.Perm (lift ss ys) := by
  unfold place
  split
  · next ns hit =>
    change Blocks.Allowed profile xs ss (Exchange.move ns ls) ys ↔ _
    have order := Exchange.perm ns ls
    exact ⟨fun h => order.trans h.2.2,fun h => ⟨perm,same,order.symm.trans h⟩⟩
  · next miss =>
    refine iff_of_false (impossible profile xs ys) fun order => ?_
    have feasible : (labels profile ls).Perm (labels profile (lift ss xs)) := by
      unfold labels
      rw [Blocks.observed same ss]
      exact order.map _
    have h := Exchange.align_iff.mpr feasible
    simp [miss] at h

theorem allowed_iff (ok : Action.Valid a b ys)
    (built : search profile xs (edges a b) needs p q = some result)
    (perm : xs.Perm ys) (same : xs.map profile = ys.map profile) :
    Placement.Allowed profile xs result ys ↔
      needs ⊆ Action.project (edges a b) ys ∧ Fits (Action.project (edges a b) ys) p q := by
  simp [search,guard,Option.bind_eq_some_iff] at built
  obtain ⟨⟨size,_,_,spec⟩,⟨order,covered,arcs,names⟩,rfl⟩ := built
  have size' : needs.length = (Action.project (edges a b) ys).length := by
    rw [applied ok,List.length_map,size]
  have eq := lift_iff (ss := paths (List.range xs.length) (edges a b)) ok perm ⟨order,covered,arcs⟩ names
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

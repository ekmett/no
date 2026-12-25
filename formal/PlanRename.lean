import PlanConnection
import PlanEvidence
import PlanLayouts

/- The typed constraints yield a bounded list of partial assignments.
   Check both directions on the entire types before admitting any
   layout. Each other position remains on the shared order tape. -/
namespace No.Pattern.Rename
open Index
open OrderCode (Pins Placed pin)
open Action (Edges edges move demands)
open Connection (schedule candidates attached)

private abbrev forward (a b : List Nat) (p q : Ty) (pins : Pins) :=
  ren (move (attached (edges a b) pins)) id p = q

private abbrev backward (a b : List Nat) (p q : Ty) (pins : Pins) :=
  ren (move ((attached (edges a b) pins).map Prod.swap)) id q = p

private def possible (profile : Nat → List Nat) (names a b : List Nat)
    (t : Connection.Tree) :=
  (candidates (edges a b) t).filter fun pins => (pin profile names pins).isSome

def search (profile : Nat → List Nat) (names a b : List Nat) (needs : Edges) (p q : Ty) :
    Option (List Pins) := do
  let tree ← schedule (edges a b) needs
  let choices := possible profile names a b tree
  if ∀ pins ∈ choices, forward a b p q pins ↔ backward a b p q pins then
    some (choices.filter fun pins => decide (forward a b p q pins))
  else none

variable {needs : Edges} {profile : Nat → List Nat} {names a b ys : List Nat} {p q : Ty} {ps : List Pins}

private theorem built (ok : search profile names a b needs p q = some ps) :
    ∃ tree, schedule (edges a b) needs = some tree ∧
      let choices := possible profile names a b tree
      (∀ pins ∈ choices, forward a b p q pins ↔ backward a b p q pins) ∧
      ps = choices.filter fun pins => decide (forward a b p q pins) := by
  unfold search at ok
  obtain ⟨tree,hit,done⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at done
  split at done <;> try contradiction
  exact ⟨tree,hit,by assumption,(Option.some.inj done).symm⟩

theorem count (ok : search profile names a b needs p q = some ps) :
    ps.length ≤ (Connection.vertices (edges a b)).length := by
  obtain ⟨tree,_,_,rfl⟩ := built ok
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (List.length_filter_le ..)
    (Connection.size _ tree))

private theorem valid_at (valid : Action.Valid a b names) (perm : names.Perm ys) :
    Action.Valid a b ys := by
  obtain ⟨na,nb,len,l,r,nd⟩ := valid
  rw [perm.length_eq] at l r
  exact ⟨na,nb,len,l,r,perm.nodup nd⟩

-- Every admitted order rechecks the same actual renaming. No extra
-- normalization or matching is needed to choose the other observation.
private theorem checked (ok : search profile names a b needs p q = some ps)
    (order : Layouts.Allowed profile names ps ys) :
    ren (move (Action.project (edges a b) ys)) id p = q ∧
    ren (move (Action.project (edges b a) ys)) id q = p := by
  obtain ⟨_,_,same,eq⟩ := built ok
  obtain ⟨pins,mem,placed⟩ := order.2.2
  rw [eq,List.mem_filter,decide_eq_true_eq] at mem
  have cover := Connection.covered (List.mem_filter.mp mem.1).1
  rw [Action.edges_reverse a b,Action.project_reverse,Connection.projected cover placed]
  exact ⟨mem.2,(same _ mem.1).mp mem.2⟩

theorem agree (ok : search profile names a b needs p q = some ps) (valid : Action.Valid a b names)
    (order : Layouts.Allowed profile names ps ys) :
    abstractMotive (Tower.arguments a ys) p = abstractMotive (Tower.arguments b ys) q := by
  have both := checked ok order
  exact Action.agree (valid_at valid order.1) both.1 both.2

abbrev Matches (a b ys : List Nat) (p q : Ty) :=
  normal (instMany (abstractMotive (Tower.arguments a ys) p)
    ((Tower.arguments b ys).map Ix.var)) = q

-- An observation might have been learned from either role. The
-- connected search cannot omit any such order when it commits.
theorem allowed_iff (found : needs.Perm (demands names p q))
    (ok : search profile names a b needs p q = some ps)
    (valid : Action.Valid a b names) (hp : normal p = p) (hq : normal q = q) :
    Layouts.Allowed profile names ps ys ↔
      names.Perm ys ∧ names.map profile = ys.map profile ∧
      (Matches a b ys p q ∨ Matches b a ys q p) := by
  constructor
  · intro order
    refine ⟨order.1,order.2.1,.inl ?_⟩
    rw [Matches,Action.substituted (valid_at valid order.1),(checked ok order).1,hq]
  · rintro ⟨perm,labels,matchAt⟩
    have shape := valid_at valid perm
    have facts := Action.demanded (names:=names) shape hp hq matchAt
    obtain ⟨tree,hit,same,eq⟩ := built ok
    obtain ⟨pins,mem,placed⟩ := Connection.complete hit (Action.bijective valid)
      shape.2.2.2.2.2 (List.Subset.trans found.subset facts)
    have coverage := Connection.covered mem
    have can : pins ∈ possible profile names a b tree :=
      List.mem_filter.mpr ⟨mem,(OrderCode.pin_iff valid.2.2.2.2.2 coverage.1).mpr
        ⟨ys,perm,labels,placed⟩⟩
    refine ⟨perm,labels,pins,?_,placed⟩
    rw [eq,List.mem_filter,decide_eq_true_eq]
    refine ⟨can,?_⟩
    have attached := Connection.projected coverage placed
    rcases matchAt with left | right
    · rw [Matches,Action.substituted shape,normal_ren,hp,attached] at left
      exact left
    · apply (same pins can).mpr
      rw [Matches,Action.substituted shape.symm,normal_ren,hq,Action.edges_reverse,
        Action.project_reverse,attached] at right
      exact right

structure Change where
  other : List Nat
  target : Ty
  needs : Edges
  layouts : List Pins

abbrev Change.Valid (c : Change) (ds : List Tower.Field) (a names : List Nat)
    (profile : Nat → List Nat) (p : Ty) :=
  Tower.samples ds = [a,c.other] ∧ Action.Valid a c.other names ∧
  c.needs.Perm (demands names p c.target) ∧
  search profile names a c.other c.needs p c.target = some c.layouts

#print axioms count
#print axioms allowed_iff
#print axioms agree
end No.Pattern.Rename

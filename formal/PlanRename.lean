import PlanConnection
import PlanEvidence
import PlanLayouts

/- The typed constraints yield a bounded list of partial assignments.
   Check the complete types in either direction before admitting a
   layout. Each other position remains on the shared order tape. -/
namespace No.Pattern.Rename
open Index
open OrderCode (Pins Placed pin)
open Action (Edges edges move observations)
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
  return choices.filter fun pins => decide (forward a b p q pins ∨ backward a b p q pins)

variable {needs : Edges} {profile : Nat → List Nat} {names a b ys : List Nat} {p q : Ty} {ps : List Pins}

private theorem built (ok : search profile names a b needs p q = some ps) :
    ∃ tree, schedule (edges a b) needs = some tree ∧
      let choices := possible profile names a b tree
      ps = choices.filter fun pins => decide (forward a b p q pins ∨ backward a b p q pins) := by
  unfold search at ok
  obtain ⟨tree,hit,done⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨tree,hit,(Option.some.inj done).symm⟩

theorem count (ok : search profile names a b needs p q = some ps) :
    ps.length ≤ (Connection.vertices (edges a b)).length := by
  obtain ⟨tree,_,rfl⟩ := built ok
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (List.length_filter_le ..)
    (Connection.size _ tree))

private theorem valid_at (valid : Action.Valid a b names) (perm : names.Perm ys) :
    Action.Valid a b ys := by
  obtain ⟨na,nb,len,l,r,nd⟩ := valid
  rw [perm.length_eq] at l r
  exact ⟨na,nb,len,l,r,perm.nodup nd⟩

private theorem checked (ok : search profile names a b needs p q = some ps)
    (order : Layouts.Allowed profile names ps ys) :
    ren (move (Action.project (edges a b) ys)) id p = q ∨
    ren (move (Action.project (edges b a) ys)) id q = p := by
  obtain ⟨_,_,eq⟩ := built ok
  obtain ⟨pins,mem,placed⟩ := order.2.2
  rw [eq,List.mem_filter,decide_eq_true_eq] at mem
  have cover := Connection.covered (List.mem_filter.mp mem.1).1
  rw [Action.edges_reverse a b,Action.project_reverse,Connection.projected cover placed]
  exact mem.2

-- A collapse may be determined only by the second observation.
-- When both directions succeed, Action.agree gives a single body.
def body (a b ys : List Nat) (p q : Ty) : Ty :=
  if ren (move (Action.project (edges a b) ys)) id p = q then
    abstractMotive (Tower.arguments a ys) p
  else abstractMotive (Tower.arguments b ys) q

theorem applied (ok : search profile names a b needs p q = some ps)
    (valid : Action.Valid a b names) (order : Layouts.Allowed profile names ps ys) :
    let t := body a b ys p q
    (t = abstractMotive (Tower.arguments a ys) p ∨ t = abstractMotive (Tower.arguments b ys) q) ∧
    instMany t ((Tower.arguments a ys).map Ix.var) = p ∧
    instMany t ((Tower.arguments b ys).map Ix.var) = q := by
  have atOrder := valid_at valid order.1
  unfold body
  split
  · next fw =>
    exact ⟨.inl rfl,inst_abstractMotive ..,(Action.substituted atOrder p).trans fw⟩
  · next miss =>
    exact ⟨.inr rfl,(Action.substituted atOrder.symm q).trans ((checked ok order).resolve_left miss),
      inst_abstractMotive ..⟩

-- The only admitted body explains both inputs and is canonical at
-- at least one. Capturing both roles as ambient copies is insufficient.
theorem body_iff (ok : search profile names a b needs p q = some ps)
    (valid : Action.Valid a b names) (order : Layouts.Allowed profile names ps ys) (t : Ty) :
    let left := Tower.arguments a ys
    let right := Tower.arguments b ys
    body a b ys p q = t ↔
      (canonical left t ∨ canonical right t) ∧
      instMany t (left.map Ix.var) = p ∧ instMany t (right.map Ix.var) = q := by
  have atOrder := valid_at valid order.1
  have first := abstractMotive_eq_iff (Tower.arguments_nodup valid.1 atOrder.2.2.2.2.2) p t
  have last := abstractMotive_eq_iff (Tower.arguments_nodup valid.2.1 atOrder.2.2.2.2.2) q t
  constructor
  · intro h
    obtain ⟨one,l,r⟩ := applied ok valid order
    rw [h] at one l r
    exact ⟨one.imp (fun eq => (first.mp eq.symm).1) (fun eq => (last.mp eq.symm).1),l,r⟩
  · rintro ⟨choice,l,r⟩
    rcases choice with left | right
    · have eq := first.mpr ⟨left,l⟩
      have hit := (Action.substituted atOrder p).symm.trans
        (show _ = q by rw [eq]; exact r)
      rw [body,if_pos hit,eq]
    · have eq := last.mpr ⟨right,r⟩
      have back := (Action.substituted atOrder.symm q).symm.trans
        (show _ = p by rw [eq]; exact l)
      unfold body
      split
      · next fw => exact (Action.agree atOrder fw back).trans eq
      · exact eq

abbrev Matches (a b ys : List Nat) (p q : Ty) :=
  normal (instMany (abstractMotive (Tower.arguments a ys) p)
    ((Tower.arguments b ys).map Ix.var)) = q

-- An observation might have been learned from either role. The
-- connected search cannot omit any such order when it commits.
theorem allowed_iff (found : ∀ e ∈ needs, e ∈ observations p q)
    (ok : search profile names a b needs p q = some ps)
    (valid : Action.Valid a b names) (hp : normal p = p) (hq : normal q = q) :
    Layouts.Allowed profile names ps ys ↔
      names.Perm ys ∧ names.map profile = ys.map profile ∧
      (Matches a b ys p q ∨ Matches b a ys q p) := by
  constructor
  · intro order
    refine ⟨order.1,order.2.1,?_⟩
    have shape := valid_at valid order.1
    rcases checked ok order with fw | bw
    · left; rw [Matches,Action.substituted shape,fw,hq]
    · right; rw [Matches,Action.substituted shape.symm,bw,hp]
  · rintro ⟨perm,labels,matchAt⟩
    have shape := valid_at valid perm
    have facts := Action.demanded shape hp hq matchAt
    obtain ⟨tree,hit,eq⟩ := built ok
    obtain ⟨pins,mem,placed⟩ := Connection.complete hit (Action.bijective valid)
      shape.2.2.2.2.2 (fun _ h => facts (found _ h))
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
      exact .inl left
    · right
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
  Tower.samples ds = [a,c.other] ∧ Action.Valid a c.other names ∧ a ≠ c.other ∧
  (∀ e ∈ c.needs, e ∈ observations p c.target) ∧
  search profile names a c.other c.needs p c.target = some c.layouts

#print axioms count
#print axioms allowed_iff
#print axioms applied
#print axioms body_iff
end No.Pattern.Rename

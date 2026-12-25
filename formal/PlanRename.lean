import PlanForced
import PlanEvidence
import PlanPaths

/- A connected set of constraints can enumerate the possible root
   positions. A complete component cover needs only a permutation of rows.
   Both recover the same typed criterion and canonical body. -/
namespace No.Pattern.Rename
open Index
open OrderCode (Pins Placed pin)
open Action (Edges edges move observations)
open Connection (schedule candidates attached)

private def possible (profile : Nat → List Nat) (names a b : List Nat)
    (t : Connection.Tree) :=
  (candidates (edges a b) t).filter fun pins => (pin profile names pins).isSome

private def layouts (profile : Nat → List Nat) (names a b : List Nat) (p q : Ty)
    (t : Connection.Tree) :=
  (possible profile names a b t).filter fun pins =>
    decide (Paths.Fits (attached (edges a b) pins) p q)

def planned (profile : Nat → List Nat) (names a b : List Nat) (needs : Edges) (p q : Ty) :
    Option Connection.Tree → List Connection.Tree → Option Placement
  | some tree, _ => some (.pinned (layouts profile names a b p q tree))
  | none, trees =>
    match Forced.extend profile names (edges a b) needs trees with
    | some required => Paths.search profile names (edges a b) required p q
    | none => some (.pinned [])

-- A single root can determine a whole placement only if its slot
-- component reaches every moving vertex.
def walk (linked : Bool) (src needs : Edges) :=
  if linked then schedule src needs else none

private theorem walked {linked src needs t} (hit : walk linked src needs = some t) :
    schedule src needs = some t := by
  unfold walk at hit
  split at hit <;> first | exact hit | contradiction

def search (profile : Nat → List Nat) (names a b : List Nat) (needs : Edges) (p q : Ty) :=
  let src := edges a b
  let linked := Paths.connected src (Connection.vertices src).length
  let tree := walk linked src needs
  planned profile names a b needs p q tree (Forced.groups tree src needs)

variable {needs : Edges} {profile : Nat → List Nat} {names a b ys : List Nat} {p q : Ty}
  {ps : Placement}

theorem count (profile names a b p q tree) :
    (layouts profile names a b p q tree).length ≤ (Connection.vertices (edges a b)).length :=
  Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (List.length_filter_le ..)
    (Connection.size _ tree))

private theorem valid_at (valid : Action.Valid a b names) (perm : names.Perm ys) :
    Action.Valid a b ys := by
  obtain ⟨na,nb,len,l,r,nd⟩ := valid
  rw [perm.length_eq] at l r
  exact ⟨na,nb,len,l,r,perm.nodup nd⟩

private theorem checked (ok : search profile names a b needs p q = some ps)
    (valid : Action.Valid a b names) (order : Placement.Allowed profile names ps ys) :
    ren (move (Action.project (edges a b) ys)) id p = q ∨
    ren (move (Action.project (edges b a) ys)) id q = p := by
  rw [Action.edges_reverse a b,Action.project_reverse]
  dsimp only [search] at ok
  cases hit : walk (Paths.connected (edges a b) (Connection.vertices (edges a b)).length) (edges a b) needs with
  | none =>
    rw [hit,planned] at ok
    split at ok
    · exact ((Paths.allowed_iff (valid_at valid order.1) ok order.1 order.2.1).mp order).2
    · cases ok
      obtain ⟨_,_,_,mem,_⟩ := order
      contradiction
  | some tree =>
    rw [hit,planned,Option.some.injEq] at ok
    subst ps
    change Layouts.Allowed profile names (layouts profile names a b p q tree) ys at order
    obtain ⟨_,_,pins,mem,placed⟩ := order
    rw [layouts,List.mem_filter,decide_eq_true_eq] at mem
    have cover := Connection.covered (List.mem_filter.mp mem.1).1
    rw [Connection.projected cover placed]
    exact mem.2

-- A collapse may be determined only by the second observation.
-- When both directions succeed, Action.agree gives a single body.
def body (a b ys : List Nat) (p q : Ty) : Ty :=
  if ren (move (Action.project (edges a b) ys)) id p = q then
    abstractMotive (Tower.arguments a ys) p
  else abstractMotive (Tower.arguments b ys) q

theorem applied (ok : search profile names a b needs p q = some ps)
    (valid : Action.Valid a b names) (order : Placement.Allowed profile names ps ys) :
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
    exact ⟨.inr rfl,(Action.substituted atOrder.symm q).trans ((checked ok valid order).resolve_left miss),
      inst_abstractMotive ..⟩

-- The only admitted body explains both inputs and is canonical at
-- at least one. Capturing both roles as ambient copies is insufficient.
theorem body_iff (ok : search profile names a b needs p q = some ps)
    (valid : Action.Valid a b names) (order : Placement.Allowed profile names ps ys) (t : Ty) :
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
-- search cannot omit any such order when it commits.
theorem allowed_iff (found : ∀ e ∈ needs, e ∈ observations p q)
    (ok : search profile names a b needs p q = some ps)
    (valid : Action.Valid a b names) (hp : normal p = p) (hq : normal q = q) :
    Placement.Allowed profile names ps ys ↔
      names.Perm ys ∧ names.map profile = ys.map profile ∧
      (Matches a b ys p q ∨ Matches b a ys q p) := by
  constructor
  · intro order
    refine ⟨order.1,order.2.1,?_⟩
    have shape := valid_at valid order.1
    rcases checked ok valid order with fw | bw
    · left; rw [Matches,Action.substituted shape,fw,hq]
    · right; rw [Matches,Action.substituted shape.symm,bw,hp]
  · rintro ⟨perm,labels,matchAt⟩
    have shape := valid_at valid perm
    have facts := Action.demanded shape hp hq matchAt
    have sub : needs ⊆ Action.project (edges a b) ys := fun _ h => facts (found _ h)
    have fit : Paths.Fits (Action.project (edges a b) ys) p q := by
      rcases matchAt with left | right
      · rw [Matches,Action.substituted shape,normal_ren,hp] at left
        exact .inl left
      · rw [Matches,Action.substituted shape.symm,normal_ren,hq,
          Action.edges_reverse,Action.project_reverse] at right
        exact .inr right
    dsimp only [search] at ok
    cases hit : walk (Paths.connected (edges a b) (Connection.vertices (edges a b)).length) (edges a b) needs with
    | none =>
      rw [hit,planned] at ok
      have extend := Forced.extend_iff (needs:=needs) (Action.bijective valid)
        valid.2.2.2.2.2 perm labels
      obtain ⟨required,done,keep⟩ := extend.mpr sub
      rw [done] at ok
      exact (Paths.allowed_iff shape ok perm labels).mpr ⟨keep,fit⟩
    | some tree =>
      rw [hit,planned,Option.some.injEq] at ok
      subst ps
      obtain ⟨pins,mem,placed⟩ := Connection.complete (walked hit) (Action.bijective valid)
        shape.2.2.2.2.2 sub
      have coverage := Connection.covered mem
      have can : pins ∈ possible profile names a b tree :=
        List.mem_filter.mpr ⟨mem,(OrderCode.pin_iff valid.2.2.2.2.2 coverage.1).mpr
          ⟨ys,perm,labels,placed⟩⟩
      refine ⟨perm,labels,pins,?_,placed⟩
      rw [layouts,List.mem_filter,decide_eq_true_eq]
      exact ⟨can,Connection.projected coverage placed ▸ fit⟩

structure Change where
  other : List Nat
  target : Ty
  needs : Edges
  placement : Placement

abbrev Change.Valid (c : Change) (ds : List Tower.Field) (a names : List Nat)
    (profile : Nat → List Nat) (p : Ty) :=
  Tower.samples ds = [a,c.other] ∧ Action.Valid a c.other names ∧ a ≠ c.other ∧
  (∀ e ∈ c.needs, e ∈ observations p c.target) ∧
  search profile names a c.other c.needs p c.target = some c.placement

#print axioms count
#print axioms allowed_iff
#print axioms applied
#print axioms body_iff
end No.Pattern.Rename

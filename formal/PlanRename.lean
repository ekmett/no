import PlanObserved

/- A connected set of constraints can enumerate the possible root
   positions. A complete component cover needs only a permutation of rows.
   Both recover the same typed criterion and canonical body. -/
namespace No.Pattern.Rename
open Index
open Action (Edges edges move observations)

-- A complete path cover can share a permutation of whole components.
-- When the cover is incomplete, a single tree may already determine
-- everything the two payloads can observe.
private def choose (direct : Bool) (profile : Nat → List Nat) (names : List Nat)
    (src needs : Edges) (p q : Ty) (rows : List (List (Forced.Trial profile names))) :
    Option Placement :=
  if direct then Observed.search src needs p q rows else
    match Forced.extendWith src needs rows with
    | none => some (.pinned (.fixed [[]]))
    | some required =>
      if required.length < src.length then Observed.search src needs p q rows
      else Paths.search profile names src required p q

def planned (profile : Nat → List Nat) (names a b : List Nat) (needs : Edges) (p q : Ty)
    (tree : Option Connection.Tree) (trees : List Connection.Tree) :=
  let src := edges a b
  let checked := Forced.samples profile names src needs (tree.elim trees (· :: []))
  choose tree.isSome profile names src needs p q checked

-- Prefer the existing connected walk when a single root can reach
-- every moving vertex.
def walk (linked : Bool) (src needs : Edges) :=
  if linked then Connection.schedule src needs else none

def search (profile : Nat → List Nat) (names a b : List Nat) (needs : Edges) (p q : Ty) :=
  let src := edges a b
  let linked := Paths.connected src (Connection.vertices src).length
  let tree := walk linked src needs
  planned profile names a b needs p q tree (Forced.groups tree src needs)

variable {needs : Edges} {profile : Nat → List Nat} {names a b ys : List Nat} {p q : Ty}
  {ps : Placement}

private theorem valid_at (valid : Action.Valid a b names) (perm : names.Perm ys) :
    Action.Valid a b ys := by
  obtain ⟨na,nb,len,l,r,nd⟩ := valid
  rw [perm.length_eq] at l r
  exact ⟨na,nb,len,l,r,perm.nodup nd⟩

private theorem sound {direct} {rows : List (List (Forced.Trial profile names))}
    (ok : choose direct profile names (edges a b) needs p q rows = some ps)
    (valid : Action.Valid a b names) (order : Placement.Allowed profile names ps ys) :
    Paths.Fits (Action.project (edges a b) ys) p q := by
  unfold choose at ok
  split at ok
  · exact Observed.sound ok valid order
  split at ok
  · cases ok
    obtain ⟨_,_,all⟩ := order
    obtain ⟨_,mem,_⟩ := all [] List.mem_cons_self
    contradiction
  split at ok
  · exact Observed.sound ok valid order
  exact ((Paths.allowed_iff (valid_at valid order.1) ok order.1 order.2.1).mp order).2

private theorem checked (ok : search profile names a b needs p q = some ps)
    (valid : Action.Valid a b names) (order : Placement.Allowed profile names ps ys) :
    ren (move (Action.project (edges a b) ys)) id p = q ∨
    ren (move (Action.project (edges b a) ys)) id q = p := by
  rw [Action.edges_reverse a b,Action.project_reverse]
  dsimp only [search,planned] at ok
  exact sound ok valid order

private theorem complete {direct ts}
    (ok : choose direct profile names (edges a b) needs p q
      (Forced.samples profile names (edges a b) needs ts) = some ps)
    (valid : Action.Valid a b names) (perm : names.Perm ys)
    (labels : names.map profile = ys.map profile) (sub : needs ⊆ Action.project (edges a b) ys)
    (fit : Paths.Fits (Action.project (edges a b) ys) p q) :
    Placement.Allowed profile names ps ys := by
  have supported := Forced.sampled (Action.bijective valid) valid.2.2.2.2.2 perm labels sub ts
  unfold choose at ok
  split at ok
  · exact Observed.complete ok valid perm labels supported fit
  obtain ⟨required,done,keep⟩ := Forced.extended valid.2.2.2.2.2 perm labels sub supported
  rw [done] at ok
  dsimp only at ok
  split at ok
  · exact Observed.complete ok valid perm labels supported fit
  exact (Paths.allowed_iff (valid_at valid perm) ok perm labels).mpr ⟨keep,fit⟩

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
    dsimp only [search,planned] at ok
    exact complete ok valid perm labels sub fit

structure Change where
  other : List Nat
  target : Ty
  needs : Edges
  -- Check the original search result. Ranking may use a smaller matrix
  -- with exactly the same placements, prepared once during recognition.
  source : Placement
  placement : Placement
  same : ∀ profile xs ys, Placement.Allowed profile xs placement ys ↔
    Placement.Allowed profile xs source ys

abbrev Change.Valid (c : Change) (ds : List Tower.Field) (a names : List Nat)
    (profile : Nat → List Nat) (p : Ty) :=
  Tower.samples ds = [a,c.other] ∧ Action.Valid a c.other names ∧ a ≠ c.other ∧
  (∀ e ∈ c.needs, e ∈ observations p c.target) ∧
  search profile names a c.other c.needs p c.target = some c.source

#print axioms allowed_iff
#print axioms applied
#print axioms body_iff
end No.Pattern.Rename

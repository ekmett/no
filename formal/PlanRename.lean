import PlanStability
import PlanOrder

/- Two observations of one family can determine a pair of lexical
   names. Compare where each name occurs, then check the actual
   renaming of the complete types in both directions. -/
namespace No.Pattern.Rename
open Index
open OrderCode (Orientation)

-- One differing coordinate replaces x by y. When both coordinates
-- occur in the first tuple, exchanging them also sends y back to x.
def action (both : Bool) (x y i : Nat) :=
  if i = x then y else if both ∧ i = y then x else i

abbrev image (both : Bool) (x y : Nat) := ren (action both x y) id

-- Preserve the syntax tree, marking every free occurrence of i.
-- Renaming lifts over binders and leaves their local names untouched.
def mark (i n : Nat) := if i = n then 0 else 1

abbrev changes (i : Nat) (p q : Ty) := ren (mark i) id p ≠ ren (mark i) id q

abbrev Evidence (both : Bool) (p q : Ty) (x y : Nat) :=
  x ≠ y ∧ changes x p q ∧ changes y p q ∧
    image both x y p = q ∧ image both y x q = p

def endpoints (both : Bool) (names : List Nat) (p q : Ty) : Option (Nat × Nat) := do
  let [x,y] := names.filter fun i => decide (changes i p q) | failure
  if Evidence both p q x y then some (x,y)
  else if Evidence both p q y x then some (y,x)
  else none

variable {names a b zs : List Nat} {p q : Ty} {i j x y u v : Nat} {both : Bool}

theorem endpoints_sound (ok : endpoints both names p q = some (x,y)) : Evidence both p q x y := by
  unfold endpoints at ok
  split at ok <;> try contradiction
  split at ok
  · cases ok; assumption
  · split at ok <;> try contradiction
    cases ok; assumption

theorem flip (e : Evidence both p q x y) : Evidence both q p y x := by
  obtain ⟨xy,l,r,fw,bw⟩ := e
  exact ⟨xy.symm,r.symm,l.symm,bw,fw⟩

theorem symmetric (x y : Nat) : action true x y = action true y x := by
  funext i
  simp [action]
  grind

theorem orient (e : Evidence both p q x y) (order : Orientation both x y u v) :
    Evidence both p q u v := by
  rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact e
  · obtain ⟨xy,l,r,fw,bw⟩ := e
    exact ⟨xy.symm,r,l,by simpa only [image,symmetric] using fw,
      by simpa only [image,symmetric] using bw⟩

private theorem endpoint (seen : changes i p q) (ok : image both u v p = q) :
    u = i ∨ v = i := by
  apply Decidable.byContradiction
  intro outside
  have keep : mark i ∘ action both u v = mark i := by
    funext n
    simp only [Function.comp_apply,action,mark]
    grind
  apply seen
  rw [← ok]
  unfold image ren
  rw [renAll_comp,keep]
  rfl

theorem visible (e : Evidence both p q x y) (nd : names.Nodup)
    (l : x ∈ names) (r : y ∈ names) :
    (names.filter fun i => decide (changes i p q)).Perm [x,y] := by
  obtain ⟨xy,left,right,fw,_⟩ := e
  have distinct : [x,y].Nodup := by simp [xy]
  apply List.perm_iff_count.mpr
  intro n
  have hit : n ∈ names ∧ changes n p q ↔ n = x ∨ n = y := by
    constructor
    · intro h
      simpa [eq_comm] using endpoint h.2 fw
    · rintro (rfl|rfl) <;> exact ⟨by assumption,by assumption⟩
  have unique : (names.filter fun i => decide (changes i p q)).Nodup := List.Pairwise.filter _ nd
  simp only [unique.count,distinct.count,List.mem_filter,decide_eq_true_eq,
    List.mem_cons,List.not_mem_nil,or_false,hit]

-- One direction of specialization already forces the endpoints. The
-- opposite placement works exactly when the tuple exchanges both.
theorem forced (e : Evidence both p q x y) :
    image both u v p = q ↔ Orientation both x y u v := by
  constructor
  · intro hit
    obtain ⟨ne,left,right,_,back⟩ := e
    rcases endpoint left hit with rfl | rfl <;>
      rcases endpoint right hit with rfl | rfl <;> try contradiction
    · exact .inl ⟨rfl,rfl⟩
    · refine .inr ⟨?_,rfl,rfl⟩
      cases both with
      | true => rfl
      | false =>
        have idem : action false u v ∘ action false u v = action false u v := by
          funext n
          simp [action]
          grind
        have again : image false u v (image false u v p) = image false u v p := by
          unfold image ren
          rw [renAll_comp,idem]; rfl
        rw [hit] at again
        exact False.elim (left (congrArg (ren _ _) (back.symm.trans again)))
  · exact fun h => (orient e h).2.2.2.1


-- The same action is used on declared slots and on their lexical
-- occupants. In a transposition either endpoint can be placed first.
abbrev Replaces (both : Bool) (a b : List Nat) (i j : Nat) :=
  i ≠ j ∧ i ∈ a ∧ (both = true ↔ j ∈ a) ∧ b = a.map (action both i j)

def positions (a b : List Nat) : Option (Nat × Nat × Bool) := do
  let (i,j) ← (a.zip b).find? fun t => t.1 != t.2
  let both := a.contains j
  guard (Replaces both a b i j)
  return (i,j,both)

private theorem project (edge : Replaces both a b i j) (nd : zs.Nodup)
    (left : zs[i]? = some x) (right : zs[j]? = some y) :
    Tower.arguments b zs = (Tower.arguments a zs).map (action both x y) := by
  obtain ⟨ne,attached,other,rfl⟩ := edge
  clear attached other
  have hi := (List.getElem?_eq_some_iff.mp left).choose
  have hj := (List.getElem?_eq_some_iff.mp right).choose
  have xy : x ≠ y := by
    rintro rfl
    exact ne (List.getElem?_inj hi nd (left.trans right.symm))
  have step (k : Nat) :
      zs[action both i j k]? = zs[k]?.map (action both x y) := by
    by_cases lhs : k = i
    · subst k; simp [action,left,right]
    by_cases rhs : k = j
    · subst k; cases both <;> simp [action,left,right,ne.symm,xy.symm]
    have keep : action both i j k = k := by simp [action,lhs,rhs]
    rw [keep]
    cases hit : zs[k]? with
    | none => rfl
    | some n =>
      have nx : n ≠ x := by rintro rfl; exact lhs (List.getElem?_inj hi nd (left.trans hit.symm)).symm
      have ny : n ≠ y := by rintro rfl; exact rhs (List.getElem?_inj hj nd (right.trans hit.symm)).symm
      simp [action,nx,ny]
  induction a with
  | nil => rfl
  | cons k ks ih =>
    unfold Tower.arguments at *
    simp only [List.map_cons,List.filterMap_cons,ih,step]
    cases zs[k]? <;> rfl

private theorem present (nd : zs.Nodup) (hit : zs[i]? = some x) :
    x ∈ Tower.arguments a zs ↔ i ∈ a := by
  constructor
  · intro seen
    obtain ⟨j,mem,row⟩ := List.mem_filterMap.mp seen
    have eq := List.getElem?_inj (List.getElem?_eq_some_iff.mp hit).choose nd
      (hit.trans row.symm)
    exact eq ▸ mem
  · exact fun mem => List.mem_filterMap.mpr ⟨i,mem,hit⟩

private theorem outside (edge : Replaces both a b i j) (nd : zs.Nodup)
    (left : zs[i]? = some x) (right : zs[j]? = some y) :
    ∀ n, n ∉ Tower.arguments a zs → action both x y n = n := by
  intro n other
  have hx := (present nd left).mpr edge.2.1
  have hy := edge.2.2.1.trans (present nd right).symm
  unfold action
  grind

theorem substituted (edge : Replaces both a b i j) (nd : zs.Nodup)
    (left : zs[i]? = some x) (right : zs[j]? = some y) (p : Ty) :
    instMany (abstractMotive (Tower.arguments a zs) p)
      ((Tower.arguments b zs).map Ix.var) = image both x y p := by
  rw [project edge nd left right]
  exact inst_abstract_renamed _ _ (outside edge nd left right)

theorem forced_at (e : Evidence both p q x y) (normalP : normal p = p)
    (edge : Replaces both a b i j) (nd : zs.Nodup)
    (left : zs[i]? = some u) (right : zs[j]? = some v) :
    normal (instMany (abstractMotive (Tower.arguments a zs) p)
      ((Tower.arguments b zs).map Ix.var)) = q ↔ Orientation both x y u v := by
  rw [substituted edge nd left right,image,normal_ren,normalP]
  exact forced e

-- Starting at either typed observation reconstructs the same body.
theorem agree (e : Evidence both p q x y) (edge : Replaces both a b i j)
    (nd : zs.Nodup) (left : zs[i]? = some x) (right : zs[j]? = some y) :
    abstractMotive (Tower.arguments a zs) p = abstractMotive (Tower.arguments b zs) q := by
  obtain ⟨xy,_,_,fw,bw⟩ := e
  have hy := edge.2.2.1.trans (present nd right).symm
  rw [project edge nd left right,← fw]
  symm
  apply abstractMotive_reindex (g:=action both y x) (outside edge nd left right)
  · intro n mem
    unfold action
    grind
  · intro n
    unfold action
    grind
  · change image both y x (image both x y p) = p
    rw [fw,bw]

structure Change where
  other : List Nat
  target : Ty
  i : Nat
  j : Nat
  x : Nat
  y : Nat
  both : Bool

abbrev Change.Valid (c : Change) (ds : List Tower.Field) (a names : List Nat) (p : Ty) :=
  Tower.samples ds = [a,c.other] ∧ Replaces c.both a c.other c.i c.j ∧
  Evidence c.both p c.target c.x c.y ∧ names[c.i]? = some c.x ∧ names[c.j]? = some c.y

-- Both names occur in both types, under an intervening binder.
#guard endpoints true [3,9] (.pi .one (.ne (.var 4) (.var 10)))
  (.pi .one (.ne (.var 10) (.var 4))) == some (3,9)
#guard endpoints false [0,3,9] (.pi .one (.ne (.var 0) (.var 4)))
  (.pi .one (.ne (.var 0) (.var 10))) == some (3,9)
#guard (endpoints false [0,3,9] (.ne (.var 3) (.var 9)) (.ne (.var 9) (.var 9))).isNone

#print axioms substituted
#print axioms forced_at
#print axioms agree

#print axioms endpoints_sound
#print axioms visible
#print axioms forced
end No.Pattern.Rename

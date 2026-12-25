import Std

/- Persistent environments in src/core/nbe.rs. The list is the chain of
   tail pointers. A tree has exactly the root and two subtree pointers
   reached during lookup. Stored weights are natural numbers. -/
namespace No.Skew

inductive Tree (α : Type) where
  | leaf (x : α)
  | node (size : Nat) (x : α) (l r : Tree α)

variable {α : Type}

def weight : Tree α → Nat
  | .leaf _ => 1
  | .node n _ _ _ => n

def flatten : Tree α → List α
  | .leaf x => [x]
  | .node _ x l r => x :: (flatten l ++ flatten r)

inductive Valid : Tree α → Prop where
  | leaf : Valid (.leaf x)
  | node : Valid l → Valid r → weight l = weight r →
      Valid (.node (2 * weight l + 1) x l r)

theorem size {t : Tree α} (h : Valid t) : (flatten t).length = weight t := by
  induction h <;> simp_all [flatten,weight] <;> omega

def seek : Tree α → Nat → Option α
  | .leaf x, 0 | .node _ x _ _, 0 => some x
  | .leaf _, _+1 => none
  | .node n _ l r, i+1 => if i < n/2 then seek l i else seek r (i-n/2)

theorem seek_iff {t : Tree α} (h : Valid t) (i : Nat) :
    seek t i = (flatten t)[i]? := by
  induction h generalizing i with
  | leaf => cases i <;> simp [seek,flatten]
  | @node l r x left right eq il ir =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [seek,flatten,List.getElem?_cons_succ,il,ir]
      have half : (2 * weight l + 1) / 2 = (flatten l).length := by rw [size left]; omega
      rw [half]
      split
      · exact (List.getElem?_append_left (by assumption)).symm
      · exact (List.getElem?_append_right (by omega)).symm

abbrev Env (α : Type) := List (Tree α)
def image (e : Env α) := e.flatMap flatten

def cons (x : α) : Env α → Env α
  | a::b::ts =>
    if weight a = weight b then .node (2*weight a+1) x a b :: ts
    else .leaf x :: a::b::ts
  | ts => .leaf x :: ts

theorem image_cons (x : α) (e : Env α) :
    image (cons x e) = x :: image e := by
  rcases e with _|⟨a,_|⟨b,ts⟩⟩
  · rfl
  · rfl
  rw [cons]
  split <;> simp [image,flatten]

def Good (e : Env α) := ∀ t ∈ e, Valid t

theorem good_cons (x : α) {e} (h : Good e) : Good (cons x e) := by
  rcases e with _|⟨a,_|⟨b,ts⟩⟩
  · simp [Good,cons,Valid.leaf]
  · simp [Good,cons,Valid.leaf] at *
    exact h
  simp only [Good,List.forall_mem_cons] at h
  rw [cons]
  split
  · rename_i eq
    exact List.forall_mem_cons.mpr ⟨.node h.1 h.2.1 eq,h.2.2⟩
  · exact List.forall_mem_cons.mpr ⟨.leaf,List.forall_mem_cons.mpr
      ⟨h.1,List.forall_mem_cons.mpr h.2⟩⟩

-- The empty forest is the identity substitution on ambient levels.
def lookup (base : Nat) (rigid : Nat → α) : Env α → Nat → Option α
  | [], i => if i < base then some (rigid (base - 1 - i)) else none
  | t::ts, i =>
    if i < weight t then seek t i else lookup base rigid ts (i-weight t)

def levelAt (base : Nat) (rigid : Nat → α) (i : Nat) :=
  if i < base then some (rigid (base - 1 - i)) else none

theorem lookup_iff (base : Nat) (rigid : Nat → α) {e : Env α} (h : Good e) (i : Nat) :
    lookup base rigid e i =
    if i < (image e).length then (image e)[i]?
    else levelAt base rigid (i - (image e).length) := by
  induction e generalizing i with
  | nil => simp [lookup,image,levelAt]
  | cons t ts ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp h
    have head := size ok
    rw [lookup]
    change _ = if i < (flatten t ++ image ts).length then (flatten t ++ image ts)[i]?
      else levelAt base rigid (i - (flatten t ++ image ts).length)
    rw [List.length_append,← head]
    split
    · rw [seek_iff ok,if_pos (by omega), List.getElem?_append_left (by omega)]
    · rw [ih rest,List.getElem?_append_right (by omega),Nat.sub_sub]
      split <;> split <;> first | rfl | omega

theorem lookup_cons (base : Nat) (rigid : Nat → α) {e} (h : Good e) (x : α) (i : Nat) :
    lookup base rigid (cons x e) (i+1) = lookup base rigid e i := by
  rw [lookup_iff base rigid (good_cons x h),lookup_iff base rigid h,image_cons]
  simp

theorem lookup_zero (base : Nat) (rigid : Nat → α) {e} (h : Good e) (x : α) :
    lookup base rigid (cons x e) 0 = some x := by
  rw [lookup_iff base rigid (good_cons x h),image_cons]
  simp

theorem capture {d i : Nat} (ok : i < d) (extra : Nat) :
    (lookup d id [] i).bind (levelAt (d+extra) id) = some (i+extra) := by
  simp only [lookup,ok,if_true,id_eq,Option.bind_some,levelAt]
  split <;> simp_all <;> omega

#print axioms capture
#print axioms lookup_cons
#print axioms lookup_zero
#print axioms seek_iff
#print axioms image_cons
#print axioms good_cons
#print axioms lookup_iff
end No.Skew

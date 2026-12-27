import OpenLawBranches
import OpenLawGeneralize
import OpenLawTemplateLabels
import OpenLawAssembly
import PermutationRows

/- Every leaf has one checked neutral form. Its local addresses vary
   by one independent permutation unless the source fixed the term.
   Both arms of a pair use the same complete telescope. -/
namespace No.OpenLaw.Template
set_option autoImplicit false
open Explicit (Raw)
open PermutationRelation (Row Allowed)

abbrev Orders := List (List Nat)

inductive Grid where
  | leaf (shape : Template) (pin : Option (List Nat))
  | pair (left right : Grid)

namespace Grid

inductive Typed {q : Request} (s : Service q) : Grid → Raw → Prop where
  | leaf {a p pin} : Template.Typed s p a → Typed s (.leaf p pin) a
  | pair {l r a b} : Typed s l a → Typed s r b → Typed s (.pair l r) (.both a b)

def rows (tys : List Raw) : Grid → List (Row Raw)
  | .leaf p pin => [⟨tys,p.demand,pin⟩]
  | .pair l r => rows tys l ++ rows tys r

def count : Grid → Nat
  | .leaf .. => 1
  | .pair l r => l.count + r.count

def atPath : Grid → Path → Option (Nat × Template)
  | .leaf p _,[] => some (0,p)
  | .pair l _,true::ps => l.atPath ps
  | .pair l r,false::ps => (r.atPath ps).map fun k => (l.count+k.1,k.2)
  | _,_ => none

def consume (vs : List Nat) : Grid → Orders → Option (Raw × Orders)
  | .leaf p _,j::js => return (← p.fill vs j,js)
  | .pair l r,js => do
    let (x,rest) ← consume vs l js
    let (y,tail) ← consume vs r rest
    return (.pair x y,tail)
  | _,_ => none

def construct (g : Grid) (vs : List Nat) (js : Orders) : Option Raw := do
  let (t,[]) ← consume vs g js | failure
  return t

def read (vs : List Nat) : Grid → Raw → Option Orders
  | .leaf p _,t => return [← p.read vs t]
  | .pair l r,.pair x y => return (← read vs l x) ++ (← read vs r y)
  | _,_ => none

theorem row_count (tys : List Raw) (g : Grid) : (rows tys g).length = g.count := by
  induction g <;> simp_all [count,rows]

variable {q : Request} {s : Service q} {a x : Raw} {g : Grid}
    {vs : List Nat} {js : Orders} {path : Path} {i : Nat} {p : Template}

theorem read_count (h : read vs g x = some js) : js.length = g.count := by
  induction g generalizing x js with
  | leaf =>
    simp [read,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,rfl⟩ := h
    rfl
  | pair l r hl hr =>
    cases x <;> try contradiction
    simp [read,Option.bind_eq_some_iff] at h
    obtain ⟨_,left,_,right,rfl⟩ := h
    rw [List.length_append,hl left,hr right,count]

theorem consume_read (nd : vs.Nodup) (h : read vs g x = some js) (tail : Orders) :
    consume vs g (js ++ tail) = some (x,tail) := by
  induction g generalizing x js tail with
  | leaf =>
    simp [read,Option.bind_eq_some_iff] at h
    obtain ⟨_,k,rfl⟩ := h
    simp [consume,(fill_iff nd).mpr k]
  | pair l r hl hr =>
    cases x <;> try contradiction
    simp [read,Option.bind_eq_some_iff] at h
    obtain ⟨_,left,_,right,rfl⟩ := h
    simp [consume,hl left,hr right]

theorem port (nd : vs.Nodup) (h : read vs g x = some js)
    (row : g.atPath path = some (i,p)) :
    ∃ j y, js[i]? = some j ∧ OpenLaw.select path x = some y ∧ p.fill vs j = some y := by
  induction g generalizing x js i path with
  | leaf =>
    cases path <;> try contradiction
    cases row
    simp [read,Option.bind_eq_some_iff] at h
    obtain ⟨_,k,rfl⟩ := h
    exact ⟨_,_,rfl,rfl,(fill_iff nd).mpr k⟩
  | pair l r hl hr =>
    cases x <;> try contradiction
    simp [read,Option.bind_eq_some_iff] at h
    obtain ⟨us,left,zs,right,rfl⟩ := h
    cases path with
    | nil => contradiction
    | cons side rest =>
      cases side
      · simp [atPath] at row
        obtain ⟨j,hj,rfl⟩ := row
        obtain ⟨k,y,hit,yes,atY⟩ := hr right hj
        refine ⟨k,y,?_,yes,atY⟩
        rw [← read_count left,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
        exact hit
      · obtain ⟨j,y,hit,yes,atY⟩ := hl left row
        exact ⟨j,y,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit],
          yes,atY⟩

-- The result occupies an initial segment. Any further rows fix
-- literal operands of equations and are checked independently.
theorem split_allowed {rs ts : List (Row Raw)} (h : Allowed (rs ++ ts) js) :
    ∃ xs ys, js = xs ++ ys ∧ Allowed rs xs ∧ Allowed ts ys := by
  induction rs generalizing js with
  | nil => exact ⟨[],_,rfl,.nil,h⟩
  | cons r rs ih =>
    cases h with
    | cons first tail =>
      obtain ⟨_,_,rfl,u,v⟩ := ih tail
      exact ⟨_::_,_,rfl,.cons first u,v⟩

theorem realized (ok : Typed s g a) (fit : Allowed (rows (supply s.binders) g) js) :
    ∃ t, read (slots s.binders) g t = some js ∧ s.Branch a t := by
  induction ok generalizing js with
  | leaf typed =>
    cases fit with
    | cons step rest =>
      cases rest
      obtain ⟨x,_,h,_,proof⟩ := typed.filled step.1
      exact ⟨x,by simp [read,h],proof⟩
  | pair _ _ hl hr =>
    obtain ⟨_,_,rfl,a,b⟩ := split_allowed fit
    obtain ⟨x,k,l⟩ := hl a
    obtain ⟨y,m,r⟩ := hr b
    exact ⟨.pair x y,by simp [read,k,m],l.pair r⟩

theorem construct_read (nd : vs.Nodup) (h : read vs g x = some js) :
    g.construct vs js = some x := by
  have inv := consume_read nd h []
  rw [List.append_nil] at inv
  simp [construct,inv]

#print axioms port
#print axioms realized
#print axioms construct_read
structure Prepared {q : Request} (s : Service q) (a : Raw) where
  grid : Grid
  typed : Typed s grid a
  measure : Index.Dimensions.Dim
  remaining : Nat

private def prepareLeaf (s : Service q) (a x : Raw) (known : s.Branch a x)
    (pinned : Bool) (fuel : Nat) : Option (Prepared s a) := do
  let (e,left) ← capture s a x known fuel
  return ⟨.leaf e.shape (if pinned then some e.order else none),.leaf e.typed,
    EventText.CoreReduct.dimensions x,left⟩

private def join (left : Prepared s a) {b : Raw} (right : Prepared s b) :
    Prepared s (.both a b) :=
  ⟨.pair left.grid right.grid,.pair left.typed right.typed,
    Index.Dimensions.join left.measure right.measure,right.remaining⟩

private theorem given {x} (h : Need.Valid s (.fixed x) a) : s.Branch a x := by
  cases h; assumption

private theorem subgoals {l r a b} (h : Need.Valid s (.both l r) (.both a b)) :
    Need.Valid s l a ∧ Need.Valid s r b := by
  cases h; exact ⟨by assumption,by assumption⟩

def schedule (s : Service q) : Nat → (n : Need) → (a : Raw) → n.Valid s a → Nat →
    Option (Prepared s a)
  | 0,_,_,_,_ | _,_,_,_,0 => failure
  | _+1,.fixed x,a,h,fuel+1 => prepareLeaf s a x (given h) true fuel
  | d+1,.free,.both a b,_,fuel+1 => do
    let l ← schedule s d .free a .free fuel
    join l <$> schedule s d .free b .free l.remaining
  | d+1,.both x y,.both a b,h,fuel+1 => do
    let l ← schedule s d x a (subgoals h).1 fuel
    join l <$> schedule s d y b (subgoals h).2 l.remaining
  | _+1,.free,a,_,fuel+1 => do
    let (x,rest) ← Branches.representative s a fuel
    prepareLeaf s a x.val x.property false rest
  | _,_,_,_,_ => failure

#print axioms schedule
end Grid
end No.OpenLaw.Template

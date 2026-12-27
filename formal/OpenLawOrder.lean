import OpenLawGrid
import OpenLawFocus

namespace No.OpenLaw.Template
set_option autoImplicit false
open Explicit (Raw)
open PermutationRelation (Row Allowed)
open Related (Batch Side Test Entry)

variable {q : Request} {s : Service q}

structure Pin where
  row : Row Raw
  order : List Nat
  only : ∀ js, row.Allows js → js = order

structure Tests {q : Request} {s : Service q} (g : Grid) (b : Batch s) where
  pins : List Pin
  tests : List PermutationRelation.Observation
  exact : ∀ {x js}, Grid.read (slots s.binders) g x = some js →
    ((∀ t ∈ tests, t.Agrees (js ++ pins.map Pin.order)) ↔
      ∀ e ∈ b.reversed, e.2.Agrees x)

open PermutationRelation (Endpoint)
open Eliminators (instantiate variables)
open EventText.CoreReduct (visit)

variable {g : Grid} {a t : Raw}

private structure Column (g : Grid) {a t : Raw} (e : Side s a t) (previous : Nat) where
  shape : Template
  endpoint : Endpoint
  more : List Pin
  left : Nat
  exact : ∀ {body js} (front tail : Orders), front.length = previous →
    Grid.read (slots s.binders) g body = some js →
    ∃ order value, (js ++ (front ++ more.map Pin.order ++ tail))[endpoint.row]? = some order ∧
      shape.fill endpoint.labels order = some value ∧ e.run body = some value

-- Pay for traversing fixed terms with a variable substitution before
-- any of them are materialized. A hole is one variable node.
private def reserve (unit : Nat) : Template → Nat → Option Nat
  | .hole _,fuel => do guard (unit ≤ fuel); return fuel-unit
  | .fixed x,fuel => do
    let n := fuel/unit
    let left ← visit x n
    return fuel-unit*(n-left)
  | .proj _ p,fuel => do guard (unit ≤ fuel); reserve unit p (fuel-unit)
  | .app f x,fuel => do guard (unit ≤ fuel); reserve unit x (← reserve unit f (fuel-unit))

private def locate (g : Grid) (e : Side s a t) (previous fuel : Nat) :
    Option (Column g e previous) := do
  let n := s.binders.length
  let width := g.count
  let cost := width*(1+(e.path.getD []).length) + (n+1)*(n+1) + previous+1
  guard (cost ≤ fuel)
  let balance := fuel - cost
  match e with
  | .selected c =>
    let ⟨(i,p),atRow⟩ ← (g.atPath c.path).attach
    let left ← reserve (8+2*n) p balance
    return ⟨pattern c.args p,⟨i,labels s.binders c.args⟩,[],left,by
      intro x js front tail _ read
      obtain ⟨j,y,hit,chosen,entered⟩ := Grid.port (slots_distinct _) read atRow
      refine ⟨j,_,?_,renamed c.slots entered,by simp [Side.run,chosen]⟩
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit]⟩
  | .constant proof _ =>
    let ⟨(v,rest),found⟩ ← (capture s a t proof balance).attach
    let left ← reserve (8+2*n) v.shape rest
    let row : Row Raw := ⟨supply s.binders,v.shape.demand,some v.order⟩
    let literal : Pin := ⟨row,v.order,fun _ h => h.2 _ rfl⟩
    let args := variables s.binders.length 0
    return ⟨pattern args v.shape,⟨width+previous,labels s.binders args⟩,[literal],left,by
      intro x js front tail len read
      have used := renamed (args:=args) (bs:=s.binders) (.refl _) (captured found).1
      rw [original_variables proof.1] at used
      refine ⟨v.order,t,?_,used,rfl⟩
      change (js ++ (front ++ [v.order] ++ tail))[g.count+previous]? = some v.order
      rw [← Grid.read_count read,← len,List.append_assoc front,List.getElem?_append_right
        (Nat.le_add_right _ _),Nat.add_sub_cancel_left,List.getElem?_append_right (Nat.le_refl _)]
      simp⟩

private theorem join_iff {j : Orders} {c : Claim} {test : Test s c}
    {l r : Endpoint} {p : Template} {body : Raw}
    (left : ∃ u x, j[l.row]? = some u ∧ p.fill l.labels u = some x ∧
      test.left.run body = some x)
    (right : ∃ v y, j[r.row]? = some v ∧ p.fill r.labels v = some y ∧
      test.right.run body = some y) :
    PermutationRelation.Observation.Agrees ⟨l,r⟩ j ↔ test.Agrees body := by
  obtain ⟨u,x,h1,f1,e1⟩ := left
  obtain ⟨v,y,h2,f2,e2⟩ := right
  simp [PermutationRelation.Observation.Agrees,Test.Agrees,h1,h2,e1,e2]
  rw [eq_comm (a:=y),same_iff f1 f2]

private structure Acc where
  pins : List Pin
  tests : List PermutationRelation.Observation
  left : Nat

private def Consistent (g : Grid) (es : List (Entry s)) (out : Acc) :=
  ∀ {x js}, Grid.read (slots s.binders) g x = some js → ∀ tail : Orders,
    ((∀ t ∈ out.tests, t.Agrees (js ++ (out.pins.map Pin.order ++ tail))) ↔
      ∀ e ∈ es, e.2.Agrees x)

private def add (g : Grid) (acc : Acc) (e : Entry s) : Option Acc := do
  let n := acc.pins.length
  let l ← locate g e.2.left n acc.left
  let r ← locate g e.2.right (n+l.more.length) l.left
  guard (l.shape = r.shape)
  return ⟨acc.pins ++ l.more ++ r.more,⟨l.endpoint,r.endpoint⟩::acc.tests,r.left⟩

private theorem step {acc out : Acc} {e : Entry s} {es}
    (h : Consistent g es acc) (done : add g acc e = some out) :
    Consistent g (e::es) out := by
  simp [add,Option.bind_eq_some_iff,guard] at done
  obtain ⟨l,_,r,_,eq,rfl⟩ := done
  intro x js read tail
  let before := acc.pins.map Pin.order
  let middle := l.more.map Pin.order
  let after := r.more.map Pin.order
  have left := l.exact before (after ++ tail) (by simp [before]) read
  have right := r.exact (before ++ middle) tail (by simp [before,middle]) read
  rw [eq] at left
  simp only [List.forall_mem_cons,List.map_append,List.append_assoc]
  simp only [before,middle,after,List.append_assoc] at left right
  exact and_congr (join_iff left right) (h read (middle ++ (after ++ tail)))

private theorem all {es prior : List (Entry s)} {acc out : Acc}
    (h : Consistent g prior acc)
    (done : es.foldlM (add g) acc = some out) :
    Consistent g (es.reverse ++ prior) out := by
  induction es generalizing prior acc with
  | nil => cases done; exact h
  | cons e es ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨_,single,rest⟩ := Option.bind_eq_some_iff.mp done
    rw [List.reverse_cons,List.append_assoc]; exact ih (step h single) rest

def tests (g : Grid) (b : Batch s) (fuel : Nat) : Option (Tests g b) := do
  let ⟨out,placed⟩ ← (b.reversed.foldlM (add g) ⟨[],[],fuel⟩).attach
  return ⟨out.pins,out.tests,by
    intro x js read
    have empty : Consistent g ([] : List (Entry s)) ⟨[],[],fuel⟩ := by
      intro body xs h tail
      simp
    simpa using (all empty placed) read []⟩

#print axioms tests
end No.OpenLaw.Template

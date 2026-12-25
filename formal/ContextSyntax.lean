import ContextCursor
import Eliminators

/- Keep every argument, including the hidden LF type supplied to
   ofApp. A reference to a constant or definition is its actual graph
   address, unchanged under weakening. Only bound variables shift. -/
namespace No.Stlc.Hoas.Contextual
open No.Coverage.Schedule.Source (Rows Constant)

inductive Occurs (g : Rows) : Nat → Explicit.Raw → Prop where
  | variableAt : g[i]? = some s!"var {j}" → Occurs g i (.var j)
  | number : g[i]? = some s!"num {n}" → Occurs g i (.num n)
  | global : Constant g name i → Occurs g i (.atom i)
  | definition {name : String} : ty < i → val < i → g[i]? = some s!"def {name} {ty} {val}" →
      Occurs g i (.atom i)
  | lambda : j < i → g[i]? = some s!"lam {j}" → Occurs g j x → Occurs g i (.lam x)
  | apply : Edge g "app" i j k → Occurs g j f → Occurs g k x → Occurs g i (.app f x)

private def leaf (g : Rows) (i : Nat) : Option Explicit.Raw := do
  let row ← g[i]?
  match row.splitOn " " with
  | ["var",slot] =>
    let j ← EventText.number slot
    guard (row = s!"var {j}")
    return .var j
  | ["num",n] =>
    guard (n.length ≤ 4096)
    let v ← n.toNat?
    guard (row = s!"num {v}")
    return .num v
  | ["const",name,t] =>
    let ty ← EventText.number t
    guard (ty < i ∧ row = s!"const {name} {ty}")
    return .atom i
  | ["def",name,t,b] =>
    let ty ← EventText.number t
    let body ← EventText.number b
    guard (ty < i ∧ body < i ∧ row = s!"def {name} {ty} {body}")
    return .atom i
  | _ => failure

private theorem leaf_ok {g i t} (hit : leaf g i = some t) : Occurs g i t := by
  obtain ⟨row,atRow,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  all_goals simp [guard,Option.bind_eq_some_iff] at hit
  · obtain ⟨_,_,rfl,rfl⟩ := hit
    exact .variableAt atRow
  · obtain ⟨_,_,_,rfl,rfl⟩ := hit
    exact .number atRow
  · obtain ⟨_,_,⟨lt,rfl⟩,rfl⟩ := hit
    exact .global ⟨_,lt,atRow⟩
  · obtain ⟨_,_,_,_,⟨lt,prev,rfl⟩,rfl⟩ := hit
    exact .definition lt prev atRow

-- Follow only the requested subterm. Sharing a subgraph between two
-- uses does not make their binder depths interchangeable.
private def expand (g : Rows) : Nat → Nat → Nat → Option (Explicit.Raw × Nat)
  | 0,_,_ | _,0,_ => none
  | depth+1,n+1,i => do
    if let some (f,x) := children g "app" i then
      let (fn,left) ← expand g depth n f
      let (arg,rest) ← expand g depth left x
      return (.app fn arg,rest)
    else if let some body := lambdaBody g i then
      let (b,rest) ← expand g depth n body
      return (.lam b,rest)
    else return (← leaf g i,n)

private theorem expanded {g depth n i t left} (hit : expand g depth n i = some (t,left)) :
    Occurs g i t := by
  induction depth generalizing n i t left with
  | zero => simp [expand] at hit
  | succ depth ih =>
    cases n with
    | zero => simp [expand] at hit
    | succ n =>
      rw [expand] at hit
      split at hit
      · next f x app =>
        obtain ⟨⟨_,_⟩,fn,rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨⟨_,_⟩,arg,eq⟩ := Option.bind_eq_some_iff.mp rest
        cases eq
        exact .apply (edge app) (ih fn) (ih arg)
      · split at hit
        · next j lam =>
          obtain ⟨⟨_,_⟩,b,eq⟩ := Option.bind_eq_some_iff.mp hit
          cases eq
          exact .lambda (body lam).1 (body lam).2 (ih b)
        · obtain ⟨_,v,eq⟩ := Option.bind_eq_some_iff.mp hit
          cases eq
          exact leaf_ok v

def syntaxAt (g : Rows) (i : Nat) := (expand g 256 32768 i).map Prod.fst

theorem observed {g i t} (hit : syntaxAt g i = some t) : Occurs g i t := by
  obtain ⟨⟨_,_⟩,seen,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact expanded seen

#print axioms observed
end No.Stlc.Hoas.Contextual

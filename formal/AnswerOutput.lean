import QuadraticOrder
import LateRows

/- Scalar answer publication. The existing finite enumerators take
   precedence. A product of independent polynomial axes can settle a
   previously declined query without expanding a Cartesian candidate box. -/
namespace No.AnswerSupport
open SignedText

private def vacant : Projection := ⟨0,fun _ => [],fun _ => none⟩

-- Charge one full-width field row per local inspection. A certified
-- contradiction needs no ranks. Otherwise check the whole product
-- before decoding the first key.
private def product (d : Application) : Option Projection := do
  let n := d.args.size
  guard (0 < n ∧ n ≤ cellLimit)
  guard (2 ≤ (QuadraticProduct.active d).length)
  match ← QuadraticProduct.inspect d (some (cellLimit / n)) with
  | .empty => return vacant
  | .table c =>
    let p := QuadraticProduct.projection d c
    guard (n * p.size ≤ cellLimit)
    return p

private def established (d : Application) := support d <|> product d

-- Defining equations can supply the fields outside the finite axes.
-- Group full, rechecked rows by the same public key as ordinary census.
def resolve (d : Application) :=
  established d <|> (LateChoice.rows d.query).map fun rows => index d rows (fun _ => true)

private theorem established_first {d p} (ok : established d = some p) : resolve d = some p := by
  simp [resolve,ok]

theorem retained {d p} (ok : support d = some p) : resolve d = some p := by
  exact established_first (by simp [established,ok])

private theorem established_ok {source all d p} (read : Application.parse source all = some d)
    (hit : established d = some p) :
    Valid d.query (display d) (fun _ => true) p ∧ d.args.size * p.size ≤ cellLimit := by
  cases prior : support d with
  | some old =>
    simp [established,prior] at hit
    cases hit
    exact ⟨support_ok prior,support_bound prior⟩
  | none =>
    simp [established,prior,product,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,plan,found,result⟩ := hit
    cases plan with
    | empty =>
      simp at result
      subst p
      have impossible (row : List Int) : ¬Statement d.query row.toArray :=
        fun ok => QuadraticProduct.empty read found _ ((Application.realizes_iff read).mp ok)
      refine ⟨⟨by simp [vacant,Projection.keys],?_,?_⟩,by simp [vacant]⟩
      · intro key
        simp [vacant,Projection.keys,impossible]
      · intro key row accepted
        contradiction
    | table c =>
      simp [Option.bind_eq_some_iff] at result
      obtain ⟨bound,rfl⟩ := result
      have ok := QuadraticProduct.generate_iff.mpr found
      exact ⟨QuadraticProduct.full read (QuadraticProduct.generated read ok),bound⟩

theorem resolve_ok {source all d p} (read : Application.parse source all = some d)
    (hit : resolve d = some p) :
    Valid d.query (display d) (fun _ => true) p ∧ d.args.size * p.size ≤ cellLimit := by
  cases prior : established d with
  | some old =>
    rw [established_first prior] at hit
    cases hit
    exact established_ok read prior
  | none =>
    simp [resolve,prior] at hit
    obtain ⟨rows,found,rfl⟩ := hit
    obtain ⟨size,exact⟩ := LateChoice.rows_ok (Application.wellScoped (Application.legal read).2) found
    exact ⟨index_exact exact _,Nat.le_trans (Nat.mul_le_mul_left _ (index_bound ..)) size⟩

def lines (source : String) : Option (List String) := do
  let d ← Application.parse source (allowAll := true)
  let p ← resolve d
  return (p.keys.filter p.accepts).map (render d.query)

theorem output {source rows} (ok : lines source = some rows) :
    ∃ d p, Application.parse source (allowAll := true) = some d ∧
      resolve d = some p ∧ d.args.size * p.size ≤ cellLimit ∧
      (p.keys.filter p.accepts).Nodup ∧
      (∀ key row, p.witness key = some row →
        d.Realizes row.toArray ∧ key ++ (d.hidden row.toArray).toList = row) ∧
      rows = (p.keys.filter p.accepts).map (render d.query) ∧
      ∀ line, line ∈ rows ↔
        ∃ a : Array Int, d.Realizes a ∧ render d.query (d.shown a).toList = line := by
  simp [lines,Option.bind_eq_some_iff] at ok
  obtain ⟨d,parsed,p,found,rfl⟩ := ok
  obtain ⟨valid,bound⟩ := resolve_ok parsed found
  obtain ⟨nd,mem⟩ := valid.realized parsed
  refine ⟨d,p,parsed,found,bound,nd,?_,rfl,fun line => ?_⟩
  · intro key row hit
    obtain ⟨real,_,same⟩ := valid.decoded parsed hit
    exact ⟨real,same⟩
  rw [List.mem_map]
  simp only [mem]
  constructor
  · rintro ⟨_,⟨a,h,_,rfl⟩,rendered⟩
    exact ⟨a,h,rendered⟩
  · rintro ⟨a,h,rendered⟩
    exact ⟨_,⟨a,h,trivial,rfl⟩,rendered⟩

#print axioms retained
#print axioms resolve_ok
#print axioms output
end No.AnswerSupport

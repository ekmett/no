import QuadraticOrder

/- Scalar answer publication. The existing finite enumerators take
   precedence. A product of independent polynomial axes can settle a
   previously declined query without expanding a Cartesian candidate box. -/
namespace No.AnswerSupport
open SignedText

-- A local polynomial row has a field for every original slot. Bound
-- that table before construction, then divide the available rank count
-- at each axis. Check the exact product before decoding the first key.
private def product (d : Application) : Option Projection := do
  let n := d.args.size
  guard (0 < n ∧ n ≤ cellLimit)
  let count := (QuadraticProduct.active d).length
  guard (2 ≤ count ∧ count * n ≤ cellLimit)
  let c ← QuadraticProduct.generate d (some (cellLimit / n))
  let p := QuadraticProduct.projection d c
  guard (n * p.size ≤ cellLimit)
  return p

def resolve (d : Application) := support d <|> product d

theorem retained {d p} (ok : support d = some p) : resolve d = some p := by
  simp [resolve,ok]

theorem resolve_ok {source all d p} (read : Application.parse source all = some d)
    (hit : resolve d = some p) :
    Valid d.query (display d) (fun _ => true) p ∧ d.args.size * p.size ≤ cellLimit := by
  cases prior : support d with
  | some old =>
    rw [retained prior] at hit
    cases hit
    exact ⟨support_ok prior,support_bound prior⟩
  | none =>
    simp [resolve,prior,product,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,c,found,bound,rfl⟩ := hit
    exact ⟨QuadraticProduct.full read (QuadraticProduct.generated read found),bound⟩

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

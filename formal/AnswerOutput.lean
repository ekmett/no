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

-- Keep the same priority for reading witnesses and listing answers.
-- Visible boxes have a membership test. Exact products have a witness
-- at every rank. Grouped rows are already checked before projection.
private def dispatch (d : Application) (sparse dense : Projection → α)
    (groups : List (List Int) → α) : Option α :=
  (supportWith d (fun _ => true) sparse groups <|> (product d).map dense) <|>
    (LateChoice.rows d.query).map groups

def resolve (d : Application) :=
  dispatch d id id (fun rows => index d rows (fun _ => true))

private theorem resolve_eq (d : Application) :
    resolve d = ((support d <|> product d) <|>
      (LateChoice.rows d.query).map (fun rows => index d rows (fun _ => true))) := by
  simp only [resolve,dispatch,support,Option.map_id_apply]

theorem retained {d p} (ok : support d = some p) : resolve d = some p := by
  simp [resolve_eq,ok]

private def accepted (p : Projection) := p.keys.filter p.accepts

private theorem product_ok {source all d p} (read : Application.parse source all = some d)
    (hit : product d = some p) :
    Valid d.query (display d) (fun _ => true) p ∧ d.args.size * p.size ≤ cellLimit ∧
      p.keys = accepted p := by
  simp [product,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,plan,found,result⟩ := hit
  cases plan with
  | empty =>
    simp at result
    subst p
    have impossible (row : List Int) : ¬Statement d.query row.toArray :=
      fun ok => QuadraticProduct.empty read found _ ((Application.realizes_iff read).mp ok)
    refine ⟨⟨by simp [vacant,Projection.keys],?_,?_⟩,by simp [vacant],rfl⟩
    · intro key
      simp [vacant,Projection.keys,impossible]
    · intro key row accepted
      contradiction
  | table c =>
    simp [Option.bind_eq_some_iff] at result
    obtain ⟨bound,rfl⟩ := result
    have ok := QuadraticProduct.generated read (QuadraticProduct.generate_iff.mpr found)
    refine ⟨QuadraticProduct.full read ok,bound,(List.filter_eq_self.mpr ?_).symm⟩
    intro key mem
    rw [QuadraticProduct.projection_keys ok.toChecked,QuadraticProduct.membership ok.toChecked] at mem
    obtain ⟨vs,real⟩ := mem
    have scope := Application.wellScoped (Application.legal read).2
    have back := (QuadraticProduct.recover_iff scope ok.toChecked key vs).mpr real
    rw [Projection.accepts,QuadraticProduct.projection_eq]
    simp [back]

theorem resolve_ok {source all d p} (read : Application.parse source all = some d)
    (hit : resolve d = some p) :
    Valid d.query (display d) (fun _ => true) p ∧ d.args.size * p.size ≤ cellLimit := by
  cases prior : support d with
  | some old =>
    rw [retained prior] at hit
    cases hit
    exact ⟨support_ok prior,support_bound prior⟩
  | none =>
    cases plan : product d with
    | some full =>
      simp [resolve_eq,prior,plan] at hit
      cases hit
      have result := product_ok read plan
      exact ⟨result.1,result.2.1⟩
    | none =>
      simp [resolve_eq,prior,plan] at hit
      obtain ⟨rows,found,rfl⟩ := hit
      obtain ⟨size,exact⟩ := LateChoice.rows_ok (Application.wellScoped (Application.legal read).2) found
      exact ⟨index_exact exact _,Nat.le_trans (Nat.mul_le_mul_left _ (index_bound ..)) size⟩

def published (d : Application) :=
  dispatch d accepted Projection.keys (groupedKeys d)

theorem published_eq {source all d} (read : Application.parse source all = some d) :
    published d = (resolve d).map (fun p => p.keys.filter p.accepts) := by
  have grouped : groupedKeys d = accepted ∘ (fun rows => index d rows (fun _ => true)) := by
    funext rows
    exact ((index_all d rows).trans (index_keys d rows _)).symm
  have certified : (product d).map Projection.keys = (product d).map accepted := by
    cases plan : product d with
    | none => rfl
    | some p => exact congrArg some (product_ok read plan).2.2
  change published d = (resolve d).map accepted
  simp only [published,resolve,dispatch,supportWith,certified,grouped,Option.map_id_apply]
  simp [Option.map_or]

def lines (source : String) : Option (List String) := do
  let d ← Application.parse source (allowAll := true)
  return (← published d).map (render d.query)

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
  obtain ⟨d,parsed,keys,used,rfl⟩ := ok
  rw [published_eq parsed] at used
  obtain ⟨p,found,rfl⟩ := Option.map_eq_some_iff.mp used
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
#print axioms published_eq
#print axioms output
end No.AnswerSupport

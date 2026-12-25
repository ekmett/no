import PolynomialFields
import PolynomialRuns

/- Once every source occurrence is expressed in the pivot, intersect
   all its domain tests. Every surviving integer reconstructs one row.
   The original guard and alias semantics apply in both directions. -/
namespace No.PolynomialSupport
open SignedText SpanRows
open PolynomialRuns (Constraint)
open AffineView (Domain)
open SpanCheck (eval)
open RankedRuns (Span)

private def point (z : Int) : Domain := ⟨some z,some z,[]⟩

private def binding (r : Row) (pair : Arg × Poly) : Option (List Constraint) := do
  let (a,p) := pair
  let origin ← r[a.origin]?
  let bounds := if a.natural then [(p,(⟨some 0,none,[]⟩ : Domain))] else []
  let pins := a.value.toList.map fun z => (p,point z)
  return (minus p origin,point 0)::bounds ++ pins

private def satisfies (x : Int) (c : Constraint) := c.2.allows (eval c.1 x)

private def bound (r : Row) (x : Int) (pair : Arg × Poly) :=
  let (a,p) := pair
  (a.natural = true → 0 ≤ eval p x) ∧
    (values r x)[a.origin]? = some (eval p x) ∧
    (a.value = none ∨ a.value = some (eval p x))

private theorem binding_iff {r pair cs} (ok : binding r pair = some cs) (x : Int) :
    (∀ c ∈ cs, satisfies x c) ↔ bound r x pair := by
  rcases pair with ⟨⟨n,v,i⟩,p⟩
  simp [binding,Option.bind_eq_some_iff] at ok
  obtain ⟨o,h,rfl⟩ := ok
  cases n <;> cases v <;>
    simp [bound,values,Array.getElem?_map,h,satisfies,point,Domain.allows,eval_minus] <;> omega

private def target (t : Atom) : Domain :=
  if t.less then
    if t.negated then ⟨some 0,none,[]⟩ else ⟨none,some (-1),[]⟩
  else if t.negated then point 0 else ⟨none,none,[0]⟩

private def condition (r : Row) (t : Atom) : Option (List Constraint) := do
  return [(← residual r t,target t)]

private theorem condition_iff {r t cs} (ok : condition r t = some cs) (x : Int) :
    (∀ c ∈ cs, satisfies x c) ↔ t.holds (values r x) := by
  simp [condition,Option.bind_eq_some_iff] at ok
  obtain ⟨p,hit,rfl⟩ := ok
  rw [holds_iff hit]
  cases h : t.less <;> cases n : t.negated <;>
    simp [target,h,n,satisfies,point,Domain.allows] <;> omega

private theorem grouped {α : Type} {f : α → Option (List Constraint)} {xs : List α} {ys : List (List Constraint)}
    (ok : xs.mapM f = some ys) (x : Int) {pred : α → Prop}
    (step : ∀ a cs, f a = some cs → ((∀ c ∈ cs, satisfies x c) ↔ pred a)) :
    (∀ c ∈ ys.flatten, satisfies x c) ↔ ∀ a ∈ xs, pred a := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons a xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨b,read,bs,tail,rfl⟩ := ok
    rw [List.flatten_cons,List.forall_mem_append,step a b read,ih tail,List.forall_mem_cons]

private theorem bindings (q : Query) (r : Row) (x : Int) :
    (∀ a ∈ (q.args.zip r).toList, bound r x a) ↔ Bindings q.args (values r x) := by
  have pairs : q.args.zip (values r x) =
      (q.args.zip r).map (fun pair => (pair.1,eval pair.2 x)) := by
    apply Array.ext (by simp [values])
    intro i _ _
    simp [values]
  simp only [Bindings,pairs,Array.forall_mem_map,bound,Array.mem_toList_iff]

-- All coefficients come from a bounded producer table. Check the
-- remaining residuals before taking discriminants of source guards.
private def restrict (q : Query) (r : Row) : Option (List Span) := do
  guard (q.args.size = r.size)
  guard (r.any fun p => decide (p.x ≠ 0 ∧ p.y = 0))
  let args ← (q.args.zip r).toList.mapM (binding r)
  let tests ← q.atoms.toList.mapM (condition r)
  let cs := args.flatten ++ tests.flatten
  guard (cs.all fun c => PolynomialFields.within c.1)
  PolynomialRuns.collect cs

def compile (q : Query) : Option (Row × List Span) := do
  let r ← PolynomialFields.build q
  return (r,← restrict q r)

def compileAt (q : Query) (i : Nat) : Option (Row × List Span) := do
  let r ← PolynomialFields.buildAt q i
  return (r,← restrict q r)

private theorem injective {r : Row} (live : r.any (fun p => decide (p.x ≠ 0 ∧ p.y = 0)))
    {x y} (eq : values r x = values r y) : x = y := by
  obtain ⟨i,bound,h⟩ := Array.any_eq_true.mp live
  obtain ⟨slope,flat⟩ := of_decide_eq_true h
  have same := congrArg (fun a => a[i]?) eq
  simp [values,bound,eval,QuadraticBounds.term,flat] at same
  exact Int.eq_of_mul_eq_mul_left slope same

private theorem restricted {q r rs} (hit : restrict q r = some rs) :
    q.args.size = r.size ∧ RankedRuns.Normal rs ∧
    (∀ x y, values r x = values r y → x = y) ∧
    ∀ x, x ∈ RankedRuns.values rs ↔ Statement q (values r x) := by
  simp only [restrict,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,width,_,live,args,ar,tests,ts,_,_,domain⟩ := hit
  have size : q.args.size = r.size := by simpa [guard] using width
  obtain ⟨normal,all⟩ := PolynomialRuns.collect_ok domain
  have exactly (x : Int) : x ∈ RankedRuns.values rs ↔ Statement q (values r x) := by
    rw [all,List.forall_mem_append]
    change ((∀ c ∈ args.flatten, satisfies x c) ∧
      (∀ c ∈ tests.flatten, satisfies x c)) ↔ _
    rw [grouped ar x (pred:=bound r x) (fun _ _ h => binding_iff h x),bindings,
      grouped ts x (pred:=fun t => t.holds (values r x)) (fun _ _ h => condition_iff h x)]
    simp [Statement,values,size]
  exact ⟨size,normal,fun _ _ h => injective (by simpa [guard] using live) h,exactly⟩

theorem compile_ok {q r rs} (hit : compile q = some (r,rs)) :
    q.args.size = r.size ∧ RankedRuns.Normal rs ∧
    (∀ x y, values r x = values r y → x = y) ∧
    ∀ vs, Statement q vs ↔ ∃ x ∈ RankedRuns.values rs, values r x = vs := by
  simp [compile,Option.bind_eq_some_iff] at hit
  obtain ⟨built,domain⟩ := hit
  obtain ⟨size,normal,inj,exactly⟩ := restricted domain
  refine ⟨size,normal,inj,fun vs => ?_⟩
  constructor
  · intro sat
    obtain ⟨x,rfl⟩ := PolynomialFields.covers built sat
    exact ⟨x,(exactly x).mpr sat,rfl⟩
  · rintro ⟨x,h,rfl⟩
    exact (exactly x).mp h

-- The range digit is the supplied coordinate itself. In particular,
-- aliases of the pivot do not acquire another independent digit.
theorem compileAt_ok {q i r rs} (hit : compileAt q i = some (r,rs)) :
    RankedRuns.Normal rs ∧
    (∀ x ∈ RankedRuns.values rs, (values r x)[i]?.getD 0 = x) ∧
    ∀ vs, Statement q vs ↔ vs[i]?.getD 0 ∈ RankedRuns.values rs ∧
      values r (vs[i]?.getD 0) = vs := by
  simp [compileAt,Option.bind_eq_some_iff] at hit
  obtain ⟨built,domain⟩ := hit
  obtain ⟨_,normal,inj,exactly⟩ := restricted domain
  refine ⟨normal,fun x live => inj _ _ (PolynomialFields.coversAt built ((exactly x).mp live)),
    fun vs => ?_⟩
  constructor
  · intro stmt
    have eq := PolynomialFields.coversAt built stmt
    exact ⟨(exactly _).mpr (eq.symm ▸ stmt),eq⟩
  · rintro ⟨live,eq⟩
    exact eq ▸ (exactly _).mp live

#print axioms compileAt_ok
def rows (q : Query) : Option (List (List Int)) := do
  let (r,rs) ← compile q
  guard (q.args.size * RankedRuns.size rs ≤ 65536)
  return (RankedRuns.values rs).map fun x => (values r x).toList

theorem rows_ok {q out} (hit : rows q = some out) :
    out.Nodup ∧ q.args.size * out.length ≤ 65536 ∧
      ∀ xs, xs ∈ out ↔ Statement q xs.toArray := by
  simp [rows,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨r,rs,built,limit,rfl⟩ := hit
  obtain ⟨_,order,inj,exactRows⟩ := compile_ok built
  refine ⟨?_,by simpa [RankedRuns.length] using limit,fun row => ?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact order.sorted.imp fun lt eq => Int.ne_of_lt lt (inj _ _ (Array.toList_inj.mp eq))
  · rw [List.mem_map,exactRows]
    simp [← Array.toList_inj]

#print axioms compile_ok
#print axioms rows_ok
end No.PolynomialSupport

import PolynomialRow

/- Derive every original field from a single unpinned input. Solve
   equalities through additions and subtractions in either direction.
   Multiplication can supply a value, never an assumed inverse. -/
namespace No.PolynomialFields
open SignedText SpanRows
open SpanCheck (eval)

abbrev Table := Std.HashMap Nat Poly

def within (p : Poly) :=
  let bound := 10^(2*integerDigits)
  decide (p.x.natAbs < bound ∧ p.y.natAbs < bound ∧ p.bias.natAbs < bound)

private def field (h : Table) (a : Arg) : Option Poly :=
  match a.value with
  | some z => some (constant z)
  | none => h[a.origin]?

private def lookup (q : Query) (h : Table) (i : Nat) := q.args[i]?.bind (field h)

private def solve (q : Query) (h : Table) : Expr → Poly → Option (Nat × Poly)
  | .lit _,_ | .bin .mul ..,_ => none
  | .arg i,t => do
    let a ← q.args[i]?
    guard (a.value.isNone ∧ h[a.origin]?.isNone)
    return (a.origin,t)
  | .bin op x y,t => do
    match lowerWith (lookup q h) x with
    | some l => solve q h y (if op = .add then minus t l else minus l t)
    | none =>
      let r ← lowerWith (lookup q h) y
      solve q h x (if op = .add then minus t r else plus t r)

private def derive (q : Query) (h : Table) (a : Atom) := do
  guard (!a.less && a.negated)
  match lowerWith (lookup q h) a.left with
  | some x => solve q h a.right x
  | none => solve q h a.left (← lowerWith (lookup q h) a.right)

private def visit (q : Query) (h : Table) (a : Atom) :=
  match derive q h a with
  | some (i,p) => if within p then h.insert i p else h
  | none => h

-- Each productive sweep fills at least one source origin. A stalled
-- or unfinished table cannot issue a row with a missing coordinate.
private def propagate (q : Query) : Nat → Table → Table
  | 0,h => h
  | n+1,h =>
    let size := h.size
    let next := q.atoms.toList.foldl (visit q) h
    if size = next.size then next else propagate q n next

def build (q : Query) : Option Row := do
  let a ← q.args.toList.find? (·.value.isNone)
  let start : Table := (∅ : Table).insert a.origin ⟨1,0,0⟩
  let fuel := min q.args.size (65536 / max 1 q.atoms.size)
  let h := propagate q fuel start
  let fields ← q.args.toList.mapM (field h)
  return fields.toArray

variable {q : Query} {vs : Array Int} {x : Int} {h : Table}

private def Valid (vs : Array Int) (x : Int) (h : Table) :=
  ∀ (i : Nat) p, h[i]? = some p → eval p x = vs[i]?.getD 0

private theorem binding (stmt : Statement q vs) {i : Nat} {a : Arg}
    (read : q.args[i]? = some a) :
    vs[a.origin]?.getD 0 = vs[i]?.getD 0 ∧
      ∀ z, a.value = some z → z = vs[i]?.getD 0 := by
  obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp read
  have ok : i < vs.size := stmt.1 ▸ bound
  have member : (q.args[i],vs[i]) ∈ q.args.zip vs :=
    Array.mem_of_getElem (i:=i) (h:=by simp;omega) Array.getElem_zip
  obtain ⟨_,origin,pin⟩ := stmt.2.1 _ member
  dsimp only at origin pin
  rw [origin,Array.getElem?_eq_getElem ok]
  exact ⟨rfl,fun _ fixed => Option.some.inj (fixed.symm.trans
    (pin.resolve_left (by rw [fixed]; simp)))⟩

private theorem read_ok (stmt : Statement q vs) (known : Valid vs x h)
    (i p) (hit : lookup q h i = some p) : eval p x = vs[i]?.getD 0 := by
  obtain ⟨a,mem,found⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨same,pin⟩ := binding stmt mem
  rw [field] at found
  split at found
  · next z value => cases found; exact (eval_constant ..).trans (pin z value)
  · exact (known _ _ found).trans same

private theorem solve_ok (stmt : Statement q vs) (known : Valid vs x h) {e t i p}
    (target : eval t x = Expr.eval vs e)
    (hit : solve q h e t = some (i,p)) : eval p x = vs[i]?.getD 0 := by
  induction e generalizing t with
  | lit => contradiction
  | arg j =>
    simp [solve,Option.bind_eq_some_iff] at hit
    obtain ⟨a,mem,_,rfl,rfl⟩ := hit
    exact target.trans (binding stmt mem).1.symm
  | bin op a b left right =>
    rw [Expr.eval] at target
    cases op with
    | mul => contradiction
    | add | sub =>
      rw [solve] at hit <;> try decide
      split at hit
      · next u read =>
        have eq := lowerWith_ok (read_ok stmt known) read
        apply right _ hit
        simp [eval_minus,Op.eval] at target ⊢
        omega
      · obtain ⟨u,read,rest⟩ := Option.bind_eq_some_iff.mp hit
        have eq := lowerWith_ok (read_ok stmt known) read
        apply left _ rest
        simp [eval_plus,eval_minus,Op.eval] at target ⊢
        omega

private theorem visit_ok (stmt : Statement q vs) (known : Valid vs x h)
    {a : Atom} (holds : a.holds vs) : Valid vs x (visit q h a) := by
  unfold visit
  split
  · next i p found =>
    split
    · have value : eval p x = vs[i]?.getD 0 := by
        obtain ⟨_,check,step⟩ := Option.bind_eq_some_iff.mp found
        have state : a.less = false ∧ a.negated = true := by simpa [guard] using check
        have agree : a.left.eval vs = a.right.eval vs := by
          simpa [Atom.holds,state.1,state.2] using holds
        split at step
        · next u read =>
          exact solve_ok stmt known ((lowerWith_ok (read_ok stmt known) read).trans agree) step
        · obtain ⟨u,read,last⟩ := Option.bind_eq_some_iff.mp step
          exact solve_ok stmt known ((lowerWith_ok (read_ok stmt known) read).trans agree.symm) last
      intro j v hit
      rw [Std.HashMap.getElem?_insert] at hit
      split at hit
      · next same => cases hit; simpa using (beq_iff_eq.mp same ▸ value : eval p x = vs[j]?.getD 0)
      · exact known _ _ hit
    · exact known
  · exact known

private theorem preserved (stmt : Statement q vs) (n) (known : Valid vs x h) :
    Valid vs x (propagate q n h) := by
  have sweep (xs : List Atom) (start : Table) (good : Valid vs x start)
      (holds : ∀ a ∈ xs, a.holds vs) :
      Valid vs x (xs.foldl (visit q) start) := by
    induction xs generalizing start with
    | nil => exact good
    | cons a xs ih =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp holds
      exact ih _ (visit_ok stmt good head) tail
  induction n generalizing h with
  | zero => exact known
  | succ n ih =>
    have next := sweep q.atoms.toList h known (by simpa using stmt.2.2)
    rw [propagate]
    split <;> first | exact next | exact ih next

private theorem mapped {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (hit : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ i : Nat, xs[i]?.bind f = ys[i]? := by
  induction xs generalizing ys with
  | nil => cases hit; simp
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at hit
    obtain ⟨y,read,b,more,rfl⟩ := hit
    obtain ⟨len,holds⟩ := ih more
    refine ⟨by simp [len],fun i => ?_⟩
    cases i <;> simp [read,holds]

theorem covers {r} (built : build q = some r) (stmt : Statement q vs) :
    ∃ t, values r t = vs := by
  simp only [build,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at built
  obtain ⟨a,_,fs,complete,rfl⟩ := built
  let t := vs[a.origin]?.getD 0
  have base : Valid vs t ((∅ : Table).insert a.origin ⟨1,0,0⟩) := by
    intro i p found
    simp [Std.HashMap.getElem?_insert] at found
    obtain ⟨rfl,rfl⟩ := found
    simp [eval,QuadraticBounds.term,t]
  have reads := read_ok stmt (preserved stmt (min q.args.size (65536 / max 1 q.atoms.size)) base)
  obtain ⟨len,hit⟩ := mapped complete
  refine ⟨t,?_⟩
  apply Array.ext (by simp [values,len,stmt.1])
  intro i hi hv
  have bound : i < fs.length := by simpa [values] using hi
  have eq := hit i
  rw [Array.getElem?_toList,List.getElem?_eq_getElem bound] at eq
  simpa [values,bound,hv] using reads _ _ eq

#print axioms covers
end No.PolynomialFields

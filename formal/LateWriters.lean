import ComputedSupport
import LateChoice
import LateInverse
import Rectangle

/- A schedule uses equalities over the supplied original coordinates
   to recover a full row. A successful attempt may refute that row.
   A compatible zero coefficient can leave work for another equation.
   Unsupported arithmetic declines the whole attempt. -/
namespace No.LateChoice.Writers
open SignedText AnswerSupport.Components
open AnswerSupport (checkedValue checkedValue_eq checkedExpr checkedExpr_eq)

private abbrev Heap := Nat → Int

private def known (q : Query) (ids : List Nat) (i : Nat) :=
  (origin q i).all ids.contains

private def fetch (q : Query) (h : Heap) (i : Nat) : Int :=
  match q.args[i]? with
  | some a => a.value.getD (h a.origin)
  | none => 0

-- A zero coefficient cannot license an inversion, even on a candidate
-- which will eventually fail its other guards.
private abbrev Scale := {f : Target // f.slope ≠ 0}

private theorem nonzero_scale {q x f} (ok : target q x = some f) : f.slope ≠ 0 := by
  simp [target,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,⟨_,_,nz⟩,rfl⟩ := ok
  exact nz

private def scale (q : Query) (x : Expr) : Option Scale :=
  match ok : target q x with
  | none => none
  | some f => some ⟨f,nonzero_scale ok⟩

private theorem scale_ok {q x f} (ok : scale q x = some f) : target q x = some f.val := by
  unfold scale at ok
  split at ok <;> cases ok
  assumption

-- Substitute only reads supplied by the preceding schedule. All
-- occurrences of the missing field remain visible to signed lowering.
private def specializeReads (q : Query) (ids : List Nat) (h : Heap) : Expr → Expr
  | .arg i => if known q ids i then .lit (fetch q h i) else .arg i
  | .lit z => .lit z
  | .bin op l r => .bin op (specializeReads q ids h l) (specializeReads q ids h r)

private structure Equation where
  left : Expr
  right : Expr
  fixed : Option Scale

private def links (q : Query) :=
  let steps := (List.range q.atoms.size).flatMap fun i => [Step.mk i false,Step.mk i true]
  let es := (steps.filterMap (oriented q)).map fun ⟨l,r⟩ => Equation.mk l r (scale q l)
  -- Preserve every schedule already resolved by constant coefficients.
  es.filter (·.fixed.isSome) ++ es.filter (·.fixed.isNone)

-- A guard too large for polynomial projection is still an original
-- source obligation. Check both operands of every guard before deciding
-- the row, including any row ruled out by an earlier comparison.
private def observe (read : Nat → Int) (ok : Bool) (t : Atom) : Option Bool := do
  let x ← checkedExpr read t.left
  let y ← checkedExpr read t.right
  return ok && decide ((if t.less then x < y else x ≠ y) ↔ t.negated = false)

private theorem observed {a : Array Int} {read tests init out}
    (seen : ∀ t ∈ tests, ∀ i ∈ reads t.left ++ reads t.right, read i = a[i]?.getD 0)
    (done : List.foldlM (observe read) init tests = some out) :
    out = true ↔ init = true ∧ ∀ t ∈ tests, t.holds a := by
  induction tests generalizing init with
  | nil => cases done; simp
  | cons t ts ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨b,eval,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨x,left,after⟩ := Option.bind_eq_some_iff.mp eval
    obtain ⟨y,right,eq⟩ := Option.bind_eq_some_iff.mp after
    cases eq
    obtain ⟨now,later⟩ := List.forall_mem_cons.mp seen
    obtain ⟨l,r⟩ := List.forall_mem_append.mp now
    rw [ih later rest,List.forall_mem_cons]
    simp only [Bool.and_eq_true,decide_eq_true_eq,Atom.holds,
      checkedExpr_eq left l,checkedExpr_eq right r,
      and_assoc]

private def readable (q : Query) (ids : List Nat) (t : Atom) :=
  (reads t.left ++ reads t.right).all (known q ids)

-- A failed inverse alone proves nothing. First certify that the
-- specialized polynomial is a constant. A different result refutes
-- this branch immediately. Otherwise a fully supplied original test
-- must independently refute it.
private def conflict (q : Query) (ids : List Nat) (h : Heap) (i : Nat)
    (x : Expr) (y : Int) : Option Bool := do
  let p ← PolynomialFields.lowerAt q i x
  guard (PolynomialFields.within p ∧ p.x = 0 ∧ p.y = 0)
  if p.bias ≠ y then return true
  let ok ← (q.atoms.toList.filter (readable q ids)).foldlM (observe (fetch q h)) true
  return !ok

-- Only a compatible constant permits another attempt. A failed
-- arithmetic check or unsupported inversion cannot be retried.
inductive Stop where
  | compatible (remaining : Nat)
  | declined

abbrev Attempt := Except Stop

def requireSome {α} : Option α → Attempt α
  | some x => .ok x
  | none => .error .declined

theorem required {α} {x : Option α} {a} :
    requireSome x = .ok a ↔ x = some a := by cases x <;> simp [requireSome]

theorem bind_ok {α β} {f : Attempt α} {g : α → Attempt β} {b} :
    (f >>= g) = .ok b ↔ ∃ a, f = .ok a ∧ g a = .ok b := by
  cases f <;> simp [Bind.bind,Except.bind]

theorem finished_ok {α} {f : Attempt α} {x} :
    f.toOption = some x ↔ f = .ok x := by cases f <;> simp [Except.toOption]

private def solve (q : Query) (ids : List Nat) (e : Equation) (i : Nat)
    (remaining : Nat) (h : Heap) (y : Int) : Attempt (Option Int) := do
  match e.fixed <|> scale q (specializeReads q ids h e.left) with
  | some f =>
    let _ ← requireSome (guard (f.val.origin = i))
    return f.val.invert y
  | none =>
    let bad ← requireSome (conflict q ids h i (specializeReads q ids h e.left) y)
    if bad then return none else throw (.compatible remaining)

private structure Link where
  origin : Nat
  right : Expr
  solve : Nat → Heap → Int → Attempt (Option Int)

private def prepare (q : Query) (ids : List Nat) (e : Equation) : Option Link := do
  guard ((reads e.right).all (known q ids))
  let i::is := ((reads e.left).filterMap (origin q)).filter fun j => !(ids.contains j)
    | none
  guard (is.all (· == i))
  return ⟨i,e.right,solve q ids e i⟩

private structure Job where
  first : Link
  more : List Link

-- An alternative writer must use only the same known inputs and
-- supply exactly the same original coordinate.
private def job (q : Query) (es : List Equation) (ids : List Nat) : Option Job := do
  let first::others := es.filterMap (prepare q ids) | none
  return ⟨first,others.filter (·.origin == first.origin)⟩

private def schedule (q : Query) (es : List Equation) :
    Nat → List Nat → Option (List Job)
  | fuel,ids =>
    if (List.range q.args.size).all (known q ids) then some [] else
    match fuel with
    | 0 => none
    | k+1 => do
      let j ← job q es ids
      return j :: (← schedule q es k (j.first.origin::ids))

private def evaluate (q : Query) (h : Heap) (fuel : Nat) (e : Link) : Attempt (Option Int) := do
  let y ← requireSome (checkedExpr (fetch q h) e.right)
  e.solve fuel h y

private def offer (q : Query) (h : Heap) :
    Nat → Link → List Link → Attempt (Nat × Option Int)
  | fuel,e,es =>
    match evaluate q h fuel e with
    | .ok x => .ok (fuel,x)
    | .error .declined => .error .declined
    | .error (.compatible _) =>
      match es with
      | [] => .error (.compatible fuel)
      | next::rest =>
        if fuel = 0 then .error .declined else offer q h (fuel-1) next rest

private def replay (q : Query) : Nat → Heap → List Job → Attempt (Nat × Option (List Int))
  | fuel,h,[] => .ok (fuel,some (Rectangle.display q.args.toList h))
  | fuel,h,j::es => do
    let (left,choice) ← offer q h fuel j.first j.more
    let some z := choice | return (left,none)
    let v ← requireSome (checkedValue z)
    replay q left (fun i => if i = j.first.origin then v else h i) es

private def Agrees (v : Array Int) (h : Heap) (ids : List Nat) :=
  ∀ i ∈ ids, h i = v[i]?.getD 0

variable {q : Query} {v : Array Int} {h : Heap} {ids : List Nat}

private theorem fetch_ok (stmt : Statement q v) (old : Agrees v h ids)
    {i : Nat} (ok : known q ids i = true) : fetch q h i = v[i]?.getD 0 := by
  cases hit : q.args[i]? with
  | none =>
    have absent : v[i]? = none := Array.getElem?_eq_none (stmt.1 ▸ Array.getElem?_eq_none_iff.mp hit)
    simp [fetch,hit,absent]
  | some a =>
    cases val : a.value with
    | some z => simp [fetch,hit,val,fixed_read stmt hit val]
    | none =>
      have live : origin q i = some a.origin := by
        rw [origin,hit,Option.bind_some]
        change (if a.value.isSome then none else some a.origin) = _
        simp [val]
      obtain ⟨_,read,root⟩ := read_original live stmt
      have mem : a.origin ∈ ids := by simpa [known,live] using ok
      simp [fetch,hit,val,old _ mem,read,root]

private theorem specialized (stmt : Statement q v) (old : Agrees v h ids) (x) :
    (specializeReads q ids h x).eval v = x.eval v := by
  induction x with
  | arg i =>
    rw [specializeReads]
    split
    · next ok => exact fetch_ok stmt old ok
    · rfl
  | lit => rfl
  | bin _ _ _ l r => rw [specializeReads,Expr.eval,l,r,Expr.eval]

private theorem consistent {i x y} (stmt : Statement q v) (old : Agrees v h ids)
    (same : Expr.eval v x = y) : conflict q ids h i x y ≠ some true := by
  intro done
  obtain ⟨p,read,rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_,guarded,rest⟩ := Option.bind_eq_some_iff.mp rest
  have flags : PolynomialFields.within p ∧ p.x = 0 ∧ p.y = 0 := by
    simpa [guard] using guarded
  have value : p.bias = y := by
    simpa [SpanCheck.eval,QuadraticBounds.term,flags.2.1,flags.2.2] using
      (PolynomialFields.lowerAt_ok stmt read).trans same
  rw [if_neg (show ¬ p.bias ≠ y from fun neq => neq value)] at rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ok,checked,no⟩ := Option.bind_eq_some_iff.mp rest
  have valid := observed (a:=v) (fun t mem i used =>
    fetch_ok stmt old (List.all_eq_true.mp (List.mem_filter.mp mem).2 i used)) checked
  have yes := valid.mpr ⟨rfl,fun t mem =>
    stmt.2.2 _ (Array.mem_toList_iff.mp (List.mem_filter.mp mem).1)⟩
  simp [yes] at no

private theorem prepared {e} (stmt : Statement q v) (old : Agrees v h ids) (scope : q.Scoped)
    (hit : e ∈ (links q).filterMap (prepare q ids)) :
    (∀ i ∈ reads e.right, known q ids i = true) ∧
      ∀ fuel result, e.solve fuel h (e.right.eval v) = .ok result →
        result = some (v[e.origin]?.getD 0) := by
  obtain ⟨a,mem,go⟩ := List.mem_filterMap.mp hit
  have raw := (List.mem_append.mp mem).elim
    (fun p => (List.mem_filter.mp p).1) (fun p => (List.mem_filter.mp p).1)
  obtain ⟨⟨l,r⟩,present,rfl⟩ := List.mem_map.mp raw
  obtain ⟨_,_,eq⟩ := List.mem_filterMap.mp present
  obtain ⟨_,_,same⟩ := oriented_ok scope stmt eq
  obtain ⟨_,ready,rest⟩ := Option.bind_eq_some_iff.mp go
  split at rest <;> try contradiction
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp rest
  cases found
  refine ⟨by simpa [guard] using ready,?_⟩
  intro fuel answer done
  simp only [solve] at done
  split at done
  · next f built =>
    obtain ⟨_,guarded,ok⟩ := bind_ok.mp done
    cases ok
    simp [required,guard] at guarded
    dsimp only
    rw [←guarded]
    change (scale q l <|> scale q (specializeReads q ids h l)) = some f at built
    cases initial : scale q l with
    | some s =>
      simp [initial] at built
      subst s
      exact (target_iff stmt.1 stmt.2.1 (scale_ok initial) _).mp same
    | none =>
      simp [initial] at built
      exact (target_iff stmt.1 stmt.2.1 (scale_ok built) _).mp ((specialized stmt old l).trans same)
  · obtain ⟨flag,bad,done⟩ := bind_ok.mp done
    cases flag
    · contradiction
    · exact False.elim (consistent stmt old ((specialized stmt old l).trans same) (required.mp bad))

-- A successful visit pays exactly the position of the selected writer.
private theorem located {q h fuel e es left result}
    (done : offer q h fuel e es = .ok (left,result)) :
    ∃ n f, left + n = fuel ∧ (e::es)[n]? = some f ∧ evaluate q h left f = .ok result := by
  induction es generalizing fuel e with
  | nil | cons a es ih =>
    rw [offer] at done
    split at done
    · next z found =>
      cases done
      exact ⟨0,e,rfl,rfl,found⟩
    · contradiction
    · first
      | contradiction
      | split at done
        · contradiction
        · obtain ⟨n,f,cost,pos,hit⟩ := ih done
          exact ⟨n+1,f,by omega,pos,hit⟩

private theorem offered {j fuel left result} (stmt : Statement q v) (old : Agrees v h ids)
    (scope : q.Scoped) (hit : job q (links q) ids = some j)
    (done : offer q h fuel j.first j.more = .ok (left,result)) :
    result = some (v[j.first.origin]?.getD 0) := by
  obtain ⟨_,f,_,pos,found⟩ := located done
  have mem := List.mem_of_getElem? pos
  have choice : f ∈ (links q).filterMap (prepare q ids) ∧ f.origin = j.first.origin := by
    unfold job at hit
    split at hit <;> try contradiction
    next e es eq =>
      cases hit
      rw [eq]
      rcases List.mem_cons.mp mem with rfl|other
      · exact ⟨List.mem_cons_self,rfl⟩
      · obtain ⟨inside,slot⟩ := List.mem_filter.mp other
        exact ⟨List.mem_cons_of_mem _ inside,beq_iff_eq.mp slot⟩
  obtain ⟨ready,valid⟩ := prepared stmt old scope choice.1
  obtain ⟨y,eval,selected⟩ := bind_ok.mp found
  rw [←checkedExpr_eq (required.mp eval) (fun i hi => fetch_ok stmt old (ready i hi))] at selected
  rw [←choice.2]
  exact valid _ _ selected

private theorem finished (stmt : Statement q v) (old : Agrees v h ids)
    (ok : (List.range q.args.size).all (known q ids) = true) :
    Rectangle.display q.args.toList h = v.toList := by
  apply List.ext_getElem
  · simpa [Rectangle.display] using stmt.1
  intro i a b
  have lt : i < q.args.size := by simpa [Rectangle.display] using a
  have eq := fetch_ok stmt old (List.all_eq_true.mp ok i (List.mem_range.mpr lt))
  have inside : i < v.size := stmt.1 ▸ lt
  simpa [Rectangle.display,fetch,lt,inside] using eq

-- Completion is forced by the seed digits. No satisfying row is lost
-- even if several orientations could have supplied the next field.
private theorem restored {fuel quota es result} (scope : q.Scoped) (stmt : Statement q v)
    (old : Agrees v h ids) (built : schedule q (links q) fuel ids = some es)
    (done : replay q quota h es = .ok result) : result.2 = some v.toList := by
  induction fuel generalizing ids h es quota with
  | zero =>
    rw [schedule] at built
    split at built
    · next ok =>
      cases built
      rw [replay,finished stmt old ok] at done
      cases done; rfl
    · contradiction
  | succ k ih =>
    rw [schedule] at built
    split at built
    · next ok =>
      cases built
      rw [replay,finished stmt old ok] at done
      cases done; rfl
    · obtain ⟨e,hit,step⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨tail,next,eq⟩ := Option.bind_eq_some_iff.mp step
      cases eq
      rw [replay] at done
      obtain ⟨⟨left,choice⟩,found,rest⟩ := bind_ok.mp done
      have slot : choice = _ := offered stmt old scope hit found
      simp only [slot] at rest
      obtain ⟨z,safe,go⟩ := bind_ok.mp rest
      refine ih (h:=fun i => if i = e.first.origin then z else h i) ?_ next go
      intro i mem
      dsimp only
      split
      · next same => exact same.symm ▸ (checkedValue_eq (required.mp safe)).symm
      · next diff => exact old _ ((List.mem_cons.mp mem).resolve_left diff)

local instance (args : Array Arg) (a : Array Int) : Decidable (Bindings args a) := by
  unfold Bindings
  infer_instance

private def trial (q : Query) (quota : Nat) (h : Heap) (es : List Job) :
    Attempt (Nat × Option (List Int)) := do
  let (left,raw) ← replay q quota h es
  let some row := raw | return (left,none)
  let a := row.toArray
  let ok ← requireSome (q.atoms.toList.foldlM (observe (fun i => a[i]?.getD 0)) true)
  return (left,if decide (q.args.size = a.size ∧ Bindings q.args a) && ok then some row else none)

private theorem trial_ok {quota es left result} (done : trial q quota h es = .ok (left,result)) :
    ∃ raw, replay q quota h es = .ok (left,raw) ∧
      result = raw.filter (fun row => decide (Statement q row.toArray)) := by
  obtain ⟨⟨fuel,raw⟩,run,rest⟩ := bind_ok.mp done
  cases raw with
  | none => cases rest; exact ⟨_,run,rfl⟩
  | some row =>
    obtain ⟨valid,hit,eq⟩ := bind_ok.mp rest
    cases eq
    refine ⟨_,run,?_⟩
    simp [observed (a:=row.toArray) (fun _ _ _ _ => rfl) (required.mp hit),Option.filter,Statement,and_assoc]

-- The next job, the next row, and a possible retry may use only
-- the unspent balance. No balance is available on a hard failure.
def Paid {α} (fuel : Nat) : Attempt (Nat × α) → Prop
  | .ok (left,_) | .error (.compatible left) => left ≤ fuel
  | .error .declined => True

private theorem paid_less {α} {a b : Nat} {r : Attempt (Nat × α)}
    (paid : Paid a r) (le : a ≤ b) : Paid b r := by
  cases r with
  | ok x => exact Nat.le_trans paid le
  | error e =>
    cases e
    · exact Nat.le_trans paid le
    · trivial

private theorem offer_paid (q h fuel e es) :
    Paid fuel (offer q h fuel e es) := by
  induction es generalizing e fuel with
  | nil | cons a es ih =>
    rw [offer]
    split
    · exact Nat.le_refl _
    · trivial
    · first
      | exact Nat.le_refl _
      | split
        · trivial
        · exact paid_less (ih _ _) (Nat.sub_le ..)

private theorem replay_paid (q fuel h es) : Paid fuel (replay q fuel h es) := by
  induction es generalizing h fuel with
  | nil => exact Nat.le_refl _
  | cons j es ih =>
    rw [replay]
    have paid := offer_paid q h fuel j.first j.more
    cases got : offer q h fuel j.first j.more with
    | error stop =>
      rw [got] at paid
      cases stop <;> exact paid
    | ok p =>
      obtain ⟨left,choice⟩ := p
      rw [got] at paid
      cases choice with
      | none => exact paid
      | some x =>
        simp only [Bind.bind,Except.bind]
        cases value : checkedValue x with
        | none => trivial
        | some y => exact paid_less (ih _ _) paid

private theorem trial_paid (q fuel h es) : Paid fuel (trial q fuel h es) := by
  have paid := replay_paid q fuel h es
  unfold trial
  cases got : replay q fuel h es with
  | error stop =>
    rw [got] at paid
    cases stop <;> exact paid
  | ok p =>
    obtain ⟨left,row⟩ := p
    rw [got] at paid
    cases row with
    | none => exact paid
    | some r =>
      simp only [Bind.bind,Except.bind]
      cases obs : q.atoms.toList.foldlM (observe (fun i => r.toArray[i]?.getD 0)) true
      · trivial
      · exact paid

-- A compiled schedule is tied to its exact query and seed addresses.
-- Reusing it for every candidate does not repeat dependency discovery.
structure Program (q : Query) (ids : List Nat) where
  private jobs : List Job
  private scheduled : schedule q (links q) q.args.size ids = some jobs

def compile (q : Query) (ids : List Nat) : Option (Program q ids) :=
  match issued : schedule q (links q) q.args.size ids with
  | none => none
  | some es => some ⟨es,issued⟩

def Program.run (p : Program q ids) (fuel : Nat) (heap : Nat → Int) :=
  trial q fuel heap p.jobs

theorem Program.run_paid (p : Program q ids) (fuel heap) :
    Paid fuel (p.run fuel heap) := trial_paid ..

theorem Program.run_ok (p : Program q ids) {fuel left result} {heap : Nat → Int}
    (scope : q.Scoped) (ok : p.run fuel heap = .ok (left,result)) :
    (∀ row, result = some row → Statement q row.toArray) ∧
    ∀ v, Statement q v → (∀ i ∈ ids, heap i = v[i]?.getD 0) → result = some v.toList := by
  obtain ⟨raw,run,filtered⟩ := trial_ok ok
  constructor
  · intro row hit
    cases raw <;> simp [filtered,Option.filter] at hit
    grind
  · intro v stmt assigned
    have same : raw = some v.toList := restored scope stmt assigned p.scheduled run
    simp [filtered,same,Option.filter,stmt]

#print axioms Program.run_paid
#print axioms Program.run_ok
end No.LateChoice.Writers

import ComputedSupport
import LateChoice
import LateInverse
import Rectangle

/- Enumerate finite original coordinates and use signed equalities to
   recover the others. A nonintegral inverse excludes one digit vector.
   A failed arithmetic or size check declines the entire enumeration. -/
namespace No.LateChoice
open SignedText AnswerSupport.Components
open AnswerSupport (checkedValue checkedValue_eq checkedExpr checkedExpr_eq cellLimit setup)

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
    (x : Expr) (y : Int) : Option Unit := do
  let p ← PolynomialFields.lowerAt q i x
  guard (PolynomialFields.within p ∧ p.x = 0 ∧ p.y = 0)
  if p.bias ≠ y then return ()
  let ok ← (q.atoms.toList.filter (readable q ids)).foldlM (observe (fetch q h)) true
  guard (!ok)

private def solve (q : Query) (ids : List Nat) (e : Equation) (i : Nat)
    (h : Heap) (y : Int) : Option (Option Int) := do
  match e.fixed <|> scale q (specializeReads q ids h e.left) with
  | some f =>
    guard (f.val.origin = i)
    return f.val.invert y
  | none =>
    conflict q ids h i (specializeReads q ids h e.left) y
    return none

private structure Link where
  origin : Nat
  right : Expr
  solve : Heap → Int → Option (Option Int)

private def prepare (q : Query) (ids : List Nat) (e : Equation) : Option Link := do
  guard ((reads e.right).all (known q ids))
  let i::is := ((reads e.left).filterMap (origin q)).filter fun j => !(ids.contains j)
    | none
  guard (is.all (· == i))
  return ⟨i,e.right,solve q ids e i⟩

-- Write each original coordinate once. The source equalities used for
-- recovery, including any alternative writers, all remain in the query.
private def schedule (q : Query) (es : List Equation) :
    Nat → List Nat → Option (List Link)
  | fuel,ids =>
    if (List.range q.args.size).all (known q ids) then some [] else
    match fuel with
    | 0 => none
    | k+1 => do
      let e ← es.findSome? (prepare q ids)
      return e :: (← schedule q es k (e.origin::ids))

private def replay (q : Query) : Heap → List Link → Option (Option (List Int))
  | h,[] => some (some (Rectangle.display q.args.toList h))
  | h,e::es => do
    let y ← checkedExpr (fetch q h) e.right
    let some z ← e.solve h y | return none
    let v ← checkedValue z
    replay q (fun i => if i = e.origin then v else h i) es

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
    (same : Expr.eval v x = y) : conflict q ids h i x y = none := by
  cases done : conflict q ids h i x y with
  | none => rfl
  | some u =>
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
    simp [guard,yes] at no

private theorem prepared {e} (stmt : Statement q v) (old : Agrees v h ids) (scope : q.Scoped)
    (hit : (links q).findSome? (prepare q ids) = some e) :
    (∀ i ∈ reads e.right, known q ids i = true) ∧
      ∀ result, e.solve h (e.right.eval v) = some result →
        result = some (v[e.origin]?.getD 0) := by
  obtain ⟨_,a,_,pos,go,_⟩ := List.findSome?_eq_some_iff.mp hit
  have mem : a ∈ links q := by simp [pos]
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
  intro answer done
  simp only [solve] at done
  split at done
  · next f built =>
    obtain ⟨_,guarded,ok⟩ := Option.bind_eq_some_iff.mp done
    cases ok
    simp [guard] at guarded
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
  · obtain ⟨_,bad,_⟩ := Option.bind_eq_some_iff.mp done
    rw [consistent stmt old ((specialized stmt old l).trans same)] at bad
    contradiction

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
private theorem restored {fuel es result} (scope : q.Scoped) (stmt : Statement q v)
    (old : Agrees v h ids) (built : schedule q (links q) fuel ids = some es)
    (done : replay q h es = some result) : result = some v.toList := by
  induction fuel generalizing ids h es with
  | zero =>
    rw [schedule] at built
    split at built
    · next ok =>
      cases built
      rw [replay,finished stmt old ok] at done
      exact (Option.some.inj done).symm
    · contradiction
  | succ k ih =>
    rw [schedule] at built
    split at built
    · next ok =>
      cases built
      rw [replay,finished stmt old ok] at done
      exact (Option.some.inj done).symm
    · obtain ⟨e,hit,step⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨tail,next,eq⟩ := Option.bind_eq_some_iff.mp step
      cases eq
      rw [replay] at done
      obtain ⟨y,eval,rest⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨solution,selected,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨ready,valid⟩ := prepared stmt old scope hit
      have val := checkedExpr_eq eval (fun i hi => fetch_ok stmt old (ready i hi))
      rw [←val] at selected
      rw [valid _ selected] at rest
      obtain ⟨z,safe,go⟩ := Option.bind_eq_some_iff.mp rest
      refine ih (h:=fun i => if i = e.origin then z else h i) ?_ next go
      intro i mem
      dsimp only
      split
      · next same => exact same.symm ▸ (checkedValue_eq safe).symm
      · next diff => exact old _ ((List.mem_cons.mp mem).resolve_left diff)

private theorem assigned (ids : List Nat) (f : Nat → Int) (i) (mem : i ∈ ids) :
    Rectangle.fill ids (ids.map f) i = f i := by
  induction ids with
  | nil => contradiction
  | cons j js ih =>
    rw [List.map_cons,Rectangle.fill]
    split
    · next eq => rw [eq]
    · next ne => exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm ne))

private def digits (vs : Array Int) (axes : List Axis) :=
  (axes.map Axis.slot).map fun i => vs[i]?.getD 0

variable {axes : List Axis} {g : Query}

private theorem inside (stmt : Statement q v) (ok : ∀ a ∈ axes, Covered q g a) :
    digits v axes ∈ Rectangle.keys (axes.map Axis.runs) := by
  induction axes with
  | nil => exact List.mem_cons_self
  | cons a tail ih =>
    obtain ⟨live,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨x,mem,slot,_⟩ := live.complete _ stmt
    simp only [digits,List.map_cons,Rectangle.keys,slot,Option.getD_some]
    exact List.mem_flatMap.mpr ⟨x,mem,List.mem_map.mpr ⟨_,ih rest,rfl⟩⟩

local instance (args : Array Arg) (a : Array Int) : Decidable (Bindings args a) := by
  unfold Bindings
  infer_instance

private def trial (q : Query) (h : Heap) (es : List Link) : Option (Option (List Int)) := do
  let some row ← replay q h es | return none
  let a := row.toArray
  let ok ← q.atoms.toList.foldlM (observe (fun i => a[i]?.getD 0)) true
  return if decide (q.args.size = a.size ∧ Bindings q.args a) && ok then some row else none

private theorem trial_ok {es result} (done : trial q h es = some result) :
    ∃ raw, replay q h es = some raw ∧
      result = raw.filter (fun row => decide (Statement q row.toArray)) := by
  obtain ⟨raw,run,rest⟩ := Option.bind_eq_some_iff.mp done
  refine ⟨_,run,?_⟩
  cases raw with
  | none => cases rest; rfl
  | some row =>
    obtain ⟨valid,hit,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [observed (a:=row.toArray) (fun _ _ _ _ => rfl) hit,Option.filter,Statement,and_assoc]

private theorem mapped {α β : Type} {f : α → Option (Option β)} {xs ys}
    (ok : List.mapM f xs = some ys) :
    (ys.filterMap id).length ≤ xs.length ∧
    (∀ x ∈ xs, ∃ result, f x = some result) ∧
    ∀ y, y ∈ ys.filterMap id ↔ ∃ x ∈ xs, f x = some (some y) := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons a xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨b,hit,ys,done,eq⟩ := ok
    cases eq
    obtain ⟨size,all,mem⟩ := ih done
    refine ⟨?_,List.forall_mem_cons.mpr ⟨⟨_,hit⟩,all⟩,fun y => ?_⟩
    · cases b <;> simp [size,Nat.le_succ_of_le size]
    · cases b <;> simp [mem] <;> grind

-- Arbitrary finite axes may overlap. Soundness only needs each axis
-- to cover every genuine row. Count the whole box before expanding it.
def completeRows (q : Query) (axes : List Axis) : Option (List (List Int)) := do
  guard (0 < q.args.size)
  let box := axes.map Axis.runs
  if axes.any (fun a => RankedRuns.size a.runs == 0) then return []
  guard (q.args.size * Rectangle.width box ≤ cellLimit)
  let ids := axes.map Axis.slot
  let es ← schedule q (links q) q.args.size ids
  let tried ← (Rectangle.keys box).mapM fun ds => trial q (Rectangle.fill ids ds) es
  return tried.filterMap id

theorem completeRows_ok {rows} (scope : q.Scoped)
    (covered : ∀ a ∈ axes, Covered q g a)
    (ok : completeRows q axes = some rows) :
    q.args.size * rows.length ≤ cellLimit ∧
      ∀ row, row ∈ rows ↔ Statement q row.toArray := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  · next none =>
    obtain ⟨a,mem,empty⟩ := List.any_eq_true.mp none
    cases ok
    exact ⟨by simp,fun row => iff_of_false (by simp) ((covered a mem).empty (beq_iff_eq.mp empty))⟩
  · obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,paid,rest⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨es,built,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨tried,done,final⟩ := Option.bind_eq_some_iff.mp rest
    cases final
    obtain ⟨length,all,mem⟩ := mapped done
    rw [Rectangle.length] at length
    refine ⟨Nat.le_trans (Nat.mul_le_mul_left _ length) (by simpa [guard] using paid),
      fun row => (mem row).trans ?_⟩
    constructor
    · rintro ⟨_,_,run⟩
      obtain ⟨raw,_,eq⟩ := trial_ok run
      cases raw <;> simp [Option.filter] at eq
      exact eq.2.symm ▸ eq.1
    · intro stmt
      have found := inside stmt covered
      obtain ⟨result,run⟩ := all _ found
      obtain ⟨raw,attempt,eq⟩ := trial_ok run
      have same := restored scope stmt (fun i seen => assigned _ _ i seen) built attempt
      refine ⟨_,found,?_⟩
      simpa [eq,same,Option.filter,stmt] using run

-- Keep unary factors whose signed residual lowers at their original
-- coordinate. Leave every other comparison for the final check.
private inductive Factor where
  | keep
  | defer (slot : Nat)
  | shared

private def factor (q : Query) (t : Atom) : Factor :=
  match ports q t with
  | [] => .keep
  | j::js =>
    if !js.all (· == j) then .shared
    else if (PolynomialFields.lowerAt q j (.bin .sub t.left t.right)).any PolynomialFields.within
      then .keep else .defer j

private def retain (fs : Array Factor) (i : Nat) :=
  match fs[i]? with
  | some .keep => true
  | _ => false

private def seeds (q : Query) (fs : Array Factor) : List Axis :=
  let g := retained q (retain fs)
  let p := partition g
  (Rectangle.coordinates [] q.args.toList).filterMap (project g p)

-- A newly projected run may be much wider than the inputs already
-- determining that field. Preserve a complete schedule before admitting
-- extra axes. An empty projected run settles the whole product.
private def choose (q : Query) (fs : Array Factor) (axes : List Axis) :=
  let delayed := fs.toList.filterMap fun f =>
    match f with
    | .defer j => some j
    | _ => none
  if delayed.isEmpty || axes.any (fun a => RankedRuns.size a.runs == 0) then axes else
  let prior := axes.filter fun a => !delayed.contains a.slot
  if (schedule q (links q) q.args.size (prior.map Axis.slot)).isSome then prior else axes

def rows (q : Query) : Option (List (List Int)) := do
  guard (q.args.size * setup q ≤ cellLimit)
  let fs := q.atoms.map (factor q)
  completeRows q (choose q fs (seeds q fs))

theorem rows_ok {out} (scope : q.Scoped) (ok : rows q = some out) :
    q.args.size * out.length ≤ cellLimit ∧
      ∀ row, row ∈ out ↔ Statement q row.toArray := by
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ok
  let fs := q.atoms.map (factor q)
  apply completeRows_ok (g:=retained q (retain fs)) scope _ done
  intro axis mem
  have inside : axis ∈ seeds q fs := by
    change axis ∈ choose q fs (seeds q fs) at mem
    unfold choose at mem
    dsimp only at mem
    split at mem
    · exact mem
    · split at mem
      · exact (List.mem_filter.mp mem).1
      · exact mem
  obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp inside
  exact (projected scope hit).2

-- The last displayed slot aliases the second private input.
#guard Id.run do
  let some d := Application.parse ("p : int -> int -> int -> type = x y c => " ++
    "lt (int_mul (int_add x x) (int_add x 2)) 30 & " ++
    "not (ne (int_mul 2 x) (int_mul 3 y)). %query p (sub 1 X) (int_add Y 2) Y.")
    | return false
  let some out := rows d.query | return false
  return out.Perm [[-3,-2,-4,4,-4],[0,0,-2,1,-2]]

#print axioms completeRows_ok
#print axioms rows_ok
end No.LateChoice

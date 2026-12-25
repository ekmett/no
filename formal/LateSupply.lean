import LateChoice

/- A proposal may defer comparisons between different axes. Every
   other free field must be supplied by an original defining equation,
   after its inputs have become available. None of those equations is
   removed from the final branch check. -/
namespace No.LateChoice
open SignedText AnswerSupport.Components

structure Step where
  position : Nat
  reverse : Bool

private def sides (t : Atom) (rev : Bool) :=
  if rev then (t.right,t.left) else (t.left,t.right)

-- Normalize only the destination of the supplied equality. Pins are
-- constants and repeated aliases read their original coordinate.
def destination (q : Query) (x : Expr) : Option (Nat × AffineView.View) := do
  let i ← (reads x).findSome? (origin q)
  let p ← PolynomialFields.lowerAt q i x
  guard (PolynomialFields.within p ∧ p.y = 0 ∧ (p.x = 1 ∨ p.x = -1))
  return (i,⟨p.x == -1,p.bias⟩)

theorem destination_iff {q : Query} {v : Array Int} {i f x}
    (size : q.args.size = v.size) (args : Bindings q.args v)
    (hit : destination q x = some (i,f)) (y : Int) :
    x.eval v = y ↔ v[i]?.getD 0 = f.inverse.eval y := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨p,built,checked⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,ok,done⟩ := Option.bind_eq_some_iff.mp checked
  have flags : p.y = 0 ∧ (p.x = 1 ∨ p.x = -1) := by
    simp [guard] at ok
    omega
  cases done
  obtain ⟨square,sign⟩ := flags
  rw [eq_comm (a:=v[i]?.getD 0),AffineView.View.inv_eq,eq_comm (a:=y),
    ← PolynomialFields.lowerAt_bound size args built]
  rcases sign with h|h <;>
    simp [SpanCheck.eval,QuadraticBounds.term,AffineView.View.eval,square,h] <;> omega

-- The supplied position must be an equality with a real destination.
private def equation (q : Query) (e : Step) : Option (Nat × AffineView.View × Expr) := do
  let t ← q.atoms[e.position]?
  guard (!t.less && t.negated)
  let (lhs,rhs) := sides t e.reverse
  let (i,f) ← destination q lhs
  return (i,f,rhs)

variable {q g : Query} {v w : Array Int} {i : Nat} {axis : Axis}

private theorem equation_ok {e f rhs} (scope : q.Scoped) (stmt : Statement q v)
    (read : equation q e = some (i,f,rhs)) :
    rhs.Scoped q.args.size ∧ v[i]?.getD 0 = f.inverse.eval (rhs.eval v) := by
  unfold equation at read
  obtain ⟨t,pos,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,h,done⟩ := Option.bind_eq_some_iff.mp rest
  have flags : t.less = false ∧ t.negated = true := by simpa [guard] using h
  have hit := Array.mem_of_getElem? pos
  have eq : t.left.eval v = t.right.eval v := by
    simpa [Atom.holds,flags.1,flags.2] using stmt.2.2 _ hit
  have ordered : (sides t e.reverse).2.Scoped q.args.size ∧
      (sides t e.reverse).1.eval v = (sides t e.reverse).2.eval v := by
    obtain ⟨l,r⟩ := scope.terms _ hit
    unfold sides
    split
    · exact ⟨l,eq.symm⟩
    · exact ⟨r,eq⟩
  obtain ⟨⟨_,_⟩,target,eq⟩ := Option.bind_eq_some_iff.mp done
  cases eq
  exact ⟨ordered.1,(destination_iff stmt.1 stmt.2.1 target _).mp ordered.2⟩

private def available (q : Query) (p : Partition) (axes : List Axis) (written : List Nat) (i : Nat) :=
  match origin q i with
  | none => true
  | some j => written.contains j ||
    axes.any (fun a => p.owner i == p.owner a.slot)

private def supply (q : Query) (p : Partition) (axes : List Axis) : List Nat → List Step → Option (List Nat)
  | known,[] => some known
  | known,e::rest => do
    let (j,_,x) ← equation q e
    guard ((reads x).all (available q p axes known))
    supply q p axes (j::known) rest

private def Marked (v w : Array Int) (xs : List Nat) := ∀ i ∈ xs, v[i]? = w[i]?

private theorem constant (left : Statement q v) (right : Statement q w)
    (atIx : i < q.args.size) (fixed : origin q i = none) : v[i]? = w[i]? := by
  have pos := Array.getElem?_eq_getElem atIx
  rw [origin,pos,Option.bind_some] at fixed
  change (if q.args[i].value.isSome then none else some q.args[i].origin) = none at fixed
  cases value : q.args[i].value with
  | none => simp [value] at fixed
  | some z => exact (fixed_read left pos value).trans (fixed_read right pos value).symm

-- This includes every occurrence of a repeated original input.
theorem Covered.same (ok : Covered q g axis) (left : Statement q v) (right : Statement q w)
    (agree : v[axis.slot]? = w[axis.slot]?)
    (owned : (partition g).owner i = (partition g).owner axis.slot) : v[i]? = w[i]? := by
  obtain ⟨x,_,slot,l⟩ := ok.complete _ left
  obtain ⟨y,_,other,r⟩ := ok.complete _ right
  have eq := Option.some.inj (slot.symm.trans (agree.trans other))
  subst y
  exact (l _ owned).symm.trans (r _ owned)

variable {axes : List Axis} {known done : List Nat}

private theorem accessible (left : Statement q v) (right : Statement q w)
    (complete : ∀ a ∈ axes, Covered q g a)
    (agree : ∀ a ∈ axes, v[a.slot]? = w[a.slot]?) (marked : Marked v w known)
    (atIx : i < q.args.size) (hit : available q (partition g) axes known i = true) :
    v[i]? = w[i]? := by
  unfold available at hit
  split at hit
  · exact constant left right atIx (by assumption)
  next j live =>
    rw [Bool.or_eq_true] at hit
    rcases hit with seen | covered
    · obtain ⟨_,l,l'⟩ := read_original live left
      obtain ⟨_,r,r'⟩ := read_original live right
      exact l.trans (l'.symm.trans ((marked j (List.contains_iff_mem.mp seen)).trans (r'.trans r.symm)))
    · obtain ⟨a,mem,owned⟩ := List.any_eq_true.mp covered
      exact (complete _ mem).same left right (agree _ mem) (beq_iff_eq.mp owned)

private theorem supplied {plan} (scope : q.Scoped) (left : Statement q v) (right : Statement q w)
    (complete : ∀ a ∈ axes, Covered q g a)
    (agree : ∀ a ∈ axes, v[a.slot]? = w[a.slot]?)
    (marked : Marked v w known) (hit : supply q (partition g) axes known plan = some done) :
    Marked v w done := by
  induction plan generalizing known with
  | nil =>
    cases hit
    exact marked
  | cons e rest ih =>
    simp [supply,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨i,f,x,eq,ready,tail⟩ := hit
    obtain ⟨scopedX,l⟩ := equation_ok scope left eq
    have r := (equation_ok scope right eq).2
    have shared := eval_reads (a:=v) (b:=w) scopedX
      (fun k present inside => accessible left right complete agree marked inside (ready _ present))
    have same := l.trans ((congrArg f.inverse.eval shared).trans r.symm)
    apply ih _ tail
    refine List.forall_mem_cons.mpr ⟨?_,marked⟩
    by_cases live : i < q.args.size
    · have lv : i < v.size := left.1 ▸ live
      have lw : i < w.size := right.1 ▸ live
      simpa [lv,lw] using same
    · simp [←left.1,←right.1,live]

-- Each independent seed needs finite runs before any branch begins.
-- The cap applies to each candidate digit, never to a Cartesian box.
def admit (q : Query) (keep : Nat → Bool) (slots : List Nat) (steps : List Step)
    (limit : Nat) : Option (List Axis) := do
  let g := retained q keep
  let p := partition g
  guard (slots.map p.owner).Nodup
  let axes ← slots.mapM (project g p)
  guard (axes.all fun a => decide (RankedRuns.size a.runs ≤ limit))
  let known ← supply q p axes [] steps
  guard ((List.range q.args.size).all (available q p axes known))
  return axes

variable {keep : Nat → Bool} {slots : List Nat} {steps : List Step} {limit : Nat}

private theorem members (scope : q.Scoped)
    (hit : slots.mapM (project (retained q keep) (partition (retained q keep))) = some axes) :
    axes.map Axis.slot = slots ∧ ∀ a ∈ axes, Covered q (retained q keep) a := by
  induction slots generalizing axes with
  | nil => cases hit; simp
  | cons i tail ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at hit
    obtain ⟨a,proj,as,rest,rfl⟩ := hit
    obtain ⟨pos,ok⟩ := projected scope proj
    obtain ⟨names,more⟩ := ih rest
    exact ⟨by simp [pos,names],List.forall_mem_cons.mpr ⟨ok,more⟩⟩

private theorem same_slot (ok : Covered q g axis) (left : Statement q v)
    (eq : v[axis.slot]?.bind (RankedRuns.rank axis.runs) =
      w[axis.slot]?.bind (RankedRuns.rank axis.runs)) :
    v[axis.slot]? = w[axis.slot]? := by
  obtain ⟨n,_,hit,_⟩ := ok.unique left
  have l := ((ok.branch_iff _).mp hit).2
  have r := eq.symm.trans l
  obtain ⟨x,sx,rx⟩ := Option.bind_eq_some_iff.mp l
  obtain ⟨y,sy,ry⟩ := Option.bind_eq_some_iff.mp r
  rw [sx,sy,←(ok.normal.rank_iff x n).mp rx,←(ok.normal.rank_iff y n).mp ry]

-- Digit vectors distinguish full witnesses after recheck, even when
-- the displayed answer hides a sign. They need not all be inhabited.
theorem admitted (scope : q.Scoped) (ok : admit q keep slots steps limit = some axes) :
    axes.map Axis.slot = slots ∧
    (∀ a ∈ axes, Covered q (retained q keep) a ∧ RankedRuns.size a.runs ≤ limit) ∧
    ∀ v w, Statement q v → Statement q w →
      (∀ a ∈ axes, v[a.slot]?.bind (RankedRuns.rank a.runs) =
        w[a.slot]?.bind (RankedRuns.rank a.runs)) → v = w := by
  simp [admit,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,hit,small,done,ordered,full,rfl⟩ := ok
  obtain ⟨names,all⟩ := members scope hit
  refine ⟨names,fun a h => ⟨all a h,small _ h⟩,?_⟩
  intro x y left right eq
  have same := fun a h => same_slot (all a h) left (eq a h)
  have marked := supplied scope left right all same (by simp [Marked]) ordered
  apply Array.ext (left.1.symm.trans right.1)
  intro i l r
  have inside : i < q.args.size := left.1.symm ▸ l
  have observed := accessible left right all same marked inside (full i inside)
  simpa [l,r] using observed

-- This compares run cardinalities, including gaps, before using an
-- original address as a deterministic tie breaker.
def before (address : Nat → Nat) (a b : Axis) :=
  RankedRuns.size a.runs < RankedRuns.size b.runs ∨
    RankedRuns.size a.runs = RankedRuns.size b.runs ∧ address a.slot ≤ address b.slot

instance (address : Nat → Nat) (a b : Axis) : Decidable (before address a b) := by
  unfold before
  infer_instance

private def best (address : Nat → Nat) (a : Axis) : List Axis → Axis
  | [] => a
  | b::bs => best address (if before address a b then a else b) bs

private theorem minimum (address : Nat → Nat) (a : Axis) (bs : List Axis) :
    best address a bs ∈ a::bs ∧ ∀ b ∈ a::bs, before address (best address a bs) b := by
  induction bs generalizing a with
  | nil => simp [best,before]
  | cons b bs ih =>
    rw [best]
    split
    · next h =>
      obtain ⟨mem,all⟩ := ih a
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp all
      refine ⟨?_,List.forall_mem_cons.mpr ⟨first,List.forall_mem_cons.mpr ⟨?_,rest⟩⟩⟩
      · simp only [List.mem_cons] at mem ⊢
        exact Or.imp_right Or.inr mem
      · unfold before at *
        omega
    · next h =>
      obtain ⟨mem,all⟩ := ih b
      refine ⟨List.mem_cons_of_mem _ mem,List.forall_mem_cons.mpr ⟨?_,all⟩⟩
      have first := all b List.mem_cons_self
      unfold before at *
      omega

def discover (q : Query) (keep : Nat → Bool) (slots : List Nat) (steps : List Step) (limit : Nat)
    (address : Nat → Nat := id) : Option Axis := do
  let a::others ← admit q keep slots steps limit | none
  return best address a others

theorem selected {address} (scope : q.Scoped) (ok : discover q keep slots steps limit address = some axis) :
    Covered q (retained q keep) axis ∧ axis.slot ∈ slots ∧
    ∃ candidates, admit q keep slots steps limit = some candidates ∧
      axis ∈ candidates ∧ ∀ b ∈ candidates, before address axis b := by
  obtain ⟨xs,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases xs with
  | nil => contradiction
  | cons a rest =>
    cases ok
    obtain ⟨names,all,_⟩ := admitted scope found
    obtain ⟨mem,first⟩ := minimum address a rest
    exact ⟨(all _ mem).1,names ▸ List.mem_map_of_mem mem,_,found,mem,first⟩

theorem discovered {src all d address} (parsed : Application.parse src all = some d)
    (ok : discover d.query keep slots steps limit address = some axis) :
    d.Realizes v ↔ ∃ n < RankedRuns.size axis.runs, Rechecked d.query axis n v :=
  recheck parsed (selected (Application.wellScoped (Application.legal parsed).2) ok).1

-- A private input can be the first known value of a shared result.
-- Both incoming equations of the cycle still have to hold.
#guard Id.run do
  let some q := parse ("p : int -> int -> int -> type = down x y => " ++
      "not (ne x (int_add (int_mul 2 y) 14)) & not (ne down (int_mul 3 x)) & " ++
      "not (ne y (int_add (int_mul 3 x) (-17))). " ++
      "%query p (int_add A 2) (sub 1 B) (int_add C 2).") | return false
  let some a := discover q (fun _ => true) [3] [] 1 | return false
  return RankedRuns.values a.runs == [10] &&
    preview a 0 == some #[12,4,-5,10,-3,-7]

-- Multiplication by a unit gives a reversible read. The repeated
-- destination is still checked, leaving the roots of x² + x − 2.
#guard Id.run do
  let some q := parse ("p : int -> int -> type = x y => not (ne x (mul 1 y)) & " ++
      "not (ne y (sub (add (mul x x) (mul 2 y)) 2)). %query p _ _.") | return false
  let some a := discover q (fun _ => true) [0] [] 2 | return false
  return RankedRuns.values a.runs == [-2,1]

-- The independently admissible value x = 2 has no partner with x < y.
#guard Id.run do
  let some q := parse ("p : int -> int -> type = x y => " ++
      "lt (mul (add x x) (add x 2)) 30 & lt (mul (add y y) (add y 2)) 30 & " ++
      "lt x y. %query p _ _.") | return false
  let keep := fun i : Nat => decide (i < 2)
  let some a := discover q keep [1,0] [] 7 | return false
  let some final := branch q a 6 | return false
  return a.slot == 0 && RankedRuns.select a.runs 6 == some 2 &&
    decide (Statement (retained q keep) #[2,2]) &&
    !(decide (Statement final #[2,2])) &&
    (discover q keep [0] [] 7).isNone && (discover q keep [0,1] [] 6).isNone

-- A mixed destination must be supplied in an actual permitted direction.
#guard Id.run do
  let some q := parse ("p : int -> int -> int -> type = x y z => " ++
      "lt (mul (add x x) (add x 2)) 30 & lt (mul (add y y) (add y 2)) 30 & " ++
      "not (ne (mul x y) z). %query p _ _ _.") | return false
  let keep := fun i : Nat => decide (i < 2)
  let tryPlan := fun steps => discover q keep [0,1] steps 7
  let some a := tryPlan [⟨2,true⟩] | return false
  let some first := branch q a 0 | return false
  return (tryPlan []).isNone && (tryPlan [⟨2,false⟩]).isNone &&
    decide (Statement first #[-4,-3,12]) && !(decide (Statement first #[-4,-3,13]))

-- A pinned reflection supplies a repeated destination. Its other
-- occurrence feeds a translated product at the next step.
#guard Id.run do
  let some q := parse ("p : int -> int -> int -> int -> int -> int -> type = x y z alt w c => " ++
      "lt (mul (add x x) (add x 2)) 30 & lt (mul (add y y) (add y 2)) 30 & " ++
      "not (ne (mul x y) (sub c alt)) & not (ne (add w 1) (mul z x)). " ++
      "%query p _ _ Z Z _ 5.") | return false
  let plan := fun steps => discover q (fun i => decide (i < 2)) [0,1] steps 7
  let some a := plan [⟨2,true⟩,⟨3,false⟩] | return false
  let some first := branch q a 0 | return false
  return (plan [⟨3,false⟩,⟨2,true⟩]).isNone &&
    decide (Statement first #[-4,-3,-7,-7,27,5]) &&
    !(decide (Statement first #[-4,-3,-7,-7,28,5]))

-- An impossible linear backedge refutes the branch. A higher-degree
-- residual can instead leave the query open, even with a real witness.
#guard Id.run do
  let some empty := parse "p : int -> type = x => not (ne x (add (mul 3 x) 1)). %query p _."
    | return false
  let some hard := parse ("p : int -> int -> type = x y => not (ne x (mul y y)) & " ++
    "not (ne y (mul x x)). %query p _ _.") | return false
  let some a := discover empty (fun _ => true) [0] [] 1 | return false
  return RankedRuns.size a.runs == 0 &&
    (discover hard (fun _ => true) [0] [] 10).isNone && decide (Statement hard #[1,1])

#print axioms destination_iff
#print axioms admitted
#print axioms selected
#print axioms discovered
end No.LateChoice

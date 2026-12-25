import LateChoice
import LateInverse

/- A proposal may defer comparisons between different axes. Every
   other free field must be supplied by an original defining equation,
   after its inputs have become available. None of those equations is
   removed from the final branch check. -/
namespace No.LateChoice
open SignedText AnswerSupport.Components

variable {q g : Query} {v w : Array Int} {i : Nat} {axis : Axis}

-- Transport the multiplier's zero to the selected pivot. Only one
-- rank lookup is needed, independently of the width of each run.
theorem rank_zero_iff {rs} (normal : RankedRuns.Normal rs) (pivot factor : AffineView.View) :
    RankedRuns.rank rs (pivot.eval (factor.inverse.eval 0)) = none ↔
      ∀ z, pivot.eval z ∈ RankedRuns.values rs → factor.eval z ≠ 0 := by
  constructor
  · intro none z inside zero
    obtain ⟨n,seen⟩ := List.mem_iff_getElem?.mp inside
    have digit := (normal.rank_iff _ n).mpr ((RankedRuns.select_eq rs n).trans seen)
    rw [←zero,AffineView.View.cancel] at none
    simp [digit] at none
  · intro all
    cases digit : RankedRuns.rank rs (pivot.eval (factor.inverse.eval 0)) with
    | none => rfl
    | some n =>
      have seen := (normal.rank_iff _ n).mp digit
      rw [RankedRuns.select_eq] at seen
      exact False.elim (all _ (List.mem_iff_getElem?.mpr ⟨n,seen⟩)
        (AffineView.View.undo factor 0))

-- A field in an independent projection may itself be translated or
-- reflected. Only the owning component supplies a valid field formula.
private def protects (p : Partition) (i : Nat) (f : AffineView.View) (a : Axis) : Bool :=
  if let some col := a.fields[i]? then
    let field : AffineView.View := ⟨col.x == -1,col.bias⟩
    p.owner i == p.owner a.slot && col.y == 0 && (col.x == 1 || col.x == -1) &&
      (RankedRuns.rank a.runs (field.inverse.eval (f.inverse.eval 0))).isNone
  else false

private theorem protects_ok {f} (ok : Covered q g axis) (stmt : Statement q v)
    (safe : protects (partition g) i f axis = true) : f.eval (v[i]?.getD 0) ≠ 0 := by
  unfold protects at safe
  split at safe <;> try contradiction
  next col hit =>
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Option.isNone_iff_eq_none] at safe
    obtain ⟨⟨⟨owned,square⟩,sign⟩,none⟩ := safe
    let field : AffineView.View := ⟨col.x == -1,col.bias⟩
    obtain ⟨x,mem,_,read⟩ := ok.complete _ stmt
    have value : v[i]? = some (field.eval x) := by
      rw [←read i owned]
      rcases sign with h|h <;>
        simp [SpanRows.values,hit,SpanCheck.eval,QuadraticBounds.term,square,field,h,
          AffineView.View.eval] <;> omega
    have pivot : field.inverse.eval (v[i]?.getD 0) = x := by simp [value]
    exact (rank_zero_iff ok.normal field.inverse f).mp none _ (pivot.symm ▸ mem)

def nonzero (q : Query) (p : Partition) (axes : List Axis) (x : Expr) : Bool :=
  match destination q x with
  | some (i,f) => axes.any (protects p i f)
  | none => (PolynomialFields.closedValue q x).any (· != 0)

theorem nonzero_ok {axes x} (stmt : Statement q v)
    (complete : ∀ a ∈ axes, Covered q g a)
    (safe : nonzero q (partition g) axes x = true) : x.eval v ≠ 0 := by
  unfold nonzero at safe
  split at safe <;> try contradiction
  next i f hit =>
    obtain ⟨a,h,check⟩ := List.any_eq_true.mp safe
    intro zero
    have value := (destination_iff stmt.1 stmt.2.1 hit 0).mp zero
    exact protects_ok (complete _ h) stmt check (by simp [value])
  next =>
    obtain ⟨z,hit,ne⟩ := (Option.any_eq_true ..).mp safe
    rw [PolynomialFields.closedValue_ok stmt hit]
    exact bne_iff_ne.mp ne

private def available (q : Query) (p : Partition) (axes : List Axis) (written : List Nat) (i : Nat) :=
  match origin q i with
  | none => true
  | some j => written.contains j ||
    axes.any (fun a => p.owner i == p.owner a.slot)

private def ready q p axes known (x : Expr) := (reads x).all (available q p axes known)

-- Follow the unknown operand only. A known value suffices for + and
-- −. For multiplication its zero must also be excluded. A remaining
-- one-origin expression can have a repeated input such as y+y.
private def isolate (q : Query) (p : Partition) (axes : List Axis) (known : List Nat) :
    Expr → Option Nat
  | .bin op x y =>
    let l := ready q p axes known x
    let r := ready q p axes known y
    if l && !r && (op != .mul || nonzero q p axes x) then isolate q p axes known y
    else if r && !l && (op != .mul || nonzero q p axes y) then isolate q p axes known x
    else (target q (.bin op x y)).map Target.origin
  | x => (target q x).map Target.origin

private def supply (q : Query) (p : Partition) (axes : List Axis) : List Nat → List Step → Option (List Nat)
  | known,[] => some known
  | known,e::rest => do
    let (x,y) ← oriented q e
    guard (ready q p axes known y)
    let i ← isolate q p axes known x
    supply q p axes (i::known) rest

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

private theorem target_same {x : Expr} (scope : q.Scoped) (left : Statement q v)
    (right : Statement q w) (equal : x.eval v = x.eval w)
    (hit : (target q x).map Target.origin = some i) : v[i]? = w[i]? := by
  obtain ⟨f,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have l := (target_iff left.1 left.2.1 found _).mp equal
  have r := (target_iff right.1 right.2.1 found _).mp rfl
  have bound := target_lt scope found
  have lv : f.origin < v.size := left.1 ▸ bound
  have lw : f.origin < w.size := right.1 ▸ bound
  simpa [lv,lw] using Option.some.inj (l.symm.trans r)

theorem cancel_operand (op : Op) (x y z : Int) (live : op = .mul → x ≠ 0) :
    (op.eval x y = op.eval x z → y = z) ∧ (op.eval y x = op.eval z x → y = z) := by
  cases op with
  | add | sub => simp only [Op.eval]; omega
  | mul => exact ⟨Int.eq_of_mul_eq_mul_left (live rfl),Int.eq_of_mul_eq_mul_right (live rfl)⟩

private theorem isolated {x : Expr} (scope : q.Scoped) (left : Statement q v)
    (right : Statement q w) (complete : ∀ a ∈ axes, Covered q g a)
    (shared : ∀ t : Expr, t.Scoped q.args.size → ready q (partition g) axes known t = true →
      t.eval v = t.eval w)
    (inside : x.Scoped q.args.size) (equal : x.eval v = x.eval w)
    (hit : isolate q (partition g) axes known x = some i) : v[i]? = w[i]? := by
  induction x with
  | arg | lit => exact target_same scope left right equal hit
  | bin op x y l r =>
    rw [isolate] at hit
    split at hit
    · next check =>
      simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at check
      have safe : op = .mul → x.eval v ≠ 0 :=
        fun eq => nonzero_ok left complete (check.2.resolve_left (by simp [eq]))
      simp only [Expr.eval,← shared x inside.1 check.1.1] at equal
      exact r inside.2 ((cancel_operand op _ _ _ safe).1 equal) hit
    split at hit
    · next check =>
      simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at check
      have safe : op = .mul → y.eval v ≠ 0 :=
        fun eq => nonzero_ok left complete (check.2.resolve_left (by simp [eq]))
      simp only [Expr.eval,← shared y inside.2 check.1.1] at equal
      exact l inside.1 ((cancel_operand op _ _ _ safe).2 equal) hit
    · exact target_same scope left right equal hit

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
    obtain ⟨x,y,found,read,i,writer,tail⟩ := hit
    obtain ⟨sx,sy,l⟩ := oriented_ok scope left found
    have r := (oriented_ok scope right found).2.2
    have shared (t : Expr) (valid : t.Scoped q.args.size)
        (seen : ready q (partition g) axes known t = true) : t.eval v = t.eval w :=
      eval_reads valid (fun _ mem bound =>
        accessible left right complete agree marked bound (List.all_eq_true.mp seen _ mem))
    have equal := l.trans ((shared _ sy read).trans r.symm)
    have same := isolated scope left right complete shared sx equal writer
    exact ih (List.forall_mem_cons.mpr ⟨same,marked⟩) tail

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

-- A doubled alias is injective, but an odd right-hand side has no
-- inverse. Subtracting those aliases would erase the unknown.
#guard Id.run do
  let some q := parse ("p : int -> int -> int -> type = x y z => " ++
      "lt (mul (add x x) (add x 2)) 30 & not (ne (add y z) (mul 3 x)). " ++
      "%query p _ Y Y.") | return false
  let step := Step.mk 1 false
  let some (f,_) := equation q step | return false
  let some a := discover q (· == 0) [0] [step] 7 | return false
  return f.origin == 1 && f.invert (-9) == none && f.invert (-6) == some (-3) &&
    (target q (.bin .sub (.arg 1) (.arg 2))).isNone &&
    decide (Statement q #[-2,-3,-3]) && RankedRuns.size a.runs == 7

-- The zero of 1-x is at pivot 1. Removing the
-- exclusion leaves a free y at x = 1, z = 0.
#guard Id.run do
  let some q := parse ("p : int -> int -> int -> type = x y z => " ++
      "lt (mul (add x x) (add x 2)) 30 & lt (mul (add z z) (add z 2)) 30 & " ++
      "ne (sub 1 x) 0 & not (ne (mul 2 (mul (sub 1 x) y)) z). %query p _ _ _.")
    | return false
  let solve := fun n : Nat => admit q (fun i => decide (i < n)) [0,2] [⟨3,false⟩] 7
  let some [a,_] := solve 3 | return false
  let free := retained q (· != 2)
  return (RankedRuns.rank a.runs 0).isSome && (RankedRuns.rank a.runs 1).isNone &&
    (solve 2).isNone && decide (Statement q #[0,-2,-4]) &&
    decide (Statement free #[1,0,0]) && decide (Statement free #[1,41,0])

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

#print axioms rank_zero_iff
#print axioms nonzero_ok
#print axioms admitted
#print axioms selected
#print axioms discovered
end No.LateChoice

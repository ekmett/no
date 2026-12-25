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

-- The supplied position must be an equality with a real destination.
private def equation (q : Query) (e : Step) : Option (Nat × Expr) := do
  let t ← q.atoms[e.position]?
  guard (!t.less && t.negated)
  let (.arg i,rhs) := sides t e.reverse | none
  return (i,rhs)

variable {q g : Query} {v w : Array Int} {i : Nat} {axis : Axis}

private theorem equation_ok {e rhs} (scope : q.Scoped) (stmt : Statement q v)
    (read : equation q e = some (i,rhs)) :
    rhs.Scoped q.args.size ∧ v[i]?.getD 0 = rhs.eval v := by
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
  split at done <;> try contradiction
  next j x chosen =>
    cases done
    rw [chosen] at ordered
    exact ordered

private def available (q : Query) (p : Partition) (axes : List Axis) (written : List Nat) (i : Nat) :=
  match origin q i with
  | none => true
  | some j => written.contains j ||
    axes.any (fun a => p.owner i == p.owner a.slot)

private def supply (q : Query) (p : Partition) (axes : List Axis) : List Nat → List Step → Option (List Nat)
  | known,[] => some known
  | known,e::rest => do
    let (i,x) ← equation q e
    let j ← origin q i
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
    obtain ⟨i,x,eq,j,live,ready,tail⟩ := hit
    obtain ⟨scopedX,l⟩ := equation_ok scope left eq
    have r := (equation_ok scope right eq).2
    have shared := eval_reads (a:=v) (b:=w) scopedX
      (fun k present inside => accessible left right complete agree marked inside (ready _ present))
    obtain ⟨_,lhs,src⟩ := read_original live left
    obtain ⟨_,rhs,dst⟩ := read_original live right
    have same := l.trans (shared.trans r.symm)
    simp only [lhs,rhs,Option.getD_some] at same
    exact ih (List.forall_mem_cons.mpr
      ⟨src.trans (by rw [same]; exact dst.symm),marked⟩) tail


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

#print axioms admitted
#print axioms selected
#print axioms discovered
end No.LateChoice

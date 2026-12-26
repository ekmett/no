import Compare
import BoundaryPlan

/- Append a deterministic arithmetic suffix for public definitions.
   A step introduces exactly one slot. Arithmetic reads only earlier
   slots, and a literal consumes no entry of the private record. -/
namespace No.PublicExtend
open Record (Plan values prepare Binds)

inductive Op where
  | lit (n : Nat)
  | add (a b : Nat)
  | mul (a b : Nat)
  deriving DecidableEq, Repr

def Op.slot : Op → Option Nat
  | .lit n => some n
  | _ => none

def Op.gates (op : Op) (i : Nat) : List Gate :=
  match op with
  | .lit _ => []
  | .add a b => [.add a b i]
  | .mul a b => [.mul a b i]

def Op.eval (op : Op) (v : Values) : Nat :=
  match op with
  | .lit n => n
  | .add a b => v a + v b
  | .mul a b => v a * v b

def Scoped (p : Plan) := ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length

-- Compute the boundary once for the entire gate list.
instance (p : Plan) : Decidable (Scoped p) :=
  let n := p.slots.length
  inferInstanceAs (Decidable (∀ g ∈ p.gates, ∀ i ∈ g.reads, i < n))

def Op.inputs (op : Op) (p : Plan) : Prop :=
  match op with
  | .lit n => n < 2^p.width
  | .add a b | .mul a b => a < p.slots.length ∧ b < p.slots.length

instance (op : Op) (p : Plan) : Decidable (op.inputs p) := by
  cases op <;> unfold Op.inputs <;> infer_instance

def Op.Valid (op : Op) (p : Plan) := Scoped p ∧ op.inputs p

private def suffix (i : Nat) : List Op → List Gate
  | [] => []
  | op::ops => op.gates i ++ suffix (i+1) ops

def plan (p : Plan) (ops : List Op) : Plan :=
  ⟨p.width,p.slots ++ ops.map Op.slot,p.gates ++ suffix p.slots.length ops⟩

def one (p : Plan) (op : Op) := plan p [op]

def Valid (p : Plan) : List Op → Prop
  | [] => True
  | op::ops => op.Valid p ∧ Valid (one p op) ops

def Solved (p : Plan) (ws : List Nat) :=
  ∃ xs, prepare p xs = some ws ∧ Record.check p xs = true

theorem width (p : Plan) (ops : List Op) : (plan p ops).width = p.width := rfl

theorem slots_length (p : Plan) (ops : List Op) :
    (plan p ops).slots.length = p.slots.length + ops.length := by simp [plan]

theorem le_slots (p : Plan) (ops : List Op) : p.slots.length ≤ (plan p ops).slots.length := by
  rw [slots_length]; exact Nat.le_add_right ..

theorem one_slots (p : Plan) (op : Op) : (one p op).slots = p.slots ++ [op.slot] := rfl

theorem one_gates (p : Plan) (op : Op) :
    (one p op).gates = p.gates ++ op.gates p.slots.length := by simp [one,plan,suffix]

@[simp] theorem plan_nil (p : Plan) : plan p [] = p := by simp [plan,suffix]

theorem plan_cons (p : Plan) (op : Op) (ops : List Op) :
    plan p (op::ops) = plan (one p op) ops := by simp [plan,suffix,one]

theorem plan_append (p : Plan) (xs ys : List Op) :
    plan p (xs++ys) = plan (plan p xs) ys := by
  induction xs generalizing p with
  | nil => simp
  | cons op xs ih => rw [List.cons_append,plan_cons,ih,plan_cons p op xs]

@[simp] theorem valid_nil (p : Plan) : Valid p [] := trivial

theorem valid_cons (p : Plan) (op : Op) (ops : List Op) :
    Valid p (op::ops) ↔ op.Valid p ∧ Valid (one p op) ops := Iff.rfl

theorem valid_append (p : Plan) (xs ys : List Op) :
    Valid p (xs++ys) ↔ Valid p xs ∧ Valid (plan p xs) ys := by
  induction xs generalizing p with
  | nil => simp
  | cons op xs ih => rw [List.cons_append,valid_cons,ih,valid_cons p op xs,plan_cons,and_assoc]

variable {p : Plan} {op : Op} {ops : List Op} {xs ys ws zs : List Nat}

theorem scoped_one (ok : op.Valid p) : Scoped (one p op) := by
  intro g mem i read
  rw [one_slots,List.length_append,List.length_singleton]
  rw [one_gates] at mem
  rcases List.mem_append.mp mem with old | fresh
  · exact Nat.lt_succ_of_lt (ok.1 _ old _ read)
  have h := ok.2
  cases op <;> simp [Op.gates,Op.inputs] at fresh h <;> subst g <;> simp [Gate.reads] at read <;> omega

theorem scope (ok : Valid p ops) (orig : Scoped p) : Scoped (plan p ops) := by
  induction ops generalizing p with
  | nil => simpa using orig
  | cons x xs ih => rw [plan_cons]; exact ih ok.2 (scoped_one ok.1)

private def next (op : Op) (a : Array Nat) : Option Nat :=
  match op with
  | .lit n => some n
  | .add i j => return (← a[i]?) + (← a[j]?)
  | .mul i j => return (← a[i]?) * (← a[j]?)

-- Reject at the first out-of-range value, before using it as an operand.
private def run (limit : Nat) : List Op → Array Nat → Option (Array Nat)
  | [], a => some a
  | x::xs, a => do
    let n ← next x a
    guard (n < limit)
    run limit xs (a.push n)

def project (p : Plan) (ops : List Op) (xs : List Nat) : Option (List Nat) := do
  let ws ← prepare p xs
  let cells := ws.toArray
  guard (p.gates.all (Record.test (fun i => cells[i]?.getD 0)))
  let result ← run (2^p.width) ops cells
  return Boundary.collect (p.slots ++ ops.map Op.slot) result.toList

def restore (p : Plan) (ops : List Op) (ys : List Nat) : Option (List Nat) := do
  guard (Record.check (plan p ops) ys)
  return ys.take (p.slots.count none)

private theorem collect {slots} (b : Binds slots xs ws) :
    Boundary.collect slots ws = xs := by
  induction b <;> simp_all [Boundary.collect]

theorem Solved.length (yes : Solved p ws) : ws.length = p.slots.length := by
  obtain ⟨_,ready,_⟩ := yes
  exact (Record.prepare_iff.mp ready).1.width

private theorem accept (ready : prepare p xs = some ws) :
    Record.check p xs = true ↔ Accept p.gates (values ws) := by
  simp [Record.check,ready,List.all_eq_true,Record.test_iff,Accept]

theorem prepared (ok : Valid p ops) (ready : prepare (plan p ops) ys = some zs)
    (pass : Record.check (plan p ops) ys = true) :
    prepare p (ys.take (p.slots.count none)) = some (zs.take p.slots.length) ∧
      Record.check p (ys.take (p.slots.count none)) = true := by
  obtain ⟨bound,fit,room⟩ := Record.prepare_iff.mp ready
  have old : Scoped p := by
    cases ops with
    | nil => rw [bound.width,plan_nil] at room; exact room
    | cons => exact ok.1.1
  have prev := Compare.take_binding (slots:=p.slots) (more:=ops.map Op.slot) bound
  have take : prepare p (ys.take (p.slots.count none)) = some (zs.take p.slots.length) :=
    Record.prepare_iff.mpr ⟨prev,fun _ h => fit _ (List.mem_of_mem_take h),by rw [prev.width];exact old⟩
  refine ⟨take,(accept take).mpr ?_⟩
  intro g mem
  apply (congr_gate (v:=values (zs.take p.slots.length)) (w:=values zs) g ?_).mpr
  · exact (accept ready).mp pass g (List.mem_append_left _ mem)
  intro i hi
  simp only [values,List.getElem?_toArray,List.getElem?_take_of_lt (old _ mem _ hi)]

theorem project_nil (ok : Record.check p xs = true) : project p [] xs = some xs := by
  obtain ⟨w,b,r,_⟩ := Record.check_iff.mp ok
  have prep := Record.prepare_iff.mpr ⟨b,r⟩
  simp only [Record.check,prep,values] at ok
  simp only [project,prep,Option.bind_eq_bind,Option.bind_some,ok]
  simp [run,collect b,guard]

private theorem previous {i : Nat} (hi : i < ws.length) (n : Nat) :
    values (ws ++ [n]) i = values ws i := by
  simp only [values,List.getElem?_toArray,List.getElem?_append_left hi]

private theorem last {i : Nat} (len : ws.length = i) (n : Nat) :
    values (ws ++ [n]) i = n := by
  subst i
  simp [values]

private theorem fresh (ok : op.Valid p) (len : ws.length = p.slots.length) (n : Nat) :
    (Accept (op.gates p.slots.length) (values (ws ++ [n])) ∧
      ∀ k, op.slot = some k → k = n) ↔
      op.eval (values ws) = n := by
  have h := ok.2
  cases op with
  | lit x => simp [Op.gates,Accept,Op.slot,Op.eval]
  | add a b | mul a b =>
    simp only [Op.inputs,← len] at h
    simp [Op.gates,Accept,Op.slot,Op.eval,Gate.holds,previous h.1,previous h.2,last len]

private theorem bind_last {slots s n} (start : Binds slots xs ws)
    (fixed : ∀ k, s = some k → k = n) : ∃ ys, Binds (slots ++ [s]) ys (ws ++ [n]) := by
  induction start with
  | nil =>
    cases s with
    | none => exact ⟨_,.variableSlot .nil⟩
    | some k => obtain rfl := fixed k rfl; exact ⟨_,.constant .nil⟩
  | constant _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.constant h⟩
  | variableSlot _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.variableSlot h⟩

theorem one_iff (ok : op.Valid p) :
    Solved (one p op) zs ↔ ∃ ws, Solved p ws ∧ op.eval (values ws) < 2^p.width ∧
      zs = ws ++ [op.eval (values ws)] := by
  constructor
  · rintro ⟨ys,ready,pass⟩
    obtain ⟨before,good⟩ := prepared (ops:=[op]) ⟨ok,trivial⟩ ready pass
    let ws := zs.take p.slots.length
    have solved : Solved p ws := ⟨_,before,good⟩
    obtain ⟨b,fit,_⟩ := Record.prepare_iff.mp ready
    have len : zs.length = p.slots.length + 1 := b.width.trans (slots_length ..)
    have out : p.slots.length < zs.length := by omega
    let n := zs[p.slots.length]
    have eq : zs = ws ++ [n] := by
      have split := List.take_append_drop p.slots.length zs
      rw [List.drop_eq_getElem_cons out,List.drop_eq_nil_of_le (Nat.le_of_eq len)] at split
      exact split.symm
    have same : op.eval (values ws) = n := by
      apply (fresh ok solved.length n).mp
      rw [← eq]
      have satisfied := (accept ready).mp pass
      rw [one_gates,independent] at satisfied
      refine ⟨satisfied.2,?_⟩
      intro k slot
      have hit : (one p op).slots[p.slots.length]? = some (some k) := by
        simp [one_slots,slot]
      exact (b.literal hit).symm.trans (by simp [n,values,out])
    exact ⟨ws,solved,by rw [same]; exact fit n (List.getElem_mem out),by rw [same,← eq]⟩
  · rintro ⟨ws,solved,range,rfl⟩
    let n := op.eval (values ws)
    have size := solved.length
    obtain ⟨xs,ready,pass⟩ := solved
    obtain ⟨b,fit,_⟩ := Record.prepare_iff.mp ready
    obtain ⟨new,fixed⟩ := (fresh ok size n).mpr rfl
    obtain ⟨ys,bind⟩ := bind_last b fixed
    have shape : Binds (one p op).slots ys (ws++[n]) := bind
    have full : prepare (one p op) ys = some (ws ++ [n]) := by
      apply Record.prepare_iff.mpr
      refine ⟨shape,List.forall_mem_append.mpr ⟨fit,?_⟩,by rw [shape.width]; exact scoped_one ok⟩
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact range
    refine ⟨ys,full,(accept full).mpr ?_⟩
    rw [one_gates,independent]
    refine ⟨?_,new⟩
    intro g hit
    exact (congr_gate _ (fun i hi => previous (size.symm ▸ ok.1 g hit i hi) n)).mpr
      ((accept ready).mp pass g hit)

theorem solved_prefix (ok : Valid p ops) (pass : Solved (plan p ops) zs) :
    Solved p (zs.take p.slots.length) := by
  obtain ⟨_,ready,good⟩ := pass
  exact ⟨_,prepared ok ready good⟩

private theorem next_eq (ok : op.Valid p) (len : ws.length = p.slots.length) :
    next op ws.toArray = some (op.eval (values ws)) := by
  have h := ok.2
  cases op with
  | lit => rfl
  | add a b | mul a b =>
    simp only [Op.inputs,← len] at h
    simp [next,Op.eval,values,h.1,h.2]

private theorem run_iff (ok : Valid p ops) (old : Solved p ws) :
    run (2^p.width) ops ws.toArray = some zs.toArray ↔
      Solved (plan p ops) zs ∧ zs.take p.slots.length = ws := by
  induction ops generalizing p ws with
  | nil =>
    rw [run,plan_nil]
    constructor
    · intro eq
      have h := congrArg Array.toList (Option.some.inj eq)
      simp only at h
      subst zs
      exact ⟨old,by rw [← old.length,List.take_length]⟩
    · rintro ⟨yes,h⟩
      rw [← yes.length,List.take_length] at h
      rw [h]
  | cons x xs ih =>
    let n := x.eval (values ws)
    have push : ws.toArray.push n = (ws++[n]).toArray := by simp
    have shorter : p.slots.length ≤ (one p x).slots.length := le_slots p [x]
    rw [run,next_eq ok.1 old.length,plan_cons]
    constructor
    · intro ran
      obtain ⟨_,fit,tail⟩ := Option.bind_eq_some_iff.mp (show
        (guard (n < 2^p.width) : Option Unit).bind
          (fun _ => run (2^p.width) xs (ws.toArray.push n)) = some zs.toArray from ran)
      have good := (one_iff ok.1).mpr ⟨ws,old,by simpa [guard] using fit,rfl⟩
      rw [push] at tail
      obtain ⟨all,same⟩ := (ih ok.2 good).mp tail
      refine ⟨all,?_⟩
      have h := congrArg (List.take p.slots.length) same
      rwa [List.take_take,Nat.min_eq_left shorter,List.take_left' old.length] at h
    · rintro ⟨yes,h⟩
      have step := solved_prefix ok.2 yes
      obtain ⟨u,before,fit,same⟩ := (one_iff ok.1).mp step
      have eq := congrArg (List.take p.slots.length) same
      have len := before.length
      rw [List.take_take,Nat.min_eq_left shorter,h,List.take_left' len] at eq
      subst u
      have tail := (ih ok.2 step).mpr ⟨yes,rfl⟩
      rw [same,← push] at tail
      simp only [Option.bind_eq_bind,Option.bind_some,guard,if_pos fit]
      exact tail

-- A valid extended record has exactly one original assignment. Its
-- suffix needs no witness choices, including at repeated use sites.
theorem project_iff (ok : Valid p ops) :
    project p ops xs = some ys ↔
      Record.check (plan p ops) ys = true ∧ ys.take (p.slots.count none) = xs := by
  constructor
  · intro found
    obtain ⟨w,ready,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,tests,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨zs⟩,ran,done⟩ := Option.bind_eq_some_iff.mp found
    cases done
    have yes : Record.check p xs = true := by
      rw [Record.check,ready]
      simpa [guard,values] using tests
    have old : Solved p w := ⟨_,ready,yes⟩
    obtain ⟨⟨extra,prep,pass⟩,same⟩ := (run_iff (zs:=zs) ok old).mp ran
    have eq := collect (Record.prepare_iff.mp prep).1
    change Record.check (plan p ops) (Boundary.collect (plan p ops).slots zs) = true ∧
      (Boundary.collect (plan p ops).slots zs).take (p.slots.count none) = xs
    rw [eq]
    refine ⟨pass,?_⟩
    have b := (Record.prepare_iff.mp (prepared ok prep pass).1).1
    rw [same] at b
    exact (collect b).symm.trans (collect (Record.prepare_iff.mp ready).1)
  · rintro ⟨pass,rfl⟩
    obtain ⟨z,b,fit,_⟩ := Record.check_iff.mp pass
    have prep := Record.prepare_iff.mpr ⟨b,fit⟩
    obtain ⟨ready,prior⟩ := prepared ok prep pass
    have old : Solved p (z.take p.slots.length) := ⟨_,ready,prior⟩
    have ran := (run_iff (zs:=z) ok old).mpr ⟨⟨_,prep,pass⟩,rfl⟩
    simp only [Record.check,ready,values] at prior
    simp only [project,ready,Option.bind_eq_bind,Option.bind_some,prior,ran]
    have h : Boundary.collect (p.slots ++ ops.map Op.slot) z = _ := collect b
    simp [guard,h]

theorem roundtrip (ok : Valid p ops) :
    project p ops xs = some ys ↔ restore p ops ys = some xs := by
  rw [project_iff ok]
  simp [restore,guard,Option.bind_eq_some_iff]

theorem project_some (ok : Valid p ops) :
    (project p ops xs).isSome = true ↔
      ∃ ys, Record.check (plan p ops) ys = true ∧ ys.take (p.slots.count none) = xs := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun _ => project_iff ok

theorem projected (ok : Valid p ops) (hit : project p ops xs = some ys) :
    Record.check p xs = true ∧ ∃ ws tail, prepare p xs = some ws ∧
      prepare (plan p ops) ys = some (ws ++ tail) ∧ tail.length = ops.length := by
  obtain ⟨pass,rfl⟩ := (project_iff ok).mp hit
  obtain ⟨z,b,fit,_⟩ := Record.check_iff.mp pass
  have ext := Record.prepare_iff.mpr ⟨b,fit⟩
  obtain ⟨orig,checked⟩ := prepared ok ext pass
  refine ⟨checked,_,z.drop p.slots.length,orig,?_,?_⟩
  · rw [List.take_append_drop]; exact ext
  · rw [List.length_drop,b.width,slots_length,Nat.add_sub_cancel_left]

-- Two different input pairs give the same disclosed square.
-- The literal takes a physical slot but no witness entry.
#guard Id.run do
  let p : Plan := ⟨16,[none,none],[.lt 0 1]⟩
  let ops := [Op.add 0 1,.mul 2 2,.lit 3,.add 3 4]
  return project p ops [1,6] == some [1,6,7,49,52] &&
    project p ops [2,5] == some [2,5,7,49,52] &&
    restore p ops [1,6,7,49,52] == some [1,6] &&
    (restore p ops [1,6,6,49,52]).isNone && (project p ops [6,1]).isNone &&
    (project p [.add 0 2] [1,6]).isNone && (project p [.lit 65536] [1,6]).isNone

-- Multiplying a hidden overflowing intermediate by zero does not
-- make that intermediate a valid 16-bit wire.
#guard Id.run do
  let p : Plan := ⟨16,[none,some 0],[]⟩
  let ops := [Op.mul 0 0,.mul 1 2]
  return project p ops [255] == some [255,65025,0] &&
    (project p ops [256]).isNone && (restore p ops [256,65536,0]).isNone

#print axioms scope
#print axioms prepared
#print axioms one_iff
#print axioms project_iff
#print axioms project_nil
#print axioms roundtrip
#print axioms project_some
#print axioms projected
end No.PublicExtend

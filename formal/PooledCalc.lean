import IntegerProduct
import StreamCalc

/- Integer handle lifetimes during shared arithmetic. Each binary
   operation updates the live number pool before its observations.
   Only successful rows store the resulting handle in a register. -/
namespace No.SharedCalc.Pooled
open SignedText QueryRows Stream WordPool WordPool.Arithmetic

structure Handle where
  word : Word
  natural : Bool

abbrev File := Std.HashMap Nat Handle

def Holds (s : Store) (r : Handle) (v : Scalar) :=
  r.word.length = 4 ∧ ∃ x, WordPool.read s.values r.word false = some x ∧
    (x.value,r.natural) = v

def fetch (s : Store) (r : Handle) : Option Scalar :=
  (WordPool.read s.values r.word false).map fun x => (x.value,r.natural)

def memory (s : Store) (regs : File) : Memory := fun i => regs[i]?.bind (fetch s)

def Represents (s : Store) (regs : File) (values : Registers) : Prop :=
  ∀ (i : Nat), match regs[i]?,values[i]? with
    | none,none => True
    | some r,some v => Holds s r v
    | _,_ => False

variable {h : Hash} {s t u : Store} {a b : Handle} {x y : Scalar} {m : File} {v : Registers}

theorem same (ok : History h s) (left : Holds s a x) (right : Holds s b y) :
    a.word = b.word ↔ x.1 = y.1 := by
  obtain ⟨sa,one,ra,rfl⟩ := left
  obtain ⟨sb,two,rb,rfl⟩ := right
  exact ok.same sa sb ra rb

theorem Holds.fetch_eq (ok : Holds s a x) : fetch s a = some x := by
  obtain ⟨_,_,seen,rfl⟩ := ok
  simp [fetch,seen]

theorem Holds.kept (ok : Holds s a x) (stays : Preserves s.values t.values) : Holds t a x := by
  obtain ⟨size,z,seen,eq⟩ := ok
  exact ⟨size,z,retained stays seen,eq⟩

theorem Represents.read (ok : Represents s m v) : memory s m = fun i => v[i]? := by
  funext i
  have entry := ok i
  unfold memory
  cases old : m[i]? <;> cases val : v[i]? <;> rw [old,val] at entry <;> try contradiction
  · rfl
  · obtain ⟨_,cell,record,rfl⟩ := entry
    simp [fetch,record]

theorem Represents.absent (ok : Represents s m v) (i : Nat) : m[i]? = none ↔ v[i]? = none := by
  have entry := ok i
  cases old : m[i]? <;> cases val : v[i]? <;> rw [old,val] at entry <;> simp_all

theorem Represents.kept (ok : Represents s m v) (stays : Preserves s.values t.values) :
    Represents t m v := by
  intro i
  have entry := ok i
  cases old : m[i]? <;> cases val : v[i]? <;> rw [old,val] at entry <;> try contradiction
  · trivial
  · exact Holds.kept entry stays

theorem Represents.insert (ok : Represents s m v) {handle cell}
    (current : Holds s handle cell) (i : Nat) :
    Represents s (m.insert i handle) (v.insert i cell) := by
  intro j
  rw [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_insert]
  by_cases eq : i == j
  · rw [if_pos eq,if_pos eq]; exact current
  · rw [if_neg eq,if_neg eq]; exact ok j

-- A whole trial can be rewound to any earlier valid mark. Its entry
-- count may grow by less than the number of arithmetic operations.
structure Growth (h : Hash) (s t : Store) (budget : Nat) : Prop where
  live : History h t
  same : Preserves s.values t.values
  monotone : s.values.size ≤ t.values.size
  limit : t.values.size ≤ s.values.size + budget
  rewind : ∀ j ≤ s.values.size, t.rewind h j = s.rewind h j

theorem Growth.refl (ok : History h s) (k) : Growth h s s k :=
  ⟨ok,fun _ _ prev => prev,Nat.le_refl _,Nat.le_add_right _ _,fun _ _ => rfl⟩

theorem Growth.compose {i j} (one : Growth h s t i) (two : Growth h t u j) :
    Growth h s u (i+j) := by
  have first := one.limit
  have next := two.limit
  refine ⟨two.live,fun slot e hold => two.same slot e (one.same slot e hold),
    Nat.le_trans one.monotone two.monotone,by omega,?_⟩
  intro k inRange
  rw [two.rewind k (Nat.le_trans inRange one.monotone),one.rewind k inRange]

theorem Growth.restore {k} (ok : Growth h s t k) :
    t.rewind h s.values.size = s := (ok.rewind _ (Nat.le_refl _)).trans (s.rewind_here h)

def materialize (h : Hash) (s : Store) (v : Scalar) : Handle × Store :=
  let (w,t) := s.assign h (digits v.1.natAbs) (decide (v.1 < 0))
  (⟨w,v.2⟩,t)

theorem materialize_eq (h s n k) :
    materialize h s (n,k) = (⟨(issue h s n).1,k⟩,(issue h s n).2) := by
  rfl

theorem allocated (live : History h s) (room : s.values.size < radix) (value : Scalar) :
    let (r,t) := materialize h s value
    Holds t r value ∧ Growth h s t 1 := by
  obtain ⟨z,n⟩ := value
  obtain ⟨trim,numbered⟩ := digits_exact z.natAbs
  let neg := decide (z < 0)
  have issued := live.assign_ok room trim neg
  rw [materialize]
  change let (w,t) := s.assign h (digits z.natAbs) neg
         Holds t ⟨w,n⟩ (z,n) ∧ Growth h s t 1
  cases call : s.assign h (digits z.natAbs) neg with
  | mk w t =>
    rw [call] at issued
    obtain ⟨ok,_,kept,size,readable,_⟩ := issued
    obtain ⟨x,found,_,_,actual⟩ := readable false (by simp)
    refine ⟨⟨size,x,found,?_⟩,?_⟩
    · have exact : x.value = z := by
        rw [actual,WordPool.integer,numbered]
        simp only [neg,decide_eq_true_eq]
        split <;> omega
      exact Prod.ext exact rfl
    · unfold Store.assign at call
      cases made : signed s.values (chain s (h (digits z.natAbs))) (digits z.natAbs) neg with
      | mk chosen p =>
        rw [made] at call
        dsimp only at call
        split at call <;> cases call
        · exact Growth.refl live _
        · exact ⟨ok,kept,by simp [Store.push],by simp [Store.push],fun _ valid => Store.rewind_push s h _ valid⟩

-- Both operands must resolve before any arithmetic shortcut. A stale
-- address above the live prefix must fail even for zero times that
-- operand. A recycled address requires the caller's scope invariant.
private structure Input where
  word : Word
  natural : Bool
  cell : AnswerKey.Cell

private def Input.scalar (a : Input) : Scalar := (a.cell.value,a.natural)

private def operand (s : Store) (m : File) (r : Ref) : Option Input := do
  let a ← m[r.input]?
  guard (a.word.length = 4)
  let x ← WordPool.read s.values a.word false
  if r.wrapped.isSome then
    guard (a.natural && !negative x)
    return ⟨a.word,false,x⟩
  return ⟨a.word,a.natural,x⟩

private def Resolved (s : Store) : Option Input → Prop
  | none => True
  | some a => a.word.length = 4 ∧ WordPool.read s.values a.word false = some a.cell

private theorem usable {x : AnswerKey.Cell} (ok : x.Valid) :
    negative x = false ↔ 0 ≤ x.value := by
  by_cases sign : x.tag = .negative
  · have pos := ok.2 sign
    simp [negative,AnswerKey.Cell.value,sign];omega
  · simp [negative,AnswerKey.Cell.value,sign]

private theorem operand_ok (live : History h s) (ready : Represents s m v) (r : Ref) :
    Resolved s (operand s m r) ∧
      (operand s m r).map Input.scalar = SharedCalc.read (fun i => v[i]?) r := by
  have entry := ready r.input
  rw [SharedCalc.read,operand]
  dsimp only
  cases lookup : m[r.input]? <;> cases found : v[r.input]? <;>
    rw [lookup,found] at entry <;> try contradiction
  · exact ⟨trivial,rfl⟩
  · obtain ⟨width,cell,read,rfl⟩ := entry
    have sign := usable (live.canonical read)
    simp only [width,read,guard,if_true,bind,Option.bind,pure]
    by_cases cast : r.wrapped.isSome
    · rename_i arg
      by_cases allow : arg.natural = true ∧ 0 ≤ cell.value <;>
        simp [cast,sign,coerce,guard,allow,bind,Option.bind,pure,Resolved,width,read,Input.scalar]
    · simp [cast,coerce,Resolved,Input.scalar,width,read]

private def execute (h : Hash) (s : Store) (name : String) (l r : Option Input) :
    Option (Handle × Store) := do
  let a ← l
  let b ← r
  let (op,force) ← opcode name
  let (w,t) ← match op with
    | .add => Arithmetic.add h s a.word b.word
    | .sub => Arithmetic.sub h s a.word b.word
    | .mul => Arithmetic.mul h s a.word b.word
  return (⟨w,!force && a.natural && b.natural⟩,t)

private theorem execute_eq (live : History h s) (room : s.values.size < radix)
    (name : String) {l r} (left : Resolved s l) (right : Resolved s r) :
    execute h s name l r =
      (calculate name (l.map Input.scalar) (r.map Input.scalar)).map (materialize h s) := by
  rw [execute,calculate]
  cases code : opcode name with
  | none => cases l <;> cases r <;> rfl
  | some pair =>
    obtain ⟨op,force⟩ := pair
    cases l with
    | none => rfl
    | some a =>
      cases r with
      | none => rfl
      | some b =>
        obtain ⟨sa,ra⟩ := left
        obtain ⟨sb,rb⟩ := right
        cases op <;> simp only [bind,Option.bind,pure,Option.map_some,Input.scalar,Op.eval,
          add_eq live room sa sb ra rb,sub_eq live room sa sb ra rb,mul_eq live room sa sb ra rb,
          materialize_eq]

structure Report where
  pool : Store
  registers : File
  failure : Option (Nat × Failure)

-- A result check can fail after arithmetic has extended the pool.
-- The provisional word does not become a register until the last
-- observation agrees. Operand failure precedes materialization.
def run (h : Hash) (g : Groups) (check : Check) :
    List Binding → Store → File → Report
  | [],s,m => ⟨s,m,none⟩
  | b::bs,s,m =>
    let left := operand s m b.left
    let right := operand s m b.right
    let x := left.map Input.scalar
    let y := right.map Input.scalar
    match execute h s b.name left right with
    | none => ⟨s,m,some (b.out,missing b x y)⟩
    | some (r,t) =>
      match observe g check b x y (fetch t r) with
      | .error why => ⟨t,m,some (b.out,why)⟩
      | .ok _ => run h g check bs t (m.insert b.out r)

private theorem approved {g check b x y a z}
    (saw : observe g check b x y (some a) = .ok z) : z = a := by
  rw [observe] at saw
  split at saw <;> cases saw
  rfl

theorem correct (g check rows) (live : History h s) (ready : Represents s m v)
    (room : s.values.size + List.length rows ≤ radix) :
    let actual := run h g check rows s m
    let model := scan g check rows v
    Growth h s actual.pool rows.length ∧
      Represents actual.pool actual.registers model.memory ∧ actual.failure = model.failure := by
  induction rows generalizing s m v with
  | nil => exact ⟨Growth.refl live _,ready,rfl⟩
  | cons b bs ih =>
    rw [List.length_cons] at room
    obtain ⟨left,first⟩ := operand_ok live ready b.left
    obtain ⟨right,second⟩ := operand_ok live ready b.right
    rw [run,scan,inspect,execute_eq live (by omega) b.name left right,first,second]
    let a := SharedCalc.read (fun i => v[i]?) b.left
    let c := SharedCalc.read (fun i => v[i]?) b.right
    dsimp only
    cases result : calculate b.name a c with
    | none => exact ⟨Growth.refl live _,ready,rfl⟩
    | some z =>
      rw [Option.map_some]
      have event := allocated live (by omega : s.values.size < radix) z
      cases made : materialize h s z with
      | mk r t =>
        rw [made] at event
        obtain ⟨word,grow⟩ := event
        have kept := ready.kept grow.same
        have upper : t.values.size ≤ s.values.size + 1 := grow.limit
        dsimp only
        rw [word.fetch_eq]
        cases decision : observe g check b a c (some z) with
        | error why =>
          refine ⟨?_,kept,rfl⟩
          exact ⟨grow.live,grow.same,grow.monotone,
            Nat.le_trans upper (by simp),grow.rewind⟩
        | ok value =>
          obtain rfl := approved decision
          obtain ⟨rest,endOK,out⟩ := ih grow.live (kept.insert word b.out) (by omega)
          exact ⟨by simpa [Nat.add_comm 1] using grow.compose rest,endOK,out⟩

-- A concrete initial file can be built from any logical register
-- table. No address or iteration order is imported from another pool.
def prepare (h : Hash) (s : Store) : List (Nat × Scalar) → File × Store
  | [] => (∅,s)
  | (i,x)::xs =>
    let (r,t) := materialize h s x
    let (m,u) := prepare h t xs
    (m.insert i r,u)

private def atSlot (xs : List (Nat × Scalar)) (i : Nat) :=
  (xs.find? (fun p => p.1 == i)).map Prod.snd

private theorem prepared (live : History h s) (xs : List (Nat × Scalar))
    (room : s.values.size + xs.length ≤ radix) :
    let (file,t) := prepare h s xs
    Growth h s t xs.length ∧
    ∀ i : Nat, match file[i]?,atSlot xs i with
      | none,none => True
      | some r,some v => Holds t r v
      | _,_ => False := by
  induction xs generalizing s with
  | nil => exact ⟨Growth.refl live _,by simp [atSlot]⟩
  | cons p xs ih =>
    obtain ⟨k,z⟩ := p
    rw [List.length_cons] at room
    have event := allocated live (by omega : s.values.size < radix) z
    rw [prepare]
    cases made : materialize h s z with
    | mk r t =>
      rw [made] at event
      obtain ⟨word,grow⟩ := event
      have upper : t.values.size ≤ s.values.size + 1 := grow.limit
      have tail := ih grow.live (by omega)
      dsimp only
      cases loaded : prepare h t xs with
      | mk file u =>
        rw [loaded] at tail
        obtain ⟨later,valid⟩ := tail
        refine ⟨by simpa [Nat.add_comm 1] using grow.compose later,?_⟩
        intro i
        rw [Std.HashMap.getElem?_insert,atSlot,List.find?_cons]
        dsimp only
        cases k == i with
        | true => exact word.kept later.same
        | false => exact valid i

private theorem restored (v : Registers) (i : Nat) : atSlot v.toList i = v[i]? := by
  rw [atSlot]
  cases choice : v.toList.find? (fun p => p.1 == i) with
  | none =>
    cases item : v[i]? with
    | none => rfl
    | some x =>
      have mem : (i,x) ∈ v.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr item
      exact (List.find?_eq_none.mp choice _ mem (by simp)).elim
  | some pair =>
    obtain ⟨k,x⟩ := pair
    obtain rfl : k = i := by simpa using List.find?_some choice
    exact (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some choice)).symm

theorem loaded (live : History h s) (v : Registers) (room : s.values.size + v.size ≤ radix) :
    let (file,t) := prepare h s v.toList
    Growth h s t v.size ∧ Represents t file v := by
  obtain ⟨growth,values⟩ := prepared live v.toList (by simpa using room)
  refine ⟨by simpa using growth,fun i => ?_⟩
  have atI := values i
  rwa [restored] at atI

def replay (h : Hash) (s : Store) (g : Groups) (check : Check)
    (rows : List Binding) (v : Registers) :=
  let (file,t) := prepare h s v.toList
  run h g check rows t file

theorem replay_ok (live : History h s) (g check) (rows : List Binding) (v : Registers)
    (room : s.values.size + v.size + rows.length ≤ radix) :
    let actual := replay h s g check rows v
    let model := scan g check rows v
    Growth h s actual.pool (v.size + rows.length) ∧
      Represents actual.pool actual.registers model.memory ∧ actual.failure = model.failure := by
  obtain ⟨growth,valid⟩ := loaded live v (by omega)
  have bound := growth.limit
  obtain ⟨more,values,equal⟩ := correct g check rows growth.live valid (by omega)
  exact ⟨growth.compose more,values,equal⟩

-- Only the status crosses a rollback. Registers are trial-local and
-- are never dereferenced after the allocation mark has been restored.
def trial (h : Hash) (s : Store) (g check rows v) :=
  let out := replay h s g check rows v
  (out.pool.rewind h s.values.size,out.failure)

theorem trial_eq (live : History h s) (g check) (rows : List Binding) (v : Registers)
    (room : s.values.size + v.size + rows.length ≤ radix) :
    trial h s g check rows v = (s,(scan g check rows v).failure) := by
  obtain ⟨growth,_,eq⟩ := replay_ok live g check rows v room
  exact Prod.ext growth.restore eq

-- The capacity hypothesis allows a fresh address for each logical
-- seed and each invoked definition. Reuse only reduces this bound.
def allows (s : Store) (p : Stream.Program) :=
  s.values.size + p.seed.size + p.rows.length ≤ radix

theorem application {text all d} (source : Application.parse text all = some d)
    (vs : Array Int) (live : History h s)
    (room : ∀ p, Stream.prepare d vs = some p → allows s p) :
    ∃ p failure, Stream.prepare d vs = some p ∧
      trial h s p.groups p.check p.rows p.seed = (s,failure) ∧
      failure.isNone = computations d vs := by
  obtain ⟨p,found⟩ := Option.isSome_iff_exists.mp (Stream.prepared source vs)
  refine ⟨p,_,found,trial_eq live _ _ _ _ (room _ found),?_⟩
  have agrees := Stream.replay_eq source vs
  rw [Stream.replay,found] at agrees
  exact agrees

-- Crossing the inline boundary can allocate a provisional value
-- although its second visible use rejects it. It never becomes
-- a register and its address is invalid at the restored mark.
#guard Id.run do
  let h : Hash := fun _ => 0
  let (_,s) := Store.empty.assign h [1] true
  let b := Binding.mk 2 "+" (ref 0) (ref 1)
  let groups := group [b] [ref 2,ref 2]
  let stop := fun (i : Nat) (_ : Scalar) => i == 0
  let seed : Registers := (∅ : Registers).insert 0 (2^256-2^64-1,false) |>.insert 1 (1,true)
  let fail := replay h s groups stop [b] seed
  let done := replay h s groups (fun _ _ => true) [b] seed
  let some r := done.registers[2]? | return false
  let clean := fail.pool.rewind h s.values.size
  let zero : Handle := ⟨single 0,true⟩
  let stale := (∅ : File).insert 0 zero |>.insert 1 r
  let product := Binding.mk 2 "*" (ref 0) (ref 1)
  let invalid := run h ∅ stop [product] clean stale
  return invalid.failure == some (2,.right 1) && fail.failure == some (2,.result 1) && fail.registers[2]?.isNone &&
    fail.pool.values.size == s.values.size+1 && done.failure.isNone &&
    fetch done.pool r == some (2^256-2^64,false) && (fetch clean r).isNone

#print axioms execute_eq
#print axioms same
#print axioms allocated
#print axioms correct
#print axioms loaded
#print axioms replay_ok
#print axioms trial_eq
#print axioms application
end No.SharedCalc.Pooled

import ZeroProbe

/- A common result may be supplied by several original computations.
   Enclose every proposed value before allowing a dependent read, even
   if the initial table already contains a range for that result. -/
namespace No.WriterBounds
open AffineView (Assignment Domain)
open DirectedBounds (Table fits fits_ok forward signed known holds Bounded)
open Separator (Producer)
open ZeroProbe (Snapshot Satisfies)

def writer (s : Snapshot) (i : Nat) : Option Producer := do
  let .factor (.define e _) ← s.rules[i]? | failure
  return e

def input (s : Snapshot) (t : Table) (i : Nat) : Option Domain :=
  match s.literals[i]? with
  | some v => some ⟨some v,some v,[]⟩
  | none => t[i]?

def image (s : Snapshot) (t : Table) (e : Producer) : Option Domain := do
  return forward e.op (← input s t e.x) (← input s t e.y)

def merge (old : Option Domain) (d : Domain) : Domain :=
  match old with
  | none => d
  | some a =>
    ⟨a.low.bind (fun x => d.low.map (min x)),a.high.bind (fun x => d.high.map (max x)),[]⟩

-- A literal destination is checked but never overwritten.
private def put (s : Snapshot) (t : Table) (i : Nat) (d : Domain) :=
  if s.literals[i]?.isSome then t else t.insert i (merge t[i]? d)

private structure State where
  table : Table
  read : Std.HashSet Nat := ∅
  done : Std.HashSet Nat := ∅

-- A successful order needs precisely the writer positions. Freezing
-- both input slots excludes a late writer and any dependency cycle.
private def run (s : Snapshot) : State → List Nat → Option State
  | u, [] => some u
  | u, j::js => do
    let e ← writer s j
    let locked := (u.read.insert e.x).insert e.y
    guard (j ∉ u.done ∧ e.z ∉ locked)
    let d ← image s u.table e
    guard (fits s.limit d)
    run s ⟨put s u.table e.z d,locked,u.done.insert j⟩ js

def check (s : Snapshot) (base : Table) (required order : List Nat) : Option Table := do
  guard (s.literals.toList.all fun (_,x) => decide (x.natAbs ≤ s.limit))
  guard (base.toList.all fun (_,d) => fits s.limit d)
  let u ← run s {table := base} order
  guard ((List.range s.rules.size).all fun i => (writer s i).isNone || u.done.contains i)
  guard (required.all (known u.table))
  guard (u.table.toList.all fun (_,d) => fits s.limit d && d.excluded.isEmpty)
  return u.table

def Holds (s : Snapshot) (t : Table) (i : Nat) (x : Int) :=
  ∃ d, input s t i = some d ∧ d.allows x

def Encloses (s : Snapshot) (t : Table) (e : Producer) :=
  ∃ d, image s t e = some d ∧ fits s.limit d = true ∧
    (s.literals[e.z]? = none → ∀ z, d.allows z → Holds s t e.z z)

-- An interval bounds speculative values. Two solutions agree at a
-- supplied slot even when that interval contains several integers.
def Supplied (t : Table) (v w : Assignment) :=
  ∀ (i : Nat) (d : Domain), t[i]? = some d → v i = w i ∧ d.allows (v i)

structure Certificate (s : Snapshot) (base : Table) (required order : List Nat) (t : Table) : Prop where
  once : order.Nodup
  exact : ∀ j, j ∈ order ↔ (writer s j).isSome
  rows : ∀ j e, writer s j = some e → Encloses s t e
  keep : ∀ i x, Holds s base i x → Holds s t i x
  literals : ∀ (i : Nat) (x : Int), s.literals[i]? = some x → x.natAbs ≤ s.limit
  fit : ∀ (i : Nat) (d : Domain), t[i]? = some d → fits s.limit d ∧ d.excluded.isEmpty
  full : ∀ i ∈ required, known t i = true
  supply : ∀ v w, Satisfies s v → Satisfies s w → Supplied base v w → Supplied t v w

variable {s : Snapshot} {t base : Table} {d a : Domain} {i j : Nat} {x : Int}
  {e : Producer} {v w : Assignment} {order required : List Nat}

private theorem merged {old : Option Domain} (hit : d.allows x ∨ ∃ a, old = some a ∧ a.allows x) :
    (merge old d).allows x := by
  cases old with
  | none => simpa [merge] using hit
  | some a =>
    simp [Domain.allows,merge,Option.mem_def,Option.bind_eq_some_iff,Option.map_eq_some_iff] at hit ⊢
    grind

private theorem unchanged {j} (h : j ≠ i) : (put s t j d)[i]? = t[i]? := by
  unfold put
  split <;> simp [Std.HashMap.getElem?_insert,h]

private theorem stays (s : Snapshot) (j : Nat) (d : Domain) (hit : Holds s t i x) :
    Holds s (put s t j d) i x := by
  by_cases same : j = i
  · subst j
    cases opt : s.literals[i]? with
    | some v => simpa [put,opt] using hit
    | none =>
      obtain ⟨a,read,allowed⟩ := hit
      refine ⟨merge t[i]? d,by simp [input,opt,put],merged (.inr ⟨a,?_,allowed⟩)⟩
      simpa [input,opt] using read
  · simpa only [Holds,input,unchanged same] using hit

private theorem supplied (sat : Satisfies s v) (other : Satisfies s w)
    (old : Supplied t v w) (i : Nat) (read : input s t i = some d) :
    v i = w i ∧ d.allows (v i) := by
  unfold input at read
  split at read
  · next value hit => cases read; simp [Domain.allows,sat.pins _ _ hit,other.pins _ _ hit]
  · exact old _ _ read

private theorem eval {left right : Int} (ok : image s t e = some d)
    (l : Holds s t e.x left) (r : Holds s t e.y right) :
    d.allows ((signed e.op).eval left right) := by
  obtain ⟨a,ra,ha⟩ := l
  obtain ⟨b,rb,hb⟩ := r
  simp [image,ra,rb] at ok
  subst d
  have hit := ScalarBounds.image_ok (signed e.op) false ha hb (by simp)
  exact ⟨hit.1,hit.2.1,by change _ ∉ ([] : List Int); simp⟩

theorem holds_of_writer (sat : Satisfies s v) (read : writer s j = some e) :
    holds v e := by
  unfold writer at read
  obtain ⟨row,pos,rest⟩ := Option.bind_eq_some_iff.mp read
  split at rest <;> try contradiction
  cases rest
  exact sat.rules _ (Array.mem_of_getElem? pos)

private theorem publish (sat : Satisfies s v) (other : Satisfies s w) (old : Supplied t v w)
    (read : writer s j = some e) (built : image s t e = some d) :
    Supplied (put s t e.z d) v w := by
  have inputs := built
  simp only [image,Option.bind_eq_bind,Option.bind_eq_some_iff] at inputs
  obtain ⟨a,ra,b,rb,_⟩ := inputs
  obtain ⟨lx,hx⟩ := supplied sat other old _ ra
  obtain ⟨ly,hy⟩ := supplied sat other old _ rb
  have left := holds_of_writer sat read
  have right := holds_of_writer other read
  unfold holds at left right
  have agree : v e.z = w e.z := by rw [←left,←right,lx,ly]
  have allowed : d.allows (v e.z) := by
    rw [← left]
    exact eval built ⟨_,ra,hx⟩ ⟨_,rb,hy⟩
  intro k c atSlot
  unfold put at atSlot
  split at atSlot
  · exact old _ _ atSlot
  rw [Std.HashMap.getElem?_insert] at atSlot
  split at atSlot
  · next same =>
    have eq := beq_iff_eq.mp same
    subst k
    cases atSlot
    exact ⟨agree,merged (.inl allowed)⟩
  · exact old _ _ atSlot

private structure Trace (s : Snapshot) (u r : State) (js : List Nat) : Prop where
  keep : ∀ i x, Holds s u.table i x → Holds s r.table i x
  fixed : ∀ i ∈ u.read, r.table[i]? = u.table[i]?
  done : ∀ j, j ∈ r.done ↔ j ∈ u.done ∨ j ∈ js
  fresh : ∀ j ∈ js, j ∉ u.done
  once : js.Nodup
  rows : ∀ j ∈ js, ∃ e, writer s j = some e ∧ Encloses s r.table e
  supply : ∀ v w, Satisfies s v → Satisfies s w → Supplied u.table v w → Supplied r.table v w

-- Later writes can enlarge this destination. They cannot change
-- either operand, so this row's original image remains a valid bound.
private theorem retained {r : State} {read done : Std.HashSet Nat}
    (held : e.z ∉ (read.insert e.x).insert e.y) (built : image s t e = some d)
    (small : fits s.limit d = true)
    (rest : Trace s ⟨put s t e.z d,(read.insert e.x).insert e.y,done⟩ r order) :
    Encloses s r.table e := by
  simp [Std.HashSet.mem_insert] at held
  have preserve (k : Nat) (atSlot : k = e.x ∨ k = e.y) :
      input s r.table k = input s t k := by
    have kept := rest.fixed k (by simp [Std.HashSet.mem_insert];grind)
    have ne : e.z ≠ k := by grind
    simp only [input,kept,unchanged ne]
  refine ⟨d,?_,small,?_⟩
  · simpa only [image,preserve e.x (.inl rfl),preserve e.y (.inr rfl)] using built
  · intro mutable z hit
    apply rest.keep
    exact ⟨merge t[e.z]? d,by simp [input,mutable,put],merged (.inl hit)⟩

private theorem recorded {u r : State} (accepted : run s u order = some r) :
    Trace s u r order := by
  induction order generalizing u with
  | nil =>
    cases accepted
    exact ⟨fun _ _ h => h,fun _ _ => rfl,by simp,by simp,.nil,by simp,fun _ _ _ _ h => h⟩
  | cons j js ih =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff] at accepted
    obtain ⟨row,read,_,check,b,built,_,small,tail⟩ := accepted
    have safe : j ∉ u.done ∧ row.z ∉ (u.read.insert row.x).insert row.y := by
      simpa [guard] using check
    have next := ih tail
    refine ⟨fun i x h => next.keep i x (stays s row.z b h),?_,?_,?_,?_,?_,
      fun _ _ left right prior => next.supply _ _ left right (publish left right prior read built)⟩
    · intro k seen
      have earlier : k ∈ (u.read.insert row.x).insert row.y := by simp [seen]
      have ne : row.z ≠ k := by rintro rfl;exact safe.2 earlier
      exact (next.fixed _ earlier).trans (unchanged ne)
    · intro k
      simp [next.done,Std.HashSet.mem_insert,eq_comm (a:=j) (b:=k),or_left_comm,or_comm,or_assoc]
    · refine List.forall_mem_cons.mpr ⟨safe.1,?_⟩
      intro i mem old
      exact next.fresh _ mem (by simp [old])
    · exact List.nodup_cons.mpr ⟨fun hit => next.fresh j hit (by simp),next.once⟩
    · refine List.forall_mem_cons.mpr ⟨⟨row,read,?_⟩,next.rows⟩
      exact retained safe.2 built (by simpa [guard] using small) next

theorem checked (ok : check s base required order = some t) :
    Certificate s base required order t := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,pins,_,_,u,seen,_,all,_,req,_,fit,done⟩ := ok
  cases done
  have trace := recorded seen
  have covers (j e) (hit : writer s j = some e) : j ∈ order := by
    have inside : j < s.rules.size := by
      obtain ⟨_,pos,_⟩ := Option.bind_eq_some_iff.mp hit
      exact (Array.getElem?_eq_some_iff.mp pos).choose
    simp [guard] at all
    have h := all j inside
    simpa [hit,trace.done] using h
  refine ⟨trace.once,?_,?_,trace.keep,?_,?_,by simpa [guard] using req,trace.supply⟩
  · intro k
    constructor
    · intro h
      obtain ⟨e,pos,_⟩ := trace.rows k h
      simp [pos]
    · intro h
      obtain ⟨e,pos⟩ := Option.isSome_iff_exists.mp h
      exact covers _ _ pos
  · intro k e pos
    obtain ⟨_,hit,good⟩ := trace.rows _ (covers k e pos)
    cases Option.some.inj (hit.symm.trans pos)
    exact good
  · intro k n pos
    simp [guard] at pins
    exact pins _ _ pos
  · intro k d pos
    simp [guard] at fit
    simpa using fit _ _ pos

theorem Certificate.completion (cert : Certificate s base required order t)
    (sat : Satisfies s v) (other : Satisfies s w) (prior : Supplied base v w) :
    ∀ i ∈ required, v i = w i ∧ Bounded t v i ∧ (v i).natAbs ≤ s.limit := by
  intro k mem
  have present := cert.full k mem
  unfold known at present
  split at present <;> try contradiction
  next d hit =>
    obtain ⟨same,ok⟩ := cert.supply _ _ sat other prior k d hit
    exact ⟨same,⟨d,hit,ok⟩,fits_ok (cert.fit _ _ hit).1 ok⟩

-- Each value originates either in a supplied range, or in one of
-- the original computations. Distinct reads may choose different
-- writers. No compatibility between their tentative results is assumed.
inductive Reached (s : Snapshot) (base : Table) : Nat → Int → Prop where
  | supplied {i x} : Holds s base i x → Reached s base i x
  | apply {j e x y} : writer s j = some e → s.literals[e.z]? = none →
      Reached s base e.x x → Reached s base e.y y →
      Reached s base e.z ((signed e.op).eval x y)
  | zeroLeft {j e} : writer s j = some e → s.literals[e.z]? = none →
      e.op = .mul → Reached s base e.x 0 → Reached s base e.z 0
  | zeroRight {j e} : writer s j = some e → s.literals[e.z]? = none →
      e.op = .mul → Reached s base e.y 0 → Reached s base e.z 0

private theorem present (cert : Certificate s base required order t)
    (read : input s t i = some d) : ∃ n, Holds s t i n := by
  have witness : ∃ n, d.allows n := by
    unfold input at read
    split at read
    · next value _ => cases read; exact ⟨value,by simp [Domain.allows]⟩
    · obtain ⟨bounds,empty⟩ := cert.fit i d read
      simp [fits,Option.any_eq_true] at bounds
      obtain ⟨lo,l,hi,h,good,_⟩ := bounds
      exact ⟨lo,by simp [Domain.allows,l,h,good,List.isEmpty_iff.mp empty]⟩
  obtain ⟨n,hit⟩ := witness
  exact ⟨n,d,read,hit⟩

private theorem operands (cert : Certificate s base required order t)
    (atRow : writer s j = some e) :
    (∃ l, Holds s t e.x l) ∧ (∃ r, Holds s t e.y r) := by
  obtain ⟨_,built,_⟩ := cert.rows j e atRow
  simp only [image,Option.bind_eq_bind,Option.bind_eq_some_iff] at built
  obtain ⟨_,left,_,right,_⟩ := built
  exact ⟨present cert left,present cert right⟩

private theorem result (cert : Certificate s base required order t)
    (atRow : writer s j = some e) (mutable : s.literals[e.z]? = none)
    {l r} (left : Holds s t e.x l) (right : Holds s t e.y r) :
    Holds s t e.z ((signed e.op).eval l r) := by
  obtain ⟨_,built,_,cover⟩ := cert.rows _ _ atRow
  exact cover mutable _ (eval built left right)

theorem Certificate.contains (cert : Certificate s base required order t)
    (reach : Reached s base i x) : Holds s t i x := by
  induction reach with
  | supplied h => exact cert.keep _ _ h
  | apply pos openAt _ _ l r => exact result cert pos openAt l r
  | zeroLeft pos openAt mul _ l =>
    obtain ⟨_,r⟩ := (operands cert pos).2
    simpa [mul,signed,SignedText.Op.eval] using result cert pos openAt l r
  | zeroRight pos openAt mul _ r =>
    obtain ⟨_,l⟩ := (operands cert pos).1
    simpa [mul,signed,SignedText.Op.eval] using result cert pos openAt l r

theorem Certificate.safe (cert : Certificate s base required order t)
    (reach : Reached s base i x) : x.natAbs ≤ s.limit := by
  obtain ⟨c,read,hit⟩ := cert.contains reach
  unfold input at read
  split at read
  · next z atSlot =>
    cases read
    have eq : z = x := by simp [Domain.allows] at hit;omega
    exact eq ▸ cert.literals i z atSlot
  · exact fits_ok (cert.fit _ _ read).1 hit

-- Even an output slot already fixed by a literal must permit the
-- complete arithmetic computation that precedes the equality check.
theorem Certificate.computation (cert : Certificate s base required order t)
    (atRow : writer s j = some e) {l r}
    (left : Reached s base e.x l) (right : Reached s base e.y r) :
    ((signed e.op).eval l r).natAbs ≤ s.limit := by
  obtain ⟨_,built,small,_⟩ := cert.rows _ _ atRow
  exact fits_ok small (eval built (cert.contains left) (cert.contains right))

-- Slot 3 starts negative. Two writers can instead supply 1 or 12.
-- Their common subtraction and square must work for all three cases.
-- The guard at position 1 has no write and never renumbers the rows.
#guard Id.run do
  let pins := Std.HashMap.ofList [(0,-2),(1,3),(2,4),(7,1)]
  let s : Snapshot := ⟨8,0,81,pins,#[
    .factor (.define ⟨.add,0,1,3⟩ true),.factor (.domain 3),
    .factor (.define ⟨.mul,1,2,3⟩ false),.factor (.define ⟨.sub,3,2,4⟩ true),
    .factor (.define ⟨.mul,4,4,5⟩ true),.factor (.define ⟨.add,4,3,7⟩ false)]⟩
  let base := (∅ : Table).insert 3 ⟨some (-5),some (-3),[]⟩
  let test := fun src => check src base [3,4,5]
  let some t := test s [0,2,3,4,5] | return false
  let some u := test s [2,0,3,5,4] | return false
  let extra := fun e => {s with rules := s.rules.push (.factor (.define e false))}
  let ok := fun r => (r : Table)[5]?.any (fun d => d.low == some (-72) && d.high == some 81)
  return ok t && ok u && (t[7]?).isNone && (test s [0,3,2,4,5]).isNone &&
    (test s [0,3,4,5]).isNone && (test s [2,2,0,3,4,5]).isNone &&
    (test (extra ⟨.add,5,1,3⟩) [0,2,3,4,5,6]).isNone &&
    (test (extra ⟨.mul,5,1,7⟩) [0,2,3,4,5,6]).isNone

#print axioms checked
#print axioms Certificate.completion
#print axioms Certificate.contains
#print axioms Certificate.safe
#print axioms Certificate.computation
end No.WriterBounds

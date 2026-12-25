import RecordLimbs
import ChangeCount

/- Permanent storage in proof/src/tape.rs. Literals occupy their own
   buffer. Transmitted words precede the cuts in the private buffer,
   even when a cut has an earlier declaration than either operand. -/
namespace No.RecordLimbs
open AffineTape Record Boundary

namespace Inputs

inductive Site where
  | literal (x : Nat)
  | supplied
  | cut
  | computed
  deriving DecidableEq

def Site.publicValue : Site → Option Nat
  | .literal x => some x
  | _ => none

def Site.cell (mode : Purpose) : Site → Option Nat
  | .literal x => some x
  | .supplied => none
  | .cut => if mode = .opening then some 0 else none
  | .computed => some 0

def sites (p : Plan) :=
  let generated := Std.HashSet.ofList ((definitions .opening p).map Def.z)
  let affine := Std.HashSet.ofList ((definitions .affine p).map Def.z)
  p.slots.mapIdx fun i x =>
    match x with
    | some v => Site.literal v
    | none => if affine.contains i then .computed else if generated.contains i then .cut else .supplied

theorem full (p : Plan) : (sites p).map Site.publicValue = p.slots := by
  apply List.ext_getElem?
  intro i
  cases h : p.slots[i]? with
  | none => simp [sites,h]
  | some x =>
    cases x
    · simp [sites,h]
      split <;> first | rfl | split <;> rfl
    · simp [sites,h,Site.publicValue]

private theorem literals (p : Plan) :
    (sites p).filterMap Site.publicValue = p.slots.filterMap id := by
  rw [← full p,List.filterMap_map]
  rfl

theorem slots (p : Plan) (mode : Purpose) :
    (sites p).map (Site.cell mode) = mask p.slots (definitions mode p) := by
  apply List.ext_getElem?
  intro i
  cases h : p.slots[i]? with
  | none => simp [sites,mask,h]
  | some x =>
    cases x with
    | some x =>
      have kept : i ∉ (definitions mode p).map Def.z := by
        intro bad
        rw [private_slot mode p i bad] at h
        simp at h
      simp [sites,mask,h,Site.cell,kept,-List.mem_map]
    | none =>
      by_cases aff : i ∈ (definitions .affine p).map Def.z
      · have op := affine_hidden aff
        cases mode <;> simp [sites,mask,h,Site.cell,aff,op,-List.mem_map]
      · by_cases op : i ∈ (definitions .opening p).map Def.z <;>
          cases mode <;> simp [sites,mask,h,Site.cell,aff,op,-List.mem_map]

-- Every address counts words. Only the final lookup multiplies by n.
inductive Address where
  | literal (slot : Nat)
  | supplied (slot : Nat)
  | cut (slot : Nat)
  | computed
  deriving DecidableEq

private def assign : List Site → Nat → Nat → Nat → List Address
  | [],_,_,_ => []
  | .literal _ :: ss,l,v,c => .literal l :: assign ss (l+1) v c
  | .supplied :: ss,l,v,c => .supplied v :: assign ss l (v+1) c
  | .cut :: ss,l,v,c => .cut c :: assign ss l v (c+1)
  | .computed :: ss,l,v,c => .computed :: assign ss l v c

private def count (ss : List Site) := (ss.map (Site.cell .opening)).count none

def addresses (p : Plan) := let ss := sites p; assign ss 0 0 (count ss)

-- The declaration spine is shared by all three views of the same tape.
-- A repeated literal still has a separate address on each occurrence.
def Address.literalSlot : Address → Option Nat
  | .literal j => some j
  | _ => none

def Address.suppliedSlot : Address → Option Nat
  | .supplied j => some j
  | _ => none

def Address.cutSlot : Address → Option Nat
  | .cut j => some j
  | _ => none

private theorem ranges (ss l v c) :
    let as := assign ss l v c
    as.length = ss.length ∧
    as.filterMap Address.literalSlot = List.range' l (ss.filterMap Site.publicValue).length ∧
    as.filterMap Address.suppliedSlot = List.range' v (count ss) ∧
    as.filterMap Address.cutSlot = List.range' c (ss.count .cut) := by
  induction ss generalizing l v c with
  | nil => simp [assign,count]
  | cons s ss ih =>
    simp only [count] at ih
    have len (i j k) := (ih i j k).1
    have lit (i j k) := (ih i j k).2.1
    have tx (i j k) := (ih i j k).2.2.1
    have cut (i j k) := (ih i j k).2.2.2
    cases s <;> simp [assign,Address.literalSlot,Address.suppliedSlot,Address.cutSlot,
      Site.publicValue,Site.cell,count,List.range'_succ,len,lit,tx,cut]

theorem ordered (p : Plan) :
    let as := addresses p
    let first := (mask p.slots (definitions .opening p)).count none
    as.length = p.slots.length ∧
    as.filterMap Address.literalSlot = List.range (p.slots.filterMap id).length ∧
    as.filterMap Address.suppliedSlot = List.range first ∧
    as.filterMap Address.cutSlot = List.range' first ((sites p).count .cut) := by
  have size : (sites p).length = p.slots.length := by simp [sites]
  simpa only [addresses,count,slots,literals,size,List.range_eq_range'] using
    ranges (sites p) 0 0 (count (sites p))

theorem cut_order (p : Plan) (i) : (sites p)[i]? = some .cut ↔ i ∈ cutOrder p := by
  rw [mem_cutOrder]
  by_cases op : i ∈ (definitions .opening p).map Def.z
  · simp [sites,private_slot .opening p i op,op,-List.mem_map]
  · have no : i ∉ (definitions .affine p).map Def.z := fun h => op (affine_hidden h)
    cases h : p.slots[i]? with
    | none => simp [sites,h,op,-List.mem_map]
    | some v => cases v <;> simp [sites,h,no,op,-List.mem_map]

private def extra (mode : Purpose) (ss : List Site) :=
  if mode = .opening then 0 else ss.count .cut

private def logical (mode : Purpose) (ss : List Site) (front back : List Nat) :=
  loadInputs (ss.map (Site.cell .opening)) (ss.map (Site.cell mode)) front back

private theorem sizes (mode ss front back) :
    (logical mode ss front back).isSome = true ↔
      front.length = count ss ∧ back.length = extra mode ss := by
  induction ss generalizing front back with
  | nil => cases front <;> cases back <;> simp [logical,loadInputs,count,extra]
  | cons s ss ih =>
    unfold logical count extra at ih ⊢
    cases s with
    | literal | computed => simp [Site.cell,loadInputs,ih]
    | supplied => cases front <;> simp [Site.cell,loadInputs,ih]
    | cut =>
      cases mode with
      | opening => simp [Site.cell,loadInputs,ih]
      | affine => cases back <;> simp [Site.cell,loadInputs,ih]

private def flat (n : Nat) (xs : List Nat) : Option (Array UInt64) := do
  let ws ← xs.mapM (digits n)
  return ws.flatten.toArray

private def Block (n : Nat) (a : Array UInt64) (start : Nat) (xs : List Nat) :=
  ∀ i x, xs[i]? = some x → digits n x = some (Scratch.slice n a (start+i))

private theorem packed {n xs ws} (ok : List.mapM (digits n) xs = some ws) :
    ws.flatten.length = xs.length*n ∧ Block n ws.flatten.toArray 0 xs := by
  induction xs generalizing ws with
  | nil => simp at ok; simp [ok,Block]
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨w,h,ws,t,rfl⟩ := ok
    have len := (digits_iff.mp h).1.1
    obtain ⟨length,rest⟩ := ih t
    constructor
    · simp [len,length,Nat.succ_mul,Nat.add_comm]
    intro i v hv
    cases i with
    | zero =>
      simp at hv
      subst v
      rw [h]
      simp [Scratch.slice,← len]
    | succ i =>
      have sub := rest i v (by simpa using hv)
      simp [Scratch.slice,Nat.succ_mul] at sub ⊢
      rw [Nat.add_comm (i*n) n, ← List.drop_drop, ← len,List.drop_left,len]
      exact sub

private theorem Block.head {n a j x xs} (h : Block n a j (x::xs)) :
    digits n x = some (Scratch.slice n a j) := by simpa using h 0 x rfl

private theorem Block.tail {n a j x xs} (h : Block n a j (x::xs)) :
    Block n a (j+1) xs := by
  intro i v hv
  simpa [Nat.add_assoc,Nat.add_comm 1 i] using h (i+1) v (by simpa using hv)

private theorem Block.split {n a xs ys} (h : Block n a 0 (xs++ys)) :
    Block n a 0 xs ∧ Block n a xs.length ys := by
  constructor
  · intro i x hx
    have hi := (List.getElem?_eq_some_iff.mp hx).choose
    exact h i x (by rw [List.getElem?_append_left hi,hx])
  · intro i x hx
    simpa using h (xs.length+i) x (by
      rw [List.getElem?_append_right (by omega)]
      simpa using hx)

private def get (mode : Purpose) (n : Nat) (lit data : Array UInt64) : Address → Words
  | .literal i => Scratch.slice n lit i
  | .supplied i => Scratch.slice n data i
  | .cut i => if mode = .affine then Scratch.slice n data i else List.replicate n 0
  | .computed => List.replicate n 0

private theorem lookup {n mode ss front back seed lit data l v c}
    (h : logical mode ss front back = some seed)
    (pub : Block n lit l (ss.filterMap Site.publicValue))
    (supplied : Block n data v front) (cuts : Block n data c back) (i : Nat) :
    digits n (values seed i) =
      some (((assign ss l v c)[i]?.map (get mode n lit data)).getD (List.replicate n 0)) := by
  induction ss generalizing seed l v c front back i with
  | nil =>
    cases front <;> cases back <;> simp [logical,loadInputs] at h
    subst seed
    simp [values,assign,digits_zero]
  | cons s ss ih =>
    cases s with
    | literal x =>
      obtain ⟨seed,ok,rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.filterMap_cons,Site.publicValue] at pub
      cases i with
      | zero => simpa [values,assign,get] using pub.head
      | succ i => simpa [values,assign] using ih ok pub.tail supplied cuts i
    | supplied =>
      cases front with
      | nil => contradiction
      | cons x front =>
        obtain ⟨seed,ok,rfl⟩ := Option.map_eq_some_iff.mp h
        cases i with
        | zero => simpa [values,assign,get] using supplied.head
        | succ i => simpa [values,assign] using ih ok pub supplied.tail cuts i
    | computed =>
      obtain ⟨seed,ok,rfl⟩ := Option.map_eq_some_iff.mp h
      cases i with
      | zero => simp [values,assign,get,digits_zero]
      | succ i => simpa [values,assign] using ih ok pub supplied cuts i
    | cut =>
      cases mode with
      | opening =>
        have empty : back = [] := by
          simpa [extra] using ((sizes ..).mp (Option.isSome_iff_exists.mpr ⟨_,h⟩)).2
        subst back
        obtain ⟨seed,ok,rfl⟩ := Option.map_eq_some_iff.mp h
        cases i with
        | zero => simp [values,assign,get,digits_zero]
        | succ i => simpa [values,assign] using ih (c:=c+1) ok pub supplied (by simp [Block]) i
      | affine =>
        cases back with
        | nil => contradiction
        | cons x back =>
          obtain ⟨seed,ok,rfl⟩ := Option.map_eq_some_iff.mp h
          cases i with
          | zero => simpa [values,assign,get] using cuts.head
          | succ i => simpa [values,assign] using ih ok pub supplied cuts.tail i

private theorem used {mode ss front back seed}
    (h : logical mode ss front back = some seed) :
    ∀ x, x ∈ ss.filterMap Site.publicValue ∨ x ∈ front ∨ x ∈ back → x ∈ seed := by
  induction ss generalizing front back seed with
  | nil =>
    cases front <;> cases back <;> simp [logical,loadInputs] at h
    simp
  | cons s ss ih =>
    cases s with
    | literal | computed =>
      obtain ⟨seed,ok,rfl⟩ := Option.map_eq_some_iff.mp h
      specialize ih ok
      simp [Site.publicValue]
      grind
    | supplied =>
      cases front with
      | nil => contradiction
      | cons x front =>
        obtain ⟨seed,ok,rfl⟩ := Option.map_eq_some_iff.mp h
        specialize ih ok
        simp [Site.publicValue,Site.cell]
        grind
    | cut =>
      cases mode with
      | opening =>
        obtain ⟨seed,ok,rfl⟩ := Option.map_eq_some_iff.mp h
        specialize ih ok
        simp [Site.publicValue]
        grind
      | affine =>
        cases back with
        | nil => contradiction
        | cons x back =>
          obtain ⟨seed,ok,rfl⟩ := Option.map_eq_some_iff.mp h
          specialize ih ok
          simp [Site.publicValue]
          grind

def seed (mode : Purpose) (p : Plan) (buffer : List Nat) :=
  match mode with
  | .opening => fill (mask p.slots (definitions .opening p)) buffer
  | .affine => tapeSeed p buffer

private theorem logical_eq (mode : Purpose) (p : Plan) (buffer : List Nat) :
    let ss := sites p
    logical mode ss (buffer.take (count ss)) (buffer.drop (count ss)) = seed mode p buffer := by
  simp only [logical,slots,count]
  cases mode with
  | affine => rfl
  | opening =>
    suffices ∀ tx : Slots,
        loadInputs tx tx (buffer.take (tx.count none)) (buffer.drop (tx.count none)) =
          fill tx buffer from this _
    intro tx
    induction tx generalizing buffer with
    | nil => cases buffer <;> rfl
    | cons k tx ih =>
      cases k with
      | some x => simp [loadInputs,fill,ih]
      | none => cases buffer <;> simp [loadInputs,fill,ih]

structure Table (mode : Purpose) (n : Nat) where
  address : Array Address
  literals : Array UInt64
  inputs : Array UInt64

def Table.read {mode n} (t : Table mode n) (i : Nat) :=
  (t.address[i]?.map (get mode n t.literals t.inputs)).getD (List.replicate n 0)

def build (mode : Purpose) (n : Nat) (p : Plan) (buffer : List Nat) : Option (Table mode n) := do
  let ss := sites p
  let first := count ss
  guard (buffer.length = first + extra mode ss)
  let lit ← flat n (ss.filterMap Site.publicValue)
  let data ← flat n buffer
  return ⟨(assign ss 0 0 first).toArray,lit,data⟩

private theorem room {n xs a} (h : flat n xs = some a) :
    a.size = xs.length*n ∧ Block n a 0 xs := by
  obtain ⟨ws,ok,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  simpa using packed ok

theorem sound {mode n p buffer t} (ok : build mode n p buffer = some t) :
    ∃ xs, seed mode p buffer = some xs ∧
      ∀ i, digits n (values xs i) = some (t.read i) := by
  simp only [build,guard, Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,guarded,lit,l,data,v,rfl⟩ := ok
  let ss := sites p
  have size : buffer.length = count ss + extra mode ss := by
    split at guarded <;> first | assumption | contradiction
  have front : (buffer.take (count ss)).length = count ss := by simp; omega
  have back : (buffer.drop (count ss)).length = extra mode ss := by simp; omega
  obtain ⟨xs,h⟩ := Option.isSome_iff_exists.mp ((sizes mode ss _ _).mpr ⟨front,back⟩)
  refine ⟨xs,(logical_eq mode p buffer).symm.trans h,?_⟩
  have block := (room v).2
  rw [← List.take_append_drop (count ss) buffer] at block
  obtain ⟨a,b⟩ := block.split
  rw [front] at b
  intro i
  simpa [Table.read,ss] using lookup h (room l).2 a b i

theorem layout {mode n p buffer t} (ok : build mode n p buffer = some t) :
    t.address.toList = addresses p ∧
    t.literals.size = (p.slots.filterMap id).length * n ∧ t.inputs.size = buffer.length * n := by
  simp only [build,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,lit,l,data,v,rfl⟩ := ok
  exact ⟨by simp [addresses],by rw [← literals]; exact (room l).1,(room v).1⟩

theorem bounds {mode n p buffer t} (ok : build mode n p buffer = some t)
    {i : Nat} {a : Address} (hit : t.address[i]? = some a) :
    match a with
    | .literal k => k*n+n ≤ t.literals.size
    | .supplied k => k*n+n ≤ t.inputs.size
    | .cut k => mode = .affine → k*n+n ≤ t.inputs.size
    | .computed => True := by
  obtain ⟨_,_,read⟩ := sound ok
  have len := (digits_iff.mp (read i)).1.1
  by_cases zero : n = 0
  · cases a <;> simp [zero]
  cases a <;> cases mode <;>
    simp [Table.read,hit,get,Scratch.slice] at len ⊢ <;> omega

private theorem can_flat {n xs} (small : ∀ x ∈ xs, x < 2^(16*n)) :
    (flat n xs).isSome = true := by
  simp [flat]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp small
    rw [Nat.pow_mul] at h
    obtain ⟨w,ok⟩ := Option.isSome_iff_exists.mp (digits_some.mpr (show x < base^n from h))
    obtain ⟨_,got⟩ := Option.isSome_iff_exists.mp (ih t)
    obtain ⟨_,mapped,_⟩ := Option.bind_eq_some_iff.mp got
    simp [List.mapM_cons,ok,mapped]

theorem complete {mode n p buffer xs} (h : seed mode p buffer = some xs)
    (small : ∀ x ∈ xs, x < 2^(16*n)) : (build mode n p buffer).isSome = true := by
  rw [← logical_eq] at h
  have len := (sizes ..).mp (Option.isSome_iff_exists.mpr ⟨_,h⟩)
  have expected : buffer.length = count (sites p) + extra mode (sites p) := by
    simp at len
    omega
  have lits : ∀ x ∈ (sites p).filterMap Site.publicValue, x < 2^(16*n) :=
    fun x hx => small x (used h x (.inl hx))
  have data : ∀ x ∈ buffer, x < 2^(16*n) := by
    intro x hx
    rw [← List.take_append_drop (count (sites p)) buffer,List.mem_append] at hx
    exact small x (used h x (.inr hx))
  obtain ⟨lit,l⟩ := Option.isSome_iff_exists.mp (can_flat lits)
  obtain ⟨buf,b⟩ := Option.isSome_iff_exists.mp (can_flat data)
  simp [build,guard,expected,l,b]

-- The two buffers are extracted from the same full assignment. Cuts
-- occur in declaration order in the second buffer, after all supplied
-- words. Public constants never occupy either of these ranges.
def buffer (mode : Purpose) (p : Plan) (xs : List Nat) : List Nat :=
  match mode with
  | .opening => pack p xs
  | .affine => tapeInputs p (pack p xs) xs

theorem from_full {p n input xs} (width : p.width = 16*n) (ready : prepare p input = some xs)
    (mode : Purpose) :
    ∃ t, build mode n p (buffer mode p xs) = some t ∧
      ∀ i ∉ (definitions mode p).map Def.z, digits n (values xs i) = some (t.read i) := by
  obtain ⟨bind,small,_⟩ := prepare_iff.mp ready
  obtain ⟨ys,bound,agree⟩ := seed_exists mode bind
  have init : seed mode p (buffer mode p xs) = some ys := by
    cases mode with
    | opening => exact fill_iff.mpr bound
    | affine => rw [seed,buffer,tape_fill bind.width]; exact fill_iff.mpr bound
  have fit : ∀ y ∈ ys, y < 2^(16*n) := by
    rw [← width]
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
    have len := bound.width
    simp only [mask,List.length_mapIdx] at len
    have range : i < xs.length := by rw [bind.width,← len]; exact hi
    have ok : values ys i < 2^p.width := by
      by_cases generated : i ∈ (definitions mode p).map Def.z
      · have zero : (mask p.slots (definitions mode p))[i]? = some (some 0) := by
          have atWire : i < p.slots.length := by omega
          simp [mask,atWire,generated,-List.mem_map]
        rw [Scalar.constant bound zero]
        exact Nat.pow_pos (by decide)
      · rw [← agree i generated]
        simpa [values,range] using small _ (List.getElem_mem range)
    simpa [values,hi] using ok
  obtain ⟨t,got⟩ := Option.isSome_iff_exists.mp (complete init fit)
  obtain ⟨zs,start,reads⟩ := sound got
  obtain rfl := Option.some.inj (start.symm.trans init)
  exact ⟨t,got,fun i hi => by rw [agree i hi,reads]⟩

end Inputs

def replay (p : Plan) (c : SlotSweep.Colors) (data : List Nat) : Option (List Words) := do
  let n := p.width/16
  let t ← Inputs.build .opening n p data
  Scratch.run p c n t.read

theorem replay_eq {p : Plan} {n} (size : p.width = 16*n) (range : n ≤ 32)
    {c} (valid : ExactSweep.validate p c = true) (data) :
    replay p c data = (ExactSweep.replayExact p c data).bind (List.mapM (digits n)) := by
  have width : p.width/16 = n := by omega
  rw [replay,width]
  cases h : Inputs.build .opening n p data with
  | none =>
    cases report : ExactSweep.replayExact p c data with
    | none => rfl
    | some xs =>
      obtain ⟨seed,filled,_⟩ := Option.bind_eq_some_iff.mp report
      have small := ExactSweep.seed_bound valid filled report
      rw [size] at small
      have ok := Inputs.complete (mode:=.opening) (p:=p) (buffer:=data) filled small
      rw [h] at ok
      contradiction
  | some t =>
    obtain ⟨seed,filled,reads⟩ := Inputs.sound h
    exact Scratch.run_eq size range valid filled reads

theorem replay_iff {source p} (parsed : TextRecord.decodePlan source = some p)
    {c data words} (valid : ExactSweep.validate p c = true) :
    replay p c data = some words ↔ ∃ full xs, reconstruct p data = some full ∧
        prepare p full = some xs ∧ check p full = true ∧
        xs.mapM (digits (p.width/16)) = some words := by
  obtain ⟨n,size,_,range,_⟩ := TextRecord.decoded_layout parsed
  rw [replay_eq size range valid, Option.bind_eq_some_iff,show p.width/16 = n by omega]
  simp only [ExactSweep.replay_iff valid]
  grind

#print axioms Inputs.full
#print axioms Inputs.slots
#print axioms Inputs.ordered
#print axioms Inputs.cut_order
#print axioms Inputs.sound
#print axioms Inputs.layout
#print axioms Inputs.bounds
#print axioms Inputs.complete
#print axioms Inputs.from_full
#print axioms replay_eq
#print axioms replay_iff
end No.RecordLimbs

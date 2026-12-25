import Signed
import Residual

/- Original slots carry biased integers. Scratch slots, including all
   comparison witnesses, carry ordinary naturals. Shift the equations
   once at the boundary, before selecting the proof field. -/
namespace No.SignedPlan
open Record Signed

structure Plan where
  width : Nat
  slots : Slots
  gates : List Gate
  deriving DecidableEq

def Plan.WellFormed (p : Plan) : Prop :=
  0 < p.width ∧ ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length

instance (p : Plan) : Decidable p.WellFormed := by
  unfold Plan.WellFormed
  infer_instance

def Plan.k (p : Plan) := p.width - 1

def holds (v : Nat → Int) : Gate → Prop
  | .add x y z => v x + v y = v z
  | .mul x y z => v x * v y = v z
  | .eq x y => v x = v y
  | .ne x y => v x ≠ v y
  | .lt x y => v x < v y
  | .le x y => v x ≤ v y

def sub (x y z : Nat) : Gate := .add z y x

theorem sub_iff (v x y z) : holds v (sub x y z) ↔ v x - v y = v z := by
  unfold sub holds
  omega

def valid (p : Plan) (inputs : List Nat) : Prop :=
  ∃ xs, Binds p.slots inputs xs ∧ (∀ u ∈ xs, u < 2^p.width) ∧
    ∀ g ∈ p.gates, holds (decode p.k ∘ values xs) g

-- B, B²+B and the maximum legal original code are public. The
-- added upper bounds stop a wide scratch slot from aliasing a signed input.
def arity : Gate → Nat
  | .add .. => 1
  | .mul .. => 4
  | _ => 0

def emit (z b : Nat) : Gate → List Gate
  | .add x y w => [.add x y b, .add w z b]
  | .mul x y w =>
      [.mul x y b, .add x y (b+1), .mul z (b+1) (b+2),
       .add w (b+2) (b+3), .add b (z+1) (b+3)]
  | g => [g]

def aux (k : Nat) (v : Values) : Gate → List Nat
  | .add x y _ => [v x + v y]
  | .mul x y w =>
      let s := v x + v y
      let t := bias k * s
      [v x * v y, s, t, v w + t]
  | _ => []

def lower (z b : Nat) : List Gate → List Gate
  | [] => []
  | g :: gs => emit z b g ++ lower z (b + arity g) gs

-- The concrete reader permits thousands of gates. Walk forward once,
-- preserving the order of each emitted block as well as the source order.
private def lowerTR (z b : Nat) (gs : List Gate) := go b gs #[] where
  go : Nat → List Gate → Array Gate → List Gate
    | _, [], acc => acc.toList
    | i, g :: tail, acc => go (i + arity g) tail (acc ++ (emit z i g).toArray)

@[csimp] private theorem lower_eq : lower = lowerTR := by
  funext z b gs
  have go (i xs acc) : lowerTR.go z i xs acc = acc.toList ++ lower z i xs := by
    induction xs generalizing i acc with
    | nil => simp [lowerTR.go,lower]
    | cons g xs ih => simp [lowerTR.go,lower,ih]
  exact (go b gs #[]).symm

def extra (gs : List Gate) := gs.foldl (fun n g => n + arity g) 0
private theorem extra_cons (g : Gate) (gs : List Gate) :
    extra (g :: gs) = arity g + extra gs := by
  have h (n m : Nat) : gs.foldl (fun x g => x + arity g) (n+m) =
      n + gs.foldl (fun x g => x + arity g) m := by
    induction gs generalizing m with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldl_cons,Nat.add_assoc,ih]
  simpa [extra] using h (arity g) 0

def witness (k : Nat) (v : Values) (gs : List Gate) := gs.flatMap (aux k v)
def guards (n : Nat) := (List.range n).map fun i => Gate.le i (n+2)
def constants (p : Plan) := [bias p.k, bias p.k * bias p.k + bias p.k, 2^p.width - 1]

def compile (p : Plan) : Record.Plan :=
  let n := p.slots.length
  ⟨2*p.width, p.slots ++ ((constants p).map some ++ List.replicate (extra p.gates) none),
   guards n ++ lower n (n+3) p.gates⟩

def expand (p : Plan) (inputs : List Nat) : Option (List Nat) := do
  guard p.WellFormed
  let xs ← fill p.slots inputs
  let full := inputs ++ witness p.k (values xs) p.gates
  guard (check (compile p) full)
  return full

-- Biased three-bit -2 * 1 = -2, and a distinct incorrect product.
#guard (expand ⟨3, [none,none,none], [.mul 0 1 2]⟩ [2,5,2]).isSome
#guard (expand ⟨3, [none,none,none], [.mul 0 1 2]⟩ [2,5,6]).isNone


-- The sole source code is too large even though the wider record fits.
#guard !(check (compile ⟨3, [none], [.eq 0 0]⟩) [8])
#guard (compile ⟨8, [none], List.replicate 16000 (.eq 0 0)⟩).gates.length = 16001

private theorem aux_length (k v g) : (aux k v g).length = arity g := by cases g <;> rfl

theorem witness_length (k v gs) : (witness k v gs).length = extra gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [witness, extra_cons, aux_length] at ih ⊢; exact ih

theorem emit_iff {k z} {v : Values} (hz : v z = bias k)
    (hc : v (z+1) = bias k * bias k + bias k) (b : Nat) (g : Gate) :
    Accept (emit z b g) v ↔ holds (decode k ∘ v) g ∧ Compare.Stores v b (aux k v g) := by
  cases g with
  | add x y w =>
    simp only [Accept, emit, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, Gate.holds, holds, Function.comp_apply, aux, Compare.Stores, hz]
    rw [(arithmetic k _ _ _).1]
    grind
  | mul x y w =>
    simp only [Accept, emit, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, Gate.holds, holds, Function.comp_apply, aux, Compare.Stores, hz, hc]
    rw [(arithmetic k _ _ _).2.2]
    grind
  | _ => simp [Accept, emit, Gate.holds, holds, aux, Compare.Stores, decode] <;> omega

theorem lower_iff {k z} {v w : Values} (hz : v z = bias k)
    (hc : v (z+1) = bias k * bias k + bias k) (b : Nat) (gs : List Gate)
    (agree : ∀ g ∈ gs, ∀ i ∈ g.reads, v i = w i) :
    Accept (lower z b gs) v ↔
      (∀ g ∈ gs, holds (decode k ∘ w) g) ∧ Compare.Stores v b (witness k w gs) := by
  induction gs generalizing b with
  | nil => simp [Accept,lower,witness,Compare.Stores]
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp agree
    have h : holds (decode k ∘ v) g = holds (decode k ∘ w) g ∧ aux k v g = aux k w g := by
      cases g <;> simp_all [holds, aux, Gate.reads]
    rw [lower,independent,emit_iff hz hc,ih _ tail,h.1,h.2]
    simp only [witness,List.flatMap_cons,Compare.stores_append,aux_length,List.forall_mem_cons]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩, fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

private theorem cap_eq {p : Plan} (wf : p.WellFormed) : 2^p.width = 2 * bias p.k := by
  unfold bias
  have h : p.width = p.k + 1 := by unfold Plan.k; have := wf.1; omega
  conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]

-- Neither endpoint needs an extra sign-extension bit in the widened
-- record. The largest product scratch is w + B * (u + v), at most
-- (2B-1) + B * (4B-2) = (2B)²-1 for any three n-bit biased words.
private theorem bounds {B u v w : Nat} (hu : u < 2*B) (hv : v < 2*B) (hw : w < 2*B) :
    u * v < 2*B * (2*B) ∧ u + v < 2*B * (2*B) ∧ B*(u+v) < 2*B * (2*B) ∧
    w + B*(u+v) < 2*B * (2*B) := by
  have eq : 2*B * (2*B) = 4*(B*B) := by grind
  have hi := Nat.mul_le_mul_left B (show u+v+2 ≤ 4*B by omega)
  have lo := Nat.mul_le_mul_left B (show 1 ≤ B by omega)
  rw [Nat.mul_add,Nat.mul_comm B 2, Nat.mul_left_comm B 4 B] at hi
  exact ⟨Nat.mul_lt_mul_of_lt_of_le hu (by omega) (by omega), by omega, by omega, by omega⟩

theorem fits {p : Plan} (wf : p.WellFormed) (v : Values) (g : Gate)
    (h : ∀ i ∈ g.reads, v i < 2^p.width) : ∀ x ∈ aux p.k v g, x < 2^(2*p.width) := by
  rw [cap_eq wf] at h
  simp only [Nat.two_mul p.width, Nat.pow_add, cap_eq wf]
  cases g <;> simp [Gate.reads, aux] at h ⊢
  · exact (bounds h.1 h.2.1 h.2.2).2.1
  · exact bounds h.1 h.2.1 h.2.2

private theorem bounded {n b : Nat} (space : n+3 ≤ b) {gs}
    (h : ∀ g ∈ gs, ∀ i ∈ g.reads, i < n) :
    ∀ op ∈ lower n b gs, ∀ i ∈ op.reads, i < b + extra gs := by
  induction gs generalizing b with
  | nil => simp [lower]
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    simp only [lower,List.forall_mem_append,extra_cons,← Nat.add_assoc]
    refine ⟨?_,ih (by omega) tail⟩
    cases g <;> simp [Gate.reads,emit,arity] at head ⊢ <;> omega

private def extended (p : Plan) (xs scratch : List Nat) := xs ++ (constants p ++ scratch)

private theorem binding_append {ws inputs xs} (binding : Binds ws inputs xs) (ks scratch : List Nat) :
    Binds (ws ++ (ks.map some ++ List.replicate scratch.length none))
      (inputs ++ scratch) (xs ++ (ks ++ scratch)) := by
  induction binding with
  | nil =>
    simp only [List.nil_append]
    induction ks with
    | nil =>
      change Binds (List.replicate scratch.length none) scratch scratch
      induction scratch with
      | nil => exact .nil
      | cons _ _ ih => exact .variableSlot ih
    | cons _ _ ih => exact .constant ih
  | constant _ ih => exact .constant ih
  | variableSlot _ ih => exact .variableSlot ih

private theorem bind {p : Plan} {inputs xs scratch}
    (binding : Binds p.slots inputs xs) (len : scratch.length = extra p.gates) :
    Binds (compile p).slots (inputs ++ scratch) (extended p xs scratch) := by
  simp only [compile, ← len]
  exact binding_append binding _ _

private theorem store {xs : List Nat} (ys : List Nat) :
    Compare.Stores (values (xs ++ ys)) xs.length ys := by
  rw [Compare.stores_values]
  intro j h
  simp only [values,List.getElem?_toArray,
    List.getElem?_append_right (Nat.le_add_right xs.length j), Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem h]; rfl

private theorem old {xs ys : List Nat} {i} (h : i < xs.length) :
    values (xs ++ ys) i = values xs i := by
  simp only [values,List.getElem?_toArray,List.getElem?_append_left h]

private theorem guarded {width : Nat} (xs : List Nat) {v : Values}
    (hi : v (xs.length + 2) = 2^width - 1)
    (agree : ∀ i < xs.length, v i = values xs i) :
    Accept (guards xs.length) v ↔ ∀ u ∈ xs, u < 2^width := by
  simp only [Accept,guards,List.forall_mem_map,List.mem_range,Gate.holds,hi]
  have pos := Nat.two_pow_pos width
  constructor
  · intro all u hu
    obtain ⟨i,h,rfl⟩ := List.getElem_of_mem hu
    have l := all i h
    rw [agree i h] at l
    simp [values,h] at l
    omega
  · intro valid i h
    have l := valid _ (List.getElem_mem h)
    rw [agree i h]
    simp [values,h]
    omega

private theorem equations {p : Plan} {inputs xs} (binding : Binds p.slots inputs xs)
    (wf : p.WellFormed) (scratch : List Nat) :
    Accept (compile p).gates (values (extended p xs scratch)) ↔
      (∀ u ∈ xs, u < 2^p.width) ∧ (∀ g ∈ p.gates, holds (decode p.k ∘ values xs) g) ∧
      Compare.Stores (values (extended p xs scratch)) (xs.length + 3) (witness p.k (values xs) p.gates) := by
  have h := store (xs := xs) (constants p ++ scratch)
  simp only [constants,List.cons_append,List.nil_append,Compare.Stores] at h
  simp only [compile, ← binding.width, independent,extended,constants,
    List.cons_append,List.nil_append]
  rw [guarded xs h.2.2.1 (fun _ hi => old hi),
      lower_iff h.1 h.2.1 _ _ (w := values xs) (fun g hg i hi => old (binding.width ▸ wf.2 g hg i hi))]

private theorem range {p : Plan} {inputs xs} (binding : Binds p.slots inputs xs)
    (wf : p.WellFormed) (fit : ∀ u ∈ xs, u < 2^p.width) :
    InRange (compile p) (extended p xs (witness p.k (values xs) p.gates)) := by
  constructor
  · have cap : 2^p.width ≤ 2^(2*p.width) := Nat.pow_le_pow_right (by decide) (by omega)
    have square : 2^(2*p.width) = 4*(bias p.k * bias p.k) := by
      rw [Nat.two_mul,Nat.pow_add,cap_eq wf]
      grind
    have hl := cap_eq wf
    have h : 0 < bias p.k := Nat.two_pow_pos p.k
    have low := Nat.mul_le_mul_left (bias p.k) (show 1 ≤ bias p.k from h)
    simp only [extended, compile, constants,List.forall_mem_append,List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true,and_true]
    refine ⟨fun x hx => Nat.lt_of_lt_of_le (fit x hx) cap, ⟨by omega,by omega,by omega⟩,?_⟩
    intro x hx
    obtain ⟨g,hg,mem⟩ := List.mem_flatMap.mp hx
    refine fits wf _ g ?_ _ mem
    intro i hi
    have scope : i < xs.length := by rw [binding.width]; exact wf.2 g hg i hi
    simp [values,scope]
    exact fit _ (List.getElem_mem scope)
  · simp only [compile,extended,List.length_append,List.forall_mem_append,
      binding.width,witness_length,show (constants p).length = 3 from rfl,← Nat.add_assoc]
    refine ⟨?_, bounded (Nat.le_refl _) wf.2⟩
    simp [guards, Gate.reads]
    omega

-- Check the original n-bit range even when *only* the 2n-bit record
-- was provided. A satisfying signed assignment determines every other word.
theorem compile_iff {p : Plan} {inputs xs} (wf : p.WellFormed)
    (binding : Binds p.slots inputs xs) (scratch : List Nat) :
    check (compile p) (inputs ++ scratch) = true ↔
      (∀ u ∈ xs, u < 2^p.width) ∧ (∀ g ∈ p.gates, holds (decode p.k ∘ values xs) g) ∧
      scratch = witness p.k (values xs) p.gates := by
  constructor
  · intro ok
    obtain ⟨ys,assigned,_,good⟩ := check_iff.mp ok
    have len := Compare.count assigned
    simp [compile, constants,List.count_append, Compare.count binding] at len
    have same := assigned.unique (bind binding len)
    subst ys
    obtain ⟨fit,holdsAll,auxiliary⟩ := (equations binding wf scratch).mp good
    have stored := store (xs := xs) (constants p ++ scratch)
    simp only [constants,List.cons_append,List.nil_append,Compare.Stores] at stored
    exact ⟨fit,holdsAll,Compare.unique stored.2.2.2 auxiliary (len.trans (witness_length ..).symm)⟩
  · rintro ⟨fit,holdsAll,rfl⟩
    let scratch := witness p.k (values xs) p.gates
    refine check_iff.mpr ⟨_,bind binding (witness_length ..),range binding wf fit,
      (equations binding wf _).mpr ⟨fit,holdsAll,?_⟩⟩
    have stored := store (xs := xs) (constants p ++ scratch)
    simp only [constants,List.cons_append,List.nil_append,Compare.Stores] at stored
    exact stored.2.2.2

theorem expand_iff {p : Plan} {inputs full} (wf : p.WellFormed) :
    expand p inputs = some full ↔
      ∃ xs, Binds p.slots inputs xs ∧ (∀ u ∈ xs, u < 2^p.width) ∧
        (∀ g ∈ p.gates, holds (decode p.k ∘ values xs) g) ∧
        full = inputs ++ witness p.k (values xs) p.gates := by
  simp [expand,Option.bind_eq_some_iff,fill_iff,guard,wf]
  constructor
  · rintro ⟨xs,h,pass,rfl⟩
    obtain ⟨fit,holdsAll,_⟩ := (compile_iff wf h _).mp pass
    exact ⟨xs,h,fit,holdsAll,rfl⟩
  · rintro ⟨xs,h,fit,holdsAll,rfl⟩
    exact ⟨xs,h,(compile_iff wf h _).mpr ⟨fit,holdsAll,rfl⟩,rfl⟩

private theorem take_binding {slots more : Slots} {data cells}
    (h : Binds (slots ++ more) data cells) :
    Binds slots (data.take (slots.count none)) (cells.take slots.length) := by
  induction slots generalizing data cells with
  | nil => simp; exact .nil
  | cons slot slots ih =>
    cases slot <;> cases h
    · simp
      exact .variableSlot (ih ‹_›)
    · simp
      exact .constant (ih ‹_›)

-- No split point is supplied by the sender. Both boundaries are read
-- from the public ownership of the slots in the two successive plans.
theorem recover {p : Plan} {full} (wf : p.WellFormed) :
    check (compile p) full = true ↔
      expand p (full.take (p.slots.count none)) = some full := by
  rw [expand_iff wf]
  constructor
  · intro accepted
    obtain ⟨ys,h,_⟩ := check_iff.mp accepted
    have b := take_binding (slots := p.slots) h
    let n := p.slots.count none
    have ok := (compile_iff wf b (full.drop n)).mp (by
      change check _ (full.take n ++ full.drop n) = true
      rwa [List.take_append_drop])
    exact ⟨_, b, ok.1, ok.2.1, by rw [← ok.2.2]; exact (List.take_append_drop ..).symm⟩
  · rintro ⟨_,b,fit,truth,eq⟩
    exact eq.symm ▸ (compile_iff wf b _).mpr ⟨fit,truth,rfl⟩

theorem scope {p : Plan} (wf : p.WellFormed) :
    ∀ g ∈ (compile p).gates, ∀ i ∈ g.reads, i < (compile p).slots.length := by
  simp only [compile,List.forall_mem_append,List.length_append,List.length_map,
    List.length_replicate,show (constants p).length = 3 from rfl,← Nat.add_assoc]
  refine ⟨?_, bounded (Nat.le_refl _) wf.2⟩
  simp [guards,Gate.reads]
  omega

private theorem uncompare {p : Record.Plan} {full}
    (scopeOK : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) (positive : 0 < p.width)
    (checked : check (Compare.compile p) full = true) :
    Compare.expand p (full.take (p.slots.count none)) = some full := by
  obtain ⟨ys,assigned,fit,_⟩ := check_iff.mp checked
  have b := take_binding (slots := p.slots) assigned
  have ready : prepare p (full.take (p.slots.count none)) = some (ys.take p.slots.length) := by
    apply prepare_iff.mpr
    refine ⟨b,fun u h => fit.1 _ (List.mem_of_mem_take h),?_⟩
    rw [b.width]
    exact scopeOK
  have ok := (Compare.compile_iff ready positive (full.drop (p.slots.count none))).mp
    (by rwa [List.take_append_drop])
  exact Compare.expand_iff.mpr ⟨_,ready,positive,ok.1,by rw [← ok.2,List.take_append_drop]⟩

theorem ring_iff {p : Plan} {full} (wf : p.WellFormed) :
    check (Compare.compile (compile p)) full = true ↔
      ∃ middle, expand p (full.take (p.slots.count none)) = some middle ∧
        Compare.expand (compile p) middle = some full := by
  constructor
  · intro yes
    have e := uncompare (scope wf) (Nat.mul_pos (by decide) wf.1) yes
    obtain ⟨_,_,_,checked,_⟩ := Compare.expand_iff.mp e
    have enough : p.slots.count none ≤ (compile p).slots.count none := by
      simp only [compile,List.count_append]; omega
    have original := (recover wf).mp checked
    rw [List.take_take,Nat.min_eq_left enough] at original
    exact ⟨_,original,e⟩
  · rintro ⟨_,_,h⟩
    obtain ⟨xs,ready,pos,valid,rfl⟩ := Compare.expand_iff.mp h
    exact (Compare.compile_iff ready pos _).mpr ⟨valid,rfl⟩

theorem expand_valid {p : Plan} {inputs} (wf : p.WellFormed) :
    (expand p inputs).isSome = true ↔ valid p inputs := by
  simp [valid,Option.isSome_iff_exists,expand_iff wf]
  constructor
  · rintro ⟨_,xs,b,fit,h,_⟩
    exact ⟨xs,b,fit,h⟩
  · rintro ⟨xs,b,fit,h⟩
    exact ⟨_,xs,b,fit,h,rfl⟩

-- Accepted codes are canonical, so no extended unsigned slot can
-- produce a new signed answer by wraparound.
theorem accepted {p : Plan} {full} (wf : p.WellFormed)
    (yes : check (Compare.compile (compile p)) full = true) :
    ∃ xs, Binds p.slots (full.take (p.slots.count none)) xs ∧
      (∀ u ∈ xs, Fits p.k (decode p.k u) ∧ encode p.k (decode p.k u) = u) ∧
      ∀ g ∈ p.gates, holds (decode p.k ∘ values xs) g := by
  obtain ⟨_,hs,_⟩ := (ring_iff wf).mp yes
  obtain ⟨xs,b,fit,h,_⟩ := (expand_iff wf).mp hs
  have width : p.k + 1 = p.width := by have := wf.1; unfold Plan.k; omega
  exact ⟨xs,b,fun u hu => canonical (by rw [width]; exact fit _ hu),h⟩

def ring (p : Plan) := Compare.compile (compile p)

-- Both lowerings append their witnesses. The public count of private
-- source slots therefore recovers the original input words exactly.
theorem complete {p : Plan} {inputs} (wf : p.WellFormed) (ok : valid p inputs) :
    ∃ full, check (ring p) full = true ∧ full.take (p.slots.count none) = inputs := by
  obtain ⟨middle,first⟩ := Option.isSome_iff_exists.mp ((expand_valid wf).mpr ok)
  obtain ⟨xs,b,fit,truth,eq⟩ := (expand_iff wf).mp first
  have pass : check (compile p) middle = true := by
    rw [eq]
    exact (compile_iff wf b _).mpr ⟨fit,truth,rfl⟩
  obtain ⟨ys,bound,range,_⟩ := check_iff.mp pass
  let full := middle ++ Compare.witness (values ys) (compile p).gates
  have second : Compare.expand (compile p) middle = some full :=
    Compare.expand_iff.mpr ⟨ys,prepare_iff.mpr ⟨bound,range⟩,Nat.mul_pos (by decide) wf.1,pass,rfl⟩
  have original : full.take (p.slots.count none) = inputs := by
    unfold full
    rw [eq,List.append_assoc,← Compare.count b,List.take_left]
  exact ⟨full,(ring_iff wf).mpr ⟨middle,by rwa [original],second⟩,original⟩

-- The same frozen integer vector must support every sample. The inputs
-- here are the reduced trace's hypotheses, including exact replay of all
-- omitted definitions. The concrete transcript lies outside this model.
theorem frequent {p : Plan} {full ys qs}
    (wf : p.WellFormed)
    (ready : prepare (ring p) full = some ys)
    (exactDefs : Accept ((Boundary.definitions .affine (ring p)).map AffineTape.Def.gate) (values ys))
    (unique : List.Nodup qs) (cert : ∀ q ∈ qs, Candidates.Certified q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt (Boundary.residuals (ring p)) (values ys) q)
    (many : (Bridge.bits (ring p).width (Boundary.residuals (ring p)) - 1) / 253 < qs.length) :
    ∃ xs, Binds p.slots (full.take (p.slots.count none)) xs ∧
      (∀ u ∈ xs, Fits p.k (decode p.k u) ∧ encode p.k (decode p.k u) = u) ∧
      ∀ g ∈ p.gates, holds (decode p.k ∘ values xs) g := by
  obtain ⟨sep,large⟩ := Candidates.bounds unique cert
  exact accepted wf (Residual.frequent ready exactDefs sep large passes many)

#print axioms sub_iff
#print axioms emit_iff
#print axioms lower_iff
#print axioms fits
#print axioms compile_iff
#print axioms expand_iff
#print axioms recover
#print axioms ring_iff
#print axioms expand_valid
#print axioms accepted
#print axioms complete
#print axioms frequent
end No.SignedPlan

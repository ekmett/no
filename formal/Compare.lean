import Record
import CompareBasis

/- Lower comparisons over bounded naturals to ring equations. The
   additional wires are committed before the characteristic is drawn.
   z and z+1 hold zero and one. The first scratch wire is b. -/
namespace No.Compare
open No.Record

def arity : Gate → Nat
  | .le .. => 1
  | .lt .. => 2
  | .ne .. => 5
  | _ => 0

def emit (z b : Nat) : Gate → List Gate
  | .le x y => [.add x b y]
  | .lt x y => [.add x b y, .add (z+1) (b+1) b]
  | .ne x y =>
    [.add x b (b+2), .add y (b+1) (b+2), .mul b (b+1) z,
     .add b (b+1) (b+3), .add (z+1) (b+4) (b+3)]
  | g => [g]

def aux (w : Values) : Gate → List Nat
  | .le x y => [w y - w x]
  | .lt x y => [w y - w x, w y - w x - 1]
  | .ne x y =>
    let s := w y - w x
    let t := w x - w y
    [s,t,max (w x) (w y),s+t,s+t-1]
  | _ => []

def Stores (v : Values) : Nat → List Nat → Prop
  | _, [] => True
  | i, x::xs => v i = x ∧ Stores v (i+1) xs

theorem stores_append (v b xs ys) :
    Stores v b (xs ++ ys) ↔ Stores v b xs ∧ Stores v (b + xs.length) ys := by
  induction xs generalizing b with
  | nil => simp [Stores]
  | cons x xs ih =>
    simp [Stores,ih,and_assoc,Nat.add_assoc,Nat.add_comm 1]

theorem aux_length (w g) : (aux w g).length = arity g := by cases g <;> rfl

theorem same_aux {w v : Values} (g : Gate) (eq : ∀ i ∈ g.reads, v i = w i) :
    aux v g = aux w g := by
  cases g <;> simp_all [aux,Gate.reads]

-- A nonzero difference is represented by its two directed slacks.
-- Their product is zero and their sum is a successor. The common
-- upper endpoint is therefore exactly the larger input.
theorem ne_iff (x y s t hi d r : Nat) :
    (x+s=hi ∧ y+t=hi ∧ s*t=0 ∧ s+t=d ∧ 1+r=d) ↔
    x ≠ y ∧ s=y-x ∧ t=x-y ∧ hi=max x y ∧ d=(y-x)+(x-y) ∧ r=(y-x)+(x-y)-1 := by
  rw [Nat.mul_eq_zero]
  omega

theorem emit_iff {v : Values} {z} (hz : v z = 0) (ho : v (z+1) = 1)
    (b : Nat) (g : Gate) :
    Accept (emit z b g) v ↔ g.holds v ∧ Stores v b (aux v g) := by
  cases g <;> simp [Accept,emit,aux,Gate.holds,Stores,hz,ho] <;>
    first | exact ne_iff .. | omega

theorem fits {w : Values} {limit : Nat} (g : Gate)
    (h : ∀ i ∈ g.reads, w i < limit) : ∀ x ∈ aux w g, x < limit := by
  cases g <;> simp [Gate.reads,aux] at * <;> omega

theorem fresh {z b : Nat} (space : z+2 ≤ b) (g : Gate)
    (h : ∀ i ∈ g.reads, i < z) :
    ∀ op ∈ emit z b g, ∀ i ∈ op.reads, i < b + arity g := by
  cases g <;> simp [Gate.reads,emit,arity] at * <;> omega

def Ring : Gate → Prop
  | .add .. | .mul .. | .eq .. => True
  | _ => False

theorem only_ring (z b : Nat) (g : Gate) : ∀ op ∈ emit z b g, Ring op := by
  cases g <;> simp [emit,Ring]

private def countAux : List Gate → Nat
  | [] => 0
  | g::gs => arity g + countAux gs

private def blocks (z b : Nat) : List Gate → List Gate
  | [] => []
  | g::gs => emit z b g ++ blocks z (b + arity g) gs

private def scratch (w : Values) (gs : List Gate) := gs.flatMap (aux w)

private theorem scratch_length (w gs) : (scratch w gs).length = countAux gs := by
  induction gs <;> simp_all [scratch,countAux,aux_length]

private theorem blocks_ring (z b gs) : ∀ op ∈ blocks z b gs, Ring op := by
  induction gs generalizing b with
  | nil => simp [blocks]
  | cons g gs ih =>
    rw [blocks,List.forall_mem_append]
    exact ⟨only_ring z b g,ih _⟩

private theorem blocks_iff {v w : Values} {z} (hz : v z = 0) (ho : v (z+1) = 1)
    (b : Nat) (gs : List Gate) (agree : ∀ g ∈ gs, ∀ i ∈ g.reads, v i = w i) :
    Accept (blocks z b gs) v ↔ Accept gs w ∧ Stores v b (scratch w gs) := by
  induction gs generalizing b with
  | nil => simp [blocks,scratch,Accept,Stores]
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp agree
    rw [blocks,independent,emit_iff hz ho,ih _ tail,congr_gate g head,same_aux g head]
    simp only [scratch,List.flatMap_cons,stores_append,aux_length,Accept,List.forall_mem_cons]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩, fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

private theorem blocks_bounded {z b : Nat} (space : z+2 ≤ b) {gs}
    (h : ∀ g ∈ gs, ∀ i ∈ g.reads, i < z) :
    ∀ op ∈ blocks z b gs, ∀ i ∈ op.reads, i < b + countAux gs := by
  induction gs generalizing b with
  | nil => simp [blocks]
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    rw [blocks,List.forall_mem_append,countAux,← Nat.add_assoc]
    refine ⟨?_,ih (by omega) tail⟩
    intro op ho i hi
    exact Nat.lt_of_lt_of_le (fresh space g head op ho i hi) (Nat.le_add_right _ _)

-- Both the compiler and the witness writer use the public first-use
-- order. The source slots remain a prefix, including all signed codes.
def extra (gs : List Gate) := countAux (basis gs)
def lower (z b : Nat) (gs : List Gate) := blocks z b (basis gs)
def witness (w : Values) (gs : List Gate) := scratch w (basis gs)

theorem witness_length (w gs) : (witness w gs).length = extra gs :=
  scratch_length _ _

theorem ring (z b gs) : ∀ op ∈ lower z b gs, Ring op := blocks_ring _ _ _

theorem lower_iff {v w : Values} {z} (hz : v z = 0) (ho : v (z+1) = 1)
    (b : Nat) (gs : List Gate) (agree : ∀ g ∈ gs, ∀ i ∈ g.reads, v i = w i) :
    Accept (lower z b gs) v ↔ Accept gs w ∧ Stores v b (witness w gs) := by
  rw [lower,blocks_iff hz ho _ _ (basis_reads (P:=fun i => v i = w i) agree),basis_iff]
  rfl

theorem bounded {z b : Nat} (space : z+2 ≤ b) {gs}
    (h : ∀ g ∈ gs, ∀ i ∈ g.reads, i < z) :
    ∀ op ∈ lower z b gs, ∀ i ∈ op.reads, i < b + extra gs :=
  blocks_bounded space (basis_reads h)

-- Test the reduced basis. In particular, opposite weak comparisons
-- can become equality and leave no auxiliary slots at all.
def constants (n : Nat) : List Nat := if n = 0 then [] else [0,1]

def compile (p : Plan) : Plan :=
  let z := p.slots.length
  let gs := basis p.gates
  let n := countAux gs
  ⟨p.width,p.slots ++ ((constants n).map some ++ List.replicate n none),
    blocks z (z+2) gs⟩

private theorem plain {gs} (empty : countAux gs = 0) (z b : Nat) :
    blocks z b gs = gs := by
  induction gs generalizing b with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨zero,tail⟩ := Nat.add_eq_zero_iff.mp empty
    rw [blocks,ih tail]
    cases g <;> simp [arity,emit] at zero ⊢

theorem no_aux {p : Plan} (empty : extra p.gates = 0) :
    compile p = ⟨p.width,p.slots,basis p.gates⟩ := by
  unfold extra at empty
  simp [compile,plain empty,empty,constants]

theorem compiled_scope {p : Plan} (ok : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) :
    ∀ g ∈ (compile p).gates, ∀ i ∈ g.reads, i < (compile p).slots.length := by
  by_cases empty : extra p.gates = 0
  · rw [no_aux empty]
    exact basis_reads ok
  have room := bounded (b:=p.slots.length+2) (Nat.le_refl _) ok
  unfold extra at empty room
  intro g hg i hi
  have bound := room g hg i hi
  simp [compile,constants,empty]
  omega

def extended (p : Plan) (xs scratch : List Nat) :=
  xs ++ (constants (extra p.gates) ++ scratch)

theorem append_binding {ws ins xs} (binding : Binds ws ins xs) (fixed scratch : List Nat) :
    Binds (ws ++ (fixed.map some ++ List.replicate scratch.length none))
      (ins ++ scratch) (xs ++ (fixed ++ scratch)) := by
  induction binding with
  | nil =>
    simp only [List.nil_append]
    induction fixed with
    | nil =>
      simp only [List.map_nil,List.nil_append]
      induction scratch with
      | nil => exact .nil
      | cons _ _ ih => exact .variableSlot ih
    | cons _ _ ih => exact .constant ih
  | constant _ ih => exact .constant ih
  | variableSlot _ ih => exact .variableSlot ih

theorem old_value {p : Plan} {xs scratch} {i : Nat} (h : i < xs.length) :
    values (extended p xs scratch) i = values xs i := by
  simp only [values,extended,List.getElem?_toArray,List.getElem?_append_left h]

theorem stores_values (v : Values) (i : Nat) (xs : List Nat) :
    Stores v i xs ↔ ∀ j, (h : j < xs.length) → v (i+j) = xs[j] := by
  induction xs generalizing i with
  | nil => simp [Stores]
  | cons x xs ih =>
    rw [Stores,ih]
    constructor
    · rintro ⟨head,tail⟩ j h
      cases j with
      | zero => exact head
      | succ j =>
        simpa [Nat.add_assoc,Nat.add_comm 1] using tail j (by simpa using h)
    · intro all
      refine ⟨all 0 (by simp),?_⟩
      intro j hj
      simpa [Nat.add_assoc,Nat.add_comm 1] using all (j+1) (by simpa using hj)

theorem actual (p : Plan) (xs scratch : List Nat) :
    Stores (values (extended p xs scratch)) xs.length (constants (extra p.gates) ++ scratch) := by
  rw [stores_values]
  intro j h
  simp only [values,extended,List.getElem?_toArray,
    List.getElem?_append_right (Nat.le_add_right xs.length j),Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem h]; rfl

theorem unique {v i xs ys} (a : Stores v i xs) (b : Stores v i ys)
    (len : xs.length = ys.length) : xs = ys :=
  List.ext_getElem len (fun j hj hk =>
    ((stores_values v i xs).mp a j hj).symm.trans ((stores_values v i ys).mp b j hk))

theorem count {ws ins xs} (h : Binds ws ins xs) : ins.length = ws.count none := by
  induction h <;> simp_all

theorem compiled_binding {p : Plan} {ins xs scratch}
    (binding : Binds p.slots ins xs) (len : scratch.length = extra p.gates) :
    Binds (compile p).slots (ins ++ scratch) (extended p xs scratch) := by
  have hit := append_binding binding (constants (extra p.gates)) scratch
  rw [len] at hit
  exact hit

theorem compiled_equations {p : Plan} {ins xs scratch} (ready : prepare p ins = some xs) :
    Accept (compile p).gates (values (extended p xs scratch)) ↔
      Accept p.gates (values xs) ∧ Stores (values (extended p xs scratch))
        (xs.length+(constants (extra p.gates)).length) (witness (values xs) p.gates) := by
  obtain ⟨binding,_,scope⟩ := prepare_iff.mp ready
  have agree : ∀ g ∈ p.gates, ∀ i ∈ g.reads, values (extended p xs scratch) i = values xs i :=
    fun g hg i hi => old_value (scope g hg i hi)
  by_cases empty : extra p.gates = 0
  · have noWords := List.length_eq_zero_iff.mp ((witness_length (values xs) p.gates).trans empty)
    rw [no_aux empty,noWords]
    simp only [basis_iff,Stores,and_true]
    constructor
    · exact fun ok g hg => (congr_gate g (agree g hg)).mp (ok g hg)
    · exact fun ok g hg => (congr_gate g (agree g hg)).mpr (ok g hg)
  have h := actual p xs scratch
  simp only [constants,if_neg empty,List.cons_append,List.nil_append,Stores] at h
  simp only [constants,if_neg empty,List.length_cons,List.length_nil]
  rw [binding.width] at *
  exact lower_iff h.1 h.2.1 _ _ agree

theorem range {p : Plan} {ins xs} (ready : prepare p ins = some xs) (positive : 0 < p.width) :
    InRange (compile p) (extended p xs (witness (values xs) p.gates)) := by
  obtain ⟨binding,fit,scope⟩ := prepare_iff.mp ready
  have one : 1 < 2^p.width := Nat.one_lt_two_pow (by omega)
  constructor
  · simp only [extended,List.forall_mem_append]
    refine ⟨fit,?_,?_⟩
    · change ∀ x ∈ constants _, x < 2^p.width
      unfold constants
      split <;> simp <;> omega
    intro x hx
    obtain ⟨g,hg,used⟩ := List.mem_flatMap.mp hx
    exact fits g (basis_reads (range_ok (p:=p) (xs:=xs) ⟨fit,scope⟩) g hg) x used
  · rw [(compiled_binding binding (witness_length ..)).width]
    apply compiled_scope
    rwa [← binding.width]

-- No freedom remains in the scratch suffix. In particular, flipping
-- the direction of a disequality is not a second encoding.
theorem compile_iff {p : Plan} {ins xs} (ready : prepare p ins = some xs)
    (positive : 0 < p.width) (scratch : List Nat) :
    check (compile p) (ins ++ scratch) = true ↔
      check p ins = true ∧ scratch = witness (values xs) p.gates := by
  obtain ⟨binding,ranges⟩ := prepare_iff.mp ready
  constructor
  · intro ok
    obtain ⟨ys,assigned,_,good⟩ := check_iff.mp ok
    have len := count assigned
    have skip (n : Nat) : ((constants n).map some).count none = 0 := by
      unfold constants
      split <;> simp
    simp [compile,List.count_append,count binding,skip] at len
    have same := assigned.unique (compiled_binding binding len)
    subst ys
    obtain ⟨exactGates,actualAux⟩ := (compiled_equations ready).mp good
    have emitted := (stores_append ..).mp (actual p xs scratch)
    exact ⟨check_iff.mpr ⟨xs,binding,ranges,exactGates⟩,
      unique emitted.2 actualAux (len.trans (witness_length _ _).symm)⟩
  · rintro ⟨ok,rfl⟩
    obtain ⟨ys,assigned,_,good⟩ := check_iff.mp ok
    have eq := binding.unique assigned
    subst ys
    refine check_iff.mpr ⟨_,compiled_binding binding (witness_length _ _),
      range ready positive,(compiled_equations ready).mpr ⟨good,?_⟩⟩
    exact ((stores_append ..).mp (actual p xs (witness (values xs) p.gates))).2

def expand (p : Plan) (inputs : List Nat) : Option (List Nat) := do
  let xs ← prepare p inputs
  let full := inputs ++ witness (values xs) p.gates
  if 0 < p.width ∧ check (compile p) full = true then some full else none

theorem expand_iff {p inputs full} :
    expand p inputs = some full ↔
    ∃ xs, prepare p inputs = some xs ∧ 0 < p.width ∧ check p inputs = true ∧
      full = inputs ++ witness (values xs) p.gates := by
  cases h : prepare p inputs with
  | none => simp [expand,h]
  | some xs =>
    by_cases pos : 0 < p.width
    · simp [expand,h,pos,compile_iff h pos]; intro _; exact eq_comm
    · simp [expand,h,pos]

-- The public slot prefix determines both the number of inputs and
-- the number of cells belonging to the original plan.
theorem take_binding {slots more : Slots} {data cells}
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

theorem prepared_prefix {p : Plan} {full ys}
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length)
    (ready : prepare (compile p) full = some ys) :
    prepare p (full.take (p.slots.count none)) = some (ys.take p.slots.length) := by
  obtain ⟨assigned,fit,_⟩ := prepare_iff.mp ready
  have b := take_binding (slots := p.slots) assigned
  exact prepare_iff.mpr
    ⟨b,fun _ h => fit _ (List.mem_of_mem_take h),by rw [b.width]; exact scope⟩

theorem recover_expansion {p : Plan} {full}
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) (positive : 0 < p.width)
    (checked : check (compile p) full = true) :
    expand p (full.take (p.slots.count none)) = some full := by
  obtain ⟨ys,assigned,fit,_⟩ := check_iff.mp checked
  have ready := prepared_prefix scope (prepare_iff.mpr ⟨assigned,fit⟩)
  have ok := (compile_iff ready positive (full.drop (p.slots.count none))).mp
    (by rwa [List.take_append_drop])
  exact expand_iff.mpr ⟨_,ready,positive,ok.1,by rw [← ok.2,List.take_append_drop]⟩

#print axioms no_aux
#print axioms compiled_scope
#print axioms take_binding
#print axioms prepared_prefix
#print axioms recover_expansion
#print axioms ne_iff
#print axioms emit_iff
#print axioms lower_iff
#print axioms ring
#print axioms fits
#print axioms compile_iff
#print axioms expand_iff
end No.Compare

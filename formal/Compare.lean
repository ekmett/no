import Record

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

def extra : List Gate → Nat
  | [] => 0
  | g::gs => arity g + extra gs

def lower (z b : Nat) : List Gate → List Gate
  | [] => []
  | g::gs => emit z b g ++ lower z (b + arity g) gs

def witness (w : Values) (gs : List Gate) := gs.flatMap (aux w)

theorem witness_length (w gs) : (witness w gs).length = extra gs := by
  induction gs <;> simp_all [witness,extra,aux_length]

theorem ring (z b gs) : ∀ op ∈ lower z b gs, Ring op := by
  induction gs generalizing b with
  | nil => simp [lower]
  | cons g gs ih =>
    rw [lower,List.forall_mem_append]
    exact ⟨only_ring z b g,ih _⟩

theorem lower_iff {v w : Values} {z} (hz : v z = 0) (ho : v (z+1) = 1)
    (b : Nat) (gs : List Gate) (agree : ∀ g ∈ gs, ∀ i ∈ g.reads, v i = w i) :
    Accept (lower z b gs) v ↔ Accept gs w ∧ Stores v b (witness w gs) := by
  induction gs generalizing b with
  | nil => simp [lower,witness,Accept,Stores]
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp agree
    rw [lower,independent,emit_iff hz ho,ih _ tail,congr_gate g head,same_aux g head]
    simp only [witness,List.flatMap_cons,stores_append,aux_length,Accept,List.forall_mem_cons]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩, fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

theorem bounded {z b : Nat} (space : z+2 ≤ b) {gs}
    (h : ∀ g ∈ gs, ∀ i ∈ g.reads, i < z) :
    ∀ op ∈ lower z b gs, ∀ i ∈ op.reads, i < b + extra gs := by
  induction gs generalizing b with
  | nil => simp [lower]
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    rw [lower,List.forall_mem_append,extra,← Nat.add_assoc]
    refine ⟨?_,ih (by omega) tail⟩
    intro op ho i hi
    exact Nat.lt_of_lt_of_le (fresh space g head op ho i hi) (Nat.le_add_right _ _)

def compile (p : Plan) : Plan :=
  let z := p.slots.length
  ⟨p.width,p.slots ++ (some 0 :: some 1 :: List.replicate (extra p.gates) none),
    lower z (z+2) p.gates⟩

def extended (xs scratch : List Nat) := xs ++ (0::1::scratch)

theorem append_binding {ws ins xs} (binding : Binds ws ins xs) (scratch : List Nat) :
    Binds (ws ++ (some 0::some 1::List.replicate scratch.length none))
      (ins ++ scratch) (extended xs scratch) := by
  induction binding with
  | nil =>
    apply Binds.constant
    apply Binds.constant
    change Binds (List.replicate scratch.length none) scratch scratch
    induction scratch with
    | nil => exact .nil
    | cons _ _ ih => exact .variableSlot ih
  | constant _ ih => exact .constant ih
  | variableSlot _ ih => exact .variableSlot ih

theorem old_value {xs scratch} {i : Nat} (h : i < xs.length) :
    values (extended xs scratch) i = values xs i := by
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

theorem actual (xs scratch : List Nat) :
    Stores (values (extended xs scratch)) xs.length (0::1::scratch) := by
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
    Binds (compile p).slots (ins ++ scratch) (extended xs scratch) := by
  unfold compile
  simp only [← len]
  exact append_binding binding scratch

theorem compiled_equations {p : Plan} {ins xs scratch} (ready : prepare p ins = some xs) :
    Accept (compile p).gates (values (extended xs scratch)) ↔
      Accept p.gates (values xs) ∧
      Stores (values (extended xs scratch)) (xs.length+2) (witness (values xs) p.gates) := by
  obtain ⟨binding,_,scope⟩ := prepare_iff.mp ready
  have h := actual xs scratch
  simp only [Stores] at h
  unfold compile
  rw [← binding.width]
  exact lower_iff h.1 h.2.1 _ _ (fun g hg i hi => old_value (scope g hg i hi))

theorem range {p : Plan} {ins xs} (ready : prepare p ins = some xs) (positive : 0 < p.width) :
    InRange (compile p) (extended xs (witness (values xs) p.gates)) := by
  obtain ⟨binding,fit,scope⟩ := prepare_iff.mp ready
  have one : 1 < 2^p.width := Nat.one_lt_two_pow (by omega)
  constructor
  · simp only [extended,compile,List.forall_mem_append,List.forall_mem_cons]
    refine ⟨fit,by omega,one,?_⟩
    intro x hx
    obtain ⟨g,hg,used⟩ := List.mem_flatMap.mp hx
    exact fits g (range_ok (p:=p) (xs:=xs) ⟨fit,scope⟩ g hg) x used
  · simp only [compile,extended,List.length_append,List.length_cons,witness_length]
    rw [← binding.width]
    have eq : xs.length + (extra p.gates + 1 + 1) = xs.length + 2 + extra p.gates := by omega
    rw [eq]
    exact bounded (Nat.le_refl _) scope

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
    simp [compile,List.count_append,count binding] at len
    have same := assigned.unique (compiled_binding binding len)
    subst ys
    obtain ⟨exactGates,actualAux⟩ := (compiled_equations ready).mp good
    have emitted := actual xs scratch
    simp only [Stores] at emitted
    exact ⟨check_iff.mpr ⟨xs,binding,ranges,exactGates⟩,
      unique emitted.2.2 actualAux (len.trans (witness_length _ _).symm)⟩
  · rintro ⟨ok,rfl⟩
    obtain ⟨ys,assigned,_,good⟩ := check_iff.mp ok
    have eq := binding.unique assigned
    subst ys
    refine check_iff.mpr ⟨_,compiled_binding binding (witness_length _ _),
      range ready positive,(compiled_equations ready).mpr ⟨good,?_⟩⟩
    have emitted := actual xs (witness (values xs) p.gates)
    simp only [Stores] at emitted
    exact emitted.2.2

#print axioms ne_iff
#print axioms emit_iff
#print axioms lower_iff
#print axioms ring
#print axioms fits
#print axioms compile_iff
end No.Compare

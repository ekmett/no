import BoundaryText
import Permutation
import ReadMask
import Scalar

/- Every supplied linear position must be used exactly once. A read
   chooses a power of two by factoring the public 2^255. One sum per
   label checks all its reads against a single sparse public mask. -/
namespace No.PermutationTape
open Record Permutation

structure Block where
  slots : Slots
  gates : List Gate
  order : Values → List Nat
  inputs : List Nat → Option (List Nat)

private structure Group where
  supply : List Nat
  demand : List Nat

private abbrev Group.valid (g : Group) :=
  0 < g.demand.length ∧ g.demand.length = g.supply.length

private def Group.slots (g : Group) : Slots :=
  some (mask g.supply) :: List.replicate (g.demand.length - 2) none

-- The final addition targets the public mask directly. Only intermediate
-- partial sums have fresh outputs, so compact replay reconstructs them.
private def chain (target : Nat) : Nat → Nat → List Nat → List Gate
  | _, prev, [] => [.eq prev target]
  | _, prev, [x] => [.add prev x target]
  | i, prev, x::y::xs => .add prev x i :: chain target (i+1) i (y::xs)

private def partials : Nat → List Nat → List Nat
  | _, [] | _, [_] => []
  | z, x::y::xs => (z+x) :: partials (z+x) (y::xs)

private def address (i j : Nat) := i+1+2*j

private def totals (i : Nat) : Nat → List Group → List Gate
  | _, [] => []
  | j, g::gs =>
    let rows := match g.demand.map (address i) with
      | [] => []
      | x::xs => chain j (j+1) x xs
    rows ++ totals i (j+g.slots.length) gs

private def prefixSlots (n : Nat) : Slots :=
  if n = 0 then [] else some (2^255) :: List.replicate (2*n) none

private def factors (i n : Nat) : List Gate :=
  (List.range n).map fun j => .mul (address i j) (address i j + 1) i

private def decode (n i : Nat) (v : Values) :=
  (List.range n).map fun j => (v (address i j)).log2

private def sums (order : List Nat) (g : Group) :=
  match g.demand.map (fun j => 2^(order[j]?.getD 0)) with
  | [] => []
  | z::zs => partials z zs

private def encode (n : Nat) (gs : List Group) (order : List Nat) : Option (List Nat) := do
  guard (order.length = n ∧ ∀ j ∈ order, j < n)
  let pairs := order.flatMap fun j => [2^j, 2^(255-j)]
  return pairs ++ gs.flatMap (sums order)

private def emit (n i : Nat) (gs : List Group) : Block :=
  ⟨prefixSlots n ++ gs.flatMap Group.slots,
    factors i n ++ totals i (i + (prefixSlots n).length) gs,
    decode n i, encode n gs⟩

variable {α : Type} [DecidableEq α] {supply demand : List α} {i : Nat} {b : Block}

private def group (supply demand : List α) (a : α) : Group :=
  ⟨positions supply a, positions demand a⟩

private def groups (supply demand : List α) :=
  (supply ++ demand).eraseDups.map (group supply demand)

private def valid (gs : List Group) :=
  gs.all fun g => decide g.valid

def build (supply demand : List α) (i : Nat) : Option Block := do
  guard (supply.length = demand.length ∧ demand.length ≤ 256)
  let gs := groups supply demand
  guard (valid gs)
  let b := emit demand.length i gs
  guard (i + b.slots.length ≤ 4096)
  return b

private theorem built (emitted : build supply demand i = some b) :
    supply.length = demand.length ∧ demand.length ≤ 256 ∧
      (∀ g ∈ groups supply demand, g.valid) ∧
      i + b.slots.length ≤ 4096 ∧ b = emit demand.length i (groups supply demand) := by
  simp [build,valid,guard,Option.bind_eq_some_iff,List.all_eq_true] at emitted
  obtain ⟨⟨len,cap⟩,same,limit,rfl⟩ := emitted
  exact ⟨len,cap,fun g h => same _ h,limit,rfl⟩

private theorem chain_sum {v : Values} {target i prev xs}
    (ok : Accept (chain target i prev xs) v) :
    v prev + (xs.map v).sum = v target := by
  induction xs generalizing i prev with
  | nil => simpa [chain,Accept,Gate.holds] using ok
  | cons x xs ih =>
    cases xs with
    | nil => simpa [chain,Accept,Gate.holds] using ok
    | cons y ys =>
      have next : v prev + v x = v i := ok (.add prev x i) (by rw [chain]; exact List.mem_cons_self)
      have tail := ih (i:=i+1) (prev:=i)
        (fun row h => ok _ (by rw [chain]; exact List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons] at tail ⊢
      rwa [← Nat.add_assoc,next]

theorem split_fixed {v : Values} {j : Nat} {xs ys : Slots}
    (h : ∀ l k, (xs ++ ys)[l]? = some (some k) → v (j+l) = k) :
    (∀ l k, xs[l]? = some (some k) → v (j+l) = k) ∧
    (∀ l k, ys[l]? = some (some k) → v (j+xs.length+l) = k) := by
  constructor
  · intro l k hit
    exact h l k (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose])
  · intro l k hit
    rw [Nat.add_assoc]
    exact h _ k (by rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left])

private theorem class_sum {v : Values} {j i gs}
    (valid : ∀ g ∈ gs, Group.valid g)
    (fixed : ∀ l k, (gs.flatMap Group.slots)[l]? = some (some k) → v (j+l) = k)
    (pass : Accept (totals i j gs) v) :
    ∀ g ∈ gs, (g.demand.map (v ∘ address i)).sum = mask g.supply := by
  induction gs generalizing j with
  | nil => simp
  | cons g gs ih =>
    have pos := (valid g (by simp)).1
    obtain ⟨first,after⟩ := split_fixed (xs:=g.slots) (ys:=gs.flatMap Group.slots) fixed
    have pinned : v j = mask g.supply := first 0 _ rfl
    rw [totals,independent] at pass
    rw [List.forall_mem_cons]
    refine ⟨?_,ih (fun x h => valid x (by simp [h])) after pass.2⟩
    rw [← pinned,← List.map_map]
    cases e : g.demand.map (address i) with
    | nil => simp [(List.map_eq_nil_iff.mp e)] at pos
    | cons x xs =>
      have ok := pass.1
      rw [e] at ok
      exact chain_sum ok

private theorem factor {v : Values} {n i j} (within : j < n)
    (fixed : ∀ l k, (prefixSlots n)[l]? = some (some k) → v (i+l) = k)
    (pass : Accept (factors i n) v) :
    let r := (decode n i v)[j]?.getD 0
    r ≤ 255 ∧ v (address i j) = 2^r ∧ v (address i j+1) = 2^(255-r) := by
  have cap : v i = 2^255 := fixed 0 _ (by simp [prefixSlots,Nat.ne_of_gt (Nat.zero_lt_of_lt within)])
  have product : v (address i j) * v (address i j+1) = 2^255 := by
    rw [← cap]
    exact pass _ (List.mem_map.mpr ⟨j,List.mem_range.mpr within,rfl⟩)
  obtain ⟨r,le,h⟩ := ReadMask.divisor product
  simp only [decode,List.getElem?_map,List.getElem?_range within,Option.map_some,Option.getD_some,
    h,Nat.log2_two_pow]
  refine ⟨le,trivial,?_⟩
  apply Nat.mul_left_cancel (Nat.two_pow_pos r)
  rw [← h,product,h,Nat.mul_comm,Nat.pow_sub_mul_pow _ le]

theorem sound {v : Values} (emitted : build supply demand i = some b)
    (fixed : ∀ j k, b.slots[j]? = some (some k) → v (i+j) = k)
    (ok : Accept b.gates v) : Assigned supply demand (b.order v) := by
  obtain ⟨_,_,same,_,rfl⟩ := built emitted
  simp only [emit,independent] at fixed ok ⊢
  obtain ⟨cap,pins⟩ := split_fixed fixed
  obtain ⟨products,adds⟩ := ok
  apply assigned (by simp [decode])
  intro a ha
  have member : group supply demand a ∈ groups supply demand :=
    List.mem_map_of_mem (mem_eraseDups.mpr ha)
  apply (permutation (positions_nodup supply a)).mp
  refine ⟨?_,by rw [List.length_map]; exact (same _ member).2⟩
  have total := class_sum same pins adds _ member
  rw [powerSum,List.map_map]
  refine Eq.trans (congrArg List.sum (List.map_congr_left ?_)) total
  intro j hj
  exact (factor (positions_subset hj) cap products).2.1.symm

private theorem chain_length (t i prev xs) :
    (chain t i prev xs).length = max 1 xs.length := by
  induction xs generalizing i prev with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => rw [chain,List.length_cons,ih]; simp

private theorem group_cost (i j : Nat) (gs : List Group) (ok : ∀ g ∈ gs, g.valid) :
    let n := (gs.map (fun g => g.demand.length)).sum
    (gs.flatMap Group.slots).length ≤ n ∧ (totals i j gs).length ≤ n := by
  induction gs generalizing j with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons g gs ih =>
    have pos := (ok g (by simp)).1
    obtain ⟨words,rows⟩ := ih (j+g.slots.length) (fun z hz => ok z (by simp [hz]))
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,totals]
    constructor
    · simp only [Group.slots,List.length_cons,List.length_replicate]
      omega
    · cases e : g.demand.map (address i) with
      | nil => simp; omega
      | cons x xs =>
        have len := congrArg List.length e
        simp only [List.length_map,List.length_cons] at len
        simp only [chain_length]
        omega

theorem cost (emitted : build supply demand i = some b) :
    b.slots.length ≤ 1 + 3*demand.length ∧ b.gates.length ≤ 2*demand.length := by
  obtain ⟨_,_,ok,_,rfl⟩ := built emitted
  obtain ⟨words,rows⟩ := group_cost i (i + (prefixSlots demand.length).length) _ ok
  have sum : ((groups supply demand).map (fun g => g.demand.length)).sum = demand.length := by
    simp only [groups,List.map_map,Function.comp_def,group]
    exact total_positions supply demand
  rw [sum] at words rows
  have cap : (prefixSlots demand.length).length ≤ 1 + 2*demand.length := by
    unfold prefixSlots
    split <;> simp <;> omega
  simp only [emit,List.length_append,factors,List.length_map,List.length_range]
  omega

private theorem mask_width {xs : List α} (short : xs.length ≤ 256) (a : α) :
    mask (positions xs a) < 2^256 := by
  apply Nat.lt_pow_two_of_testBit
  intro j large
  cases hit : (mask (positions xs a)).testBit j with
  | false => rfl
  | true => have := positions_subset ((lookup _ _).mp hit); omega

theorem limits (emitted : build supply demand i = some b) :
    i+b.slots.length ≤ 4096 ∧ b.gates.length ≤ 16384 ∧
      ∀ x, some x ∈ b.slots → x < 2^256 := by
  have gates := (cost emitted).2
  obtain ⟨len,short,_,limit,rfl⟩ := built emitted
  refine ⟨limit,by omega,?_⟩
  intro x hit
  simp only [emit,List.mem_append,List.mem_flatMap] at hit
  rcases hit with pre | ⟨g,mg,here⟩
  · unfold prefixSlots at pre
    split at pre
    · contradiction
    · simp at pre
      subst x
      decide
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp mg
    simp [Group.slots,group] at here
    subst x
    exact mask_width (len.symm ▸ short) a

-- The private words of any block in declaration order. A valid
-- opening pins both factors and every intermediate sum, not only
-- the selected exponents.
def payload (v : Values) : Nat → Slots → List Nat
  | _, [] => []
  | i, some _::ws => payload v (i+1) ws
  | i, none::ws => v i :: payload v (i+1) ws

private theorem payload_append (v i xs ys) :
    payload v i (xs ++ ys) = payload v i xs ++ payload v (i+xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [payload]
  | cons x xs ih =>
    cases x <;> simp [payload,ih,Nat.add_assoc,Nat.add_comm 1]

private theorem pair_values {v : Values} {i : Nat} (order : List Nat)
    (pairs : ∀ j, j < order.length →
      let r := order[j]?.getD 0
      v (address i j) = 2^r ∧ v (address i j + 1) = 2^(255-r)) :
    payload v (i+1) (List.replicate (2*order.length) none) =
      order.flatMap (fun j => [2^j,2^(255-j)]) := by
  induction order generalizing i with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨z,w⟩ := pairs 0 (by simp)
    have more := ih (i:=i+2) (by
      intro j hj
      simpa [address,Nat.mul_add,show i+1+(2*j+2) = i+2+1+2*j by omega]
        using pairs (j+1) (by simpa using hj))
    change v (i+1) = 2^r at z
    change v (i+1+1) = 2^(255-r) at w
    simp only [List.length_cons,Nat.mul_succ,List.replicate_succ,payload,z,w,more]
    rfl

private theorem sum_values {v : Values} {target i prev xs}
    (ok : Accept (chain target i prev xs) v) :
    payload v i (List.replicate (xs.length-1) none) =
      partials (v prev) (xs.map v) := by
  induction xs generalizing i prev with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have next : v prev + v x = v i :=
        ok (.add prev x i) (by rw [chain]; exact List.mem_cons_self)
      have tail := ih (i:=i+1) (prev:=i)
        (fun row h => ok _ (by rw [chain]; exact List.mem_cons_of_mem _ h))
      change v i :: payload v (i+1) (List.replicate ((y::ys).length-1) none) = _
      rw [tail]; simp only [List.map_cons,partials,next]

private theorem totals_values {v : Values} {i j : Nat} {gs : List Group} {order : List Nat}
    (weights : ∀ g ∈ gs, ∀ x ∈ g.demand, v (address i x) = 2^(order[x]?.getD 0))
    (ok : Accept (totals i j gs) v) :
    payload v j (gs.flatMap Group.slots) = gs.flatMap (sums order) := by
  induction gs generalizing j with
  | nil => rfl
  | cons g gs ih =>
    rw [totals,independent] at ok
    rw [List.flatMap_cons,List.flatMap_cons,payload_append,
      ih (fun h mem => weights h (by simp [mem])) ok.2]
    apply congrArg (· ++ _)
    have e : (g.demand.map (address i)).map v = g.demand.map (fun x => 2^(order[x]?.getD 0)) :=
      (List.map_map ..).trans (List.map_congr_left (weights g (by simp)))
    have pass := ok.1
    rw [sums,←e,Group.slots,payload]
    cases hit : g.demand.map (address i) with
    | nil =>
      rw [List.map_eq_nil_iff.mp hit]
      rfl
    | cons x xs =>
      have len := congrArg List.length hit
      rw [List.length_map,List.length_cons] at len
      rw [hit] at pass
      rw [len,show xs.length+1-2 = xs.length-1 by omega]
      exact sum_values pass

theorem canonical {v : Values} (emitted : build supply demand i = some b)
    (fixed : ∀ j k, b.slots[j]? = some (some k) → v (i+j) = k)
    (ok : Accept b.gates v) : b.inputs (b.order v) = some (payload v i b.slots) := by
  have perm := (sound emitted fixed ok).2
  obtain ⟨len,_,_,_,rfl⟩ := built emitted
  simp only [emit,independent] at fixed ok perm ⊢
  have cap := (split_fixed fixed).1
  let order := decode demand.length i v
  have count : order.length = demand.length := by simp [order,decode]
  have bounded : ∀ j ∈ order, j < demand.length :=
    fun j hj => len ▸ List.mem_range.mp (perm.subset hj)
  have init : payload v i (prefixSlots demand.length) =
      order.flatMap (fun j => [2^j,2^(255-j)]) := by
    rw [prefixSlots]
    split
    · rename_i zero
      have : order = [] := List.length_eq_zero_iff.mp (count.trans zero)
      rw [this]; rfl
    · rw [payload,← count]
      exact pair_values order (fun j hj => (factor (count ▸ hj) cap ok.1).2)
  have later := totals_values (order:=order) (by
    intro g mem x inGroup
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact (factor (positions_subset inGroup) cap ok.1).2.1) ok.2
  rw [payload_append,init,later]
  change encode _ _ order = _
  simp [encode,guard,count]
  rw [if_pos bounded]
  rfl

private theorem bound_words {ws inputs xs v start} (h : Binds ws inputs xs)
    (read : ∀ j x, xs[j]? = some x → v (start+j) = x) :
    payload v start ws = inputs := by
  induction h generalizing start with
  | nil => rfl
  | constant rest ih =>
    rw [payload]
    exact ih (fun j x hit => by rw [Nat.add_assoc,Nat.add_comm 1]; exact read (j+1) x hit)
  | variableSlot rest ih =>
    rw [payload]
    exact congr (congrArg List.cons (read 0 _ rfl)) (ih (fun j x hit => by rw [Nat.add_assoc,Nat.add_comm 1]; exact read (j+1) x hit))

-- The block may be embedded anywhere in a larger plan. The accepted
-- record contains the canonical assignment at that position, and its
-- unique compact opening is the usual declaration-order boundary.
theorem opening {p : Plan} {pre post full xs}
    (emitted : build supply demand (List.length pre) = some b)
    (layout : p.slots = pre ++ b.slots ++ post)
    (included : ∀ g ∈ b.gates, g ∈ p.gates)
    (ready : prepare p full = some xs) (ok : check p full = true) :
    let v := values xs
    Assigned supply demand (b.order v) ∧
      (∃ words, b.inputs (b.order v) = some words ∧
        full = payload v 0 pre ++ words ++ payload v (pre.length+b.slots.length) post) ∧
      ∀ data, Boundary.reconstruct p data = some full ↔ data = Boundary.pack p xs := by
  have bind := (prepare_iff.mp ready).1
  obtain ⟨ys,other,_,pass⟩ := check_iff.mp ok
  obtain rfl := other.unique bind
  let v := values ys
  have pins : ∀ j k, b.slots[j]? = some (some k) → v (pre.length+j) = k := by
    intro j k hit
    apply Scalar.constant bind
    rw [layout,List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
  have holds : Accept b.gates v := fun g h => pass g (included g h)
  refine ⟨sound emitted pins holds, ⟨_,canonical emitted pins holds,?_⟩,Boundary.unique_payload ready ok⟩
  have all : payload v 0 p.slots = full :=
    bound_words bind (fun j x hit => by simp [v,values,hit])
  rw [layout,payload_append,payload_append,List.length_append,Nat.zero_add,Nat.zero_add] at all
  exact all.symm

-- A block can be concatenated with others without reaching into their
-- slots. In particular, the running sums read only preceding cells.
private def Inside (lo hi : Nat) (rows : List Gate) :=
  ∀ g ∈ rows, ∀ x ∈ g.reads, lo ≤ x ∧ x < hi

private theorem chain_inside {lo hi target i prev xs}
    (sum : lo ≤ target ∧ target < hi)
    (room : lo ≤ i ∧ i + (List.length xs - 1) ≤ hi)
    (first : lo ≤ prev ∧ prev < hi)
    (rest : ∀ x ∈ xs, lo ≤ x ∧ x < hi) :
    Inside lo hi (chain target i prev xs) := by
  induction xs generalizing i prev with
  | nil => simp [Inside,chain,Gate.reads,sum,first]
  | cons x xs ih =>
    obtain ⟨left,later⟩ := List.forall_mem_cons.mp rest
    cases xs with
    | nil => simp [Inside,chain,Gate.reads,left,sum,first]
    | cons y ys =>
      simp only [List.length_cons] at room
      rw [chain,Inside,List.forall_mem_cons]
      refine ⟨?_,ih (i:=i+1) (prev:=i) (by simp only [List.length_cons]; omega) (by omega) later⟩
      simp [Gate.reads,left,first]; omega

private theorem totals_inside {lo hi i j gs}
    (room : lo ≤ j ∧ j + (List.flatMap Group.slots gs).length ≤ hi)
    (reads : ∀ g ∈ gs, ∀ x ∈ g.demand, lo ≤ address i x ∧ address i x < hi) :
    Inside lo hi (totals i j gs) := by
  induction gs generalizing j with
  | nil => simp [Inside,totals]
  | cons g gs ih =>
    simp only [List.flatMap_cons,List.length_append] at room
    obtain ⟨these,more⟩ := List.forall_mem_cons.mp reads
    rw [totals,Inside,List.forall_mem_append]
    refine ⟨?_,ih (j:=j+g.slots.length) (by omega) more⟩
    have within : ∀ x ∈ g.demand.map (address i), lo ≤ x ∧ x < hi := by simpa using these
    cases e : g.demand.map (address i) with
    | nil => simp
    | cons x xs =>
      rw [e,List.forall_mem_cons] at within
      have len := congrArg List.length e
      simp only [List.length_map,List.length_cons] at len
      simp only [Group.slots,List.length_cons,List.length_replicate] at room
      exact chain_inside (by omega) (by omega) within.1 within.2

theorem local_addresses (emitted : build supply demand i = some b) :
    ∀ g ∈ b.gates, ∀ j ∈ g.reads, i ≤ j ∧ j < i+b.slots.length := by
  obtain ⟨_,_,_,_,rfl⟩ := built emitted
  let hi := i + (emit demand.length i (groups supply demand)).slots.length
  have reads (x : Nat) (inside : x < demand.length) : i ≤ address i x ∧ address i x + 1 < hi := by
    simp [address,hi,emit,prefixSlots,Nat.ne_of_gt (Nat.zero_lt_of_lt inside)]
    omega
  simp only [emit,List.forall_mem_append]
  constructor
  · intro g h j hj
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp h
    have bound := reads x (List.mem_range.mp mem)
    change i ≤ j ∧ j < hi
    simp [Gate.reads] at hj
    omega
  · apply totals_inside
    · rw [List.length_append]; omega
    · intro g mem x hit
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      have bound := reads x (positions_subset hit)
      exact ⟨bound.1,Nat.lt_of_succ_lt bound.2⟩

-- Exercise the arithmetic width independently of the source parser's
-- lower nesting limit. The single class fills every bit of the mask.
private def dense (n : Nat) : Option Nat := do
  let labels := List.replicate n true
  let b ← build labels labels 0
  let p : Plan := ⟨256,b.slots,b.gates⟩
  let order := (List.range n).reverse
  let full ← b.inputs order
  let xs ← prepare p full
  guard (check p full && b.order (values xs) == order)
  let data := Boundary.pack p xs
  guard (Boundary.reconstruct p data == some full)
  return data.length

#guard dense 256 == some 512
#guard (dense 257).isNone
#guard (build [true] [true] 4092).isSome
#guard (build [true] [true] 4093).isNone
#guard (build [false,true] [true,true] 0).isNone

#print axioms local_addresses
#print axioms canonical
#print axioms opening
#print axioms sound
#print axioms cost
#print axioms limits
end No.PermutationTape

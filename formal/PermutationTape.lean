import BoundaryText
import Permutation
import ReadMask
import Scalar

/- Every supplied linear position must be used exactly once. A read
   chooses a power of two by factoring the largest rank weight. One
   sum per label checks its reads against a sparse public mask. -/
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
def chain (target : Nat) : Nat → Nat → List Nat → List Gate
  | _, prev, [] => [.eq prev target]
  | _, prev, [x] => [.add prev x target]
  | i, prev, x::y::xs => .add prev x i :: chain target (i+1) i (y::xs)

def partials : Nat → List Nat → List Nat
  | _, [] | _, [_] => []
  | z, x::y::xs => (z+x) :: partials (z+x) (y::xs)

def address (i j : Nat) := i+1+2*j

private def totals (i : Nat) : Nat → List Group → List Gate
  | _, [] => []
  | j, g::gs =>
    let rows := match g.demand.map (address i) with
      | [] => []
      | x::xs => chain j (j+1) x xs
    rows ++ totals i (j+g.slots.length) gs

private def prefixSlots (n : Nat) : Slots :=
  if n = 0 then [] else some (2^(n-1)) :: List.replicate (2*n) none

private def factors (i n : Nat) : List Gate :=
  (List.range n).map fun j => .mul (address i j) (address i j + 1) i

private def decode (n i : Nat) (v : Values) :=
  (List.range n).map fun j => (v (address i j)).log2

private def sums (order : List Nat) (g : Group) :=
  match g.demand.map (fun j => 2^(order[j]?.getD 0)) with
  | [] => []
  | z::zs => partials z zs

-- The exponent belongs to the whole block. Its largest possible
-- rank in a nonempty block of n positions is n-1.
private def pairs (d : Nat) (order : List Nat) :=
  order.flatMap fun j => [2^j,2^(d-j)]

private def encode (n : Nat) (gs : List Group) (order : List Nat) : Option (List Nat) := do
  guard (order.length = n ∧ ∀ j ∈ order, j < n)
  return pairs (n-1) order ++ gs.flatMap (sums order)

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

private theorem position_count (xs : List α) (a : α) : (positions xs a).length = xs.count a := by
  induction xs with
  | nil => simp [positions]
  | cons x xs ih =>
    simp only [positions,List.getElem?_toArray] at ih ⊢
    rw [List.length_cons,List.range_succ_eq_map,List.filter_cons,List.filter_map]
    simp [Function.comp_def,List.count_cons]
    split <;> simp_all

-- Emission already checks every multiplicity, including labels missing
-- from one side. Consequently there is a total routing of the addresses.
theorem build_perm (emitted : build supply demand i = some b) : supply.Perm demand := by
  apply List.perm_iff_count.mpr
  intro a
  by_cases seen : a ∈ supply ++ demand
  · have mem : group supply demand a ∈ groups supply demand :=
      List.mem_map.mpr ⟨_,mem_eraseDups.mpr seen,rfl⟩
    simpa [group,position_count] using ((built emitted).2.2.1 _ mem).2.symm
  · simp at seen
    rw [List.count_eq_zero_of_not_mem seen.1,List.count_eq_zero_of_not_mem seen.2]

#print axioms build_perm

theorem chain_sum {v : Values} {target i prev xs}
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
    r ≤ n-1 ∧ v (address i j) = 2^r ∧ v (address i j+1) = 2^(n-1-r) := by
  have cap : v i = 2^(n-1) := fixed 0 _ (by simp [prefixSlots,Nat.ne_of_gt (Nat.zero_lt_of_lt within)])
  have product : v (address i j) * v (address i j+1) = 2^(n-1) := by
    rw [← cap]
    exact pass _ (List.mem_map.mpr ⟨j,List.mem_range.mpr within,rfl⟩)
  obtain ⟨r,le,h,other⟩ := (ReadMask.factors ..).mp product
  simp only [decode,List.getElem?_map,List.getElem?_range within,Option.map_some,Option.getD_some,
    h,Nat.log2_two_pow]
  exact ⟨le,trivial,other⟩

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

-- The first factor at a demand position is the exact power of the
-- selected supply rank. Other blocks can compare these wires directly.
theorem address_power {v : Values} (emitted : build supply demand i = some b)
    (fixed : ∀ j k, b.slots[j]? = some (some k) → v (i+j) = k)
    (ok : Accept b.gates v) {j : Nat} (inside : j < demand.length) :
    v (address i j) = 2^((b.order v)[j]?.getD 0) := by
  obtain ⟨_,_,_,_,rfl⟩ := built emitted
  simp only [emit,independent] at fixed ok ⊢
  exact (factor inside (split_fixed fixed).1 ok.1).2.1

theorem address_inside (emitted : build supply demand i = some b)
    {j : Nat} (inside : j < demand.length) :
    i ≤ address i j ∧ address i j < i + b.slots.length := by
  obtain ⟨_,_,_,_,rfl⟩ := built emitted
  simp [address,emit,prefixSlots,Nat.ne_of_gt (Nat.zero_lt_of_lt inside)]
  omega

theorem chain_length (t i prev xs) :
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
      exact Nat.pow_lt_pow_right (by decide) (by omega)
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

theorem payload_append (v i xs ys) :
    payload v i (xs ++ ys) = payload v i xs ++ payload v (i+xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [payload]
  | cons x xs ih =>
    cases x <;> simp [payload,ih,Nat.add_assoc,Nat.add_comm 1]

private theorem pair_values {v : Values} {i d : Nat} (order : List Nat)
    (placed : ∀ j, j < order.length →
      let r := order[j]?.getD 0
      v (address i j) = 2^r ∧ v (address i j + 1) = 2^(d-r)) :
    payload v (i+1) (List.replicate (2*order.length) none) =
      pairs d order := by
  induction order generalizing i with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨z,w⟩ := placed 0 (by simp)
    have more := ih (i:=i+2) (by
      intro j hj
      simpa [address,Nat.mul_add,show i+1+(2*j+2) = i+2+1+2*j by omega]
        using placed (j+1) (by simpa using hj))
    change v (i+1) = 2^r at z
    change v (i+1+1) = 2^(d-r) at w
    simp only [List.length_cons,Nat.mul_succ,List.replicate_succ,payload,z,w,more]
    rfl

theorem sum_values {v : Values} {target i prev xs}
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
      pairs (demand.length-1) order := by
    rw [prefixSlots]
    split
    · rename_i zero
      have : order = [] := List.length_eq_zero_iff.mp (count.trans zero)
      rw [this]; rfl
    · rw [payload,← count]
      apply pair_values
      rw [count]
      exact fun j hj => (factor hj cap ok.1).2
  have later := totals_values (order:=order) (by
    intro g mem x inGroup
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact (factor (positions_subset inGroup) cap ok.1).2.1) ok.2
  rw [payload_append,init,later]
  change encode _ _ order = _
  simp [encode,guard,count]
  rw [if_pos bounded]
  rfl

theorem bound_words {ws inputs xs v start} (h : Binds ws inputs xs)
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
def Inside (lo hi : Nat) (rows : List Gate) :=
  ∀ g ∈ rows, ∀ x ∈ g.reads, lo ≤ x ∧ x < hi

theorem chain_inside {lo hi target i prev xs}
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

-- Describe the actual partial-sum chains without exposing the private
-- grouping representation. Every summand is a factor in this block.
inductive Sums (i n : Nat) : Nat → Slots → List Gate → Prop where
  | done {j} : Sums i n j [] []
  | group {j k x xs ss gs} (pin : k < 2^n)
      (inside : ∀ z ∈ x::xs, i < z ∧ z < i+1+2*n)
      (rest : Sums i n (j+1+(xs.length-1)) ss gs) :
      Sums i n j (some k :: (List.replicate (xs.length-1) none ++ ss))
        (chain j (j+1) x xs ++ gs)

private theorem sums_shape {n j : Nat} {gs : List Group}
    (ok : ∀ g ∈ gs, g.valid ∧ mask g.supply < 2^n ∧ ∀ k ∈ g.demand, k < n) :
    Sums i n j (gs.flatMap Group.slots) (totals i j gs) := by
  induction gs generalizing j with
  | nil => exact .done
  | cons g gs ih =>
    obtain ⟨⟨pos,small,inRange⟩,other⟩ := List.forall_mem_cons.mp ok
    rw [totals,List.flatMap_cons]
    cases hit : g.demand.map (address i) with
    | nil => simp at hit; simp [hit,Group.valid] at pos
    | cons x xs =>
      have len : g.demand.length = xs.length+1 := by simpa using congrArg List.length hit
      have inside : ∀ z ∈ x::xs, i < z ∧ z < i+1+2*n := by
        rw [← hit]
        intro z mem
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
        have := inRange k hk
        unfold address
        omega
      have next := ih (j:=j+g.slots.length) other
      simp only [Group.slots,List.length_cons,List.length_replicate,len,
        List.cons_append,show xs.length+1-2=xs.length-1 by omega] at next ⊢
      exact .group small inside (by simpa [Nat.add_assoc,Nat.add_comm 1] using next)

theorem shape (emitted : build supply demand i = some b) :
    (b.slots = [] ∧ b.gates = []) ∨
    ∃ ss gs, 0 < demand.length ∧
      b.slots = some (2^(demand.length-1)) :: (List.replicate (2*demand.length) none ++ ss) ∧
      b.gates = ((List.range demand.length).map fun j =>
        Gate.mul (i+1+2*j) (i+1+2*j+1) i) ++ gs ∧
      Sums i demand.length (i+1+2*demand.length) ss gs ∧ ss.length ≤ demand.length := by
  have bound := (cost emitted).1
  obtain ⟨len,_,all,_,rfl⟩ := built emitted
  by_cases pos : demand.length = 0
  · have a : supply = [] := List.length_eq_zero_iff.mp (len.trans pos)
    have b : demand = [] := List.length_eq_zero_iff.mp pos
    subst supply demand
    exact .inl ⟨rfl,rfl⟩
  right
  have aggs : Sums i demand.length (i+1+2*demand.length)
      ((groups supply demand).flatMap Group.slots)
      (totals i (i+1+2*demand.length) (groups supply demand)) := by
    apply sums_shape
    intro g mem
    refine ⟨all g mem,?_⟩
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    refine ⟨?_,fun _ h => positions_subset h⟩
    apply Nat.lt_pow_two_of_testBit
    intro j large
    cases hit : (mask (positions supply a)).testBit j with
    | false => exact hit
    | true => have := positions_subset ((lookup _ _).mp hit); omega
  simp [emit,prefixSlots,pos,address,factors] at bound ⊢
  exact ⟨by omega,by simpa [Nat.add_assoc,Nat.add_comm 1] using aggs,by omega⟩

#print axioms shape

-- Completeness for one block. An assignment alone forces all the
-- class checks, including for labels that appear on only one side.
variable {order : List Nat}

private theorem lengths (h : Assigned supply demand order) : supply.length = demand.length :=
  (show order.length = supply.length by simpa using h.2.length_eq).symm.trans
    (assigned_iff.mp h).1

private theorem positive {xs : List α} {a : α} (h : a ∈ xs) :
    0 < (positions xs a).length := by
  obtain ⟨j,lt,rfl⟩ := List.getElem_of_mem h
  exact List.length_pos_of_mem (mem_positions.mpr (List.getElem?_eq_getElem lt))

private def weights (order : List Nat) (g : Group) :=
  g.demand.map (fun j => 2^(order[j]?.getD 0))

private theorem class_data (h : Assigned supply demand order)
    (width : supply.length ≤ 256) (g : Group) (hit : g ∈ groups supply demand) :
    g.valid ∧ (weights order g).sum = mask g.supply ∧ mask g.supply < 2^256 := by
  obtain ⟨a,seen,rfl⟩ := List.mem_map.mp hit
  have mem := mem_eraseDups.mp seen
  obtain ⟨sum,count⟩ := (assigned_iff.mp h).2 _ mem
  have used : 0 < (positions demand a).length := by
    rcases List.mem_append.mp mem with prior | needed
    · exact count.symm ▸ positive prior
    · exact positive needed
  rw [powerSum,List.map_map] at sum
  exact ⟨⟨used,count⟩,sum,mask_width width a⟩

-- Count the actual space used by a label, including the public mask
-- and only those sums before the final one. No witness is inspected.
def required (supply demand : List α) :=
  (if demand.length = 0 then 0 else 1 + 2*demand.length) +
  ((supply ++ demand).eraseDups.map (fun a => 1 + ((positions demand a).length - 2))).sum

private theorem space (supply demand : List α) (i : Nat) :
    (emit demand.length i (groups supply demand)).slots.length = required supply demand := by
  simp only [required,emit,List.length_append,List.length_flatMap,groups,List.map_map,
    Function.comp_def,group,Group.slots,List.length_cons,List.length_replicate]
  simp [prefixSlots,Nat.add_comm 1,apply_ite List.length]

theorem slots_eq (emitted : build supply demand i = some b) :
    b.slots.length = required supply demand := by
  rw [(built emitted).2.2.2.2,space]

-- Structural admission is independent of any selected order.
theorem build_iff :
    (build supply demand i).isSome ↔ supply.Perm demand ∧
      demand.length ≤ 256 ∧ i + required supply demand ≤ 4096 := by
  constructor
  · intro someBlock
    obtain ⟨block,ok⟩ := Option.isSome_iff_exists.mp someBlock
    exact ⟨build_perm ok,(built ok).2.1,by rw [← slots_eq ok]; exact (limits ok).1⟩
  · rintro ⟨perm,small,room⟩
    have classes : valid (groups supply demand) = true := by
      apply List.all_eq_true.mpr
      intro g mem
      obtain ⟨a,seen,rfl⟩ := List.mem_map.mp mem
      have present : a ∈ demand := by
        simpa [perm.mem_iff] using mem_eraseDups.mp seen
      exact decide_eq_true ⟨positive present,by
        simp [group,position_count,List.perm_iff_count.mp perm a]⟩
    rw [← space supply demand i] at room
    simp [build,guard,classes,perm.length_eq,small,room]

theorem capacity (h : Assigned supply demand order) :
    (build supply demand i).isSome ↔ supply.length ≤ 256 ∧ i + required supply demand ≤ 4096 := by
  have perm : supply.Perm demand := by
    apply List.perm_iff_count.mpr
    intro a
    simpa [position_count] using (h.class_perm a).length_eq.symm
  rw [build_iff,perm.length_eq,and_iff_right perm]

private def initial (order : List Nat) : List Nat :=
  if order.length = 0 then [] else 2^(order.length-1) :: pairs (order.length-1) order

private def placed (order : List Nat) (g : Group) :=
  mask g.supply :: sums order g

theorem bind_append {a b x y u v}
    (l : Binds a x u) (r : Binds b y v) : Binds (a ++ b) (x ++ y) (u ++ v) := by
  induction l with
  | nil => exact r
  | constant _ ih => exact .constant ih
  | variableSlot _ ih => exact .variableSlot ih

theorem variableCells (xs : List Nat) :
    Binds (List.replicate xs.length none) xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .variableSlot ih

private theorem initial_bind (order : List Nat) :
    Binds (prefixSlots order.length) (pairs (order.length-1) order) (initial order) := by
  have len (d : Nat) : (pairs d order).length = 2*order.length := by
    induction order with
    | nil => rfl
    | cons x xs ih =>
      change (pairs d xs).length + 2 = _
      rw [List.length_cons,Nat.mul_succ,ih]
  unfold initial prefixSlots
  split
  · rename_i h
    rw [List.length_eq_zero_iff.mp h]
    exact .nil
  · rw [←len (order.length-1)]
    exact .constant (variableCells _)

theorem partial_count (z : Nat) (xs : List Nat) :
    (partials z xs).length = xs.length - 1 := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => rw [partials,List.length_cons,ih]; rfl

private theorem class_bind (g : Group) (ord : List Nat) :
    Binds g.slots (sums ord g) (placed ord g) := by
  have len : (sums ord g).length = g.demand.length - 2 := by
    have size : (weights ord g).length = g.demand.length := List.length_map _
    rw [← size]
    unfold sums weights
    split <;> rename_i eq <;> rw [eq]
    · rfl
    · rw [partial_count]; rfl
  rw [Group.slots,←len]
  exact .constant (variableCells _)

private theorem classes_bind (gs : List Group) (ord : List Nat) :
    Binds (gs.flatMap Group.slots) (gs.flatMap (sums ord)) (gs.flatMap (placed ord)) := by
  induction gs with
  | nil => exact .nil
  | cons g gs ih => exact bind_append (class_bind g ord) ih

-- Every intermediate sum is a prefix of a sum with nonnegative terms.
-- A valid class total is its sparse mask, so the last addition cannot
-- conceal an overflow in an earlier one.
theorem partial_bound (z : Nat) (xs : List Nat) :
    ∀ y ∈ partials z xs, y ≤ z + xs.sum := by
  induction xs generalizing z with
  | nil => simp [partials]
  | cons x xs ih =>
    cases xs with
    | nil => simp [partials]
    | cons y ys =>
      have tail := ih (z+x)
      rw [partials,List.forall_mem_cons,List.sum_cons,← Nat.add_assoc]
      exact ⟨Nat.le_add_right _ _,tail⟩

private theorem sums_bound (g : Group) :
    ∀ y ∈ sums order g, y ≤ (weights order g).sum := by
  unfold sums weights
  split <;> rename_i eq <;> rw [eq]
  · simp
  · rw [List.sum_cons]; exact partial_bound _ _

private theorem initial_range (width : order.length ≤ 256) (short : ∀ j ∈ order, j < order.length) :
    ∀ y ∈ initial order, y < 2^256 := by
  unfold initial
  split
  · simp
  rw [List.forall_mem_cons,pairs,List.forall_mem_flatMap]
  refine ⟨Nat.pow_lt_pow_right (by decide) (by omega),?_⟩
  intro j hj
  rw [List.forall_mem_cons,List.forall_mem_cons]
  refine ⟨?_,?_,by simp⟩
  · exact Nat.pow_lt_pow_right (by decide) (Nat.lt_of_lt_of_le (short _ hj) width)
  · exact Nat.pow_lt_pow_right (by decide) (by omega)

private theorem totals_range (h : Assigned supply demand order) (width : supply.length ≤ 256) :
    ∀ y ∈ (groups supply demand).flatMap (placed order), y < 2^256 := by
  rw [List.forall_mem_flatMap]
  intro g hg
  obtain ⟨_,sum,cap⟩ := class_data h width g hg
  rw [placed,List.forall_mem_cons]
  refine ⟨cap,fun y hy => Nat.lt_of_le_of_lt (sums_bound g y hy) ?_⟩
  rwa [sum]

private theorem at_pair {v : Values} {d : Nat} (store : Compare.Stores v (i+1) (pairs d order)) :
    ∀ j < order.length, let r := order[j]?.getD 0
    v (address i j) = 2^r ∧ v (address i j+1) = 2^(d-r) := by
  induction order generalizing i with
  | nil => simp
  | cons r rs ih =>
    change v (i+1) = 2^r ∧ v (i+1+1) = 2^(d-r) ∧
        Compare.Stores v (i+2+1) (pairs d rs) at store
    rintro (_|j) hj
    · exact ⟨store.1,store.2.1⟩
    · simpa [address,Nat.mul_add,show i+1+(2*j+2) = i+2+1+2*j by omega] using
        ih store.2.2 j (by simpa using hj)

private theorem initial_correct {v : Values}
    (short : ∀ j ∈ order, j < order.length) (store : Compare.Stores v i (initial order)) :
    Accept (factors i order.length) v ∧ decode order.length i v = order ∧
      ∀ j < order.length, v (address i j) = 2^(order[j]?.getD 0) := by
  unfold initial at store
  split at store
  · rename_i h
    rw [List.length_eq_zero_iff.mp h]
    exact ⟨by simp [Accept,factors],rfl,by simp⟩
  rw [Compare.Stores] at store
  have placed := at_pair store.2
  refine ⟨?_,?_,fun j inside => (placed j inside).1⟩
  · intro g used
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
    have inside := List.mem_range.mp hj
    have le : order[j]?.getD 0 ≤ order.length-1 := by
      rw [List.getElem?_eq_getElem inside,Option.getD_some]
      have := short _ (List.getElem_mem inside)
      omega
    simp only [Gate.holds,(placed j inside).1,(placed j inside).2,store.1]
    rw [Nat.mul_comm,Nat.pow_sub_mul_pow _ le]
  · apply List.ext_getElem (by simp [decode])
    intro j _ inside
    simp [decode,(placed j inside).1,List.getElem?_eq_getElem inside]

theorem chain_complete {v : Values} {t j prev xs}
    (sum : v prev + (List.map v xs).sum = v t)
    (store : Compare.Stores v j (partials (v prev) (xs.map v))) :
    Accept (chain t j prev xs) v := by
  induction xs generalizing j prev with
  | nil => simpa [chain,Accept,Gate.holds] using sum
  | cons x xs ih =>
    cases xs with
    | nil => simpa [chain,Accept,Gate.holds] using sum
    | cons y ys =>
      simp only [List.map_cons,partials,Compare.Stores] at store
      rw [List.map_cons,List.sum_cons,← Nat.add_assoc,← store.1] at sum
      rw [chain,Accept,List.forall_mem_cons]
      refine ⟨store.1.symm,ih (prev:=j) (j:=j+1) sum ?_⟩
      rw [store.1]
      exact store.2

private theorem totals_complete {v : Values} {gs : List Group} {j : Nat}
    (sum : ∀ g ∈ gs, (weights order g).sum = mask g.supply)
    (reads : ∀ g ∈ gs, ∀ x ∈ g.demand, v (address i x) = 2^(order[x]?.getD 0))
    (store : Compare.Stores v j (gs.flatMap (placed order))) :
    Accept (totals i j gs) v := by
  induction gs generalizing j with
  | nil => simp [totals,Accept]
  | cons g gs ih =>
    rw [List.flatMap_cons,Compare.stores_append,(class_bind g order).width] at store
    rw [totals,independent]
    refine ⟨?_,ih (fun c mem => sum c (by simp [mem])) (fun c mem => reads c (by simp [mem])) store.2⟩
    have prefixSum := sum g (by simp)
    have eq : (g.demand.map (address i)).map v = weights order g :=
      (List.map_map ..).trans (List.map_congr_left (reads g (by simp)))
    have words := store.1
    rw [placed,Compare.Stores] at words
    have running : sums order g = match (g.demand.map (address i)).map v with
        | [] => []
        | z::zs => partials z zs := by rw [eq]; rfl
    rw [running] at words
    rw [← eq,← words.1] at prefixSum
    cases e : g.demand.map (address i) with
    | nil => simp [Accept]
    | cons x xs =>
      rw [e,List.map_cons,List.sum_cons] at prefixSum
      rw [e] at words
      exact chain_complete prefixSum words.2

-- The producer computes the certificate. Any ambient value function
-- containing its filled slice, including one in a concatenated plan,
-- passes all the block's equations and reads back the supplied order.
theorem complete (emitted : build supply demand i = some b)
    (h : Assigned supply demand order) :
    ∃ full xs, b.inputs order = some full ∧ Binds b.slots full xs ∧
      (∀ x ∈ xs, x < 2^256) ∧
      ∀ v, Compare.Stores v i xs → Accept b.gates v ∧ b.order v = order := by
  obtain ⟨same,width,_,_,rfl⟩ := built emitted
  let gs := groups supply demand
  have len := h.1.length_eq
  have small : supply.length ≤ 256 := same.symm ▸ width
  have inside : ∀ j ∈ order, j < demand.length :=
    fun j mem => same ▸ List.mem_range.mp (h.2.subset mem)
  have short : ∀ j ∈ order, j < order.length := len.symm ▸ inside
  refine ⟨pairs (demand.length-1) order ++ gs.flatMap (sums order), initial order ++ gs.flatMap (placed order),
    ?_,?_,?_,?_⟩
  · change encode demand.length gs order = _
    simp [encode,guard,len]
    rw [if_pos inside]
    rfl
  · have init := initial_bind order
    rw [len] at init
    exact bind_append init (classes_bind gs order)
  · exact List.forall_mem_append.mpr ⟨initial_range (len.symm ▸ width) short,totals_range h small⟩
  · intro v store
    obtain ⟨init,later⟩ := (Compare.stores_append ..).mp store
    obtain ⟨mul,decoded,weights⟩ := initial_correct short init
    rw [(initial_bind order).width,len] at later
    simp only [emit,independent,← len]
    refine ⟨⟨mul,?_⟩,decoded⟩
    rw [len]
    apply totals_complete (order:=order) _ _ later
    · exact fun g mem => (class_data h small g mem).2.1
    · intro g mem x hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      exact weights x (len.symm ▸ positions_subset hx)

theorem required_le (h : Assigned supply demand order) (width : supply.length ≤ 256) :
    required supply demand ≤ 1 + 3*demand.length := by
  have size := (group_cost 0 0 _ (fun g mem => (class_data h width g mem).1)).1
  have sum : ((groups supply demand).map (fun g => g.demand.length)).sum = demand.length := by
    simp only [groups,List.map_map,Function.comp_def,group]
    exact total_positions supply demand
  rw [sum] at size
  rw [← space supply demand 0]
  simp only [emit,List.length_append,prefixSlots]
  split <;> simp only [List.length_cons,List.length_replicate,List.length_nil] <;> omega

-- A block surrounded by public words, for example the source literals
-- appended to an atomic spine. No assumptions about private slots in
-- unrelated blocks are needed in the local theorem above.
def framed (pre : List Nat) (b : Block) (post : List Nat) : Plan :=
  ⟨256,pre.map some ++ b.slots ++ post.map some,b.gates⟩

theorem public_bind (ks : List Nat) : Binds (ks.map some) [] ks := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih => exact .constant ih

theorem public_payload (v : Values) (start : Nat) (ks : List Nat) :
    payload v start (ks.map some) = [] := by
  induction ks generalizing start with
  | nil => rfl
  | cons x xs ih => exact ih (start+1)

theorem stored (pre xs post : List Nat) :
    Compare.Stores (values (pre ++ xs ++ post)) pre.length xs := by
  rw [Compare.stores_values]
  intro j hj
  simp only [values,List.getElem?_toArray,List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right pre.length j),
    Nat.add_sub_cancel_left,List.getElem?_append_left hj,List.getElem?_eq_getElem hj,Option.getD_some]

theorem readback {pre post full xs}
    (emitted : build supply demand (List.length pre) = some b)
    (ready : prepare (framed pre b post) full = some xs)
    (ok : check (framed pre b post) full = true) :
    Assigned supply demand (b.order (values xs)) ∧ b.inputs (b.order (values xs)) = some full := by
  have atStart : build supply demand (pre.map some).length = some b := by simpa using emitted
  obtain ⟨perm,⟨words,encode,eq⟩,_⟩ :=
    opening (post:=post.map some) atStart rfl (fun _ m => m) ready ok
  simp only [public_payload,List.nil_append,List.append_nil] at eq
  exact ⟨perm,eq.symm ▸ encode⟩

theorem record {pre post : List Nat}
    (emitted : build supply demand pre.length = some b)
    (h : Assigned supply demand order)
    (literalWidth : ∀ x ∈ pre ++ post, x < 2^256) :
    let p := framed pre b post
    ∃ full xs, b.inputs order = some full ∧ prepare p full = some xs ∧
      check p full = true ∧ b.order (values xs) = order ∧
      (∀ other ys, prepare p other = some ys → check p other = true →
        (b.order (values ys) = order ↔ other = full)) ∧
      ∀ data, Boundary.reconstruct p data = some full ↔ data = Boundary.pack p xs := by
  obtain ⟨full,xs,encoded,bind,width,run⟩ := complete emitted h
  obtain ⟨gates,decoded⟩ := run _ (stored pre xs post)
  have layout : Binds (framed pre b post).slots full (pre ++ xs ++ post) := by
    simpa [framed] using bind_append (bind_append (public_bind pre) bind) (public_bind post)
  have limits : InRange (framed pre b post) (pre ++ xs ++ post) := by
    refine ⟨?_,?_⟩
    · obtain ⟨l,r⟩ := List.forall_mem_append.mp literalWidth
      exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨l,width⟩,r⟩
    · intro g mem j hit
      have := (local_addresses emitted g mem j hit).2
      rw [List.length_append,List.length_append,bind.width]
      omega
  let p := framed pre b post
  have ready : prepare p full = some (pre ++ xs ++ post) := prepare_iff.mpr ⟨layout,limits⟩
  have checked : check p full = true := check_iff.mpr ⟨_,layout,limits,gates⟩
  refine ⟨full,_,encoded,ready,checked,decoded,?_,Boundary.unique_payload ready checked⟩
  intro other ys parsed valid
  constructor
  · intro chosen
    have unique := (readback emitted parsed valid).2
    rw [chosen,encoded] at unique
    exact (Option.some.inj unique).symm
  · rintro rfl
    obtain rfl := Option.some.inj (parsed.symm.trans ready)
    exact decoded

-- Factor pairs precede every class sum. Their exponents can be
-- recovered even before the totals have been checked.
private theorem pairs_injective {d : Nat} {a b left right : List Nat} (len : a.length = b.length)
    (eq : pairs d a ++ left = pairs d b ++ right) : a = b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons j js ih =>
    cases b with
    | nil => contradiction
    | cons k ks =>
      simp only [pairs,List.flatMap_cons,List.cons_append,List.nil_append,List.cons.injEq] at eq
      have head := congrArg Nat.log2 eq.1
      rw [Nat.log2_two_pow,Nat.log2_two_pow] at head
      exact congr (congrArg List.cons head) (ih (Nat.succ.inj len) eq.2.2)

theorem inputs_injective {a c full}
    (emitted : build supply demand i = some b)
    (left : b.inputs a = some full) (right : b.inputs c = some full) : a = c := by
  obtain ⟨_,_,_,_,rfl⟩ := built emitted
  simp [emit,encode,guard,Option.bind_eq_some_iff] at left right
  exact pairs_injective (left.1.1.trans right.1.1.symm) (left.2.trans right.2.symm)

theorem projects {pre post full xs}
    (emitted : build supply demand (List.length pre) = some b)
    (ready : prepare (framed pre b post) full = some xs)
    (ok : check (framed pre b post) full = true) :
    b.inputs order = some full ↔ b.order (values xs) = order := by
  have exactInputs := (readback emitted ready ok).2
  exact ⟨fun saved => inputs_injective emitted exactInputs saved,fun eq => eq ▸ exactInputs⟩

-- A standalone block always fits within the plan limits at up to
-- 256 reads. No premise requires an emitted plan, a passing gate,
-- or an accepted input vector. The empty block has the empty record.
theorem record_iff :
    (∃ b full, build supply demand 0 = some b ∧ b.inputs order = some full ∧
      check ⟨256,b.slots,b.gates⟩ full = true) ↔
    Assigned supply demand order ∧ supply.length ≤ 256 := by
  constructor
  · rintro ⟨b,full,emitted,encoded,ok⟩
    have accept : check (framed [] b []) full = true := by simpa [framed] using ok
    obtain ⟨xs,bind,bounded,_⟩ := check_iff.mp accept
    have ready := prepare_iff.mpr (And.intro bind bounded)
    obtain ⟨assigned,actual⟩ := readback (pre:=[]) (post:=[]) emitted ready accept
    rw [inputs_injective emitted actual encoded] at assigned
    exact ⟨assigned,((capacity assigned).mp (Option.isSome_iff_exists.mpr ⟨_,emitted⟩)).1⟩
  · rintro ⟨h,width⟩
    have room : 0 + required supply demand ≤ 4096 := by
      have := required_le h width
      have := lengths h
      omega
    obtain ⟨b,emitted⟩ := Option.isSome_iff_exists.mp ((capacity h).mpr ⟨width,room⟩)
    obtain ⟨full,_,encoded,_,checked,_⟩ := record (pre:=[]) (post:=[]) emitted h (by simp)
    exact ⟨b,full,emitted,encoded,by simpa [framed] using checked⟩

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

#guard dense 0 == some 0 && dense 1 == some 2
#guard dense 256 == some 512
#guard (dense 257).isNone
#guard (build [false,true] [true,true] 0).isNone

-- All labels in a sparse permutation use the same block exponent.
#guard Id.run do
  let some b := build [1,2,1] [1,1,2] 0 | return false
  return b.slots.head? == some (some 4) && b.inputs [2,0,1] == some [4,1,1,4,2,2]

-- End at the last legal slot, then shift the entire block one slot
-- right. Exercise both a single read and ranks sharing a sparse mask.
private def boundary (supply demand : List Nat) : Bool :=
  let i := 4096 - required supply demand
  (build supply demand i).isSome && (build supply demand (i+1)).isNone

#guard boundary [1] [1]
#guard boundary [7,4,7] [7,7,4]

#print axioms address_power
#print axioms address_inside
#print axioms slots_eq
#print axioms build_iff
#print axioms capacity
#print axioms complete
#print axioms record
#print axioms projects
#print axioms record_iff
#print axioms local_addresses
#print axioms canonical
#print axioms opening
#print axioms sound
#print axioms cost
#print axioms limits
end No.PermutationTape

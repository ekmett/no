import Std

/- Sparse integer equations over natural assignments. Coefficients are
   signed and slot names may repeat. Interrupting elimination exhausts
   the caller's work budget. Only checked contradictions reject a row. -/
namespace No.IntegerRows

abbrev Terms := List (Nat × Int)

def total (ρ : Nat → Int) : Terms → Int
  | [] => 0
  | (i,c)::xs => c * ρ i + total ρ xs

def scale (k : Int) (xs : Terms) : Terms := xs.map fun (i,a) => (i,k*a)

theorem total_scale (ρ : Nat → Int) (k : Int) (xs : Terms) :
    total ρ (scale k xs) = k * total ρ xs := by
  induction xs with
  | nil => simp [scale,total]
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    simp only [scale,List.map_cons,total,Int.mul_add,Int.mul_assoc] at ih ⊢
    rw [ih]

theorem total_append (ρ : Nat → Int) (xs ys : Terms) :
    total ρ (xs ++ ys) = total ρ xs + total ρ ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Int.add_assoc]

structure Row where
  terms : Terms
  rhs : Int

def Row.Holds (ρ : Nat → Nat) (r : Row) :=
  total (fun i => (ρ i : Int)) r.terms = r.rhs

abbrev Facts := List (Nat × Nat)

private theorem total_perm (ρ) {xs ys : Terms} (perm : xs.Perm ys) :
    total ρ xs = total ρ ys := by
  induction perm with
  | nil => rfl
  | cons z _ ih => obtain ⟨i,a⟩ := z; simp only [total,ih]
  | swap x y =>
    obtain ⟨i,a⟩ := x
    obtain ⟨j,b⟩ := y
    simp only [total]
    omega
  | trans _ _ l r => exact l.trans r

private def before (x y : Nat × Int) := decide (x.1 ≤ y.1)

private def prepend (i : Nat) (a : Int) (xs : Terms) : Terms :=
  if a = 0 then xs else (i,a)::xs

private def gather (x : Nat × Int) : Terms → Terms
  | [] => prepend x.1 x.2 []
  | (i,a)::xs =>
    if x.1 = i then prepend i (x.2+a) xs else prepend x.1 x.2 ((i,a)::xs)

private def compress (xs : Terms) := xs.foldr gather []

private theorem total_prepend (ρ i a xs) :
    total ρ (prepend i a xs) = a * ρ i + total ρ xs := by
  by_cases h : a = 0 <;> simp [prepend,h,total]

private theorem total_gather (ρ : Nat → Int) (x : Nat × Int) (xs : Terms) :
    total ρ (gather x xs) = x.2 * ρ x.1 + total ρ xs := by
  cases xs with
  | nil => exact total_prepend ..
  | cons y ys =>
    obtain ⟨i,a⟩ := y
    by_cases h : x.1 = i <;>
      simp [gather,h,total_prepend,total,Int.add_mul,Int.add_assoc]

private theorem total_compress (ρ) (xs : Terms) :
    total ρ (compress xs) = total ρ xs := by
  unfold compress
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    rw [List.foldr_cons,total_gather,ih,total]

-- Dividing by the gcd of the coefficients keeps the rows primitive.
-- Nondivisibility of the target yields the contradictory row 0 = 1.
private def content : Terms → Nat
  | [] => 0
  | (_,a)::xs => a.natAbs.gcd (content xs)

private def divide (d : Nat) (xs : Terms) := xs.map fun (i,c) => (i,c / (d : Int))

private theorem div_total (ρ : Nat → Int) (xs : Terms) {d : Nat} (h : d ∣ content xs) :
    (d : Int) * total ρ (divide d xs) = total ρ xs := by
  induction xs with
  | nil => simp [divide,total]
  | cons x xs ih =>
    obtain ⟨i,c⟩ := x
    have divides : (d : Int) ∣ c := Int.dvd_natAbs.mp
      (Int.ofNat_dvd.mpr (Nat.dvd_trans h (Nat.gcd_dvd_left ..)))
    have rest := ih (Nat.dvd_trans h (Nat.gcd_dvd_right ..))
    simp only [divide,List.map_cons,total,Int.mul_add,← Int.mul_assoc,
      Int.mul_ediv_cancel' divides] at rest ⊢
    rw [rest]

private def primitive (r : Row) : Row :=
  let d := content r.terms
  if d ≤ 1 then r
  else if (d : Int) ∣ r.rhs then ⟨divide d r.terms,r.rhs / (d : Int)⟩
  else ⟨[],1⟩

private theorem primitive_iff (ρ : Nat → Nat) (r : Row) :
    (primitive r).Holds ρ ↔ r.Holds ρ := by
  unfold primitive
  dsimp only
  split
  · rfl
  next nontriv =>
    let d := content r.terms
    have pos : (d : Int) ≠ 0 := by unfold d; omega
    have eq := div_total (fun i => (ρ i : Int)) r.terms (Nat.dvd_refl d)
    split
    next dvd =>
      simp only [Row.Holds]
      constructor
      · intro h
        rw [← eq,h,Int.mul_ediv_cancel' dvd]
      · intro h
        apply Int.eq_of_mul_eq_mul_left pos
        rw [eq,h,Int.mul_ediv_cancel' dvd]
    next miss =>
      have impossible : ¬ r.Holds ρ := fun h => miss ⟨_,(eq.trans h).symm⟩
      simpa [Row.Holds,total] using impossible

private def prepare (r : Row) := primitive ⟨compress (r.terms.mergeSort before),r.rhs⟩

private theorem prepare_iff (ρ r) : (prepare r).Holds ρ ↔ r.Holds ρ := by
  rw [prepare,primitive_iff]
  simp only [Row.Holds,total_compress,total_perm _ (List.mergeSort_perm _ before)]

-- A nonzero pivot preserves the complete solution set when it remains
-- available alongside each transformed row. No rational rounding enters.
private def combine (p r : Row) (a b : Int) : Row :=
  primitive ⟨compress ((scale a r.terms).merge (scale (-b) p.terms) before),a*r.rhs + (-b)*p.rhs⟩

private theorem combine_iff {p : Row} {ρ : Nat → Nat} (sat : p.Holds ρ)
    (r : Row) {a : Int} (nz : a ≠ 0) (b : Int) :
    (combine p r a b).Holds ρ ↔ r.Holds ρ := by
  rw [combine,primitive_iff]
  unfold Row.Holds at sat ⊢
  simp only [total_compress,total_perm _ (List.merge_perm_append before),total_append,total_scale,sat]
  constructor
  · intro eq
    apply Int.eq_of_mul_eq_mul_left nz
    omega
  · intro eq
    rw [eq]

private def eliminate (p r : Row) : Row :=
  match p.terms with
  | [] => r
  | (i,a)::_ =>
    if a = 0 then r
    else match r.terms.lookup i with
    | none => r
    | some b => combine p r a b

private theorem eliminate_iff {p : Row} {ρ : Nat → Nat} (sat : p.Holds ρ)
    (r : Row) : (eliminate p r).Holds ρ ↔ r.Holds ρ := by
  unfold eliminate
  split
  · rfl
  · split
    · rfl
    next nz =>
      split
      · rfl
      · exact combine_iff sat r nz _

private def words (x : Int) := x.natAbs.log2 / 256 + 1

private def width (r : Row) :=
  r.terms.foldl (fun size t => max size (words t.2)) (words r.rhs)

-- Meter before materializing products. The square pays for multiplication
-- and exact division at the current limb count, including intermediate rows.
private def charge (budget size width : Nat) : Option Nat := do
  let fee := size * width * width
  guard (fee ≤ budget)
  return budget-fee

private def pairCost (budget : Nat) (p r : Row) :=
  charge budget (p.terms.length + r.terms.length + 2) (max (width p) (width r))

private def forward : List Row → Row → Nat → Option (Row × Nat)
  | [],r,fuel => some (r,fuel)
  | p::ps,r,fuel => do
    let remaining ← pairCost fuel p r
    forward ps (eliminate p r) remaining

private def backward (p : Row) : List Row → Nat → Option (List Row × Nat)
  | [],fuel => some ([],fuel)
  | r::rs,fuel => do
    let remaining ← pairCost fuel p r
    let (tail,left) ← backward p rs remaining
    return (eliminate p r::tail,left)

private def Holds (ρ : Nat → Nat) (rows : List Row) := ∀ r ∈ rows, r.Holds ρ

private theorem forward_iff {ρ basis r fuel p left}
    (ok : forward basis r fuel = some (p,left)) (sat : Holds ρ basis) :
    p.Holds ρ ↔ r.Holds ρ := by
  induction basis generalizing r fuel with
  | nil => cases ok; rfl
  | cons q qs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp sat
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp ok
    exact (ih next tail).trans (eliminate_iff head r)

private theorem backward_iff {ρ p basis fuel out left}
    (ok : backward p basis fuel = some (out,left)) (sat : p.Holds ρ) :
    Holds ρ out ↔ Holds ρ basis := by
  induction basis generalizing out fuel with
  | nil => cases ok; rfl
  | cons r rs ih =>
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,rec,ret⟩ := Option.bind_eq_some_iff.mp next
    cases ret
    exact List.forall_mem_cons.trans ((and_congr (eliminate_iff sat r) (ih rec)).trans
      List.forall_mem_cons.symm)

private def seed (r : Row) (fuel : Nat) : Option Nat := do
  let size := r.terms.length + 1
  let left ← charge fuel (size * (size.log2 + 1)) 1
  charge left size (width r)

-- A sum with strictly positive coefficients is zero precisely when
-- each of its inputs is zero. This natural-domain law is stronger than
-- signed row reduction and can free pivots elsewhere in the system.
private theorem positive_total (ρ : Nat → Nat) (xs : Terms)
    (pos : ∀ x ∈ xs, 0 < x.2) :
    let v := total (fun i => (ρ i : Int)) xs
    0 ≤ v ∧ (v = 0 ↔ ∀ x ∈ xs, ρ x.1 = 0) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    obtain ⟨h,ps⟩ := List.forall_mem_cons.mp pos
    change 0 < a at h
    obtain ⟨nonneg,zero⟩ := ih ps
    have left := Int.mul_nonneg (Int.le_of_lt h) (Int.natCast_nonneg (ρ i))
    simp only [total,List.forall_mem_cons]
    refine ⟨Int.add_nonneg left nonneg,?_⟩
    rw [← zero]
    constructor
    · intro eq
      have mul : a * (ρ i : Int) = 0 := by omega
      have v := (Int.mul_eq_zero.mp mul).resolve_left (Int.ne_of_gt h)
      exact ⟨by omega,by omega⟩
    · rintro ⟨e,f⟩
      simp [e,f]

private def orient (r : Row) : Row :=
  match r.terms with
  | [] => r
  | (_,a)::_ => if a < 0 then ⟨scale (-1) r.terms,-r.rhs⟩ else r

private theorem orient_iff (ρ r) : (orient r).Holds ρ ↔ r.Holds ρ := by
  unfold orient
  split
  · rfl
  · split
    · simp [Row.Holds,total_scale]
    · rfl

private def zeroRow (x : Nat × Int) : Row := ⟨[(x.1,1)],0⟩

private def splitPositive (r : Row) : List Row :=
  if r.terms.all (fun x => decide (0 < x.2)) then
    if r.rhs = 0 then r.terms.map zeroRow
    else if r.rhs < 0 then [⟨[],1⟩] else [r]
  else [r]

private theorem splitPositive_iff (ρ r) :
    Holds ρ (splitPositive r) ↔ r.Holds ρ := by
  unfold splitPositive
  split
  next pos =>
    obtain ⟨le,eq⟩ := positive_total ρ r.terms
      (fun x mem => of_decide_eq_true (List.all_eq_true.mp pos x mem))
    split
    next zero =>
      unfold Holds
      rw [List.forall_mem_map]
      have unit (x : Nat × Int) : (zeroRow x).Holds ρ ↔ ρ x.1 = 0 := by
        simp only [Row.Holds,zeroRow,total,Int.one_mul,Int.add_zero]
        exact Int.ofNat_inj (n:=0)
      simp only [unit]
      unfold Row.Holds
      rw [zero,eq]
    next =>
      split
      next neg =>
        constructor
        · intro h
          have impossible : (0 : Int) = 1 := h _ (List.mem_singleton_self _)
          contradiction
        · intro h
          unfold Row.Holds at h
          exfalso
          omega
      · exact List.forall_mem_singleton
  · exact List.forall_mem_singleton

private def expand (r : Row) := splitPositive (orient r)

private theorem expand_iff (ρ r) : Holds ρ (expand r) ↔ r.Holds ρ :=
  (splitPositive_iff ρ _).trans (orient_iff ρ _)

-- Every original row is billed before sorting and combining duplicate
-- slots. Splitting zero sums here lets other rows use the new equalities.
private def inputs : List Row → List Row → Nat → Option (List Row × Nat)
  | [],acc,fuel => some (acc.reverse,fuel)
  | r::rs,acc,fuel => do
    let remaining ← seed r fuel
    inputs rs (expand (prepare r) ++ acc) remaining

private theorem inputs_iff {ρ : Nat → Nat} {rows acc fuel out left}
    (ok : inputs rows acc fuel = some (out,left)) :
    Holds ρ out ↔ Holds ρ rows ∧ Holds ρ acc := by
  induction rows generalizing acc fuel with
  | nil => cases ok; simp [Holds]
  | cons r rs ih =>
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp ok
    rw [ih next]
    have prepared := (expand_iff ρ (prepare r)).trans (prepare_iff ρ r)
    unfold Holds at *
    rw [List.forall_mem_append,prepared,List.forall_mem_cons]
    simp only [and_assoc,and_left_comm]

-- Clear every old pivot from the incoming row, then clear its pivot
-- from all old rows. An isolated coordinate may emerge on either side
-- even when other columns remain free.
private def reduce : List Row → List Row → Nat → Option (List Row × Nat)
  | [],basis,fuel => some (basis,fuel)
  | r::rs,basis,fuel => do
    let (p,after) ← forward basis r fuel
    if p.terms.isEmpty then
      if p.rhs = 0 then reduce rs basis after else return ([p],after)
    else
      let (next,remaining) ← backward p basis after
      reduce rs (p::next) remaining

private theorem reduce_iff {ρ : Nat → Nat} {rows basis fuel out left}
    (ok : reduce rows basis fuel = some (out,left)) :
    Holds ρ out ↔ Holds ρ basis ∧ Holds ρ rows := by
  induction rows generalizing basis fuel with
  | nil => cases ok; simp [Holds]
  | cons r rs ih =>
    rw [reduce] at ok
    obtain ⟨⟨p,after⟩,step,branch⟩ := Option.bind_eq_some_iff.mp ok
    have pivot (hb : Holds ρ basis) : p.Holds ρ ↔ r.Holds ρ :=
      forward_iff step hb
    dsimp only at branch
    split at branch
    next empty =>
      have fixed : p.Holds ρ ↔ p.rhs = 0 := by
        simp [Row.Holds,List.isEmpty_iff.mp empty,total,eq_comm]
      split at branch
      next zero =>
        rw [ih branch]
        constructor
        · rintro ⟨hb,tail⟩
          exact ⟨hb,List.forall_mem_cons.mpr ⟨(pivot hb).mp (fixed.mpr zero),tail⟩⟩
        · rintro ⟨hb,all⟩
          exact ⟨hb,(List.forall_mem_cons.mp all).2⟩
      next bad =>
        cases branch
        constructor
        · intro sat
          exact (bad (fixed.mp (sat p (by simp)))).elim
        · rintro ⟨hb,all⟩
          exact (bad (fixed.mp ((pivot hb).mpr (all r (by simp))))).elim
    next =>
      obtain ⟨⟨next,_⟩,back,rest⟩ := Option.bind_eq_some_iff.mp branch
      rw [ih rest]
      constructor
      · rintro ⟨sat,tail⟩
        obtain ⟨hp,others⟩ := List.forall_mem_cons.mp sat
        have hb := (backward_iff back hp).mp others
        exact ⟨hb,List.forall_mem_cons.mpr ⟨(pivot hb).mp hp,tail⟩⟩
      · rintro ⟨hb,sat⟩
        obtain ⟨hr,tail⟩ := List.forall_mem_cons.mp sat
        have hp := (pivot hb).mpr hr
        exact ⟨List.forall_mem_cons.mpr ⟨hp,(backward_iff back hp).mpr hb⟩,tail⟩

private def inspect (r : Row) : Option Facts :=
  match r.terms with
  | [] => if r.rhs = 0 then some [] else none
  | [(i,a)] =>
    if a = 0 then if r.rhs = 0 then some [] else none
    else
      let n := (r.rhs/a).toNat
      if a * n = r.rhs then some [(i,n)] else none
  | _ => some []

private def collect : List Row → Facts → Option Facts
  | [],acc => some acc.reverse
  | r::rs,acc => do
    let facts ← inspect r
    collect rs (facts ++ acc)

private theorem inspect_ok {ρ r} (hit : Row.Holds ρ r) :
    ∃ facts, inspect r = some facts ∧ ∀ i n, (i,n) ∈ facts → ρ i = n := by
  obtain ⟨xs,c⟩ := r
  change total (fun i => (ρ i : Int)) xs = c at hit
  cases xs with
  | nil => simp [inspect,←hit,total]
  | cons head tail =>
    obtain ⟨i,a⟩ := head
    cases tail with
    | cons => simp [inspect]
    | nil =>
      simp only [total,Int.add_zero] at hit
      subst c
      by_cases h : a = 0
      · simp [inspect,h]
      · simp [inspect,h,Int.mul_ediv_cancel_left _ h]

private theorem collect_ok {ρ rs acc} (sat : ∀ r ∈ rs, Row.Holds ρ r)
    (known : ∀ i n, (i,n) ∈ acc → ρ i = n) :
    ∃ facts, collect rs acc = some facts ∧ ∀ i n, (i,n) ∈ facts → ρ i = n := by
  induction rs generalizing acc with
  | nil => exact ⟨acc.reverse,rfl,fun i n h => known i n (List.mem_reverse.mp h)⟩
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp sat
    obtain ⟨ys,found,correct⟩ := inspect_ok head
    rw [collect,found]
    apply ih tail (acc:=ys ++ acc)
    intro i n mem
    exact (List.mem_append.mp mem).elim (correct _ _) (known _ _)

-- The outer option reports exhaustion. With fuel remaining, the inner
-- option distinguishes a contradiction from a list of forced coordinates.
-- An empty list carries no claim that the constraints are satisfiable.
def solve (rows : List Row) (budget : Nat) : Option (Option Facts × Nat) := do
  let (xs,fuel) ← inputs rows [] budget
  let (basis,left) ← reduce xs [] fuel
  return (collect (basis.flatMap expand) [],left)

theorem entails {rows budget out remaining ρ} (ok : solve rows budget = some (out,remaining))
    (sat : ∀ r ∈ rows, r.Holds ρ) :
    ∃ facts, out = some facts ∧ ∀ i n, (i,n) ∈ facts → ρ i = n := by
  obtain ⟨⟨xs,_⟩,loaded,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨basis,left⟩,step,ret⟩ := Option.bind_eq_some_iff.mp next
  cases ret
  have full : Holds ρ xs := (inputs_iff loaded).mpr ⟨sat,by simp [Holds]⟩
  have valid : Holds ρ basis := (reduce_iff step).mpr ⟨by simp [Holds],full⟩
  refine collect_ok ?_ (by simp)
  intro r mem
  obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp mem
  exact (expand_iff ρ p).mpr (valid p hp) r hr

private theorem charge_le {budget size width left}
    (ok : charge budget size width = some left) : left ≤ budget := by
  obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
  cases ret
  exact Nat.sub_le ..

private theorem forward_le {rows r fuel out left}
    (ok : forward rows r fuel = some (out,left)) : left ≤ fuel := by
  induction rows generalizing r fuel with
  | nil => cases ok; exact Nat.le_refl _
  | cons p ps ih =>
    obtain ⟨_,paid,next⟩ := Option.bind_eq_some_iff.mp ok
    exact Nat.le_trans (ih next) (charge_le paid)

private theorem backward_le {p rows fuel out left}
    (ok : backward p rows fuel = some (out,left)) : left ≤ fuel := by
  induction rows generalizing out fuel with
  | nil => cases ok; exact Nat.le_refl _
  | cons r rs ih =>
    obtain ⟨_,paid,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,tail,ret⟩ := Option.bind_eq_some_iff.mp next
    cases ret
    exact Nat.le_trans (ih tail) (charge_le paid)

private theorem inputs_le {rows acc fuel out left}
    (ok : inputs rows acc fuel = some (out,left)) : left ≤ fuel := by
  induction rows generalizing acc fuel with
  | nil => cases ok; exact Nat.le_refl _
  | cons r rs ih =>
    obtain ⟨_,paid,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,sort,width⟩ := Option.bind_eq_some_iff.mp paid
    exact Nat.le_trans (ih next) (Nat.le_trans (charge_le width) (charge_le sort))

private theorem reduce_le {rows basis fuel out left}
    (ok : reduce rows basis fuel = some (out,left)) : left ≤ fuel := by
  induction rows generalizing basis fuel with
  | nil => cases ok; exact Nat.le_refl _
  | cons r rs ih =>
    rw [reduce] at ok
    obtain ⟨⟨_,_⟩,step,branch⟩ := Option.bind_eq_some_iff.mp ok
    refine Nat.le_trans ?_ (forward_le step)
    dsimp only at branch
    split at branch
    · split at branch
      · exact ih branch
      · cases branch; exact Nat.le_refl _
    · obtain ⟨⟨_,_⟩,back,rest⟩ := Option.bind_eq_some_iff.mp branch
      exact Nat.le_trans (ih rest) (backward_le back)

theorem remaining_le {rows budget out remaining}
    (ok : solve rows budget = some (out,remaining)) : remaining ≤ budget := by
  obtain ⟨⟨_,_⟩,loaded,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,step,ret⟩ := Option.bind_eq_some_iff.mp next
  cases ret
  exact Nat.le_trans (reduce_le step) (inputs_le loaded)

-- A redundant row, a contradiction, and a computation out of fuel
-- have different outcomes even when none produces a coordinate.
private def twice (target : Int) : List Row :=
  [⟨[(0,1),(1,1)],7⟩,⟨[(0,2),(1,2)],target⟩]

#guard (solve (twice 14) 16384).map Prod.fst == some (some [])
#guard (solve (twice 16) 16384).map Prod.fst == some none
#guard (solve (twice 14) 0).isNone

#print axioms remaining_le
#print axioms entails
end No.IntegerRows

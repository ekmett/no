import Compare

/- A read supplies a power-of-two address, which doubles as the weight of
   a linear variable. Seven bounded ring equations select a set bit from
   a public or previously constrained mask, independent of its density. -/
namespace No.ReadMask

theorem divisor {x y d : Nat} (product : x*y = 2^d) :
    ∃ j ≤ d, x = 2^j := by
  induction d generalizing x y with
  | zero =>
    have : x = 1 := Nat.eq_one_of_mul_eq_one_right product
    exact ⟨0,Nat.le_refl _,this⟩
  | succ d ih =>
    rw [Nat.pow_succ] at product
    by_cases even : x % 2 = 0
    · have hx : x = (x/2)*2 := by omega
      rw [hx,Nat.mul_right_comm] at product
      obtain ⟨j,le,h⟩ := ih (Nat.mul_right_cancel (by decide) product)
      exact ⟨j+1, by omega,by rw [Nat.pow_succ,← h]; exact hx⟩
    · have hy : y = (y/2)*2 := by
        have e : x*y%2 = 2^d*2%2 := congrArg (· % 2) product
        rw [Nat.mul_mod,Nat.mul_mod_left] at e
        rw [show x % 2 = 1 by omega, Nat.one_mul] at e
        omega
      rw [hy,← Nat.mul_assoc] at product
      obtain ⟨j,le,h⟩ := ih (Nat.mul_right_cancel (by decide) product)
      exact ⟨j,by omega,h⟩

-- A selected bit has an odd quotient. The low remainder must be strictly
-- smaller than the address, even when it contains all the preceding bits.
theorem selection (d mask z : Nat) :
    (∃ w h lo slack, z*w = 2^d ∧ (h+h+1)*z + lo = mask ∧ lo+1+slack = z) ↔
    ∃ j ≤ d, z = 2^j ∧ mask.testBit j = true := by
  constructor
  · rintro ⟨w,h,lo,slack,power,word,bound⟩
    obtain ⟨j,le,rfl⟩ := divisor power
    refine ⟨j,le,rfl,?_⟩
    rw [← word,Nat.mul_comm,Nat.testBit_mul_two_pow_add_eq,Nat.testBit_lt_two_pow (by omega)]
    simp [show (h+h+1)%2=1 by omega]
  · rintro ⟨j,le,rfl,hit⟩
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at hit
    have low := Nat.mod_lt mask (Nat.two_pow_pos j)
    refine ⟨2^(d-j), mask / 2^j / 2, mask % 2^j, 2^j - mask%2^j - 1,?_,?_,by omega⟩
    · rw [Nat.mul_comm,Nat.pow_sub_mul_pow _ le]
    · rw [show mask / 2^j / 2 + mask / 2^j / 2 + 1 = mask / 2^j by omega,
          Nat.mul_comm,Nat.div_add_mod]

-- The nine variable slots at i contain z, its complementary factor,
-- high part, double, odd quotient, shifted quotient, low part, successor
-- and slack. The first slot is also the output consumed by the caller.
def gates (one cap mask i : Nat) : List Gate :=
  [.mul i (i+1) cap, .add (i+2) (i+2) (i+3), .add (i+3) one (i+4),
   .mul (i+4) i (i+5), .add (i+5) (i+6) mask,
   .add (i+6) one (i+7), .add (i+7) (i+8) i]

theorem read {v : Values} {one cap mask i d}
    (unit : v one = 1) (power : v cap = 2^d)
    (ok : Accept (gates one cap mask i) v) :
    ∃ j ≤ d, v i = 2^j ∧ (v mask).testBit j = true := by
  apply (selection d (v mask) (v i)).mp
  simp [gates,Accept,Gate.holds,unit,power] at ok
  obtain ⟨p,dbl,odd,prod,word,next,bound⟩ := ok
  refine ⟨v (i+1), v (i+2), v (i+6), v (i+8), p, ?_, ?_⟩
  · rw [dbl,odd,prod,word]
  · rw [next,bound]

def witness (d mask j : Nat) : List Nat :=
  let z := 2^j
  let q := mask / z
  let h := q / 2
  let lo := mask % z
  [z, 2^(d-j), h, h+h, q, q*z, lo, lo+1, z-lo-1]

-- For every admitted address the producer's nine cells satisfy the
-- circuit. Conversely a successful read fixes all nine cells, including
-- both slacks and the complementary factor.
theorem exact_read {v : Values} {one cap mask i d}
    (unit : v one = 1) (power : v cap = 2^d) :
    Accept (gates one cap mask i) v ↔
      ∃ j ≤ d, (v mask).testBit j = true ∧ Compare.Stores v i (witness d (v mask) j) := by
  constructor
  · intro ok
    obtain ⟨j,le,hz,hit⟩ := read unit power ok
    refine ⟨j,le,hit,?_⟩
    simp [gates,Accept,Gate.holds,unit,power,hz] at ok
    obtain ⟨p,dbl,odd,prod,word,next,bound⟩ := ok
    have w : v (i+1) = 2^(d-j) := by
      apply Nat.mul_left_cancel (Nat.two_pow_pos j)
      rw [p,Nat.mul_comm,Nat.pow_sub_mul_pow _ le]
    have q : v mask / 2^j = v (i+4) := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.add_mul,Nat.one_mul]; omega
    have r := Nat.div_add_mod (v mask) (2^j)
    rw [q,Nat.mul_comm] at r
    simp [Compare.Stores,witness,q,hz,w,Nat.add_assoc]
    omega
  · rintro ⟨j,le,hit,cells⟩
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at hit
    have low := Nat.mod_lt (v mask) (Nat.two_pow_pos j)
    simp [Compare.Stores,witness] at cells
    obtain ⟨a,b,c,dbl,q,t,r,next,slack⟩ := cells
    simp [gates,Accept,Gate.holds,unit,power,a,b,c,dbl,q,t,r,next,slack]
    rw [Nat.mul_comm,Nat.pow_sub_mul_pow _ le,Nat.mul_comm _ (2^j),Nat.div_add_mod]
    omega

-- A contiguous run is cheaper to check than a general sparse mask.
-- Its least bit is the rank offset, and d is the largest local rank.
def interval (lo d : Nat) := (2^(d+1)-1) * 2^lo

theorem interval_iff (lo d j : Nat) :
    (interval lo d).testBit j = true ↔ lo ≤ j ∧ j ≤ lo+d := by
  simp [interval,Nat.testBit_mul_two_pow]
  omega

theorem factors (d x y : Nat) :
    x*y = 2^d ↔ ∃ j ≤ d, x = 2^j ∧ y = 2^(d-j) := by
  constructor
  · intro h
    obtain ⟨j,le,rfl⟩ := divisor h
    refine ⟨j,le,rfl,Nat.mul_left_cancel (Nat.two_pow_pos j) ?_⟩
    rw [h,Nat.mul_comm,Nat.pow_sub_mul_pow _ le]
  · rintro ⟨j,le,rfl,rfl⟩
    rw [Nat.mul_comm,Nat.pow_sub_mul_pow _ le]

-- Gate the cap instead of the factors. The only inactive solution
-- is (1,1), so a disabled alternative cannot hide another address.
theorem activated {on : Nat} (bit : on = 0 ∨ on = 1) (d x y : Nat) :
    x*y = 1 + on*(2^d-1) ↔
      (on = 0 ∧ x = 1 ∧ y = 1) ∨
      (on = 1 ∧ ∃ j ≤ d, x = 2^j ∧ y = 2^(d-j)) := by
  rcases bit with rfl | rfl
  · simpa using factors 0 x y
  · have h : 1+(2^d-1) = 2^d := by have := Nat.two_pow_pos d; omega
    simp [h,factors]

open Record

-- Only sparse masks need a shared power. A contiguous run can use
-- its local offset, and a singleton needs no factor pair at all.
private def low (m : Nat) := (2^(m.log2+1)-m).log2

def bits (m : Nat) :=
  if m = interval (low m) (m.log2 - low m) then 0 else m.log2+1

-- The activation address is 1 for an unconditional read. Slot 2 is
-- reserved only when some sparse read requests a power of two.
structure Lookup (m on i : Nat) where
  slots : Slots
  rows : List Gate
  weight : Nat
  inputs : Nat → Option Nat → List Nat
  sound : ∀ {v : Values}, v 1 = 1 → (0 < bits m → ∃ d : Nat, v 2 = 2^d) →
    (∀ j k, slots[j]? = some (some k) → v (i+j) = k) →
    Accept rows v →
    (v on = 0 → v weight = 0) ∧
    (v on = 1 → ∃ j, v weight = 2^j ∧ m.testBit j = true)

private def sparse (m on i : Nat) (need : 0 < bits m) : Lookup m on i :=
  if h : on = 1 then
    ⟨some m :: List.replicate 9 none, gates 1 2 i (i+1),i+1,
      fun d rank => witness d m (rank.getD 0),by
        intro v unit required fixed pass
        obtain ⟨_,power⟩ := required need
        have mask : v i = m := fixed 0 _ rfl
        obtain ⟨j,_,hz,hit⟩ := read unit power pass
        rw [mask] at hit
        exact ⟨by simp [h,unit],fun _ => ⟨j,hz,hit⟩⟩⟩
  else
    ⟨some m :: List.replicate 13 none,
      [.add on (i+1) 1,.mul on i (i+2),.add (i+2) (i+1) (i+3)] ++
        gates 1 2 (i+3) (i+4) ++ [.mul on (i+4) (i+13)],i+13,
      fun d rank => match rank with
        | none => [1,0,1] ++ witness d 1 0 ++ [0]
        | some j => [0,m,m] ++ witness d m j ++ [2^j],by
        intro v unit required fixed pass
        obtain ⟨_,power⟩ := required need
        have mask : v i = m := fixed 0 _ rfl
        simp only [independent] at pass
        obtain ⟨⟨control,bit⟩,weight⟩ := pass
        simp [Accept,Gate.holds,unit,mask] at control weight
        constructor
        · intro off
          rw [← weight,off,Nat.zero_mul]
        · intro active
          rw [active,Nat.one_mul] at weight control
          obtain ⟨j,_,hz,hit⟩ := read unit power bit
          rw [show v (i+3) = m by omega] at hit
          exact ⟨j,weight.symm.trans hz,hit⟩⟩

-- A singleton has no rank choice. With a variable activation we
-- scale just the known weight. An unconditional read uses it directly.
private def singleton (lo on i : Nat) : Lookup (interval lo 0) on i :=
  if h : on = 1 then
    ⟨[some (2^lo)],[],i,fun _ _ => [],by
      intro v unit _ fixed _
      exact ⟨by simp [h,unit],fun _ => ⟨lo,fixed 0 _ rfl,(interval_iff ..).mpr (by omega)⟩⟩⟩
  else
    ⟨[some (2^lo),none],[.mul on i (i+1)],i+1,
      fun _ rank => [if rank.isSome then 2^lo else 0],by
        intro v _ _ fixed pass
        have scale : v i = 2^lo := fixed 0 _ rfl
        simp [Accept,Gate.holds,scale] at pass
        exact ⟨fun off => by rw [← pass,off,Nat.zero_mul],fun active =>
          ⟨lo,by rw [← pass,active,Nat.one_mul],(interval_iff ..).mpr (by omega)⟩⟩⟩

private def run (lo d on i : Nat) : Lookup (interval lo d) on i :=
  if h : on = 1 then
    ⟨[some (2^d),some (2^lo),none,none,none],
      [.mul (i+2) (i+3) i,.mul (i+1) (i+2) (i+4)],i+4,
      fun _ rank =>
        let j := rank.getD lo
        [2^(j-lo),2^(lo+d-j),2^j],by
        intro v unit _ fixed pass
        have cap : v i = 2^d := fixed 0 _ rfl
        have scale : v (i+1) = 2^lo := fixed 1 _ rfl
        simp [Accept,Gate.holds,cap,scale] at pass
        obtain ⟨j,le,hz,_⟩ := (factors ..).mp pass.1
        exact ⟨by simp [h,unit],fun _ =>
          ⟨lo+j,by rw [← pass.2,hz,Nat.pow_add],(interval_iff ..).mpr (by omega)⟩⟩⟩
  else
    ⟨[some (2^d-1),some (2^lo),none,none,none,none,none,none],
      [.mul on i (i+2),.add 1 (i+2) (i+3),.mul (i+4) (i+5) (i+3),
        .mul on (i+1) (i+6),.mul (i+6) (i+4) (i+7)],i+7,
      fun _ rank => match rank with
        | none => [0,1,1,1,0,0]
        | some j => [2^d-1,2^d,2^(j-lo),2^(lo+d-j),2^lo,2^j],by
        intro v unit _ fixed pass
        have cap : v i = 2^d-1 := fixed 0 _ rfl
        have scale : v (i+1) = 2^lo := fixed 1 _ rfl
        simp [Accept,Gate.holds,unit,cap,scale] at pass
        obtain ⟨x,y,prod,z,w⟩ := pass
        rw [← y,← x] at prod
        constructor
        · intro off
          rw [← w,← z,off,Nat.zero_mul,Nat.zero_mul]
        · intro active
          have act := (activated (Or.inr active) ..).mp prod
          obtain ⟨j,le,hz,_⟩ := (act.resolve_left (by simp [active])).2
          exact ⟨lo+j,by rw [← w,← z,active,Nat.one_mul,hz,Nat.pow_add],
            (interval_iff ..).mpr (by omega)⟩⟩

-- A run ending at h differs from the next power of two by exactly
-- its lowest bit. Reconstruct the mask before choosing the shortcut.
def lookup (m on i : Nat) : Lookup m on i :=
  let h := m.log2
  let lo := low m
  if valid : m = interval lo (h-lo) then
    match d : h-lo with
    | 0 => (valid.trans (congrArg (interval lo) d)).symm ▸ singleton lo on i
    | n+1 => (valid.trans (congrArg (interval lo) d)).symm ▸ run lo (n+1) on i
  else sparse m on i (by rw [bits,if_neg valid]; exact Nat.succ_pos _)

-- No set bit of a sparse mask is lost by using the maximum width.
-- The disabled branch reads bit zero of the unit at every width.
theorem covers {m j n : Nat} (sparse : 0 < bits m) (fit : bits m ≤ n)
    (hit : m.testBit j = true) : j ≤ n-1 := by
  unfold bits at sparse fit
  split at sparse
  · contradiction
  rename_i hole
  rw [if_neg hole] at fit
  apply Nat.le_of_not_gt
  intro outside
  have lt : m < 2^j := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow lt] at hit
  contradiction

-- A sufficient shared exponent leaves precisely the original ranks
-- and fixes all nine witness entries at each selected rank.
theorem sparse_exact {v : Values} {one cap mask i d}
    (unit : v one = 1) (power : v cap = 2^d)
    (sparse : 0 < bits (v mask)) (fit : bits (v mask) ≤ d+1) :
    Accept (gates one cap mask i) v ↔
      ∃ j, (v mask).testBit j = true ∧ Compare.Stores v i (witness d (v mask) j) := by
  rw [exact_read unit power]
  exact exists_congr fun j => ⟨And.right,fun ok => ⟨covers sparse fit ok.1,ok⟩⟩

-- A valid selected rank or an inactive read fixes the private words.
-- Supplying the corresponding physical cells suffices at any offset.
private def Complete {m on i : Nat} (q : Lookup m on i) : Prop :=
  ∀ {d : Nat} {rank : Option Nat}, m < 2^256 → d < 256 → bits m ≤ d+1 →
    (rank = none → on ≠ 1) → (∀ j, rank = some j → m.testBit j = true) →
    ∃ cells, Binds q.slots (q.inputs d rank) cells ∧
      (∀ n ∈ cells, n < 2^256) ∧
      ∀ v : Values, v 1 = 1 → (0 < bits m → v 2 = 2^d) →
        v on = (if rank.isSome then 1 else 0) → Compare.Stores v i cells →
        Accept q.rows v ∧ v q.weight = (rank.map (fun j => 2^j)).getD 0

private theorem variables (xs : List Nat) :
    Binds (List.replicate xs.length none) xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .variableSlot ih

private theorem variables_at {n : Nat} (xs : List Nat) (eq : xs.length = n) :
    Binds (List.replicate n none) xs xs := eq ▸ variables xs

private theorem power_fit {j : Nat} (h : j < 256) : 2^j < 2^256 :=
  Nat.pow_lt_pow_right (by decide) h

private theorem interval_bound {lo w : Nat} (small : interval lo w < 2^256) :
    lo+w < 256 := by
  have hit : (interval lo w).testBit (lo+w) = true := (interval_iff ..).mpr (by omega)
  apply Nat.lt_of_not_ge
  intro outside
  have lt := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) outside)
  rw [Nat.testBit_lt_two_pow lt] at hit
  contradiction

private theorem witness_fit {m j d : Nat} (small : m < 2^256) (exp : d < 256) (le : j ≤ d) :
    ∀ n ∈ witness d m j, n < 2^256 := by
  have := power_fit (show j < 256 by omega)
  have := power_fit (show d-j < 256 by omega)
  have := Nat.mod_lt m (Nat.two_pow_pos j)
  have := Nat.div_le_self m (2^j)
  have := Nat.div_mul_le_self m (2^j)
  simp [witness]
  omega

private theorem witness_ok {m j d mask i : Nat} {v : Values} (le : j ≤ d)
    (hit : m.testBit j = true) (unit : v 1 = 1) (power : v 2 = 2^d) (fixed : v mask = m)
    (cells : Compare.Stores v i (witness d m j)) :
    Accept (gates 1 2 mask i) v ∧ v i = 2^j := by
  refine ⟨(exact_read unit power).mpr ?_,cells.1⟩
  rw [fixed]
  exact ⟨j,le,hit,cells⟩

private theorem singleton_complete (lo on i : Nat) : Complete (singleton lo on i) := by
  intro d rank small _ _ off pick
  have scale := power_fit (show lo < 256 from interval_bound small)
  cases rank with
  | none =>
    rw [singleton,dif_neg (off rfl)]
    refine ⟨[2^lo,0],.constant (.variableSlot .nil),by simp [scale],?_⟩
    intro v _ _ active cells
    simp [Compare.Stores] at cells
    simp [Accept,Gate.holds,active,cells]
  | some j =>
    have eq := (interval_iff ..).mp (pick j rfl)
    obtain rfl : j = lo := by omega
    rw [singleton]
    split
    · refine ⟨[2^j],.constant .nil,by simp [scale],?_⟩
      intro v _ _ _ cells
      exact ⟨by simp [Accept],cells.1⟩
    · refine ⟨[2^j,2^j],.constant (.variableSlot .nil),by simp [scale],?_⟩
      intro v _ _ active cells
      simp [Compare.Stores] at cells
      simp [Accept,Gate.holds,active,cells]

private theorem run_complete (lo w on i : Nat) : Complete (run lo w on i) := by
  intro d rank small _ _ off pick
  have top := interval_bound small
  have scale := power_fit (show lo < 256 by omega)
  have cap := power_fit (show w < 256 by omega)
  have reduced : 2^w-1 < 2^256 := by omega
  cases rank with
  | none =>
    rw [run,dif_neg (off rfl)]
    refine ⟨[2^w-1,2^lo,0,1,1,1,0,0],.constant (.constant (variables [0,1,1,1,0,0])),
      by simp [reduced,scale],?_⟩
    intro v unit _ active cells
    simp [Compare.Stores] at cells
    simp [Accept,Gate.holds,active,unit,cells]
  | some j =>
    obtain ⟨lower,upper⟩ := (interval_iff ..).mp (pick j rfl)
    have left := power_fit (show j-lo < 256 by omega)
    have right := power_fit (show lo+w-j < 256 by omega)
    have select := power_fit (show j < 256 by omega)
    have mul : 2^(j-lo)*2^(lo+w-j) = 2^w := by
      rw [← Nat.pow_add,show j-lo+(lo+w-j) = w by omega]
    have lift : 2^lo*2^(j-lo) = 2^j := by
      rw [Nat.mul_comm,Nat.pow_sub_mul_pow _ lower]
    rw [run]
    split
    · refine ⟨[2^w,2^lo,2^(j-lo),2^(lo+w-j),2^j],
        .constant (.constant (variables [2^(j-lo),2^(lo+w-j),2^j])),
        by simp [cap,scale,left,right,select],?_⟩
      intro v _ _ _ cells
      simp [Compare.Stores] at cells
      simp [Accept,Gate.holds,cells,mul,lift]
    · refine ⟨[2^w-1,2^lo,2^w-1,2^w,2^(j-lo),2^(lo+w-j),2^lo,2^j],
        .constant (.constant (variables [2^w-1,2^w,2^(j-lo),2^(lo+w-j),2^lo,2^j])),
        by simp [reduced,cap,scale,left,right,select],?_⟩
      intro v unit _ active cells
      have one : 1+(2^w-1) = 2^w := by have := Nat.two_pow_pos w; omega
      simp [Compare.Stores] at cells
      simp [Accept,Gate.holds,cells,active,unit,mul,lift,one]

private theorem sparse_complete (m on i : Nat) (need : 0 < bits m) :
    Complete (sparse m on i need) := by
  intro d rank small exp fit off pick
  cases rank with
  | none =>
    rw [sparse,dif_neg (off rfl)]
    have fits := witness_fit (m:=1) (j:=0) (by decide) exp (Nat.zero_le d)
    refine ⟨m :: ([1,0,1] ++ witness d 1 0 ++ [0]),
      .constant (variables_at ([1,0,1] ++ witness d 1 0 ++ [0]) (by simp [witness])),?_,?_⟩
    · simp only [List.forall_mem_cons,List.forall_mem_append]
      exact ⟨small,⟨by decide,fits⟩,by decide⟩
    intro v unit power active cells
    change Compare.Stores v i (m::1::0::1::(witness d 1 0 ++ [0])) at cells
    simp only [Compare.Stores,Compare.stores_append] at cells
    obtain ⟨mask,x,y,z,ws,last,_⟩ := cells
    have ok := witness_ok (Nat.zero_le d) (by decide) unit (power need) z ws
    change v (i+13) = 0 at last
    simp only [independent]
    exact ⟨⟨⟨by simp [Accept,Gate.holds,unit,active,x,y,z],ok.1⟩,
      by simp [Accept,Gate.holds,active,last]⟩,last⟩
  | some j =>
    have hit := pick j rfl
    have le : j ≤ d := by simpa using covers need fit hit
    have fits := witness_fit small exp le
    rw [sparse]
    split
    · refine ⟨m :: witness d m j,.constant (variables_at (witness d m j) (by simp [witness])),
        List.forall_mem_cons.mpr ⟨small,fits⟩,?_⟩
      intro v unit power _ cells
      exact witness_ok le hit unit (power need) cells.1 cells.2
    · refine ⟨m :: ([0,m,m] ++ witness d m j ++ [2^j]),
        .constant (variables_at ([0,m,m] ++ witness d m j ++ [2^j]) (by simp [witness])),?_,?_⟩
      · have bound := power_fit (show j < 256 by omega)
        simp only [List.forall_mem_cons,List.forall_mem_append]
        exact ⟨small,⟨by simp [small],fits⟩,by simp [bound]⟩
      intro v unit power active cells
      change Compare.Stores v i (m::0::m::m::(witness d m j ++ [2^j])) at cells
      simp only [Compare.Stores,Compare.stores_append] at cells
      obtain ⟨mask,x,y,z,ws,last,_⟩ := cells
      have ok := witness_ok le hit unit (power need) z ws
      change v (i+13) = 2^j at last
      simp only [independent]
      exact ⟨⟨⟨by simp [Accept,Gate.holds,unit,active,mask,x,y,z],ok.1⟩,
        by simp [Accept,Gate.holds,active,ok.2,last]⟩,last⟩

private theorem transport {m n on i : Nat} {q : Lookup n on i}
    (eq : m = n) (ok : Complete q) : Complete (eq.symm ▸ q : Lookup m on i) := by
  subst n
  exact ok

private theorem complete (m on i : Nat) : Complete (lookup m on i) := by
  unfold lookup
  dsimp only
  split
  · rename_i valid
    split
    · rename_i eq
      exact transport (valid.trans (congrArg (interval (low m)) eq)) (singleton_complete _ _ _)
    · rename_i _ eq
      exact transport (valid.trans (congrArg (interval (low m)) eq)) (run_complete _ _ _ _)
  · exact sparse_complete _ _ _ _

theorem lookup_complete {m on i d : Nat} {rank : Option Nat}
    (small : m < 2^256) (exp : d < 256) (fit : bits m ≤ d+1)
    (off : rank = none → on ≠ 1)
    (pick : ∀ j, rank = some j → m.testBit j = true) :
    let q := lookup m on i
    ∃ cells, Record.Binds q.slots (q.inputs d rank) cells ∧
      (∀ n ∈ cells, n < 2^256) ∧
      ∀ v : Values, v 1 = 1 → (0 < bits m → v 2 = 2^d) →
        v on = (if rank.isSome then 1 else 0) → Compare.Stores v i cells →
        Accept q.rows v ∧ v q.weight = (rank.map (fun j => 2^j)).getD 0 :=
  complete m on i small exp fit off pick

#print axioms lookup_complete

private def checked (m on d : Nat) (rank : Option Nat) : Bool :=
  let q := lookup m on 3
  let p : Plan := ⟨256,some 0 :: some 1 :: some (2^d) :: q.slots,q.rows⟩
  Record.check p (q.inputs d rank)

#guard bits 5 == 3 && bits 3 == 0 && bits (2^255) == 0
#guard checked 5 0 2 none && checked 0 0 0 none && !checked 0 1 0 (some 0)
#guard checked 5 1 2 (some 2) && !checked 5 1 2 (some 1) && !checked 5 1 1 (some 2)
#guard bits (2^255+1) == 256 && checked (2^255+1) 1 255 (some 255)

#print axioms covers
#print axioms sparse_exact
#print axioms interval_iff
#print axioms factors
#print axioms activated
#print axioms lookup

#print axioms selection
#print axioms read
#print axioms exact_read
end No.ReadMask

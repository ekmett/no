import ResidualExpansion

/- Only the optional branch sees a candidate. The comparison's local cap
   depends solely on the surviving columns and the two observations. -/
namespace No.Separator.Forms

variable {Q : Type}
abbrev Compare (Q : Type) := Q → Rows → Nat → Attempt Bool

def SoundComparison (g : Input) (q : Walk Q) (compare : Compare Q) : Prop :=
  ∀ cache, q.ready cache → ∀ rows : Rows, (∀ p ∈ rows.columns, p.2 ≠ (0,0)) →
    ∀ n, Paid n (compare cache rows n) (fun verdict => verdict = true →
      ∀ {h v}, Valid h g v → ¬ rows.Holds (signed v))

structure Report where
  expansion : Credit
  support : Nat
  compared : Nat
  verdict : Option Bool

def Report.remaining (r : Report) := r.expansion.remaining - r.compared

def compareRows (compare : Compare Q) (exp : Outcome (Rows × Q)) : Report :=
  let c := exp.credit
  match exp.answer with
  | none => ⟨c,0,0,none⟩
  | some (rows,cache) =>
    let size := rows.columns.length
    let budget := min (16*(size+2)) c.remaining
    let result := compare cache rows budget
    ⟨c,size,budget - balance result,result.toOption.map Prod.fst⟩

structure Candidate where
  first : Nat
  last : Nat
  chargedVertices : Nat

def probe (g : Input) (q : Walk Q) (initial : Q) (compare : Compare Q)
    (candidate : Candidate) : Report :=
  compareRows compare (expand g q initial candidate.first candidate.last (16*candidate.chargedVertices))

structure Certified (g : Input) (n : Nat) (r : Report) : Prop where
  funded : Funded n r.expansion
  unique : r.expansion.writers.Nodup
  localBound : r.compared ≤ 16*(r.support+2)
  exactBill : r.remaining + r.expansion.rowWork + r.expansion.unitWork + r.compared = n
  reject : r.verdict = some true → ∀ {h v}, ¬ Valid h g v

variable {g : Input} {q : Walk Q} {initial : Q} {compare : Compare Q}

theorem probe_ok (ord : Ordered g) (walk : Reliable g q) (ready : q.ready initial)
    (sound : SoundComparison g q compare) (candidate : Candidate) :
    Certified g (16*candidate.chargedVertices) (probe g q initial compare candidate) := by
  have checked := expand_ok ord walk ready candidate.first candidate.last (16*candidate.chargedVertices)
  rw [probe]
  generalize expand g q initial candidate.first candidate.last (16*candidate.chargedVertices) = exp at *
  have funded := checked.cost
  have once : exp.credit.writers.Nodup := funded.once.imp (fun lt => Nat.ne_of_lt lt)
  have total := funded.global
  unfold compareRows
  dsimp only
  cases hit : exp.answer with
  | none =>
    exact ⟨funded,once,Nat.zero_le _,by simpa [Report.remaining] using total,fun eq => nomatch eq⟩
  | some result =>
    obtain ⟨rows,cache⟩ := result
    obtain ⟨live,compact,holds⟩ := checked.success hit
    have tested := sound cache live rows compact (min (16*(rows.columns.length+2)) exp.credit.remaining)
    refine ⟨funded,once,?_,?_,?_⟩
    · dsimp only;omega
    · unfold Report.remaining;dsimp only;omega
    · intro rejected h v ok
      dsimp only at rejected
      cases call : compare cache rows (min (16*(rows.columns.length+2)) exp.credit.remaining) with
      | error _ => rw [call] at rejected;contradiction
      | ok out =>
        obtain ⟨verdict,left⟩ := out
        rw [call] at rejected
        exact tested.done call (Option.some.inj rejected) ok (holds ok)

-- The result is only a veto. An inactive candidate does not invoke the
-- walk or comparison. All other cases return the unchanged fallback.
def veto {α : Type} (empty fallback : α) (g : Input) (q : Walk Q) (initial : Q)
    (compare : Compare Q) : Option Candidate → α
  | none => fallback
  | some trial =>
    if (probe g q initial compare trial).verdict = some true then empty else fallback

theorem inactive {α : Type} (empty fallback : α) :
    veto empty fallback g q initial compare none = fallback := rfl

theorem preserve {α : Type} (empty fallback : α) (ord : Ordered g) (walk : Reliable g q)
    (ready : q.ready initial) (sound : SoundComparison g q compare) {h v}
    (witness : Valid h g v) (candidate : Option Candidate) :
    veto empty fallback g q initial compare candidate = fallback := by
  cases candidate with
  | none => rfl
  | some trial =>
    exact if_neg (fun hit => (probe_ok ord walk ready sound trial).reject hit witness)

def capped (first last size vertexLimit : Nat) : Candidate := ⟨first,last,min size vertexLimit⟩

theorem capped_work {Q : Type} {g : Input} {q : Walk Q} {initial : Q} {compare : Compare Q}
    (ord : Ordered g) (walk : Reliable g q) (ready : q.ready initial)
    (sound : SoundComparison g q compare) (first last size vertexLimit : Nat) :
    let r := probe g q initial compare (capped first last size vertexLimit)
    r.expansion.rowWork + r.expansion.unitWork + r.compared ≤ min (16*size) (16*vertexLimit) := by
  have bill := (probe_ok ord walk ready sound (capped first last size vertexLimit)).exactBill
  change _ = 16 * min size vertexLimit at bill
  dsimp only
  omega

#print axioms probe_ok
#print axioms capped_work
end No.Separator.Forms

/- The first operand is nonnegative. The second must admit a signed
   absolute value before the remainder loop spends any credit. -/
namespace No.Separator.Forms

private def gcdCost (a b : Nat) : Nat :=
  if b = 0 then 0 else 1 + gcdCost b (a%b)
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)

private def euclid : Nat → Nat → Nat → Attempt Int
  | a,0,n => .ok (a,n)
  | _,_+1,0 => .error 0
  | a,b+1,n+1 => euclid (b+1) (a%(b+1)) n

private theorem paid (a b n : Nat) :
    euclid a b n = if gcdCost a b ≤ n then .ok (a.gcd b,n-gcdCost a b) else .error 0 := by
  induction n generalizing a b with
  | zero => cases b <;> rw [gcdCost] <;> simp [euclid]
  | succ n ih =>
    cases b with
    | zero => rw [gcdCost]; simp [euclid]
    | succ b =>
      have eq : Nat.gcd (b+1) (a%(b+1)) = a.gcd (b+1) := by
        rw [Nat.gcd_comm a,Nat.gcd_rec (b+1) a,Nat.gcd_comm]
      rw [euclid,ih,gcdCost.eq_def a (b+1),if_neg (Nat.succ_ne_zero b),eq]
      split <;> split <;> first | omega | congr 2 <;> omega

private def gcd (x y : Int) (credit : Nat) : Attempt Int :=
  if y.natAbs < 2^127 then euclid x.toNat y.natAbs credit else .error credit

variable {x y g : Int} {credit left : Nat}

private theorem gcd_eq (hx : 0 ≤ x) (y : Int) (credit : Nat) :
    gcd x y credit =
      if y.natAbs < 2^127 then
        let cost := gcdCost x.natAbs y.natAbs
        if cost ≤ credit then .ok (Int.gcd x y,credit-cost) else .error 0
      else .error credit := by
  rw [gcd,paid,show x.toNat = x.natAbs by omega]
  rfl

private theorem gcd_le (x y : Int) (credit : Nat) : balance (gcd x y credit) ≤ credit := by
  rw [gcd,paid]
  split <;> try split <;> simp [balance]
  exact Nat.le_refl _

private theorem gcd_ok (hx : 0 ≤ x) (hit : gcd x y credit = .ok (g,left)) :
    g = (Int.gcd x y : Int) := by
  rw [gcd_eq hx] at hit
  split at hit <;> try contradiction
  dsimp only at hit
  split at hit <;> cases hit
  rfl

private def nonzeroRem (x d : Int) : Option Bool :=
  if 0 < d then some (decide (x.tmod d ≠ 0)) else none

private theorem nonzeroRem_ok {d : Int} (hit : nonzeroRem x d = some true) : ¬ d ∣ x := by
  rw [Int.dvd_iff_tmod_eq_zero]
  unfold nonzeroRem at hit
  split at hit <;> simp_all

#print axioms gcd_eq
end No.Separator.Forms

/- The comparison reads an optional interval per terminal. Only the
   proportional part can be used without an interval. Shared terms are
   tracked by their integral sum and its common divisor. -/
namespace No.Separator.Forms
namespace Projection

def fits (z : Int) : Prop := -2^127 ≤ z ∧ z < 2^127
instance (z : Int) : Decidable (fits z) := inferInstanceAs (Decidable (_ ∧ _))

-- The first argument is already nonnegative in every reachable call.
-- This check also handles an overflowing absolute value on that side.
private def stride (a b : Int) (n : Nat) : Attempt Int :=
  if 0 ≤ a ∧ a < 2^127 then gcd a b n else .error n

private theorem stride_ok (a b : Int) (n : Nat) :
    Paid n (stride a b n) (fun d => d = (Int.gcd a b : Int)) := by
  unfold stride
  split
  · next h => exact ⟨gcd_le ..,gcd_ok h.1⟩
  · exact declined ..

private theorem multiple {d x : Int} (h : d ∣ x) (y : Int) : d ∣ x*y := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨z*y,Int.mul_assoc ..⟩

structure Rest where
  lo : Int
  hi : Int
  offset : Int
  divisor : Int

def Rest.fresh (x : Int) : Rest := ⟨x,x,x,0⟩

def Rest.contains (r : Rest) (z : Int) : Prop :=
  r.lo ≤ z ∧ z ≤ r.hi ∧ r.divisor ∣ z - r.offset

private theorem fresh_ok (x : Int) : (Rest.fresh x).contains x := by
  simp [Rest.contains,Rest.fresh]

-- The zero coefficient is skipped by the caller in the Rust loop.
private def extend (r : Rest) (k lo hi : Int) (n : Nat) : Attempt Rest :=
  if k = 0 then .ok (r,n) else
  debit n 4 fun left =>
    let a := k*lo
    let b := k*hi
    let lower := r.lo + min a b
    let upper := r.hi + max a b
    if fits a ∧ fits b ∧ fits lower ∧ fits upper then
      if lo = hi then
        if fits (r.offset+a) then .ok (⟨lower,upper,r.offset+a,r.divisor⟩,left)
        else .error left
      else chain (stride r.divisor k left) fun d rest =>
        .ok (⟨lower,upper,r.offset,d⟩,rest)
    else .error left

private theorem interval {lo hi x : Int} (l : lo ≤ x) (h : x ≤ hi) (k : Int) :
    min (k*lo) (k*hi) ≤ k*x ∧ k*x ≤ max (k*lo) (k*hi) := by
  by_cases pos : 0 ≤ k
  · have := Int.mul_le_mul_of_nonneg_left l pos
    have := Int.mul_le_mul_of_nonneg_left h pos
    omega
  · have := Int.mul_le_mul_of_nonpos_left (a:=k) (by omega) l
    have := Int.mul_le_mul_of_nonpos_left (a:=k) (by omega) h
    omega

private theorem extend_ok (r : Rest) (k lo hi : Int) (n : Nat) :
    Paid n (extend r k lo hi n)
      (fun t => ∀ {z x}, r.contains z → lo ≤ x → x ≤ hi → t.contains (z+k*x)) := by
  unfold extend
  split
  · next zero => exact delivered _ (fun h _ _ => by simpa [zero] using h)
  apply debit_ok
  intro left _
  dsimp only
  split
  · split
    · split
      · apply delivered
        intro z x old l h
        have eq : x = lo := by omega
        subst x
        obtain ⟨low,high,residue⟩ := old
        refine ⟨by dsimp;omega,by dsimp;omega,?_⟩
        dsimp only
        rwa [show z+k*lo-(r.offset+k*lo) = z-r.offset by omega]
      · exact declined ..
    · refine (stride_ok ..).thenDo ?_
      rintro d rfl rest _
      apply delivered
      intro z x old l h
      obtain ⟨low,high,residue⟩ := old
      obtain ⟨il,ih⟩ := interval l h k
      refine ⟨by dsimp;omega,by dsimp;omega,?_⟩
      exact (show z+k*x-r.offset = z-r.offset+k*x by omega).symm ▸
        Int.dvd_add (Int.dvd_trans (Int.gcd_dvd_left ..) residue)
          (multiple (Int.gcd_dvd_right ..) x)
  · exact declined ..

def pull (r : Rest) (k : Int) : Option Pair :=
  let lo := if k < 0 then r.lo else -r.hi
  let hi := if k < 0 then r.hi else -r.lo
  let d : Int := k.natAbs
  if fits lo ∧ fits hi ∧ 0 < d ∧ fits d then
    some (lo/d + (if lo%d = 0 then 0 else 1),hi/d)
  else none

private theorem ceil_le {lo d t : Int} (pos : 0 < d) (bound : lo ≤ t*d) :
    lo/d + (if lo%d = 0 then 0 else 1) ≤ t := by
  split
  · have := Int.ediv_le_of_le_mul pos bound;omega
  · have lt : lo < t*d := by
      apply Classical.byContradiction
      intro fail
      have eq : lo = t*d := by omega
      have zero : lo%d = 0 := by rw [eq,Int.mul_emod_left]
      contradiction
    have := Int.ediv_lt_of_lt_mul pos lt;omega

theorem pull_ok {r : Rest} {k t z : Int} {i : Pair} (hit : pull r k = some i)
    (inRest : r.contains z) (eq : k*t+z = 0) : i.1 ≤ t ∧ t ≤ i.2 := by
  obtain ⟨lo,hi,_⟩ := inRest
  have span : (if k < 0 then r.lo else -r.hi) ≤ t*(k.natAbs : Int) ∧
      t*(k.natAbs : Int) ≤ (if k < 0 then r.hi else -r.lo) := by
    split
    · rw [show (k.natAbs : Int) = -k by omega,Int.mul_neg,Int.mul_comm];omega
    · rw [show (k.natAbs : Int) = k by omega,Int.mul_comm];omega
  unfold pull at hit
  dsimp only at hit
  generalize (if k < 0 then r.lo else -r.hi) = l at span hit
  generalize (if k < 0 then r.hi else -r.lo) = u at span hit
  split at hit <;> try contradiction
  next ok =>
    cases hit
    exact ⟨ceil_le ok.2.2.1 span.1,(Int.le_ediv_iff_mul_le ok.2.2.1).mpr span.2⟩

private def solves (r : Rest) (k t : Int) := ∃ z, r.contains z ∧ k*t+z = 0

private def offsetTest (r : Rest) (k : Int) (n : Nat) : Attempt Bool :=
  chain (stride r.divisor k n) fun d left =>
    match nonzeroRem r.offset d with
    | none => .error left
    | some b => .ok (b,left)

private theorem offset_ok (r : Rest) (k : Int) (n : Nat) :
    Paid n (offsetTest r k n) (fun b => ∀ {t}, solves r k t → b ≠ true) := by
  refine (stride_ok ..).thenDo ?_
  rintro d rfl left _
  split
  · exact declined ..
  · next b rem =>
    apply delivered
    rintro t ⟨z,⟨_,_,res⟩,eq⟩ rfl
    apply nonzeroRem_ok rem
    have a := Int.dvd_trans (Int.gcd_dvd_left r.divisor k) res
    have b := multiple (Int.gcd_dvd_right r.divisor k) t
    have zdiv : (Int.gcd r.divisor k : Int) ∣ z := by
      rw [show z = -(k*t) by omega,Int.dvd_neg];exact b
    simpa only [show z-(z-r.offset) = r.offset by omega] using Int.dvd_sub zdiv a

private def cross (x y : Rest) (k l : Int) (n : Nat) : Attempt Bool :=
  let a := (l.natAbs : Int) * x.divisor
  let b := k * y.divisor
  if fits l.natAbs ∧ fits a ∧ fits b then
    chain (stride a b n) fun d left =>
      if d ≤ 1 then .ok (false,left) else
      let u := l*x.offset
      let v := k*y.offset
      if fits u ∧ fits v ∧ fits (u-v) then
        match nonzeroRem (u-v) d with
        | none => .error left
        | some bad => .ok (bad,left)
      else .error left
  else .error n

private def joint (x y : Rest) (k l : Int) (b : Bool) :=
  ∀ {t}, solves x k t → solves y l t → b ≠ true

private theorem eliminate {x y : Rest} {k l d t : Int} (sx : solves x k t)
    (sy : solves y l t) (left : d ∣ (l.natAbs : Int)*x.divisor) (right : d ∣ k*y.divisor) :
    d ∣ l*x.offset-k*y.offset := by
  have left' : d ∣ l*x.divisor := by
    by_cases pos : 0 ≤ l
    · rwa [Int.natAbs_of_nonneg pos] at left
    · rwa [show (l.natAbs : Int) = -l by omega,Int.neg_mul,Int.dvd_neg] at left
  obtain ⟨a,⟨_,_,⟨u,hu⟩⟩,ha⟩ := sx
  obtain ⟨b,⟨_,_,⟨v,hv⟩⟩,hb⟩ := sy
  have eq : l*x.offset-k*y.offset = (k*y.divisor)*v-(l*x.divisor)*u := by
    have := congrArg (l * ·) hu
    have := congrArg (k * ·) hv
    have := congrArg (l * ·) ha
    have := congrArg (k * ·) hb
    grind
  rw [eq]
  exact Int.dvd_sub (multiple right _) (multiple left' _)

private theorem cross_ok (x y : Rest) (k l : Int) (n : Nat) :
    Paid n (cross x y k l n) (joint x y k l) := by
  unfold cross
  dsimp only
  split
  · refine (stride_ok ..).thenDo ?_
    rintro d rfl left _
    split
    · exact delivered _ (fun _ _ => Bool.false_ne_true)
    split
    · split
      · exact declined ..
      · next b rem =>
        apply delivered
        rintro t sx sy rfl
        exact nonzeroRem_ok rem (eliminate sx sy (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..))
    · exact declined ..
  · exact declined ..

private def finish (x y : Rest) (k l : Int) (n : Nat) : Attempt Bool :=
  debit n 14 fun left =>
    if fits k ∧ fits l then
      match pull x k, pull y l with
      | some (xl,xh),some (yl,yh) =>
        if max xl yl > min xh yh then .ok (true,left) else
        debit left 8 fun rest =>
          chain (offsetTest x k rest) fun first a =>
            if first then .ok (true,a) else
            chain (offsetTest y l a) fun second b =>
              if second then .ok (true,b) else cross x y k l b
      | _,_ => .error left
    else .error left

private theorem finish_ok (x y : Rest) (k l : Int) (n : Nat) :
    Paid n (finish x y k l n) (joint x y k l) := by
  apply debit_ok
  intro left _
  split
  · split
    · next xl xh yl yh first second =>
      split
      · apply delivered
        rintro t ⟨a,ha,ea⟩ ⟨b,hb,eb⟩ _
        have sx := pull_ok first ha ea
        have sy := pull_ok second hb eb
        dsimp only at sx sy
        omega
      apply debit_ok
      intro rest _
      refine (offset_ok ..).thenDo ?_
      intro one ok a _
      split
      · next bad => exact delivered _ (fun sx _ _ => ok sx bad)
      refine (offset_ok ..).thenDo ?_
      intro two good b _
      split
      · next bad => exact delivered _ (fun _ sy _ => good sy bad)
      · exact cross_ok ..
    · exact declined ..
  · exact declined ..

structure Acc where
  pivot : Option Pair
  scale : Int
  x : Rest
  y : Rest

def Acc.initial (p : Pair) : Acc := ⟨none,0,.fresh p.1,.fresh p.2⟩

-- m is the common integer contribution before division by the gcd
-- of all accepted ratios. The proof never allocates a vector of ratios.
def Represents (s : Acc) (p : Pair) :=
  ∃ m z w : Int, s.scale ∣ m ∧ (s.pivot = none → m = 0) ∧
    s.x.contains z ∧ s.y.contains w ∧
    p = plus (scaled (s.pivot.getD (0,0)) m) (z,w)

private theorem initial_ok (p : Pair) : Represents (.initial p) p :=
  ⟨0,p.1,p.2,⟨0,rfl⟩,fun _ => rfl,fresh_ok _,fresh_ok _,by simp [Acc.initial]⟩

private def normalize (s : Acc) (a b : Int) (n : Nat) : Attempt Acc :=
  match s.pivot with
  | some _ => .ok (s,n)
  | none => chain (stride a.natAbs b n) fun d left =>
    if 0 < d then .ok ({s with pivot := some (a.tdiv d,b.tdiv d)},left)
    else .error left

-- The first shared column chooses its exact signed gcd direction.
theorem normalized {a b : Int} (nz : a ≠ 0) :
    let d : Int := Int.gcd (a.natAbs : Int) b
    0 < d ∧ scaled (a.tdiv d,b.tdiv d) d = (a,b) := by
  let d : Int := Int.gcd (a.natAbs : Int) b
  have pos : 0 < d := by
    have := Int.gcd_pos_of_ne_zero_left b (a:=(a.natAbs : Int)) (by omega)
    unfold d;omega
  have divide (x : Int) (div : d ∣ x) : x.tdiv d*d = x := by
    obtain ⟨y,rfl⟩ := div
    rw [Int.mul_tdiv_cancel_left _ (by omega),Int.mul_comm]
  exact ⟨pos,Prod.ext (divide _ (Int.dvd_natAbs.mp (Int.gcd_dvd_left ..)))
    (divide _ (Int.gcd_dvd_right ..))⟩

private theorem normalize_ok (s : Acc) (a b : Int) (n : Nat) :
    Paid n (normalize s a b n) (fun t => ∀ {p}, Represents s p → Represents t p) := by
  rw [normalize]
  split
  · exact delivered _ (fun h => h)
  · next empty =>
    refine (stride_ok ..).thenDo ?_
    intro d _ left _
    split
    · apply delivered
      rintro p ⟨m,z,w,h,free,lo,hi,eq⟩
      have := free empty
      subst m
      exact ⟨0,z,w,h,fun _ => rfl,lo,hi,by simpa [scaled,plus] using eq⟩
    · exact declined ..

-- The right multiply is attempted only when the left product matched.
-- A non-collinear column stays in the rests. Overflow always declines.
private def classify (s : Acc) (a b : Int) (n : Nat) : Attempt (Acc × Bool) :=
  match s.pivot with
  | none => .error n
  | some (x,y) =>
    if x = 0 ∨ (a = -2^127 ∧ x = -1) then .error n else
    let ratio := a.tdiv x
    if fits (x*ratio) then
      if x*ratio = a then
        if fits (y*ratio) then
          if y*ratio = b then
            chain (stride s.scale ratio n) fun d left => .ok (({s with scale := d},true),left)
          else .ok ((s,false),n)
        else .error n
      else .ok ((s,false),n)
    else .error n

private def Grouped (s : Acc) (a b : Int) (out : Acc × Bool) :=
  ∀ {p}, Represents s p → ∀ v, Represents out.1
    (if out.2 then plus p (scaled (a,b) v) else p)

private theorem classify_ok (s : Acc) (a b : Int) (n : Nat) :
    Paid n (classify s a b n) (Grouped s a b) := by
  rw [classify]
  split
  · exact declined ..
  · next x y pivot =>
    split
    · exact declined ..
    dsimp only
    have keep : Grouped s a b (s,false) := fun rep _ => rep
    split
    · split
      · next hx =>
        split
        · split
          · next hy =>
            refine (stride_ok ..).thenDo ?_
            rintro d rfl left _
            apply delivered
            rintro p ⟨m,z,w,div,_,lo,hi,rfl⟩ v
            have add := Int.dvd_add (Int.dvd_trans (Int.gcd_dvd_left s.scale (a.tdiv x)) div)
              (multiple (Int.gcd_dvd_right s.scale (a.tdiv x)) v)
            refine ⟨m+(a.tdiv x)*v,z,w,add,by simp [pivot],lo,hi,?_⟩
            simp only [pivot,Option.getD_some,plus,scaled,if_true,Prod.mk.injEq]
            rw [Int.mul_add,Int.mul_add,← Int.mul_assoc x (a.tdiv x),
              ← Int.mul_assoc y (a.tdiv x),hx,hy]
            omega
          · exact delivered _ keep
        · exact declined ..
      · exact delivered _ keep
    · exact declined ..

theorem primitive {a b : Int} (nz : a ≠ 0) :
    let d : Int := Int.gcd (a.natAbs : Int) b
    Int.gcd (a.tdiv d) (b.tdiv d) = 1 := by
  let d : Int := Int.gcd (a.natAbs : Int) b
  have pos : 0 < d := (normalized (b:=b) nz).1
  have left : a.tdiv d*d = a := congrArg Prod.fst (normalized (b:=b) nz).2
  have right : b.tdiv d*d = b := congrArg Prod.snd (normalized (b:=b) nz).2
  have law := Int.gcd_mul_right (a.tdiv d) d (b.tdiv d)
  rw [left,right] at law
  have same : d.natAbs = Int.gcd a b := by simp [d,Int.gcd]
  apply Nat.eq_of_mul_eq_mul_left (n:=d.natAbs) (by omega)
  rw [Nat.mul_one,Nat.mul_comm,←law,same]

private def select (s : Acc) (a b : Int) (bounds : Option Pair) (n : Nat) : Attempt (Acc × Bool) :=
  if a ≠ 0 ∧ b ≠ 0 ∧ ¬ bounds.any (fun p => p.1 == p.2) then
    chain (normalize s a b n) fun t left => classify t a b left
  else .ok ((s,false),n)

private theorem select_ok (s : Acc) (a b : Int) (bounds : Option Pair) (n : Nat) :
    Paid n (select s a b bounds n) (Grouped s a b) := by
  rw [select]
  split
  · refine (normalize_ok ..).thenDo ?_
    intro t kept left _
    exact (classify_ok ..).relax (Nat.le_refl _) (fun _ move {_} rep => move (kept rep))
  · exact delivered _ (fun rep _ => rep)

-- The outer error is uncertainty. A successful none here denotes an
-- already crossed interval, which is impossible for any valid witness.
private def column (s : Acc) (a b : Int) (bounds : Option Pair) (n : Nat) : Attempt (Option Acc) :=
  chain (select s a b bounds n) fun (t,grouped) rest =>
    if grouped then .ok (some t,rest) else
    match bounds with
    | none => .error rest
    | some (lo,hi) =>
      if lo > hi then .ok (none,rest) else
      chain (extend t.x a lo hi rest) fun x budget =>
        chain (extend t.y b lo hi budget) fun y final =>
          .ok (some {t with x,y},final)

def Within (bounds : Option Pair) (v : Int) :=
  ∀ {lo hi}, bounds = some (lo,hi) → lo ≤ v ∧ v ≤ hi

private theorem column_ok (s : Acc) (a b : Int) (bounds : Option Pair) (n : Nat) :
    Paid n (column s a b bounds n) (fun out =>
      ∀ {p v}, Represents s p → Within bounds v →
        ∃ t, out = some t ∧ Represents t (plus p (scaled (a,b) v))) := by
  refine (select_ok ..).thenDo ?_
  rintro ⟨t,flag⟩ move rest _
  cases flag with
  | true => exact delivered _ (fun rep _ => ⟨t,rfl,move rep _⟩)
  | false =>
    simp only [Bool.false_eq_true,if_false]
    cases bounds with
    | none => exact declined ..
    | some range =>
      obtain ⟨lo,hi⟩ := range
      dsimp only
      split
      · apply delivered
        intro p v _ within
        have := within rfl
        omega
      · refine (extend_ok ..).thenDo ?_
        intro x xok budget _
        refine (extend_ok ..).thenDo ?_
        intro y yok final _
        apply delivered
        intro p v rep within
        have kept : Represents t p := move rep v
        obtain ⟨m,z,w,div,free,l,h,rfl⟩ := kept
        obtain ⟨lower,upper⟩ := within rfl
        exact ⟨_,rfl,m,z+a*v,w+b*v,div,free,xok l lower upper,yok h lower upper,
          by simp [plus,scaled,Int.add_assoc]⟩

private def conclude (s : Acc) (n : Nat) : Attempt Bool :=
  match s.pivot with
  | none => .ok (false,n)
  | some (a,b) => finish s.x s.y (a*s.scale) (b*s.scale) n

private theorem conclude_ok (s : Acc) (n : Nat) :
    Paid n (conclude s n) (fun b => Represents s (0,0) → b ≠ true) := by
  rw [conclude]
  split
  · exact delivered _ (fun _ => Bool.false_ne_true)
  · next a b pivot =>
    apply (finish_ok ..).relax (Nat.le_refl _)
    rintro answer law ⟨m,z,w,⟨t,rfl⟩,_,lo,hi,zero⟩
    simp only [pivot,Option.getD_some,plus,scaled,Prod.mk.injEq] at zero
    exact law (t:=t) ⟨z,lo,by rw [Int.mul_assoc];exact zero.1.symm⟩
      ⟨w,hi,by rw [Int.mul_assoc];exact zero.2.symm⟩

def scan (bounds : Nat → Option Pair) : List (Nat × Pair) → Acc → Nat → Attempt Bool
  | [],s,n => conclude s n
  | (i,(a,b))::xs,s,n =>
    debit n 4 fun initial =>
      chain (column s a b (bounds i) initial) fun result left =>
        match result with
        | none => .ok (true,left)
        | some t => scan bounds xs t left

theorem scan_ok (bounds : Nat → Option Pair) (xs : List (Nat × Pair)) (s : Acc) (n : Nat) :
    Paid n (scan bounds xs s n)
      (fun b => ∀ v, (∀ i, Within (bounds i) (v i)) →
        ∀ p, Represents s p → plus p (total xs v) = (0,0) → b ≠ true) := by
  induction xs generalizing s n with
  | nil =>
    apply (conclude_ok ..).relax (Nat.le_refl _)
    intro b ok v _ p rep zero
    simp [total] at zero
    subst p
    exact ok rep
  | cons pair xs ih =>
    obtain ⟨i,a,b⟩ := pair
    rw [scan]
    apply debit_ok
    intro initial _
    refine (column_ok ..).thenDo ?_
    intro out move left _
    cases out with
    | none =>
      apply delivered
      intro v valid p rep
      obtain ⟨_,eq,_⟩ := move rep (valid i)
      contradiction
    | some t =>
      apply (ih t left).relax (Nat.le_refl _)
      intro b ok v valid p rep zero
      obtain ⟨_,eq,next⟩ := move rep (valid i)
      cases eq
      apply ok v valid _ next
      rw [total_cons] at zero
      simpa [plus,Int.add_assoc] using zero

variable {Q : Type} {g : Input} {q : Walk Q}
def boundsLaw (g : Input) (q : Walk Q) (bounds : Q → Nat → Option Pair) :=
  ∀ cache, q.ready cache → ∀ {h v}, Valid h g v →
    ∀ {i lo hi}, bounds cache i = some (lo,hi) → lo ≤ signed v i ∧ signed v i ≤ hi

def disjoint (bounds : Q → Nat → Option Pair) : Compare Q :=
  fun cache rows n => scan (bounds cache) rows.columns (.initial rows.constant) n

theorem disjoint_ok {bounds : Q → Nat → Option Pair} (good : boundsLaw g q bounds) :
    SoundComparison g q (disjoint bounds) := by
  intro cache ready rows _ n
  apply (scan_ok ..).relax (Nat.le_refl _)
  intro b ok yes h v valid holds
  exact ok (signed v) (fun _ {_ _} hit => good cache ready valid hit) rows.constant
    (initial_ok _) holds yes

theorem disjoint_preserves {bounds : Q → Nat → Option Pair} {initial : Q} {α : Type}
    (empty fallback : α) (ord : Ordered g) (walk : Reliable g q) (ready : q.ready initial)
    (good : boundsLaw g q bounds) {h v} (witness : Valid h g v) (candidate : Option Candidate) :
    veto empty fallback g q initial (disjoint bounds) candidate = fallback :=
  preserve empty fallback ord walk ready (disjoint_ok good) witness candidate

-- Overlapping windows can still force opposite parity. The shared root
-- needs no bounds, but either residual does. A short budget declines.
#guard Id.run do
  let bounds := fun (_ : Unit) (i : Nat) => if i = 0 then none else some (0,4)
  let rows := fun offset : Int => Rows.mk (0,offset) [(0,(1,1)),(1,(-2,0)),(2,(0,-2))]
  let .ok (true,0) := disjoint bounds () (rows 1) 49 | return false
  let .error 0 := disjoint bounds () (rows 1) 48 | return false
  let .ok (false,_) := disjoint bounds () (rows 2) 49 | return false
  return (disjoint (fun _ _ => none) () (rows 1) 49).toOption.isNone

-- Changing the ratio gcd opens the integer window. The second
-- multiply-back in the last check overflows, so it cannot reject.
#guard Id.run do
  let run := disjoint (fun _ _ => none) ()
  let .ok (true,_) := run ⟨(-1,-2),[(0,(2,4)),(1,(6,12))]⟩ 64 | return false
  let .ok (false,_) := run ⟨(-1,-2),[(0,(2,4)),(1,(-3,-6))]⟩ 64 | return false
  return (run ⟨(0,0),[(0,(1,2)),(1,(2^126,1))]⟩ 64).toOption.isNone

end Projection

#print axioms Projection.primitive
#print axioms Projection.pull_ok
#print axioms Projection.disjoint_ok
#print axioms Projection.disjoint_preserves
end No.Separator.Forms

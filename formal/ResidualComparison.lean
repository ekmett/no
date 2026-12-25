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

/- The comparison reads an optional interval per terminal. A missing
   interval leaves the congruence test available. Shared terms are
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

def fixed (bounds : Option Pair) := bounds.any (fun p => p.1 == p.2)

def Within (bounds : Option Pair) (v : Int) :=
  ∀ {lo hi}, bounds = some (lo,hi) → lo ≤ v ∧ v ≤ hi

-- A missing span removes only the interval test. Every unfixed
-- column still contributes its coefficient to the residue stride.
structure Rest where
  span : Option Pair
  offset : Int
  divisor : Int

def Rest.fresh (x : Int) : Rest := ⟨some (x,x),x,0⟩

def Rest.contains (r : Rest) (z : Int) : Prop :=
  Within r.span z ∧ r.divisor ∣ z - r.offset

private theorem fresh_ok (x : Int) : (Rest.fresh x).contains x := by
  simp [Rest.contains,Rest.fresh,Within]

-- Outer none is arithmetic refusal. Inner none is a valid estimate
-- without a finite span. Skip the second product in that case.
private def shift (prior bounds : Option Pair) (k : Int) : Option (Option Pair) :=
  match bounds with
  | none => some none
  | some (lo,hi) =>
    let a := k*lo
    if fits a then
      match prior with
      | none => some none
      | some (l,h) =>
        let b := k*hi
        let span := (l + min a b,h + max a b)
        if fits b ∧ fitsPair span then some (some span) else none
    else none

private theorem interval {lo hi x : Int} (l : lo ≤ x) (h : x ≤ hi) (k : Int) :
    min (k*lo) (k*hi) ≤ k*x ∧ k*x ≤ max (k*lo) (k*hi) := by
  by_cases pos : 0 ≤ k
  · have := Int.mul_le_mul_of_nonneg_left l pos
    have := Int.mul_le_mul_of_nonneg_left h pos
    omega
  · have := Int.mul_le_mul_of_nonpos_left (a:=k) (by omega) l
    have := Int.mul_le_mul_of_nonpos_left (a:=k) (by omega) h
    omega

private theorem shift_ok {prior bounds span : Option Pair} {k z x : Int}
    (hit : shift prior bounds k = some span) (old : Within prior z)
    (valid : Within bounds x) : Within span (z+k*x) := by
  intro low high got
  subst span
  obtain _|⟨lo,hi⟩ := bounds
  · simp [shift] at hit
  obtain _|⟨l,h⟩ := prior
  · simp [shift] at hit
  have := old rfl
  have := interval (valid rfl).1 (valid rfl).2 k
  simp [shift] at hit
  omega

private def extend (r : Rest) (k : Int) (bounds : Option Pair) (n : Nat) : Attempt Rest :=
  if k = 0 then .ok (r,n) else
  debit n 4 fun left =>
    match shift r.span bounds k with
    | none => .error left
    | some span =>
      if let some (lo,_) := bounds.filter (fun p => p.1 == p.2) then
        let off := r.offset + k*lo
        if fits off then .ok (⟨span,off,r.divisor⟩,left) else .error left
      else chain (stride r.divisor k left) fun d rest =>
        .ok (⟨span,r.offset,d⟩,rest)

private theorem extend_ok (r : Rest) (k : Int) (bounds : Option Pair) (n : Nat) :
    Paid n (extend r k bounds n)
      (fun t => ∀ {z x}, r.contains z → Within bounds x → t.contains (z+k*x) ∧
        t.offset = r.offset + (if fixed bounds then k*x else 0)) := by
  simp only [extend]
  split
  · next zero => exact delivered _ (fun h _ => by simp [zero,h])
  apply debit_ok
  intro left _
  split
  · exact declined ..
  next span shifted =>
    split
    · next lo hi singleton =>
      split
      · apply delivered
        intro z x old valid
        obtain ⟨given,same⟩ := Option.filter_eq_some_iff.mp singleton
        have both := valid given
        have eq : x = lo := by simp at same; omega
        refine ⟨⟨shift_ok shifted old.1 valid,?_⟩,by simp [fixed,given,same,eq]⟩
        dsimp only
        rw [eq,show z+k*lo-(r.offset+k*lo) = z-r.offset by omega]
        exact old.2
      · exact declined ..
    · next missing =>
      have variableBound : fixed bounds = false := by
        cases bounds with
        | none => rfl
        | some p =>
          cases eq : p.1 == p.2 with
          | false => simpa only [fixed,Option.any] using eq
          | true => exact (missing p.1 p.2 (by simp [Option.filter,eq])).elim
      refine (stride_ok ..).thenDo ?_
      rintro d rfl rest _
      apply delivered
      intro z x old valid
      refine ⟨⟨shift_ok shifted old.1 valid,?_⟩,by simp [variableBound]⟩
      exact (show z+k*x-r.offset = z-r.offset+k*x by omega).symm ▸
        Int.dvd_add (Int.dvd_trans (Int.gcd_dvd_left ..) old.2)
          (multiple (Int.gcd_dvd_right ..) x)

def pull (r : Pair) (k : Int) : Option Pair :=
  let lo := if k < 0 then r.1 else -r.2
  let hi := if k < 0 then r.2 else -r.1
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

theorem pull_ok {r : Pair} {k t z : Int} {i : Pair} (hit : pull r k = some i)
    (inRest : r.1 ≤ z ∧ z ≤ r.2) (eq : k*t+z = 0) : i.1 ≤ t ∧ t ≤ i.2 := by
  obtain ⟨lo,hi⟩ := inRest
  have span : (if k < 0 then r.1 else -r.2) ≤ t*(k.natAbs : Int) ∧
      t*(k.natAbs : Int) ≤ (if k < 0 then r.2 else -r.1) := by
    split
    · rw [show (k.natAbs : Int) = -k by omega,Int.mul_neg,Int.mul_comm];omega
    · rw [show (k.natAbs : Int) = k by omega,Int.mul_comm];omega
  unfold pull at hit
  dsimp only at hit
  generalize (if k < 0 then r.1 else -r.2) = l at span hit
  generalize (if k < 0 then r.2 else -r.1) = u at span hit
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
    rintro t ⟨z,⟨_,res⟩,eq⟩ rfl
    apply nonzeroRem_ok rem
    have a := Int.dvd_trans (Int.gcd_dvd_left r.divisor k) res
    have b := multiple (Int.gcd_dvd_right r.divisor k) t
    have zdiv : (Int.gcd r.divisor k : Int) ∣ z := by
      rw [show z = -(k*t) by omega,Int.dvd_neg];exact b
    simpa only [show z-(z-r.offset) = r.offset by omega] using Int.dvd_sub zdiv a

-- The first congruence check ignores correlations between residuals.
-- With no variable stride the constant equation is already decisive.
private inductive Stage where
  | reject
  | stop
  | refine

private def cross (x y : Rest) (k l : Int) (n : Nat) : Attempt Stage :=
  let a := (l.natAbs : Int) * x.divisor
  let b := k * y.divisor
  if fits l.natAbs ∧ fits a ∧ fits b then
    chain (stride a b n) fun d left =>
      let u := l*x.offset
      let v := k*y.offset
      if fits u ∧ fits v ∧ fits (u-v) then
        if d ∣ u-v then .ok ((if d = 0 then .stop else .refine),left)
        else .ok (.reject,left)
      else .error left
  else .error n

private def joint (x y : Rest) (k l : Int) (b : Stage) :=
  ∀ {t}, solves x k t → solves y l t → b ≠ .reject

private theorem eliminate {x y : Rest} {k l d t : Int} (sx : solves x k t)
    (sy : solves y l t) (left : d ∣ (l.natAbs : Int)*x.divisor) (right : d ∣ k*y.divisor) :
    d ∣ l*x.offset-k*y.offset := by
  have left' : d ∣ l*x.divisor := by
    by_cases pos : 0 ≤ l
    · rwa [Int.natAbs_of_nonneg pos] at left
    · rwa [show (l.natAbs : Int) = -l by omega,Int.neg_mul,Int.dvd_neg] at left
  obtain ⟨a,⟨_,⟨u,hu⟩⟩,ha⟩ := sx
  obtain ⟨b,⟨_,⟨v,hv⟩⟩,hb⟩ := sy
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
    · split
      · split <;> exact delivered _ (fun _ _ h => nomatch h)
      · next bad =>
        apply delivered
        exact fun sx sy _ => bad (eliminate sx sy (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..))
    · exact declined ..
  · exact declined ..

private def residues (x y : Rest) (k l : Int) (n : Nat) : Attempt Stage :=
  debit n 8 fun rest =>
    chain (offsetTest x k rest) fun first a =>
      if first then .ok (.reject,a) else
      chain (offsetTest y l a) fun second b =>
        if second then .ok (.reject,b) else cross x y k l b

private theorem residues_ok (x y : Rest) (k l : Int) (n : Nat) :
    Paid n (residues x y k l n) (joint x y k l) := by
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

private def finish (x y : Rest) (k l : Int) (n : Nat) : Attempt Stage :=
  debit n 2 fun left =>
    if fits k ∧ fits l then
      match x.span,y.span with
      | some xs,some ys =>
        debit left 12 fun rest =>
          match pull xs k, pull ys l with
          | some (xl,xh),some (yl,yh) =>
            if max xl yl > min xh yh then .ok (.reject,rest) else residues x y k l rest
          | _,_ => .error rest
      | _,_ => residues x y k l left
    else .error left

private theorem finish_ok (x y : Rest) (k l : Int) (n : Nat) :
    Paid n (finish x y k l n) (joint x y k l) := by
  apply debit_ok
  intro left _
  split
  · split
    · next xs ys sx sy =>
      apply debit_ok
      intro rest _
      split
      · next xl xh yl yh first second =>
        split
        · apply delivered
          rintro t ⟨a,ha,ea⟩ ⟨b,hb,eb⟩ _
          have a1 := pull_ok first (ha.1 sx) ea
          have b1 := pull_ok second (hb.1 sy) eb
          dsimp only at a1 b1
          omega
        · exact residues_ok ..
      · exact declined ..
    · exact residues_ok ..
  · exact declined ..

structure Acc where
  pivot : Option Pair
  scale : Int
  x : Rest
  y : Rest
  kept : List (Nat × Pair) := []
  correlated : Bool := false

def Acc.initial (p : Pair) : Acc := ⟨none,0,.fresh p.1,.fresh p.2,[],false⟩

-- m is the common integer contribution before division by the gcd
-- of all accepted ratios. The proof never allocates a vector of ratios.
def Represents (s : Acc) (p : Pair) (v : Nat → Int) :=
  ∃ m z w : Int, s.scale ∣ m ∧ (s.pivot = none → m = 0) ∧
    s.x.contains z ∧ s.y.contains w ∧
    p = plus (scaled (s.pivot.getD (0,0)) m) (z,w) ∧
    (z,w) = plus (s.x.offset,s.y.offset) (total s.kept v)

private theorem initial_ok (p : Pair) (v : Nat → Int) : Represents (.initial p) p v :=
  ⟨0,p.1,p.2,⟨0,rfl⟩,fun _ => rfl,fresh_ok _,fresh_ok _,by simp [Acc.initial],by simp [Acc.initial,Rest.fresh,total]⟩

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
    Paid n (normalize s a b n) (fun t => ∀ {p v}, Represents s p v → Represents t p v) := by
  rw [normalize]
  split
  · exact delivered _ (fun h => h)
  · next empty =>
    refine (stride_ok ..).thenDo ?_
    intro d _ left _
    split
    · apply delivered
      rintro p v ⟨m,z,w,h,free,lo,hi,eq,compact⟩
      have := free empty
      subst m
      exact ⟨0,z,w,h,fun _ => rfl,lo,hi,by simpa [scaled,plus] using eq,compact⟩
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
  ∀ {p f}, Represents s p f → ∀ v, Represents out.1
    (if out.2 then plus p (scaled (a,b) v) else p) f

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
            rintro p f ⟨m,z,w,div,_,lo,hi,rfl,compact⟩ v
            have add := Int.dvd_add (Int.dvd_trans (Int.gcd_dvd_left s.scale (a.tdiv x)) div)
              (multiple (Int.gcd_dvd_right s.scale (a.tdiv x)) v)
            refine ⟨m+(a.tdiv x)*v,z,w,add,by simp [pivot],lo,hi,?_,compact⟩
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
    exact (classify_ok ..).relax (Nat.le_refl _) (fun _ move {_ _} rep => move (kept rep))
  · exact delivered _ (fun rep _ => rep)

-- Keep only unfixed columns outside the chosen direction. The
-- list represents the written prefix of the original column buffer.
private def record (s : Acc) (i : Nat) (a b : Int) (bounds : Option Pair) : Acc :=
  if fixed bounds then s else
    {s with kept := s.kept ++ [(i,(a,b))],
            correlated := s.correlated || (a != 0 && b != 0)}

-- The outer error is uncertainty. A successful none here denotes an
-- already crossed interval, which is impossible for any valid witness.
private def column (s : Acc) (i : Nat) (a b : Int) (bounds : Option Pair) (n : Nat) : Attempt (Option Acc) :=
  chain (select s a b bounds n) fun (t,grouped) rest =>
    if grouped then .ok (some t,rest) else
    if bounds.any (fun p => decide (p.1 > p.2)) then .ok (none,rest) else
    chain (extend t.x a bounds rest) fun x budget =>
      chain (extend t.y b bounds budget) fun y final =>
        .ok (some (record {t with x,y} i a b bounds),final)

private theorem column_ok (s : Acc) (i : Nat) (a b : Int) (bounds : Option Pair) (n : Nat) :
    Paid n (column s i a b bounds n) (fun out =>
      ∀ {p f}, Represents s p f → Within bounds (f i) →
        ∃ t, out = some t ∧ Represents t (plus p (scaled (a,b) (f i))) f) := by
  refine (select_ok ..).thenDo ?_
  rintro ⟨t,flag⟩ move rest _
  cases flag with
  | true => exact delivered _ (fun rep _ => ⟨t,rfl,move rep _⟩)
  | false =>
    simp only [Bool.false_eq_true,if_false]
    split
    · next crossed =>
      apply delivered
      intro p v _ within
      cases bounds with
      | none => contradiction
      | some pair =>
        have := within (lo:=pair.1) (hi:=pair.2) rfl
        simp at crossed
        omega
    · refine (extend_ok ..).thenDo ?_
      intro x xok budget _
      refine (extend_ok ..).thenDo ?_
      intro y yok final _
      apply delivered
      intro p f rep within
      have kept : Represents t p f := move rep (f i)
      obtain ⟨m,z,w,div,free,l,h,rfl,compact⟩ := kept
      obtain ⟨xl,xo⟩ := xok l within
      obtain ⟨yl,yo⟩ := yok h within
      refine ⟨_,rfl,m,z+a*f i,w+b*f i,?_,?_,?_,?_,?_,?_⟩
      all_goals cases fix : fixed bounds <;>
        simp [record,fix,xo,yo,total_snoc,plus,scaled,Prod.mk.injEq] at compact ⊢ <;>
        first | assumption | omega

-- Supplied roots need only be nominated. The equation remains true
-- for every original assignment regardless of the nomination policy.
structure Policy where
  cases : Nat
  reserve : Nat → Bool
  address : Nat → Nat
  supplied : Nat → Nat → Attempt Bool

def Policy.Paid (p : Policy) := ∀ i n, balance (p.supplied i n) ≤ n

-- Only selected terms survive. Their dense slots must represent
-- the original coordinates when read by a subsequent case.
def Policy.Routes (p : Policy) (v w : Nat → Int) :=
  ∀ i n left, p.supplied i n = .ok (true,left) → w (p.address i) = v i

def static : Policy := ⟨0,fun _ => true,id,fun _ n => .ok (false,n)⟩

structure Condition where
  offset : Int
  divisor : Int
  terms : List (Nat × Int)

def sumTerms (xs : List (Nat × Int)) (v : Nat → Int) :=
  xs.foldr (fun (i,a) z => a*v i + z) 0

theorem sumTerms_cons (i a xs v) :
    sumTerms ((i,a)::xs) v = a*v i + sumTerms xs v := rfl

theorem sumTerms_snoc (xs i a v) :
    sumTerms (xs ++ [(i,a)]) v = sumTerms xs v + a*v i := by
  induction xs with
  | nil => simp [sumTerms]
  | cons item xs ih =>
    obtain ⟨j,b⟩ := item
    rw [List.cons_append,sumTerms_cons,ih,sumTerms_cons,Int.add_assoc]

def Condition.holds (c : Condition) (v : Nat → Int) :=
  c.divisor ∣ c.offset + sumTerms c.terms v

inductive Decision where
  | empty
  | direct
  | cases (condition : Condition)

def Acceptable (v : Nat → Int) : Decision → Prop
  | .empty => False
  | .direct => True
  | .cases c => c.holds v

def determinant (k l : Int) (p : Pair) : Int := l*p.1 - k*p.2

private theorem det_plus (k l : Int) (x y : Pair) :
    determinant k l (plus x y) = determinant k l x + determinant k l y := by
  simp [determinant,plus,Int.mul_add]
  omega

private theorem det_scaled (k l : Int) (x : Pair) (n : Int) :
    determinant k l (scaled x n) = determinant k l x * n := by
  simp [determinant,scaled,Int.sub_mul,Int.mul_assoc]

-- One multiply per side of the same column, then one subtraction.
-- Adding the two independent row strides would lose their correlation.
private def collect (p : Policy) (k l : Int) :
    List (Nat × Pair) → Condition → Nat → Attempt Condition
  | [],c,n => .ok (c,n)
  | (i,x)::xs,c,n =>
    let a := determinant k l x
    if fits (l*x.1) ∧ fits (k*x.2) ∧ fits a then
      chain (if p.cases = 0 then .ok (false,n) else p.supplied i n) fun keep left =>
        if keep then collect p k l xs {c with terms := c.terms ++ [(p.address i,a)]} left
        else chain (stride c.divisor a left) fun d rest =>
          collect p k l xs {c with divisor := d} rest
    else .error n

private theorem collect_ok {p : Policy} (paid : p.Paid) (k l : Int)
    (xs : List (Nat × Pair)) (c : Condition) (n : Nat) :
    Paid n (collect p k l xs c n) (fun out => ∀ v w, p.Routes v w →
      c.divisor ∣ c.offset + sumTerms c.terms w + determinant k l (total xs v) → out.holds w) := by
  induction xs generalizing c n with
  | nil =>
    apply delivered
    simp [Condition.holds,total,determinant]
  | cons item xs ih =>
    obtain ⟨i,x⟩ := item
    rw [collect]
    split
    · have choice : Paid n (if p.cases = 0 then .ok (false,n) else p.supplied i n)
          (fun flag => flag = true → ∃ rest, p.supplied i n = .ok (true,rest)) := by
        split
        · exact delivered _ (fun fail => nomatch fail)
        · exact ⟨paid ..,fun hit eq => ⟨_,eq ▸ hit⟩⟩
      refine choice.thenDo ?_
      intro keep found left _
      split
      · next selected =>
        obtain ⟨rest,kept⟩ := found selected
        apply (ih _ _).relax (Nat.le_refl _)
        intro out law v w route good
        apply law v w route
        dsimp only
        rw [sumTerms_snoc,route i n rest kept]
        rw [total_cons,det_plus,det_scaled] at good
        simpa only [Int.add_assoc] using good
      · refine (stride_ok ..).thenDo ?_
        rintro d rfl rest _
        apply (ih _ _).relax (Nat.le_refl _)
        intro out law v w route good
        apply law v w route
        rw [total_cons,det_plus,det_scaled] at good
        have a := Int.dvd_trans (Int.gcd_dvd_left c.divisor (determinant k l x)) good
        have b := multiple (Int.gcd_dvd_right c.divisor (determinant k l x)) (v i)
        have both := Int.dvd_sub a b
        dsimp only
        rwa [show ∀ a b c : Int, a+(b+c)-b = a+c from by intros; omega] at both
    · exact declined ..

private def allDivisor : List (Nat × Int) → Int → Nat → Attempt Int
  | [],d,n => .ok (d,n)
  | (_,a)::xs,d,n =>
    chain (stride d a n) fun u rest => allDivisor xs u rest

private theorem all_ok (xs : List (Nat × Int)) (d : Int) (n : Nat) :
    Paid n (allDivisor xs d n) (fun u => ∀ v c, d ∣ c + sumTerms xs v → u ∣ c) := by
  induction xs generalizing d n with
  | nil =>
    apply delivered
    simp [sumTerms]
  | cons item xs ih =>
    obtain ⟨i,a⟩ := item
    rw [allDivisor]
    refine (stride_ok ..).thenDo ?_
    rintro u rfl left _
    apply (ih _ _).relax (Nat.le_refl _)
    intro out law v c good
    apply law v
    rw [sumTerms_cons] at good
    have both := Int.dvd_sub (Int.dvd_trans (Int.gcd_dvd_left d a) good)
      (multiple (Int.gcd_dvd_right d a) (v i))
    rwa [show ∀ a b c : Int, a+(b+c)-b = a+c from by intros; omega] at both

private def keep (c : Condition) :=
  if c.terms.isEmpty || c.divisor == 1 then Decision.direct else .cases c

private def assess (c : Condition) (correlated : Bool) (n : Nat) : Attempt Decision :=
  if correlated then
    debit n (c.terms.length+1) fun left =>
    chain (allDivisor c.terms c.divisor left) fun d rest =>
      if d ∣ c.offset then .ok (keep c,rest) else .ok (.empty,rest)
  else .ok (keep c,n)

private theorem assess_ok (c : Condition) (correlated : Bool) (n : Nat) :
    Paid n (assess c correlated n) (fun out => ∀ v, c.holds v → Acceptable v out) := by
  have kept : ∀ v, c.holds v → Acceptable v (keep c) := by
    unfold keep
    split <;> intro _ h <;> first | exact h | exact True.intro
  unfold assess
  split
  · apply debit_ok
    intro left _
    refine (all_ok ..).thenDo ?_
    intro d law rest _
    split
    · exact delivered _ kept
    · next fail =>
      exact delivered _ (fun v good => fail (law v _ good))
  · exact delivered _ kept

private def prepare (p : Policy) (s : Acc) (k l : Int) (n : Nat) : Attempt Decision :=
  if p.cases = 0 ∧ s.correlated = false then .ok (.direct,n) else
  debit n (s.kept.length*4) fun left =>
  debit left (if p.cases = 0 then 0 else s.kept.length) fun rest =>
  if p.cases = 0 ∨ p.reserve s.kept.length then
    let c := Condition.mk (determinant k l (s.x.offset,s.y.offset)) 0 []
    chain (collect p k l s.kept c rest) fun out budget => assess out s.correlated budget
  else .error rest

private theorem prepare_ok {p : Policy} (paid : p.Paid) (s : Acc) (k l : Int) (n : Nat) :
    Paid n (prepare p s k l n) (fun out => ∀ v w, p.Routes v w →
      determinant k l (s.x.offset,s.y.offset) + determinant k l (total s.kept v) = 0 →
        Acceptable w out) := by
  unfold prepare
  split
  · exact delivered _ (fun _ _ _ _ => True.intro)
  apply debit_ok
  intro left _
  apply debit_ok
  intro rest _
  split
  · refine (collect_ok paid ..).thenDo ?_
    intro c valid budget _
    apply (assess_ok ..).relax (Nat.le_refl _)
    intro out law v w route eq
    exact law w (valid v w route (by simp [sumTerms,eq]))
  · exact declined ..

private theorem cancels {s : Acc} {v : Nat → Int} {a b : Int}
    (pivot : s.pivot = some (a,b)) (rep : Represents s (0,0) v) :
    let k := a*s.scale
    let l := b*s.scale
    determinant k l (s.x.offset,s.y.offset) + determinant k l (total s.kept v) = 0 := by
  obtain ⟨m,z,w,⟨t,rfl⟩,_,_,_,zero,kept⟩ := rep
  dsimp only
  rw [← det_plus,← kept]
  simp only [pivot,Option.getD_some,plus,scaled,Prod.mk.injEq] at zero
  have left : z = -(a*s.scale*t) := by rw [Int.mul_assoc]; omega
  have right : w = -(b*s.scale*t) := by rw [Int.mul_assoc]; omega
  simp only [determinant,left,right,Int.mul_neg]
  rw [Int.mul_left_comm (b*s.scale)]
  omega

private def conclude (p : Policy) (s : Acc) (n : Nat) : Attempt Decision :=
  match s.pivot with
  | none => .ok (.direct,n)
  | some (a,b) =>
    let k := a*s.scale
    let l := b*s.scale
    chain (finish s.x s.y k l n) fun stage left =>
      match stage with
      | .reject => .ok (.empty,left)
      | .stop => .ok (.direct,left)
      | .refine => prepare p s k l left

private theorem conclude_ok {p : Policy} (paid : p.Paid) (s : Acc) (n : Nat) :
    Paid n (conclude p s n) (fun d => ∀ v w, p.Routes v w → Represents s (0,0) v → Acceptable w d) := by
  rw [conclude]
  split
  · exact delivered _ (fun _ _ _ _ => True.intro)
  · next a b pivot =>
    refine (finish_ok ..).thenDo ?_
    intro stage law left _
    cases stage with
    | reject =>
      apply delivered
      rintro v _ _ ⟨m,z,w,⟨t,rfl⟩,_,lo,hi,zero,_⟩
      simp only [pivot,Option.getD_some,plus,scaled,Prod.mk.injEq] at zero
      exact law (t:=t) ⟨z,lo,by rw [Int.mul_assoc];exact zero.1.symm⟩
        ⟨w,hi,by rw [Int.mul_assoc];exact zero.2.symm⟩ rfl
    | stop => exact delivered _ (fun _ _ _ _ => True.intro)
    | refine =>
      apply (prepare_ok paid ..).relax (Nat.le_refl _)
      exact fun _ valid v w route r => valid v w route (cancels pivot r)

def scan (p : Policy) (bounds : Nat → Option Pair) :
    List (Nat × Pair) → Acc → Nat → Attempt Decision
  | [],s,n => conclude p s n
  | (i,(a,b))::xs,s,n =>
    debit n 4 fun initial =>
      chain (column s i a b (bounds i) initial) fun result left =>
        match result with
        | none => .ok (.empty,left)
        | some t => scan p bounds xs t left

theorem scan_ok {p : Policy} (paid : p.Paid) (bounds : Nat → Option Pair)
    (xs : List (Nat × Pair)) (s : Acc) (n : Nat) :
    Paid n (scan p bounds xs s n)
      (fun d => ∀ v w, p.Routes v w → (∀ i, Within (bounds i) (v i)) →
        ∀ u, Represents s u v → plus u (total xs v) = (0,0) → Acceptable w d) := by
  induction xs generalizing s n with
  | nil =>
    apply (conclude_ok paid ..).relax (Nat.le_refl _)
    intro d ok v w route _ u rep zero
    simp [total] at zero
    subst u
    exact ok v w route rep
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
      intro v _ _ valid u rep
      obtain ⟨_,eq,_⟩ := move rep (valid i)
      contradiction
    | some t =>
      apply (ih t left).relax (Nat.le_refl _)
      intro d ok v w route valid u rep zero
      obtain ⟨_,eq,next⟩ := move rep (valid i)
      cases eq
      apply ok v w route valid _ next
      rw [total_cons] at zero
      simpa [plus,Int.add_assoc] using zero

def check (p : Policy) (bounds : Nat → Option Pair) (rows : Rows) (n : Nat) :=
  scan p bounds rows.columns (.initial rows.constant) n

theorem check_ok {p : Policy} (paid : p.Paid) (bounds : Nat → Option Pair)
    (rows : Rows) (n : Nat) :
    Paid n (check p bounds rows n) (fun d => ∀ v w, p.Routes v w → (∀ i, Within (bounds i) (v i)) →
      rows.Holds v → Acceptable w d) := by
  apply (scan_ok paid ..).relax (Nat.le_refl _)
  exact fun _ ok v w route good => ok v w route good _ (initial_ok _ _)

variable {Q : Type} {g : Input} {q : Walk Q}
def boundsLaw (g : Input) (q : Walk Q) (bounds : Q → Nat → Option Pair) :=
  ∀ cache, q.ready cache → ∀ {h v}, Valid h g v →
    ∀ {i lo hi}, bounds cache i = some (lo,hi) → lo ≤ signed v i ∧ signed v i ≤ hi

def disjoint (bounds : Q → Nat → Option Pair) : Compare Q :=
  fun cache rows n => chain (check static (bounds cache) rows n) fun decision left =>
    .ok (match decision with | .empty => true | _ => false,left)

theorem disjoint_ok {bounds : Q → Nat → Option Pair} (good : boundsLaw g q bounds) :
    SoundComparison g q (disjoint bounds) := by
  intro cache ready rows _ n
  have paid : static.Paid := fun _ _ => Nat.le_refl _
  refine (check_ok paid ..).thenDo ?_
  intro d ok left _
  apply delivered
  intro yes h v valid holds
  have safe := ok (signed v) (signed v) (fun _ _ _ _ => rfl) (fun _ {_ _} hit => good cache ready valid hit) holds
  cases d <;> contradiction

theorem disjoint_preserves {bounds : Q → Nat → Option Pair} {initial : Q} {α : Type}
    (empty fallback : α) (ord : Ordered g) (walk : Reliable g q) (ready : q.ready initial)
    (good : boundsLaw g q bounds) {h v} (witness : Valid h g v) (candidate : Option Candidate) :
    veto empty fallback g q initial (disjoint bounds) candidate = fallback :=
  preserve empty fallback ord walk ready (disjoint_ok good) witness candidate

-- Overlapping windows can still force opposite parity. The shared root
-- and residuals can be unbounded. A short budget declines.
#guard Id.run do
  let bounds := fun (_ : Unit) (i : Nat) => if i = 0 then none else some (0,4)
  let rows := fun offset : Int => Rows.mk (0,offset) [(0,(1,1)),(1,(-2,0)),(2,(0,-2))]
  let .ok (true,0) := disjoint bounds () (rows 1) 49 | return false
  let .error 0 := disjoint bounds () (rows 1) 48 | return false
  let .ok (false,_) := disjoint bounds () (rows 2) 49 | return false
  let .ok (true,_) := disjoint (fun _ _ => none) () (rows 1) 49 | return false
  return true

-- The independent strides are one. Combining equal occurrences of
-- A in X+Y+A=8 and X+Y-A=8-k leaves 2A=k. The same elimination
-- must work if A happens to select the shared direction first.
#guard Id.run do
  let run := disjoint (fun _ _ => some (0,8)) ()
  let xs := [(0,(1,1)),(1,(1,1)),(2,(1,-1))]
  for order in [xs,xs.reverse] do
    let .ok (true,_) := run ⟨(-8,-7),order⟩ 80 | return false
    let .ok (false,_) := run ⟨(-8,-6),order⟩ 80 | return false
  return true

-- Changing the ratio gcd opens the integer window. The second
-- multiply-back in the last check overflows, so it cannot reject.
#guard Id.run do
  let run := disjoint (fun _ _ => none) ()
  let .ok (true,_) := run ⟨(-1,-2),[(0,(2,4)),(1,(6,12))]⟩ 64 | return false
  let .ok (false,_) := run ⟨(-1,-2),[(0,(2,4)),(1,(-3,-6))]⟩ 64 | return false
  return (run ⟨(0,0),[(0,(1,2)),(1,(2^126,1))]⟩ 64).toOption.isNone

end Projection

#print axioms Projection.check_ok
#print axioms Projection.primitive
#print axioms Projection.pull_ok
#print axioms Projection.disjoint_ok
#print axioms Projection.disjoint_preserves
end No.Separator.Forms

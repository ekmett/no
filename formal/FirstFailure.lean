import ResidualRun

/- A public residual bound for one fixed, bounded assignment. The scan
   assumes a gate holds only when computing bounds for later gates.
   No widths or gate outcomes from the assignment enter the scan. -/
namespace No.FirstFailure
open Record
open ResidualSweep (Mode)

def bitlen (x : Nat) := if x = 0 then 0 else x.log2 + 1

def add (a b : Nat) := if min a b = 0 then max a b else max a b + 1

def mul (a b : Nat) :=
  if min a b = 0 then 0 else if min a b = 1 then max a b else a + b

private theorem literal (n : Nat) : n < 2^bitlen n := by
  unfold bitlen
  split
  · omega
  · exact Nat.lt_log2_self

private theorem widen {x a b : Nat} (h : x < 2^a) (le : a ≤ b) : x < 2^b :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) le)

private theorem sum {x y a b : Nat} (hx : x < 2^a) (hy : y < 2^b) : x+y < 2^add a b := by
  have left := widen hx (Nat.le_max_left a b)
  have right := widen hy (Nat.le_max_right a b)
  unfold add
  split
  · rcases show a = 0 ∨ b = 0 by omega with h|h
    · subst a; simp at hx; omega
    · subst b; simp at hy; omega
  · rw [Nat.pow_succ]; omega

private theorem product {x y a b : Nat} (hx : x < 2^a) (hy : y < 2^b) : x*y < 2^mul a b := by
  unfold mul
  split
  · rcases show a = 0 ∨ b = 0 by omega with h|h
    · subst a; simp at hx; simp [hx]
    · subst b; simp at hy; simp [hy]
  split
  · rcases show a = 1 ∨ b = 1 by omega with h|h
    · subst a
      have le := Nat.mul_le_mul_right y (show x ≤ 1 by omega)
      rw [Nat.one_mul] at le
      exact Nat.lt_of_le_of_lt le (widen hy (Nat.le_max_right ..))
    · subst b
      have le := Nat.mul_le_mul_left x (show y ≤ 1 by omega)
      rw [Nat.mul_one] at le
      exact Nat.lt_of_le_of_lt le (widen hx (Nat.le_max_left ..))
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt hx hy

abbrev Widths := Array Nat
abbrev Cells := Array (Option Nat)

def initial (w : Nat) (slots : Cells) : Widths :=
  slots.map fun x => match x with
    | none => w
    | some k => min w (bitlen k)

def get (b : Widths) (i : Nat) := b[i]?.getD 0

def narrow (slots : Cells) (b : Widths) (i k : Nat) :=
  if slots[i]? = some none then b.setIfInBounds i (min (get b i) k) else b

def next (slots : Cells) (b : Widths) : Gate → Widths
  | .add x y z => narrow slots b z (add (get b x) (get b y))
  | .mul x y z => narrow slots b z (mul (get b x) (get b y))
  | .lt x y => match slots[y]? with
    | some (some (k+1)) => narrow slots b x (bitlen k)
    | _ => b
  | .le x y => match slots[y]? with
    | some (some k) => narrow slots b x (bitlen k)
    | _ => b
  | _ => b

def cost (b : Widths) : Gate → Nat
  | .add x y z => max (add (get b x) (get b y)) (get b z)
  | .mul x y z => max (mul (get b x) (get b y)) (get b z)
  | .eq x y => max (get b x) (get b y)
  | _ => 0

-- Tag each occurrence, including duplicate equations. In residual
-- mode the same public selector as the verifier marks exact omissions.
abbrev Step := Gate × Bool

def steps (m : Mode) (p : Plan) : List Step :=
  Boundary.collectGates .affine p.slots.toArray
    (fun g d => some (g,m == .expanded || d.isNone)) p.gates ∅

def scan (slots : Cells) : List Step → Widths → Nat → Nat
  | [],_,acc => acc
  | (g,keep)::gs,b,acc =>
    let acc := if keep then max acc (cost b g) else acc
    scan slots gs (next slots b g) acc

def bits (m : Mode) (p : Plan) :=
  let slots := p.slots.toArray
  scan slots (steps m p) (initial p.width slots) 0

def cap (m : Mode) (p : Plan) := (bits m p - 1) / 253

variable {p : Plan} {inputs xs : List Nat} {v : Values} {w : Nat}
    {slots : Cells} {g : Gate} {b : Widths} {m : Mode}

private def Bounded (v : Values) (b : Widths) := ∀ i, v i < 2^get b i

private theorem initial_ok (ready : prepare p inputs = some xs) :
    Bounded (values xs) (initial p.width p.slots.toArray) := by
  obtain ⟨binding,range⟩ := prepare_iff.mp ready
  intro i
  have lt : values xs i < 2^p.width := by
    simp only [values,List.getElem?_toArray]
    cases h : xs[i]? with
    | some x => exact range.1 x (List.mem_of_getElem? h)
    | none => exact Nat.two_pow_pos _
  simp only [get,initial,Array.getElem?_map,List.getElem?_toArray]
  cases slot : p.slots[i]? with
  | none =>
    have empty : xs[i]? = none := List.getElem?_eq_none (by
      rw [binding.width]; exact List.getElem?_eq_none_iff.mp slot)
    simp [values,empty]
  | some entry =>
    cases entry with
    | none => exact lt
    | some x =>
      change values xs i < 2^min p.width (bitlen x)
      rcases Nat.le_total p.width (bitlen x) with h|h
      · rw [Nat.min_eq_left h]; exact lt
      · rw [Nat.min_eq_right h,Scalar.constant binding slot]; exact literal _

private theorem narrow_ok {i k : Nat} (h : Bounded v b) (small : v i < 2^k) :
    Bounded v (narrow slots b i k) := by
  unfold narrow
  split
  · intro j
    unfold get
    rw [Array.getElem?_setIfInBounds]
    split
    · subst j
      split
      · change v i < 2^min (get b i) k
        rcases Nat.le_total (get b i) k with le|le
        · rw [Nat.min_eq_left le]; exact h _
        · rw [Nat.min_eq_right le]; exact small
      · rename_i out
        simpa [get,Array.getElem?_eq_none (Nat.le_of_not_lt out)] using h i
    · exact h j
  · exact h

private theorem next_ok (binding : Binds p.slots inputs xs)
    (h : Bounded (values xs) b) (ok : g.holds (values xs)) :
    Bounded (values xs) (next p.slots.toArray b g) := by
  cases g <;> simp only [next,Gate.holds,List.getElem?_toArray] at *
  case add x y z => exact narrow_ok h (ok ▸ sum (h x) (h y))
  case mul x y z => exact narrow_ok h (ok ▸ product (h x) (h y))
  case lt x y =>
    split
    · rename_i k eq
      rw [Scalar.constant binding eq] at ok
      exact narrow_ok h (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ ok) (literal k))
    · exact h
  case le x y =>
    split
    · rename_i k eq
      rw [Scalar.constant binding eq] at ok
      exact narrow_ok h (Nat.lt_of_le_of_lt ok (literal k))
    · exact h
  all_goals exact h

private theorem difference {x y a d : Nat} (hx : x < 2^a) (hy : y < 2^d) :
    Bridge.gap x y < 2^max a d := by
  have := widen hx (Nat.le_max_left a d)
  have := widen hy (Nat.le_max_right a d)
  unfold Bridge.gap
  omega

theorem cost_ok (h : ∀ i, v i < 2^get b i) (g : Gate) :
    Bridge.residual v g < 2^cost b g := by
  cases g <;> simp only [Bridge.residual,cost]
  case add x y z => exact difference (sum (h x) (h y)) (h z)
  case mul x y z => exact difference (product (h x) (h y)) (h z)
  case eq x y => exact difference (h x) (h y)
  all_goals decide

def retained (s : Step) := if s.2 then some s.1 else none

theorem projected (m : Mode) (p : Plan) :
    (steps m p).map Prod.fst = p.gates ∧
    (steps m p).filterMap retained = ForwardSweep.chosen m p ∧
    ∀ g, (g,false) ∈ steps m p → m = .residual ∧
      g ∈ (Boundary.definitions .affine p).map AffineTape.Def.gate := by
  unfold steps ForwardSweep.chosen Boundary.residuals Boundary.remaining Boundary.keep
    Boundary.definitions Boundary.scan
  generalize p.slots.toArray = slots
  generalize p.gates = gs
  generalize (∅ : Std.HashSet Nat) = seen
  induction gs generalizing seen with
  | nil => cases m <;> simp [Boundary.collectGates]
  | cons g gs ih =>
    obtain ⟨original,remaining,skipped⟩ := ih (seen.insertMany g.reads)
    cases pick : Boundary.select .affine slots seen g with
    | none =>
      cases m <;> simp [Boundary.collectGates,pick,original,retained] at *
      · exact ⟨original,remaining,skipped⟩
      · exact ⟨remaining,skipped⟩
    | some d =>
      have eq := (Boundary.selected pick).1
      cases m <;> simp [Boundary.collectGates,pick,original,retained,eq] at *
      all_goals grind

private theorem narrow_le (slots : Cells) (b : Widths) (x k i : Nat) :
    get (narrow slots b x k) i ≤ get b i := by
  simp only [narrow,get]
  split
  · rw [Array.getElem?_setIfInBounds]
    split
    · subst i; split <;> simp [Nat.min_le_left]
    · exact Nat.le_refl _
  · exact Nat.le_refl _

private theorem next_le (slots : Cells) (b : Widths) (g : Gate) (i : Nat) :
    get (next slots b g) i ≤ get b i := by
  cases g <;> simp only [next] <;> try split
  all_goals first | exact narrow_le .. | exact Nat.le_refl _

private theorem cost_le (h : ∀ i, get b i ≤ w) (g : Gate) :
    cost b g ≤ Bridge.exponent w g := by
  cases g <;> simp only [cost,Bridge.exponent,add,mul]
  case add x y z => have := h x; have := h y; have := h z; split <;> omega
  case mul x y z =>
    have := h x; have := h y; have := h z
    split <;> try split
    all_goals omega
  case eq x y => exact Nat.max_le.mpr ⟨h x,h y⟩
  all_goals exact Nat.le_refl _

private theorem scan_le (gs : List Step) (h : ∀ i, get b i ≤ w) (acc : Nat) :
    scan slots gs b acc ≤ max acc (Bridge.bits w (gs.filterMap retained)) := by
  induction gs generalizing b acc with
  | nil => exact Nat.le_max_left ..
  | cons s gs ih =>
    obtain ⟨g,keep⟩ := s
    have le (i) := Nat.le_trans (next_le slots b g i) (h i)
    have localBound := cost_le h g
    rw [scan]
    apply Nat.le_trans (ih le _)
    cases keep <;> simp [retained,Bridge.bits] <;> omega

theorem bits_le (m : Mode) (p : Plan) :
    bits m p ≤ Bridge.bits p.width (ForwardSweep.chosen m p) := by
  have h (i) : get (initial p.width p.slots.toArray) i ≤ p.width := by
    simp only [get,initial,Array.getElem?_map]
    cases p.slots.toArray[i]? with
    | none => exact Nat.zero_le _
    | some x => cases x <;> simp [Nat.min_le_left]
  simpa only [bits,Nat.zero_max,(projected m p).2.1] using
    scan_le (slots:=p.slots.toArray) (steps m p) h 0

theorem cap_le (m : Mode) (p : Plan) :
    cap m p ≤ (Bridge.bits p.width (ForwardSweep.chosen m p) - 1) / 253 :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (bits_le m p) _)

def First (v : Values) (gs : List Gate) (g : Gate) :=
  ∃ before after, gs = before ++ g::after ∧ Accept before v ∧ ¬g.holds v

private theorem accum (slots : Cells) (gs : List Step) (b : Widths) (acc : Nat) :
    acc ≤ scan slots gs b acc := by
  induction gs generalizing b acc with
  | nil => exact Nat.le_refl _
  | cons s gs ih =>
    obtain ⟨g,k⟩ := s
    rw [scan]
    apply Nat.le_trans _ (ih _ _)
    split <;> omega

private theorem witness (gs : List Step) (binding : Binds p.slots inputs xs)
    (h : Bounded (values xs) b) (acc : Nat)
    (omitted : ∀ g, (g,false) ∈ gs → g.holds (values xs))
    (bad : ¬Accept (gs.map Prod.fst) (values xs)) :
    ∃ g ∈ gs.filterMap retained, First (values xs) (gs.map Prod.fst) g ∧
      Bridge.residual (values xs) g < 2^scan p.slots.toArray gs b acc := by
  induction gs generalizing b acc with
  | nil => simp [Accept] at bad
  | cons s gs ih =>
    obtain ⟨g,k⟩ := s
    rw [scan]
    by_cases ok : g.holds (values xs)
    · have rest : ¬Accept (gs.map Prod.fst) (values xs) := by
        intro good
        apply bad
        exact List.forall_mem_cons.mpr ⟨ok,good⟩
      obtain ⟨e,mem,⟨pre,post,eq,old,fail⟩,small⟩ := ih (next_ok binding h ok)
        (if k then max acc (cost b g) else acc) (fun _ hg => omitted _ (List.mem_cons_of_mem _ hg)) rest
      refine ⟨e,?_,⟨g::pre,post,?_,List.forall_mem_cons.mpr ⟨ok,old⟩,fail⟩,small⟩
      · cases k <;> simp [retained,mem]
      · rw [List.map_cons,eq]; rfl
    · have yes : k = true := by
        cases k
        · exact False.elim (ok (omitted g List.mem_cons_self))
        · rfl
      subst k
      refine ⟨g,by simp [retained],⟨[],gs.map Prod.fst,rfl,by simp [Accept],ok⟩,?_⟩
      exact widen (cost_ok h g) (Nat.le_trans (Nat.le_max_right acc _) (accum ..))

-- Only residual verification can assume the omitted affine definitions.
def Exact (m : Mode) (p : Plan) (v : Values) :=
  m = .residual → Accept ((Boundary.definitions .affine p).map AffineTape.Def.gate) v

theorem first (ready : prepare p inputs = some xs) (bad : check p inputs = false)
    (exactDefs : Exact m p (values xs)) :
    ∃ g ∈ ForwardSweep.chosen m p, First (values xs) p.gates g ∧
      Bridge.residual (values xs) g < 2^bits m p ∧
      ∀ q f, Bridge.Pass (ForwardSweep.chosen m p) (values xs) f q →
        0 < Bridge.residual (values xs) g ∧ q ∣ Bridge.residual (values xs) g := by
  obtain ⟨original,kept,skipped⟩ := projected m p
  obtain ⟨binding,ranges⟩ := prepare_iff.mp ready
  have rejected : ¬Accept ((steps m p).map Prod.fst) (values xs) := by
    rw [original]
    exact fun good => Bool.noConfusion
      (bad.symm.trans (check_iff.mpr ⟨xs,binding,ranges,good⟩))
  have omitted : ∀ g, (g,false) ∈ steps m p → g.holds (values xs) := by
    intro g hit
    obtain ⟨mode,mem⟩ := skipped g hit
    exact exactDefs mode g mem
  obtain ⟨g,mem,failed,small⟩ := witness (steps m p) binding (initial_ok ready) 0 omitted rejected
  rw [kept] at mem
  rw [original] at failed
  refine ⟨g,mem,failed,small,?_⟩
  obtain ⟨_,_,_,_,wrong⟩ := failed
  exact fun _ _ pass => Bridge.failed_gate (pass.1 g mem) (pass.2 g mem) wrong

variable {qs : List Nat}

theorem accepted_count (ready : prepare p inputs = some xs) (bad : check p inputs = false)
    (exactDefs : Exact m p (values xs))
    (sep : qs.Pairwise Nat.Coprime) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, ∃ f, Bridge.Pass (ForwardSweep.chosen m p) (values xs) f q) :
    qs.length ≤ cap m p := by
  obtain ⟨g,_,_,small,divides⟩ := first ready bad exactDefs
  have all (q) (h : q ∈ qs) : 0 < Bridge.residual (values xs) g ∧ q ∣ Bridge.residual (values xs) g := by
    obtain ⟨f,pass⟩ := passes q h
    exact divides q f pass
  cases qs with
  | nil => exact Nat.zero_le _
  | cons q qs =>
    exact Projection.no_nat_count (all q List.mem_cons_self).1 small sep large (fun i h => (all i h).2)

theorem frequent_count (ready : prepare p inputs = some xs) (bad : check p inputs = false)
    (exactDefs : Exact m p (values xs))
    (unique : qs.Nodup) (cert : ∀ q ∈ qs, Candidates.Certified q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt (ForwardSweep.chosen m p) (values xs) q) :
    qs.length ≤ cap m p := by
  obtain ⟨sep,large⟩ := Candidates.bounds unique cert
  apply accepted_count ready bad exactDefs sep large
  intro q mem
  obtain ⟨K,field,frequent⟩ := passes q mem
  exact @SampledTrace.frequent_pass K field _ _ _ frequent

-- One conditional draw at a fixed history. The assignment, range
-- obligations and omitted definitions must be fixed before this draw.
theorem trial_rate {Ω : Type} {s : List Ω} (word : Ω → FreshDraw.Word)
    (ready : prepare p inputs = some xs) (bad : check p inputs = false)
    (exactDefs : Exact m p (values xs))
    (law : FreshDraw.Fresh s (fun ω => (CandidateMask.unpack (word ω)).1) (2^124)) :
    2^124 * Distance.count s (fun ω =>
      Candidates.Certified (FreshDraw.candidate (word ω)) ∧
      SampledTrace.FrequentAt (ForwardSweep.chosen m p) (values xs) (FreshDraw.candidate (word ω))) ≤
      cap m p * s.length := by
  apply FreshDraw.rare (bad:=fun q => Candidates.Certified q ∧
    SampledTrace.FrequentAt (ForwardSweep.chosen m p) (values xs) q)
    (FreshDraw.fresh_modulus law)
  intro qs unique hits
  exact frequent_count ready bad exactDefs unique
    (fun q h => (hits q h).1) (fun q h => (hits q h).2)

-- Same plan texts and exponents as the Rust first-failure tests.
private def pair (src : String) :=
  (TextRecord.decodePlan src).map fun p => (bits .expanded p,bits .residual p)

#guard pair "NO-NAT-1 512\nv\nk 0\nmul 1 1 0\nmul 0 0 0\n" == some (512,0)
#guard pair "NO-NAT-1 256\nv\nv\nk 256\nlt 0 2\nle 1 2\nmul 0 1 2\n" == some (17,17)
#guard pair "NO-NAT-1 512\nv\nv\nk 16\nlt 0 2\nadd 0 0 1\nmul 1 1 2\n" == some (512,10)
#guard pair "NO-NAT-1 32\nv\nv\nv\nmul 0 1 2\nmul 2 2 2\n" == some (64,64)
#guard pair "NO-NAT-1 16\nv\nv\nk 1\nmul 2 0 1\nmul 2 0 1\n" == some (16,16)
#guard pair "NO-NAT-1 16\nv\nv\nk 256\nlt 0 2\nle 1 2\neq 0 1\n" == some (9,9)

-- Only earlier comparisons and writers may narrow the current cost.
#guard pair "NO-NAT-1 512\nv\nk 256\nk 0\nlt 0 1\nmul 0 0 0\n" == some (16,16)
#guard pair "NO-NAT-1 512\nv\nk 256\nk 0\nmul 0 0 0\nlt 0 1\n" == some (1024,1024)
#guard pair "NO-NAT-1 512\nv\nk 256\nk 0\nne 0 1\nmul 2 2 0\nmul 0 0 0\n" == some (512,512)

-- A claimed zero product can have a 512-bit destination. Using the
-- current equation to narrow its own destination would miss this error.
-- The later self-product sees zero only if the first equation held.
#guard
  let p : Plan := ⟨512,[none,some 0],[.mul 1 1 0,.mul 0 0 0]⟩
  let z := 2^512 - 1
  prepare p [z] == some [z,0] && !check p [z] &&
    Bridge.residual (values [z,0]) (.mul 1 1 0) == z &&
    cap .expanded p == 2 && cap .residual p == 0 &&
    SingleRun.divisorCap p == 4

#print axioms cost_ok
#print axioms projected
#print axioms bits_le
#print axioms cap_le
#print axioms first
#print axioms accepted_count
#print axioms frequent_count
#print axioms trial_rate
end No.FirstFailure

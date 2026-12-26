import WireSumcheck

/- Algebraic compatibility of one payload matrix opening with the
   full-slot sumcheck. The matrix is a deterministic view of the prior
   message. Authenticating that view remains an explicit obligation. -/
namespace No.WireMatrix
open Encoding WireOpening WireSumcheck
variable {F : Type} [Lean.Grind.Field F] {p : Record.Plan}
  {k a w b i j : Nat}

-- Supported words have at least two bytes. This is the least power
-- of two that accommodates the entire block, including nonpowers.
def bits (p : Record.Plan) := (p.width/8-1).log2+1

theorem dimensions {source} (parsed : TextRecord.decodePlan source = some p) :
    p.width/8 ≤ 2^(bits p) ∧ (∀ d, p.width/8 ≤ 2^d → bits p ≤ d) ∧
    bits p ≤ 6 ∧ p.slots.length ≤ 2^12 := by
  obtain ⟨m,width,_,hi,slots,_⟩ := TextRecord.decoded_layout parsed
  have least (d) (fit : p.width/8 ≤ 2^d) : bits p ≤ d := by
    apply Nat.le_of_not_gt
    intro h
    have le := (Nat.le_log2 (by omega : p.width/8-1 ≠ 0)).mp
      (show d ≤ (p.width/8-1).log2 by unfold bits at h; omega)
    omega
  refine ⟨?_,least,least 6 (by omega),slots⟩
  have upper := @Nat.lt_log2_self (p.width/8-1)
  unfold bits
  omega

-- A quotient of 2^256+1 by q would be small and congruent to one
-- modulo 2^128. Then it would be one, which is too small.
private theorem top (valid : PrimeCheck.validK k) :
    (2^256+1) % PrimeCheck.modulus k ≠ 0 := by
  intro eq
  obtain ⟨c,h⟩ := Nat.dvd_of_mod_eq_zero eq
  obtain ⟨lo,hi,_⟩ := PrimeCheck.range valid
  have less : c < 9 := by
    apply Nat.lt_of_not_ge
    intro ge
    have := Nat.mul_le_mul_left (PrimeCheck.modulus k) ge
    omega
  have same := h
  rw [PrimeCheck.modulus,Nat.add_mul,Nat.one_mul,Nat.mul_right_comm k] at same
  have : c = 1 := by omega
  rw [this,Nat.mul_one] at h
  omega

private theorem power (z : F) (i : Nat) : domainPower i z = z^(2^i) := by
  induction i generalizing z with
  | zero => simp [domainPower] <;> grind
  | succ i ih =>
    rw [domainPower,ih,show z*z=z^2 by grind,Coset.power_power,Nat.pow_succ']

theorem denominator (passed : PrimeCheck.test k a = some w)
    (e : Air.Encoding F (PrimeCheck.modulus k)) (small : i < 6) :
    1 + (e.cast 256)^(2^i) ≠ 0 := by
  have valid := (PrimeCheck.test_iff.mp passed).1
  have lo := (PrimeCheck.range valid).1
  have one : e.cast 1 = 1 := by
    have nz : e.cast 1 ≠ 0 := by
      rw [← zero_cast e,Ne,e.eq,Nat.mod_eq_of_lt (show 1 < PrimeCheck.modulus k by omega),Nat.zero_mod]
      decide
    have id := e.mul 1 1
    simp at id
    grind
  have powers (n : Nat) : e.cast (256^n) = (e.cast 256)^n := by
    induction n with
    | zero => rw [Nat.pow_zero,Lean.Grind.Semiring.pow_zero,one]
    | succ n ih => rw [Nat.pow_succ,e.mul,ih,Lean.Grind.Semiring.pow_succ]
  have nz : (256^(2^i)+1) % PrimeCheck.modulus k ≠ 0 := by
    by_cases last : i = 5
    · subst i; exact top valid
    have le := Nat.pow_le_pow_right (by decide : 0 < 256)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ 4 by omega))
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Nat.succ_ne_zero _
  intro bad
  apply nz
  rw [← Nat.zero_mod (PrimeCheck.modulus k),← e.eq,e.add,powers,one,zero_cast e]
  grind

private theorem away (passed : PrimeCheck.test k a = some w)
    (e : Air.Encoding F (PrimeCheck.modulus k)) (small : b ≤ 6) :
    domainPower b (e.cast 256) ≠ 1 := by
  induction b with
  | zero =>
    have lo := (PrimeCheck.range (PrimeCheck.test_iff.mp passed).1).1
    have nz : e.cast 256 ≠ e.cast 1 := by
      rw [Ne,e.eq,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      decide
    have mult := e.mul 1 256
    rw [Nat.one_mul] at mult
    rw [domainPower]
    intro eq
    grind
  | succ b ih =>
    have prev := ih (by omega)
    rw [power] at prev
    have ne := denominator (i:=b) passed e (by omega)
    rw [power,Nat.pow_succ,← Coset.power_power]
    grind

theorem gain (passed : PrimeCheck.test k a = some w)
    (e : Air.Encoding F (PrimeCheck.modulus k)) (small : b ≤ 6) :
    scale b (e.cast 256) ≠ 0 := by
  have identity (z : F) (n : Nat) :
      (z-1)*scale n z = domainPower n z - 1 := by
    induction n generalizing z with
    | zero => rw [scale,domainPower]; grind
    | succ n ih => rw [scale,domainPower,← ih]; grind
  have neq := away passed e small
  have eq := identity (e.cast 256) b
  grind

-- No header positions in this matrix. Both kinds of padding are
-- canonical zeros, independent of the bytes at neighboring addresses.
def block (p : Record.Plan) (m : Bytes) (i : Nat) : Bytes :=
  if i < p.slots.length then (m.drop (WireStream.offset p i)).take (p.width/8) else []

def digit (cast : Nat → F) (bs : Bytes) (j : Nat) :=
  (bs[j]?.map fun x => cast x.toNat).getD 0

def matrix (p : Record.Plan) (cast : Nat → F) (m : Bytes) : WireSumcheck.Vector F :=
  fun z => digit cast (block p m (z / 2^bits p)) (z % 2^bits p)

private theorem at_cell (cast : Nat → F) (m : Bytes) (i : Nat) (lane : j < 2^bits p) :
    matrix p cast m (2^bits p*i+j) = digit cast (block p m i) j := by
  rw [matrix,Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt lane,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt lane]

theorem address (r : Bounded p) (cast : Nat → F) (live : i < p.slots.length)
    (lane : j < 2^bits p) (inWord : j < p.width/8) :
    let addr := headerSize + i*(p.width/8) + j
    headerSize ≤ addr ∧ addr < r.bytes.length ∧
    matrix p cast r.bytes (2^bits p*i+j) = digit cast r.bytes addr ∧
    matrix p cast r.bytes (2^bits p*i+j) =
      digit cast (little (2*r.limbs) (Record.values r.words i)) j := by
  have bound := Nat.mul_le_mul_right (p.width/8) (show i+1 ≤ p.slots.length from live)
  rw [Nat.succ_mul] at bound
  dsimp only
  rw [at_cell cast r.bytes i lane,block,if_pos live]
  refine ⟨by omega,by rw [message_size]; omega,?_,?_⟩
  · simp only [digit,List.getElem?_take,if_pos inWord,List.getElem?_drop,WireStream.offset]
  rw [WireStream.displacement r live]

theorem padding (cast : Nat → F) (m : Bytes) (lane : j < 2^bits p)
    (off : p.slots.length ≤ i ∨ p.width/8 ≤ j) :
    matrix p cast m (2^bits p*i+j) = 0 := by
  rw [at_cell cast m i lane]
  by_cases live : i < p.slots.length
  · have past := off.resolve_left (Nat.not_le_of_gt live)
    simp [digit,block,live,List.getElem?_take,Nat.not_lt.mpr past]
  simp [digit,block,live]

private theorem decode_block {q} (e : Air.Encoding F q) (bs : Bytes)
    (k : Nat) (fit : bs.length ≤ k) :
    horner k (digit e.cast bs) (e.cast 256) = e.cast (decode bs) := by
  induction k generalizing bs with
  | zero => simp at fit; subst bs; exact (zero_cast e).symm
  | succ k ih =>
    cases bs with
    | nil =>
      specialize ih [] (by simp)
      rw [horner,show (fun i => digit e.cast [] (i+1)) = digit e.cast [] by funext; rfl,ih]
      rw [decode,zero_cast e]; simp [digit]; grind
    | cons x xs =>
      rw [horner,decode,e.add,e.mul,← ih xs (Nat.le_of_succ_le_succ fit)]
      rfl

-- The public coordinates start with z = 256, squaring between bits.
def point : Nat → F → List F
  | 0, _ => []
  | b+1, z => z/(1+z) :: point b (z*z)

theorem coordinate (z : F) (lt : i < b) :
    (point b z)[i]? = some (z^(2^i) / (1 + z^(2^i))) := by
  induction b generalizing i z with
  | zero => omega
  | succ b ih =>
    cases i with
    | zero => simp [point] <;> grind
    | succ i =>
      rw [point,List.getElem?_cons_succ,ih _ (by omega),Nat.pow_succ',← Coset.power_power]
      rw [show z^2 = z*z by grind]

theorem length (z : F) (b : Nat) : (point b z).length = b := by
  induction b generalizing z <;> simp [point, *]

private theorem folded (b : Nat) (v : WireSumcheck.Vector F) (z : F) (i : Nat) :
    (point b z).foldl No.interpolate v i = mle b (fun j => v (2^b*i+j)) z := by
  induction b generalizing v z with
  | zero => simp [point,mle]
  | succ b ih =>
    rw [point,List.foldl_cons,ih,mle]
    congr 1
    funext j
    simp only [No.interpolate,Nat.pow_succ',Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

private theorem scaled (path : List F) (v : WireSumcheck.Vector F) (c : F) :
    c * evaluate v path = evaluate (fun j => c*v j) path := by
  induction path generalizing v with
  | nil => rfl
  | cons x xs ih =>
    change c * evaluate (No.interpolate v x) xs =
      evaluate (No.interpolate (fun j => c*v j) x) xs
    rw [ih]
    congr 1
    funext j
    unfold No.interpolate
    grind

-- Any indexed byte view with b low address coordinates and canonical
-- zero extension. The caller proves the indexing for its own layout.
theorem blocks (passed : PrimeCheck.test k a = some w)
    (e : Air.Encoding F (PrimeCheck.modulus k)) (cap : b ≤ 6)
    (v : WireSumcheck.Vector F) (rows : Nat → Bytes)
    (fit : ∀ i, (rows i).length ≤ 2^b)
    (atCell : ∀ i j, j < 2^b → v (2^b*i+j) = digit e.cast (rows i) j) (xs : List F) :
    scale b (e.cast 256) * evaluate v (point b (e.cast 256) ++ xs) =
      evaluate (fun i => e.cast (decode (rows i))) xs := by
  unfold evaluate
  rw [List.foldl_append]
  change scale _ _ * evaluate ((point b (e.cast 256)).foldl No.interpolate v) xs =
    evaluate (fun i => e.cast (decode (rows i))) xs
  rw [scaled]
  congr 1
  funext i
  rw [folded,column_link _ _ _ (away passed e cap)]
  have same (v w : Nat → F) (z : F) (n : Nat) (eq : ∀ j < n, v j = w j) :
      horner n v z = horner n w z := by
    induction n generalizing v w with
    | zero => rfl
    | succ n ih =>
      rw [horner,horner,eq 0 (by omega)]
      rw [ih _ _ (fun j h => eq (j+1) (by omega))]
  rw [same _ (digit e.cast (rows i)) _ _ (atCell i),decode_block e _ _ (fit i)]

-- The gain is No.scale, the product of all the public denominators.
-- All byte coordinates are fixed by the modulus and plan width.
theorem compatibility {source} (parsed : TextRecord.decodePlan source = some p)
    (passed : PrimeCheck.test k a = some w) (e : Air.Encoding F (PrimeCheck.modulus k))
    (m : Bytes) (xs : List F) :
    scale (bits p) (e.cast 256) *
      evaluate (matrix p e.cast m) (point (bits p) (e.cast 256) ++ xs) =
      evaluate (words p e.cast m) xs := by
  have ⟨fit,_,cap,_⟩ := dimensions parsed
  have enough (i) : (block p m i).length ≤ 2^bits p := by
    unfold block
    split <;> simp <;> omega
  rw [blocks passed e cap _ _ enough (fun i _ h => at_cell _ _ i h)]
  congr 1
  funext i
  rw [words,block]
  split
  · rfl
  · exact zero_cast e

def opened (p : Record.Plan) (cast : Nat → F) (auth : WireSumcheck.Opening F) :
    WireSumcheck.Opening F := fun xs y =>
  ∃ value, auth (point (bits p) (cast 256) ++ xs) value ∧ y = scale (bits p) (cast 256) * value

variable {d n : Nat} {source : String} {rs : List F} {u : F}

theorem complete (parsed : TextRecord.decodePlan source = some p)
    (passed : PrimeCheck.test k a = some w) (e : Air.Encoding F (PrimeCheck.modulus k))
    (r : Fixed p) (fit : p.slots.length ≤ 2^d)
    {auth : WireSumcheck.Opening F}
    (opens : ∀ zs, zs.length = bits p + d →
      auth zs (evaluate (matrix p e.cast r.bytes) zs))
    (n : Nat) (rs : List F) (u : F) :
    ∃ prove, ∀ path, path.length = d+2 → Verify (opened p e.cast auth)
      (wordWeights e.cast p n rs u) (direct e.cast p n rs u r.bytes) prove path := by
  apply word_complete r e fit
  intro xs len
  exact ⟨_,opens _ (by rw [List.length_append,length,len]),
    (compatibility parsed passed e r.bytes xs).symm⟩

-- The trusted opening must bind this padded payload view of the same
-- prior bytes. The fixed prefix spends no fresh challenges.
theorem sound {Ω : Type} {s : List Ω} {path : Ω → List F} {out : Ω → Bool}
    (parsed : TextRecord.decodePlan source = some p)
    (prior : Bytes → Prop) (r : Fixed p) (fixed : prior r.bytes)
    (passed : PrimeCheck.test k a = some w) (e : Air.Encoding F (PrimeCheck.modulus k))
    (fit : p.slots.length ≤ 2^d) {auth : WireSumcheck.Opening F}
    (binding : ∀ m, prior m → ∀ zs value, zs.length = bits p + d → auth zs value →
      value = evaluate (matrix p e.cast m) zs)
    {reply : Reply F} {prove : Strategy F}
    (wrong : ¬Answers r e.cast n rs u reply)
    (draws : Draws (PrimeCheck.modulus k) (d+2) s path)
    (accept : ∀ ω ∈ s, out ω = true →
      Verify (opened p e.cast auth) (wordWeights e.cast p n rs u) reply prove (path ω)) :
    PrimeCheck.modulus k * Distance.count s (fun ω => out ω = true) ≤ (1+2*d)*s.length := by
  apply word_sound prior r fixed e fit _ wrong (by unfold PrimeCheck.modulus; omega) draws accept
  rintro m hm xs y len ⟨value,ok,rfl⟩
  rw [binding m hm _ _ (by rw [List.length_append,length,len]) ok,compatibility parsed passed e]

-- A six-byte word uses eight lanes. Lane six cannot read the low
-- byte of the next word, and slot two is outside this payload.
#guard
  let p : Record.Plan := ⟨48,[none,none],[]⟩
  let m := List.replicate headerSize (255 : UInt8) ++ little 6 13 ++ little 6 19
  bits p == 3 && block p m 0 == little 6 13 && block p m 1 == little 6 19 && block p m 2 == []

#print axioms dimensions
#print axioms gain
#print axioms denominator
#print axioms address
#print axioms padding
#print axioms coordinate
#print axioms blocks
#print axioms compatibility
#print axioms complete
#print axioms sound
end No.WireMatrix

import NativeIdeal

/- Charge every actual byte request, counting longer XOF prefixes and
   rejected files. The native layout check runs after authentication,
   so this bound uses the wider statement parser's limit. -/
namespace No.NativeCost
open Encoding NativeCalls NativeBatchCalls NativeFri NativeFile NativeDriver
open NativeRetry (Attempt)
open ResidualSweep (Mode)
variable {A : Type} {hash : Suite} {source : String} {m : Mode} {p : Record.Plan}
  {fuel k a w : Nat} {passed : PrimeCheck.test k a = some w}
  {pin proof : Bytes} {text : String} {t : Transcript (PrimeField.checked passed)}

private theorem batch_count (valid : NativeMerkle.Proper hash)
    (f : MerklePrefix.Format A) (kind : MerklePrefix.Kind) (ids : List Nat)
    (p : BatchBytes.Batch A) (d : Bytes) :
    ((batch f kind ids p d).run hash).1.length ≤ 2^(f.height+1) := by
  rw [batch,Program.run_bind,simulation valid,List.length_append]
  apply Nat.le_trans _ (MerkleCalls.count f (NativeMerkle.digest valid) kind ids p)
  exact List.length_filterMap_le _ _

private theorem chain_count (hash : Suite) (p : Program Bool) (next : Unit → Program Bool) :
    ((chain p next).run hash).1.length ≤ (p.run hash).1.length + ((next ()).run hash).1.length := by
  rw [chain,Program.run_bind,List.length_append]
  apply Nat.add_le_add_left
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

-- Add the full binary-tree caps across decreasing layer heights.
private theorem layer_count (valid : NativeMerkle.Proper hash) (ids : List Nat)
    (ls : BatchBytes.Layers (NativeMerkle.R passed)) :
    ((layers passed ids ls).run hash).1.length ≤ 2^(ls.rounds+3) := by
  induction ls with
  | last => exact Nat.zero_le _
  | step d beta b tail ih =>
    rw [layers]
    apply Nat.le_trans (chain_count ..)
    apply Nat.le_trans (Nat.add_le_add (batch_count valid ..) ih)
    have h : (NativeMerkle.scalar passed (tail.rounds+2)).height ≤ tail.rounds+2 :=
      Nat.min_le_left _ _
    rw [BatchBytes.Layers.rounds,show tail.rounds+1+3 = tail.rounds+3+1 by omega,
      Nat.pow_succ 2 (tail.rounds+3),Nat.mul_two]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega)) _

-- A malformed statement or truncated prefix can never enter this
-- phase. A decoded packet can still fail any batch or arithmetic check.
private theorem authentication (valid : NativeMerkle.Proper hash)
    (derived : NativeFri.derive hash fuel passed pin text proof = .ok t) :
    ((authenticate passed pin t proof).run hash).1.length ≤ 2^19+2^18 := by
  rw [authenticate]
  split
  · exact Nat.zero_le _
  rename_i pack decoded
  obtain ⟨_,header,_⟩ := sources derived
  have high := (parse_size header).2.1
  have small : t.header.size.log2 ≤ 17 := by
    apply Nat.le_of_not_gt
    intro lt
    have := (Nat.le_log2 (by have := (parse_size header).1; omega)).mp
      (show 18 ≤ t.header.size.log2 by omega)
    omega
  have size := (NativeMerkle.agree (decoded:=pack) derived decoded).2.2.2
  apply Nat.le_trans (chain_count ..)
  apply Nat.add_le_add
  · exact Nat.le_trans (layer_count valid ..) (Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega))
  · apply Nat.le_trans (chain_count ..)
    rw [show ((Program.done _).run hash).1.length = 0 from rfl,Nat.add_zero]
    have h : (NativeMerkle.trace passed t.header.size.log2).height ≤ 17 := Nat.min_le_right _ _
    exact Nat.le_trans (batch_count valid ..) (Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega))

def transcriptCap (fuel : Nat) := (128+15+16)*fuel + 1

def fileCap (fuel : Nat) :=
  2 + NativeProjection.limit + transcriptCap fuel + (2^19+2^18)

private theorem finish_count (valid : NativeMerkle.Proper hash)
    (f : Attempt) (m : Mode) (p : Record.Plan) (bs : Bytes) (s : NativeProjection.Selection) :
    ((finish f m p bs s).run hash).1.length ≤ transcriptCap f.fuel + (2^19+2^18) := by
  rw [finish,Program.run_bind,List.length_append]
  apply Nat.add_le_add
  · exact Nat.le_trans (transcript_count ..) (by unfold transcriptCap; omega)
  · have same := NativeCalls.derive_eq hash f.fuel s.passed f.pin f.statement f.proof
    unfold NativeCalls.derive at same
    rw [same]
    cases derived : NativeFri.derive hash f.fuel s.passed f.pin f.statement f.proof with
    | error => exact Nat.zero_le _
    | ok t =>
      apply Nat.le_trans (chain_count ..)
      exact authentication valid derived

private theorem pin_count (valid : NativeMerkle.Proper hash)
    (f : Attempt) (m : Mode) (p : Record.Plan) (bs : Bytes) :
    ((pinned f m p bs).run hash).1.length ≤
      1 + (NativeProjection.limit + (transcriptCap f.fuel + (2^19+2^18))) := by
  rw [pinned,Program.run_bind,List.length_append]
  apply Nat.add_le_add (Nat.le_refl 1)
  split
  · rw [Program.run_bind,List.length_append]
    apply Nat.add_le_add (selector_count ..)
    split
    · exact Nat.zero_le _
    · exact finish_count valid ..
  · exact Nat.zero_le _

theorem file_count (valid : NativeMerkle.Proper hash) (source : String) (m : Mode) (f : Attempt) :
    ((NativeFile.program source m f).run hash).1.length ≤ fileCap f.fuel := by
  rw [NativeFile.program]
  split
  · rw [Program.run_bind,List.length_append]
    rename_i _ _ p input _ _
    have first : ((blake source.toUTF8.data.toList).run hash).1.length = 1 := rfl
    rw [first,prepare]
    split
    · split
      · change 1 + 0 ≤ _
        unfold fileCap; omega
      · rename_i bs _
        have rest : ((pinned f m p bs).run hash).1.length ≤ _ := pin_count valid f m p bs
        exact Nat.le_trans (Nat.add_le_add_left rest _) (by unfold fileCap; omega)
    · change 1 + 0 ≤ _
      unfold fileCap; omega
  · exact Nat.zero_le _

-- The public executable uses fuel 256 independently at each field draw.
theorem runtime_cap : fileCap 256 = 927139 := by decide

def byteCallCap (observers submissions : Nat) :=
  observers + submissions * fileCap 256

/-- Every reached operation spends its own kind of allowance. Count
    every observer reply of the requested width and both file verdicts. -/
inductive Certified : Nat → Nat → Driver 256 A → Prop where
  | done {o s x} : Certified o s (.done x)
  | observe {o s q next}
      (rest : ∀ bs : Bytes, bs.length = q.width → Certified o s (next bs)) :
      Certified (o+1) s (.observe q next)
  | submit {o s file next} {limit : file.fuel = 256}
      (rest : ∀ verdict, Certified o s (next verdict)) :
      Certified o (s+1) (.submit file limit next)

variable {o s : Nat} {driver : Driver 256 A}

theorem budget (source : String) (m : Mode) (caps : Certified o s driver) :
    NativeIdeal.Budget (compile source m driver) (byteCallCap o s) := by
  intro hash suite
  have valid : NativeMerkle.Proper hash := fun msg => suite.size .blake msg 32
  induction caps with
  | done => exact Nat.zero_le _
  | @observe o s q next _ ih =>
    have small := ih (q.answer hash) (suite.size ..)
    rw [compile,Program.run]
    change ((compile source m (next (q.answer hash))).run hash).1.length + 1 ≤ _
    unfold byteCallCap at *
    omega
  | @submit o s file next limit _ ih =>
    have checked := file_count valid source m file
    rw [limit] at checked
    rw [compile,Program.run_bind,List.length_append,Program.run_bind,List.length_append]
    specialize ih ((NativeFile.program source m file).run hash).2
    apply Nat.le_trans (Nat.add_le_add checked (Nat.add_le_add ih (Nat.le_refl 0)))
    unfold byteCallCap
    rw [Nat.succ_mul]
    omega

theorem ideal (m : Mode) (parsed : TextRecord.decodePlan source = some p)
    (caps : Certified o s driver) :
    let pool := NativeIdeal.tapes (compile source m driver) 256
    NativeIdeal.Bound parsed m (byteCallCap o s) pool (NativeIdeal.falseFile source m p driver) ∧
    NativeIdeal.Bound parsed m (byteCallCap o s) pool (NativeIdeal.falseAnswer source m p driver) :=
  ⟨NativeIdeal.sound driver parsed (budget source m caps),
    NativeIdeal.relation driver parsed (budget source m caps)⟩

-- Bound the integer numerator per byte call. Suppress the two factors
-- of 1/2 only in the quadratic collision terms. The denominator remains
-- exactly that of NativeIdeal.Bound.
private def stage (n d D : Nat) :=
  100000*(2^129*d*D) + 2^253*(n-1) +
    15*((Extraction.lost n+1)*d) + ((2*n)/6+1)*d + 2^119*d

private def collisions (Q : Nat) :=
  144 * (17*Q + 3*(144*Q) + (100000*Q + 144*Q))

private def perCall (n d D Q : Nat) :=
  2^256 * stage n d D + 2^253*d * collisions Q

private theorem stage_eq (Q n : Nat) (gate : Record.Plan) (room : 0 < 2^253-1-5*n) :
    (NativeIdeal.limits Q).total (SingleRun.standard gate n room) n =
      Q * stage n (2^253-1-5*n) (SingleRun.divisorCap gate) := by
  simp only [NativeIdeal.limits,Retry.Limits.total,Retry.price,SingleRun.standard,stage,
    NativeProjection.limit]
  rw [Nat.mul_comm 100000 Q, Nat.mul_assoc Q 100000]
  simp only [Nat.mul_add]

private theorem collisions_le (Q : Nat) :
    let H := 144*Q
    H*(17*Q) + 3*(H*(H-1)/2) + (H*(100000*Q) + H*(H-1)/2) ≤ Q * collisions Q := by
  intro H
  have half : H*(H-1)/2 ≤ H*H :=
    Nat.le_trans (Nat.div_le_self ..) (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have bound := Nat.add_le_add
    (Nat.add_le_add (Nat.le_refl (H*(17*Q))) (Nat.mul_le_mul_left 3 half))
    (Nat.add_le_add (Nat.le_refl (H*(100000*Q))) half)
  apply Nat.le_trans bound
  rw [collisions,← Nat.mul_assoc Q 144,Nat.mul_comm Q 144]
  rw [Nat.mul_left_comm 3 H,← Nat.mul_add,← Nat.mul_add,← Nat.mul_add]
  exact Nat.le_refl _

private theorem divisor_le (parsed : TextRecord.decodePlan source = some p) (m : Mode) :
    SingleRun.divisorCap (NativeProjection.plan m p) ≤ 4 := by
  obtain ⟨_,width,_,top,_⟩ := TextRecord.decoded_layout parsed
  have max : Bridge.bits (NativeProjection.plan m p).width (NativeProjection.plan m p).gates
      ≤ 1024 := by
    apply Bridge.bits_least.mpr
    intro g _
    change Bridge.exponent p.width g ≤ 1024
    cases g <;> simp [Bridge.exponent] <;> omega
  unfold SingleRun.divisorCap
  omega

private theorem linear {n d D Q : Nat}
    (rows : n ≤ 2^14) (small : d ≤ 2^253) (large : 2^253-1-5*2^14 ≤ d)
    (gates : D ≤ 4) (budget : Q ≤ 2^105) :
    2^105 * perCall n d D Q ≤ 2^256 * (2^253*d) := by
  have capCosts : perCall n d D Q ≤ perCall (2^14) (2^253) 4 (2^105) := by
    unfold perCall stage collisions Extraction.lost
    repeat first
      | exact Nat.le_refl _
      | assumption
      | apply Nat.add_le_add
      | apply Nat.mul_le_mul
      | apply Nat.div_le_div_right
      | apply Nat.sub_le_sub_right
  exact Nat.le_trans (Nat.mul_le_mul_left _ capCosts)
    (Nat.le_trans (by decide +kernel) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ large)))

theorem rate {Q : Nat} {pool : List NativeWorld.Tape} {bad : NativeWorld.Tape → Prop}
    {parsed : TextRecord.decodePlan source = some p}
    (bound : NativeIdeal.Bound parsed m Q pool bad) :
    2^105 * Distance.count pool bad ≤ Q * pool.length := by
  by_cases small : Q ≤ 2^105
  · let n := NativeRetry.rows m p
    let d := 2^253-1-5*n
    let gate := NativeProjection.plan m p
    let denominator := 2^256 * (2^253*d)
    have width : n ≤ 2^14 := (FriSize.layout parsed m).2.1
    have positive : 0 < denominator := Nat.mul_pos (Nat.two_pow_pos _)
      (Nat.mul_pos (Nat.two_pow_pos _) (NativeIdeal.room m parsed))
    have le := linear (d:=d) width (by unfold d; omega) (by unfold d; omega)
      (divisor_le parsed m) small
    have cost := bound.2
    rw [stage_eq] at cost
    have num := Nat.add_le_add
      (Nat.le_refl (2^256 * (Q * stage n d (SingleRun.divisorCap gate))))
      (Nat.mul_le_mul_left (2^253*d) (collisions_le Q))
    have capped : denominator * Distance.count pool bad ≤
        Q * perCall n d (SingleRun.divisorCap gate) Q * pool.length := by
      apply Nat.le_trans cost
      apply Nat.mul_le_mul_right
      apply Nat.le_trans num
      rw [perCall,Nat.mul_add Q,Nat.mul_left_comm Q (2^256),Nat.mul_left_comm Q (2^253*d)]
      exact Nat.le_refl _
    apply Nat.le_of_mul_le_mul_left _ positive
    rw [Nat.mul_left_comm]
    apply Nat.le_trans (Nat.mul_le_mul_left _ capped)
    rw [← Nat.mul_assoc, Nat.mul_left_comm (2^105) Q, ← Nat.mul_assoc denominator,
      Nat.mul_comm denominator Q]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)
  · have count := Distance.complement pool bad
    exact Nat.mul_le_mul (by omega) (by omega)

/-- Both false-acceptance events have probability at most
    byteCallCap o s / 2^105 in the finite ideal experiment. -/
theorem driver_rate (m : Mode) (parsed : TextRecord.decodePlan source = some p)
    (caps : Certified o s driver) :
    let pool := NativeIdeal.tapes (compile source m driver) 256
    0 < pool.length ∧
    2^105 * Distance.count pool (NativeIdeal.falseFile source m p driver) ≤
      byteCallCap o s * pool.length ∧
    2^105 * Distance.count pool (NativeIdeal.falseAnswer source m p driver) ≤
      byteCallCap o s * pool.length := by
  obtain ⟨files,answers⟩ := ideal m parsed caps
  exact ⟨files.1,rate files,rate answers⟩

-- A driver can branch on arbitrary earlier replies before submission.
-- With one file this allows another 121436 byte requests.
theorem below (m : Mode) (parsed : TextRecord.decodePlan source = some p)
    (caps : Certified o s driver) (small : byteCallCap o s < 2^20) :
    let pool := NativeIdeal.tapes (compile source m driver) 256
    2^85 * Distance.count pool (NativeIdeal.falseFile source m p driver) < pool.length ∧
    2^85 * Distance.count pool (NativeIdeal.falseAnswer source m p driver) < pool.length := by
  intro pool
  obtain ⟨live,first,second⟩ := driver_rate m parsed caps
  have tight (k : Nat) (le : 2^105 * k ≤ byteCallCap o s * pool.length) :
      2^85 * k < pool.length := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^20)
    rw [← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt le (Nat.mul_lt_mul_of_pos_right small live)
  exact ⟨tight _ first,tight _ second⟩

-- One arbitrary file and no additional observer queries.
def single (file : Attempt) (limit : file.fuel = 256) : Driver 256 Bool :=
  .submit file limit .done

theorem single_rate (m : Mode) (parsed : TextRecord.decodePlan source = some p)
    (file : Attempt) (limit : file.fuel = 256) :
    let d := single file limit
    let pool := NativeIdeal.tapes (compile source m d) 256
    2^85 * Distance.count pool (NativeIdeal.falseFile source m p d) < pool.length ∧
    2^85 * Distance.count pool (NativeIdeal.falseAnswer source m p d) < pool.length :=
  below (driver:=single file limit) m parsed
    (show Certified 0 1 _ from .submit fun _ => .done) (by decide)

#print axioms file_count
#print axioms runtime_cap
#print axioms budget
#print axioms ideal
#print axioms rate
#print axioms driver_rate
#print axioms below
#print axioms single_rate
end No.NativeCost

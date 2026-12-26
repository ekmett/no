import BitOpening

/- Public terminal computations of the bit-prefix audit. Both loops
   read the low coordinate first. No challenge restrictions are needed. -/
namespace No.PrefixEvaluation
open WireSumcheck RetainedRecord
variable {F K A : Type} [Lean.Grind.Field F]

-- Ones below k, one boundary value, then zeros.
private def row (k : Nat) (b : F) : Vector F :=
  fun i => if i < k then 1 else if i = k then b else 0

def step (k : Nat) (b z : F) :=
  if k%2 = 0 then (1-z)*b else 1-z+z*b

-- Division by two advances to the next bit of the original cutoff.
def scan (k : Nat) (b : F) : List F → F
  | [] => b
  | z::zs => scan (k/2) (step k b z) zs

private theorem fold (k : Nat) (b z : F) :
    No.interpolate (row k b) z = row (k/2) (step k b z) := by
  funext i
  unfold No.interpolate row step
  grind

private theorem boundary (k : Nat) (b : F) (zs : List F) :
    evaluate (row k b) zs = if k < 2^zs.length then scan k b zs else 1 := by
  induction zs generalizing k b with
  | nil =>
    change row k b 0 = if k < 1 then b else 1
    cases k <;> simp [row]
  | cons z zs ih =>
    change evaluate (No.interpolate (row k b) z) zs = _
    rw [fold,ih,scan,List.length_cons,Nat.pow_succ]
    have same : k/2 < 2^zs.length ↔ k < 2^zs.length*2 := by omega
    simp only [same]

theorem support (bytes : Nat) (zs : List F) :
    evaluate (PayloadBits.support F bytes) zs =
      if 8*bytes < 2^zs.length then scan (8*bytes) 0 zs else 1 := by
  have eq : PayloadBits.support F bytes = row (8*bytes) 0 := by
    funext i; simp [PayloadBits.support,row]
  rw [eq,boundary]

-- A positive-width payload contributes at least one odd lane. With
-- an empty payload the cube still has at least one address.
theorem strict (P : Record.Plan) (c : Profile P) (h : Nat) :
    8*(widths P c).sum < 2^BitOpening.depth P c h := by
  have room : 8*(widths P c).sum + BitOpening.suffix P c h ≤ 2^BitOpening.depth P c h :=
    PayloadBits.fits _ _
  have pos := Nat.two_pow_pos (BitOpening.depth P c h)
  by_cases someLane : 0 < BitOpening.suffix P c h
  · omega
  have empty : SupportOpening.live (.retained P c) = [] := by
    apply List.length_eq_zero_iff.mp
    unfold BitOpening.suffix SupportOpening.draws at someLane
    omega
  rw [SupportOpening.live_retained,List.filter_eq_nil_iff] at empty
  have eq : widths P c = (idsFor P c.allow).map (fun _ => 0) :=
    List.map_congr_left fun i hi => by simpa using empty i hi
  have none : (widths P c).sum = 0 := by simp [eq,List.map_const',List.sum_replicate_nat]
  omega

def equality (scale : F) : List F → List F → F
  | x::xs, z::zs => equality (scale * ((1-z)*(1-x) + z*x)) xs zs
  | _,_ => scale

theorem equality_eq (scale : F) (r zs : List F) (len : r.length = zs.length) :
    equality scale r zs = scale * evaluate (ByteRound.eqWeights r) zs := by
  induction r generalizing zs scale with
  | nil =>
    have nil : zs = [] := by simpa using len.symm
    subst zs
    simp [equality,evaluate,ByteRound.eqWeights]; grind
  | cons x xs ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      have head : No.interpolate (ByteRound.eqWeights (x::xs)) z =
          fun i => ((1-z)*(1-x)+z*x) * ByteRound.eqWeights xs i := by
        funext i
        simp [No.interpolate,ByteRound.eqWeights,Nat.mul_add_div]
        grind
      rw [equality,ih _ _ (by simpa using len)]
      change _ = scale * evaluate (No.interpolate (ByteRound.eqWeights (x::xs)) z) zs
      rw [head,← WireMatrix.scaled]
      grind

-- At the terminal, neither the opened scalar nor the public selector
-- evaluation need be Boolean.
theorem bit_gate (p : PrimeField.Modulus) (y s : PrimeField.Residue p) :
    (ByteRound.prefixFor 2 (PrimeField.encoding p).cast).gate y s = s * (y * (y-1)) := by
  rw [ByteRound.prefixFor_gate,ByteCheck.factors,ByteCheck.factors,ByteCheck.factors,
    show (PrimeField.encoding p).cast 0 = 0 from rfl,
    show (PrimeField.encoding p).cast 1 = 1 from rfl]
  grind

-- Keep the packet shape, authenticated scalar and request evaluation
-- unchanged. The last two public evaluations use only the two scans.
theorem verifyOne [DecidableEq F] {D : Nat} (L : ByteRound.Rule F D)
    (P : Record.Plan) (c : Profile P) (h : Nat) (auth : PublicCheck.Authenticator F K A)
    (key : K) (w : Vector F) (target : F) (pkt : PublicCheck.Packet F A) (path : List F) :
    let n := (widths P c).sum
    let d := BitOpening.depth P c h
    CombinedPacket.verifyOne L d auth key (PayloadBits.support F n) w target pkt path =
    match path.drop d with
    | [] => false
    | scale::zs =>
      decide (path.length = d+(d+1) ∧ pkt.coefficients.length = D*d) &&
      pkt.opening.any (auth key zs pkt.terminal) &&
      decide (CombinedPacket.replay D target pkt.coefficients zs = some
        (evaluate w zs * pkt.terminal + equality scale (path.take d) zs *
          L.gate pkt.terminal (scan (8*n) 0 zs))) := by
  intro n d
  unfold CombinedPacket.verifyOne
  cases rest : path.drop d with
  | nil => rfl
  | cons scale zs =>
    by_cases size : path.length = d+(d+1)
    · have len := congrArg List.length rest
      simp only [List.length_drop,List.length_cons] at len
      have count : zs.length = d := by omega
      have both : (path.take d).length = zs.length := by rw [List.length_take]; omega
      have fit : 8*n < 2^zs.length := by rw [count]; exact strict P c h
      dsimp only
      rw [support,if_pos fit,equality_eq _ _ _ both,Lean.Grind.Semiring.mul_assoc scale]
    · simp [size]

-- Empty payload with no reserve, and a full cube in the generic
-- calculation. The latter has a high bit beyond the supplied path.
#guard
  let P : Record.Plan := ⟨16,[none,some 0],[.le 0 1]⟩
  let c := Profile.honest P
  let zs : List Rat := [2,0,-1]
  (widths P c).sum == 0 && BitOpening.suffix P c 0 == 0 && BitOpening.depth P c 0 == 0 &&
    scan 0 (0 : Rat) [] == evaluate (PayloadBits.support Rat 0) [] &&
    scan 8 0 zs == 0 && evaluate (PayloadBits.support Rat 1) zs == 1

-- Distinct low and high coordinates and a non-Boolean path.
#guard
  let zs : List Rat := [2,0,1,-3,5]
  let r : List Rat := [1,0,1/2,7,-1]
  scan 24 0 zs == 16 && scan 24 0 zs == evaluate (PayloadBits.support Rat 3) zs &&
    equality 3 r zs == 1755 && equality 3 r zs == 3*evaluate (ByteRound.eqWeights r) zs

#print axioms support
#print axioms strict
#print axioms equality_eq
#print axioms bit_gate
#print axioms verifyOne
end No.PrefixEvaluation

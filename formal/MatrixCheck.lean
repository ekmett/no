import PublicCheck
import PublicMatrix

/- One public arithmetic check with a verifier-supplied authenticator.
   The token authenticates the unscaled matrix value. The packet carries
   only its ordinary terminal scalar and the original evidence field. -/
namespace No.MatrixCheck
open PublicMatrix PublicCheck WireSumcheck WireOpening PaddingMask
variable {F K A Ω : Type} [Lean.Grind.Field F] {k a w : Nat}
  {p : Rows} {h : Nat} {u : F}

def unscale (cast : Nat → F) (y : F) := y / scale 6 (cast 256)

def adapt (cast : Nat → F) (auth : Authenticator F K A) : Authenticator F K A :=
  fun key zs y token => auth key (WireMatrix.point 6 (cast 256) ++ zs) (unscale cast y) token

variable (passed : PrimeCheck.test k a = some w) (e : Air.Encoding F (PrimeCheck.modulus k))

include passed in
theorem unscale_iff (y v : F) :
    unscale e.cast y = v ↔ y = scale 6 (e.cast 256) * v := by
  have nz := WireMatrix.gain passed e (Nat.le_refl 6)
  unfold unscale
  grind

variable [DecidableEq F] (s : Schedule F) (auth : Authenticator F K A) (key : K)

-- The public statement fixes the plan, row profile and reserve count.
-- Shortening a retained word does not move its declaration address.
def verify (p : Rows) (h : Nat) (cast : Nat → F) (u : F)
    (claim : Extraction.Slot → F) (reply : Reply F) (packet : Packet F A) (path : List F) : Bool :=
  decide (s.reserve.length = h) &&
    PublicCheck.verify s (adapt cast auth) key p cast (depth p.plan h) u claim reply packet path

-- For each token the executable check is exactly the existential
-- matrix-opening relation. The quotient is its unique possible value.
include passed in
theorem verify_iff {claim : Extraction.Slot → F} {reply : Reply F}
    {packet : Packet F A} {path : List F} :
    verify s auth key p h e.cast u claim reply packet path = true ↔
      s.reserve.length = h ∧ ∃ proof, PublicCheck.decode reply packet path = some proof ∧
        PublicOpening.Accept s p e.cast (depth p.plan h) u claim reply
          (opened e.cast (opening auth key packet.opening)) proof path := by
  have same : opening (adapt e.cast auth) key packet.opening =
      opened e.cast (opening auth key packet.opening) := by
    funext zs y
    apply propext
    constructor
    · exact fun hit => ⟨unscale e.cast y,hit,(unscale_iff passed e _ _).mp rfl⟩
    · rintro ⟨v,hit,eq⟩
      rw [← (unscale_iff passed e _ _).mpr eq] at hit
      exact hit
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,PublicCheck.verify_iff,same]

theorem required {cast : Nat → F} {claim : Extraction.Slot → F} {reply : Reply F}
    {packet : Packet F A} {path : List F}
    (ok : verify s auth key p h cast u claim reply packet path = true) :
    s.reserve.length = h ∧ PublicOpening.Layout s p (depth p.plan h) u ∧
    packet.coefficients.length = 2*(depth p.plan h+3) ∧
    ∃ a b z xs token, path = a::b::z::xs ∧ z ≠ 0 ∧ xs.length = depth p.plan h+2 ∧
      packet.opening = some token ∧
      auth key (WireMatrix.point 6 (cast 256) ++ z::xs) (unscale cast packet.terminal) token = true := by
  obtain ⟨size,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨len,a,b,z,xs,token,rfl,nz,width,tok,hit⟩ := PublicCheck.required s _ key cast ok
  obtain ⟨_,_,lay,_,_⟩ := (PublicCheck.verify_iff ..).mp ok
  exact ⟨of_decide_eq_true size,lay,len,a,b,z,xs,token,rfl,nz,width,tok,hit⟩

-- At a full opening the executable tests exactly the original five
-- affine claims. Under a retained profile it uses that profile's
-- partition, including the affine gates kept by the width checks.
theorem matched {cast : Nat → F} {claim : Extraction.Slot → F} {reply : Reply F}
    {packet : Packet F A} {path : List F}
    (ok : verify s auth key p h cast u claim reply packet path = true) :
    claim = match p.profile with
      | none => WireOpening.claims cast p.plan s.n s.active u reply
      | some c => RetainedOpening.claims p.plan c.allow cast s.n s.active u reply := by
  obtain ⟨_,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,accepted⟩ := (PublicCheck.verify_iff ..).mp ok
  rcases path with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> try exact False.elim accepted
  rw [PublicOpening.Accept] at accepted
  rw [accepted.2.1]
  obtain ⟨P,_|c⟩ := p
  · funext j
    change (Rows.query cast (.full P) s.n s.active u j).bias + reply.get j = _
    rw [Rows.query_full]
    rfl
  · rfl

variable (x : Witness p h) (valid : RetainedRecord.Valid p.plan)
  (lay : PublicOpening.Layout s p (depth p.plan h) u) (count : s.reserve.length = h)

include passed valid lay count in
theorem complete (odd : (2:F) ≠ 0) (a b z : F) (nz : z ≠ 0)
    (xs : List F) (len : xs.length = depth p.plan h+2) (token : A)
    (opens : let pt := WireMatrix.point 6 (e.cast 256) ++ z::xs
             auth key pt (evaluate (matrix e.cast (frame x)) pt) token = true) :
    let d := depth p.plan h
    let c := coins x s e.cast count
    let reply := MaskedWire.respond s x.record e.cast c u
    let claim := Rows.claims e.cast p s.n s.active u reply
    let proof := PublicOpening.transcript (PublicOpening.data s p e.cast d x.record.block c)
      (lane x e.cast) (PublicOpening.coefficients s p e.cast d u a b) (z::xs)
    verify s auth key p h e.cast u claim reply (encode proof (some token)) (a::b::z::xs) = true := by
  intro d c reply claim proof
  have good := PublicMatrix.complete x s valid passed e lay count
    (auth:=fun zs v => v = evaluate (matrix e.cast (frame x)) zs) (fun _ _ => rfl) a b z nz xs len
  obtain ⟨layout,agree,nonzero,width,⟨_,rfl,scaled⟩,checks⟩ := good
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true count,PublicCheck.complete s _ key e.cast odd
    ⟨layout,agree,nonzero,width,?_,checks⟩⟩
  change auth key _ (unscale e.cast proof.terminal) token = true
  rwa [(unscale_iff passed e _ _).mpr scaled]

-- The verifier's public key must bind the plan, profile and framed
-- statement before field selection. The token certifies one value at
-- one point. Validity of the frame is a separate premise.
include passed valid lay count in
theorem sound (prior : K → Frame p h → Prop) (fixed : prior key (frame x))
    (binding : ∀ m, prior key m → ∀ zs : List F, zs.length = depth p.plan h+3 →
      let pt := WireMatrix.point 6 (e.cast 256) ++ zs
      ∀ v token, auth key pt v token = true → v = evaluate (matrix e.cast m) pt)
    {reply : Reply F}
    (wrong : reply ≠ MaskedWire.respond s x.record e.cast (coins x s e.cast count) u)
    {tapes : List Ω} {points : Ω → List F} {packets : Ω → Packet F A}
    (issue : Issue F) (draws : Draws (PrimeCheck.modulus k) (depth p.plan h+3+2) tapes points)
    (causal : ∀ ω ∈ tapes, issued issue (packets ω) (points ω))
    (claim : Extraction.Slot → F) :
    PrimeCheck.modulus k * Distance.count tapes (fun ω =>
      verify s auth key p h e.cast u claim reply (packets ω) (points ω) = true) ≤
      (1+2*(depth p.plan h+3)) * tapes.length := by
  simp only [verify,count,decide_true,Bool.true_and]
  let c := coins x s e.cast count
  let R := lane x e.cast
  refine PublicCheck.sound s (adapt e.cast auth) key lay (fun m => m = x.record.block)
    x.record rfl e (by unfold PrimeCheck.modulus; omega) (fun c' R' => c' = c ∧ R' = R)
    c R ⟨rfl,rfl⟩ ?_ wrong issue draws causal claim
  rintro _ rfl _ _ ⟨rfl,rfl⟩ zs y len token hit
  have eq := binding _ fixed zs len _ token hit
  exact ((unscale_iff passed e _ _).mp eq).trans
    (compatibility x s valid passed e lay.valid count zs)

#print axioms unscale_iff
#print axioms verify_iff
#print axioms required
#print axioms matched
#print axioms complete
#print axioms sound
end No.MatrixCheck

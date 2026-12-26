import CombinedCheck
import PublicCheck

/- The coefficient stream is typed in the selected field. The final
   scalar and its external evidence remain separate packet fields.
   No byte decoder or source of challenges is specified here. -/
namespace No.CombinedPacket
open WireSumcheck Polynomial
open PublicCheck (Packet Authenticator)
open WireOpening (Reply)

variable {F K A : Type} [Lean.Grind.Field F] {D d : Nat}

def horner : List F → F → F
  | [], _ => 0
  | a::cs, x => a + x * horner cs x

-- Store c₀,c₂,...,c_D in this order. The two endpoints sum to
-- the previous target, so the linear coefficient is determined.
def polynomial (target : F) : List F → F → F
  | [], _ => 0
  | a::cs, x => a + x * (target-a-a-horner cs 1 + x*horner cs x)

private theorem bound (a : F) (cs : List F) :
    Degree cs.length (horner (a::cs)) := by
  induction cs generalizing a with
  | nil =>
    have eq : horner [a] = fun _ => a := by funext x; simp [horner] <;> grind
    rw [eq]
    exact .constant _
  | cons x xs ih => exact .step _ (ih x)

theorem endpoints (target : F) (cs : List F) (two : 2 ≤ D) (len : cs.length = D) :
    Degree D (polynomial target cs) ∧
    target = polynomial target cs 0 + polynomial target cs 1 := by
  rcases cs with _|⟨a,_|⟨c,cs⟩⟩ <;> simp at len
  · omega
  · omega
  subst D
  exact ⟨.step _ (.step _ (bound c cs)),by simp only [polynomial]; grind⟩

private theorem represent {n : Nat} {g : F → F} (deg : Degree n g) :
    ∃ cs : List F, cs.length = n+1 ∧ horner cs = g := by
  induction deg with
  | constant a => exact ⟨[a],rfl,by funext; simp [horner] <;> grind⟩
  | step a _ ih =>
    obtain ⟨cs,len,rfl⟩ := ih
    exact ⟨a::cs,by simp [len],rfl⟩

theorem compress {g : F → F} (two : 2 ≤ D) (deg : Degree D g) :
    ∃ cs : List F, cs.length = D ∧ polynomial (g 0 + g 1) cs = g := by
  obtain ⟨_|⟨a,_|⟨b,cs⟩⟩,len,rfl⟩ := represent deg <;> simp at len
  · omega
  refine ⟨a::cs,by simp [len],?_⟩
  funext x
  simp only [polynomial,horner]
  grind

def replay (D : Nat) (target : F) (cs : List F) : List F → Option F
  | [] => if cs.isEmpty then some target else none
  | x::xs =>
    if (cs.take D).length = D then replay D (polynomial target (cs.take D) x) (cs.drop D) xs
    else none

-- The old quadratic checker accepts exactly the same pairs.
theorem quadratic (target : F) (cs path : List F) :
    replay 2 target cs path = PublicCheck.replay target cs path := by
  induction path generalizing target cs with
  | nil => rcases cs with _|⟨a,_|⟨b,cs⟩⟩ <;> rfl
  | cons x xs ih =>
    rcases cs with _|⟨a,_|⟨c,cs⟩⟩ <;> simp [replay,PublicCheck.replay]
    have eq : polynomial target [a,c] x = PublicCheck.polynomial target a c x := by
      simp only [polynomial,horner,PublicCheck.polynomial]
      grind
    rw [eq,ih]

-- The prefix-bit audit subtracts c₀,c₂,c₃,c₄ from the target, then
-- subtracts c₀ once more. This is the resulting Horner evaluation.
theorem quartic (target a c d e x : F) :
    polynomial target [a,c,d,e] x =
      a + x * ((target-a-c-d-e-a) + x * (c + x * (d + x * e))) := by
  simp only [polynomial,horner]
  grind

abbrev Stream (F : Type) := List F → List F
abbrev Issuer (F : Type) := F → F → List F → F → Stream F

-- Each chunk must have been determined by draws already seen.
def sent (D : Nat) (issue : Stream F) (cs : List F) : List F → Prop
  | [] => True
  | x::xs => issue [] = cs.take D ∧
    sent D (fun tail => issue (x::tail)) (cs.drop D) xs

def rounds (target : F) (issue : Stream F) : Prover F
  | [] => polynomial target (issue [])
  | x::xs => rounds (polynomial target (issue []) x) (fun tail => issue (x::tail)) xs

theorem replay_iff (two : 2 ≤ D) {issue : Stream F} {cs zs : List F}
    (ordered : sent D issue cs zs) (target : F) (last : Opening F) :
    (∃ y, replay D target cs zs = some y ∧ last zs y) ↔
      cs.length = D*zs.length ∧ PathCheck D last (rounds target issue) target zs := by
  induction zs generalizing issue cs target last with
  | nil =>
    cases cs with
    | nil => simp [replay,PathCheck]
    | cons => simp [replay]
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := ordered
    by_cases fits : D ≤ cs.length
    · rw [replay,List.length_take,if_pos (Nat.min_eq_left fits)]
      have ok := endpoints target (cs.take D) two (by simp [fits])
      rw [ih tail _ (fun path => last (x::path)),List.length_drop,List.length_cons,Nat.mul_succ]
      rw [PathCheck,rounds,first]
      have same : (fun path => rounds target issue (x::path)) =
          rounds (polynomial target (cs.take D) x) (fun path => issue (x::path)) := by
        funext path; rw [rounds,first]
      rw [same]
      exact ⟨fun ⟨len,pass⟩ => ⟨by omega,ok.1,ok.2,pass⟩,fun ⟨len,_,_,pass⟩ => ⟨by omega,pass⟩⟩
    · have tooShort : min D cs.length ≠ D := by omega
      simp only [replay,List.length_take,if_neg tooShort,List.length_cons,Nat.mul_succ]
      have impossible : cs.length ≠ D*xs.length + D := by omega
      simp [impossible]


def issuedOne (D d : Nat) (issue : List F → F → Stream F) (pkt : Packet F A)
    (path : List F) : Prop :=
  match path.drop d with
  | [] => True
  | c::zs => sent D (issue (path.take d) c) pkt.coefficients zs

def issued (D d : Nat) (issue : Issuer F) (pkt : Packet F A) : List F → Prop
  | x::y::path => issuedOne D d (issue x y) pkt path
  | _ => True

def strategy (issue : Issuer F) (reply : Reply F) : CombinedCheck.Strategy F :=
  fun x y r scale => rounds (combine x y reply) (issue x y r scale)

def pinned (auth : Authenticator F K A) (key : K) (pkt : Packet F A) : Opening F :=
  fun zs y => y = pkt.terminal ∧ PublicCheck.opening auth key pkt.opening zs y

variable [DecidableEq F]

def verifyOne (L : ByteRound.Rule F D) (d : Nat) (auth : Authenticator F K A) (key : K)
    (a w : Vector F) (target : F) (pkt : Packet F A) (path : List F) : Bool :=
  match path.drop d with
  | [] => false
  | c::zs =>
    decide (path.length = d+(d+1) ∧ pkt.coefficients.length = D*d) &&
    pkt.opening.any (auth key zs pkt.terminal) &&
    decide (replay D target pkt.coefficients zs = some
      (evaluate w zs * pkt.terminal + c * (evaluate (ByteRound.eqWeights (path.take d)) zs *
        L.gate pkt.terminal (evaluate a zs))))

def verify (L : ByteRound.Rule F D) (d : Nat) (auth : Authenticator F K A) (key : K)
    (a : Vector F) (request : Requests F) (reply : Reply F) (pkt : Packet F A) : List F → Bool
  | x::y::path => verifyOne L d auth key a (request x y) (combine x y reply) pkt path
  | _ => false

variable {L : ByteRound.Rule F D} {auth : Authenticator F K A} {key : K}
  {a w : Vector F} {request : Requests F} {reply : Reply F} {pkt : Packet F A}
  {path : List F} {target : F} {issue : Issuer F}

theorem verifyOne_iff {source : List F → F → Stream F} (h : issuedOne D d source pkt path) :
    verifyOne L d auth key a w target pkt path = true ↔
    path.length = d+(d+1) ∧ pkt.coefficients.length = D*d ∧
      CombinedCheck.VerifyOne L d (pinned auth key pkt) a w target
        (fun r c => rounds target (source r c)) path := by
  unfold verifyOne CombinedCheck.VerifyOne
  unfold issuedOne at h
  cases hp : path.drop d with
  | nil => simp
  | cons c zs =>
    rw [hp] at h
    dsimp only at h ⊢
    have result := replay_iff L.two h target
      (CombinedCheck.finish L (pinned auth key pkt) a w (path.take d) c)
    have len := congrArg List.length hp
    simp only [List.length_drop,List.length_cons] at len
    by_cases size : path.length = d+(d+1)
    · have eq : zs.length = d := by omega
      rw [eq] at result
      by_cases shape : pkt.coefficients.length = D*d
      · rw [← result]
        simp [CombinedCheck.finish,pinned,PublicCheck.opening,size,shape]
        grind
      · simp [size,shape]
    · simp [size]

theorem verify_iff (h : issued D d issue pkt path) :
    verify L d auth key a request reply pkt path = true ↔
    path.length = d+(d+1)+2 ∧ pkt.coefficients.length = D*d ∧
      CombinedCheck.Verify L d (pinned auth key pkt) a request reply (strategy issue reply) path := by
  rcases path with _|⟨x,_|⟨y,tail⟩⟩ <;> try simp [verify,CombinedCheck.Verify]
  exact verifyOne_iff (source:=issue x y) h

-- A fixed issuer works on all accepting tapes. Evidence may depend on
-- the completed path, but the external key and authenticator stay fixed.
omit [DecidableEq F] in
private theorem weaken {P Q : Opening F} (stronger : ∀ xs y, P xs y → Q xs y)
    {g : Prover F} (h : PathCheck D P g target path) : PathCheck D Q g target path := by
  induction path generalizing P Q g target with
  | nil => exact stronger [] target h
  | cons x xs ih =>
    rw [PathCheck] at h ⊢
    exact ⟨h.1,h.2.1,ih (fun tail => stronger (x::tail)) h.2.2⟩

theorem ordered_one {source : List F → F → Stream F} (h : issuedOne D d source pkt path)
    (ok : verifyOne L d auth key a w target pkt path = true) :
    CombinedCheck.VerifyOne L d (PublicCheck.authenticated auth key) a w target
      (fun r c => rounds target (source r c)) path := by
  have got := ((verifyOne_iff h).mp ok).2.2
  unfold CombinedCheck.VerifyOne at got ⊢
  split at got <;> simp_all only
  apply weaken _ got
  rintro xs y ⟨value,⟨_,tok⟩,eq⟩
  refine ⟨value,?_,eq⟩
  cases op : pkt.opening with
  | none => simp [PublicCheck.opening,op] at tok
  | some token => exact ⟨token,by simpa [PublicCheck.opening,op] using tok⟩

theorem ordered (h : issued D d issue pkt path)
    (ok : verify L d auth key a request reply pkt path = true) :
    CombinedCheck.Verify L d (PublicCheck.authenticated auth key) a request reply
      (strategy issue reply) path := by
  rcases path with _|⟨x,_|⟨y,tail⟩⟩ <;> try contradiction
  exact ordered_one (source:=issue x y) (path:=tail) (target:=combine x y reply)
    (w:=request x y) h ok

-- A single decoded stream can also be inspected after the fact. This
-- supplies no common issuer across different tapes.
def chunks (D : Nat) (cs : List F) : Stream F :=
  fun prior => (cs.drop (D*prior.length)).take D

omit [Lean.Grind.Field F] [DecidableEq F] in
theorem sent_chunks (D : Nat) (cs zs : List F) : sent D (chunks D cs) cs zs := by
  induction zs generalizing cs with
  | nil => trivial
  | cons x xs ih =>
    have eq : (fun tail => chunks D cs (x::tail)) = chunks D (cs.drop D) := by
      funext tail
      simp [chunks,List.drop_drop,Nat.mul_succ,Nat.add_comm]
    rw [sent,eq]
    exact ⟨by simp [chunks],ih _⟩

omit [Lean.Grind.Field F] [DecidableEq F] in
private theorem issued_chunks (D d : Nat) (pkt : Packet F A) (path : List F) :
    issued D d (fun _ _ _ _ => chunks D pkt.coefficients) pkt path := by
  rcases path with _|⟨_,_|⟨_,path⟩⟩ <;> try trivial
  rw [issued,issuedOne]
  split
  · trivial
  · exact sent_chunks ..

theorem decoded_iff :
    verify L d auth key a request reply pkt path = true ↔
    path.length = d+(d+1)+2 ∧ pkt.coefficients.length = D*d ∧
      CombinedCheck.Verify L d (pinned auth key pkt) a request reply
        (strategy (fun _ _ _ _ => chunks D pkt.coefficients) reply) path :=
  verify_iff (issued_chunks ..)

theorem required (ok : verify L d auth key a request reply pkt path = true) :
    path.length = d+(d+1)+2 ∧ pkt.coefficients.length = D*d ∧
    ∃ x y r c zs token, path = x::y::(r ++ c::zs) ∧
      r.length = d ∧ zs.length = d ∧ pkt.opening = some token ∧
      auth key zs pkt.terminal token = true := by
  obtain ⟨size,shape,_⟩ := decoded_iff.mp ok
  refine ⟨size,shape,?_⟩
  rcases path with _|⟨x,_|⟨y,tail⟩⟩ <;> try contradiction
  simp only [List.length_cons] at size
  rw [verify,verifyOne] at ok
  cases h : tail.drop d with
  | nil => simp [h] at ok
  | cons c zs =>
    rw [h] at ok
    have len := congrArg List.length h
    simp only [List.length_drop,List.length_cons] at len
    have accepted := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    cases tok : pkt.opening with
    | none => simp [tok] at accepted
    | some t =>
      refine ⟨x,y,tail.take d,c,zs,t,?_,by rw [List.length_take]; omega,by omega,rfl,?_⟩
      · rw [← h,List.take_append_drop]
      · simpa [tok] using accepted

-- The prefix-bit audit sends d quartic chunks and one terminal field
-- element. The opening token is separate and cannot replace a scalar.
theorem bit_length {cast : Nat → F}
    (ok : verify (ByteRound.prefixFor 2 cast) d auth key a request reply pkt path = true) :
    (pkt.coefficients ++ [pkt.terminal]).length = 4*d+1 := by
  rw [List.length_append,(required ok).2.1]
  rfl

-- Existence suffices for honest encoding. The chosen representation
-- depends only on the round polynomial, before its challenge is known.
noncomputable def encode (D : Nat) (g : F → F) : List F :=
  open Classical in
  if h : ∃ cs : List F, cs.length = D ∧ polynomial (g 0 + g 1) cs = g then h.choose else []

omit [DecidableEq F] in
private theorem encode_ok (two : 2 ≤ D) {g : Prover F} {last : Opening F}
    (ok : PathCheck D last g target path) :
    ∃ cs y, sent D (fun prior => encode D (g prior)) cs path ∧
      replay D target cs path = some y ∧ last path y := by
  induction path generalizing g last target with
  | nil => exact ⟨[],_,trivial,rfl,ok⟩
  | cons x xs ih =>
    obtain ⟨deg,sum,tail⟩ := ok
    have good : (encode D (g [])).length = D ∧ polynomial target (encode D (g [])) = g [] := by
      rw [sum,encode,dif_pos (compress two deg)]
      exact (compress two deg).choose_spec
    obtain ⟨cs,y,issued,run,done⟩ := ih tail
    let head := encode D (g [])
    have len : head.length = D := good.1
    have take := List.take_left (l₁:=head) (l₂:=cs)
    have drop := List.drop_left (l₁:=head) (l₂:=cs)
    rw [len] at take drop
    refine ⟨head++cs,y,⟨take.symm,?_⟩,?_,done⟩
    · rw [drop]
      exact issued
    · rw [replay,if_pos (by simp [len]),take,drop,good.2]
      exact run

theorem pack {g : CombinedCheck.Issue F} (len : path.length = d+(d+1))
    (ok : CombinedCheck.VerifyOne L d (PublicCheck.authenticated auth key) a w target g path) :
    ∃ pkt, issuedOne D d (fun r c prior => encode D (g r c prior)) pkt path ∧
      verifyOne L d auth key a w target pkt path = true := by
  unfold CombinedCheck.VerifyOne at ok
  cases h : path.drop d with
  | nil => simp [h] at ok
  | cons c zs =>
    rw [h] at ok
    obtain ⟨cs,y,sent,run,value,⟨token,hit⟩,eq⟩ := encode_ok L.two ok
    refine ⟨⟨cs,value,some token⟩,?_,?_⟩
    · rw [issuedOne,h]
      exact sent
    · simp [verifyOne,h,len,hit,run,eq]
      have shape := ((replay_iff L.two sent target (fun _ _ => True)).mp ⟨y,run,trivial⟩).1
      have size := congrArg List.length h
      simp only [List.length_drop,List.length_cons] at size
      rwa [show zs.length = d by omega] at shape

theorem complete_one {v : Vector F} (valid : ∀ i < 2^d, L.gate (v i) (a i) = 0)
    (opens : ∀ xs, xs.length = d → PublicCheck.authenticated auth key xs (evaluate v xs))
    (w : Vector F) :
    ∃ issue, ∀ path : List F, path.length = d+(d+1) →
      ∃ pkt, issuedOne D d issue pkt path ∧ verifyOne L d auth key a w (Wiring.dot v w (2^d)) pkt path = true :=
  ⟨_,fun path len => pack len (CombinedCheck.complete_one valid opens w path len)⟩

theorem complete {v : Vector F}
    (dots : ∀ x y, Wiring.dot v (request x y) (2^d) = combine x y reply)
    (valid : ∀ i < 2^d, L.gate (v i) (a i) = 0)
    (opens : ∀ xs, xs.length = d → PublicCheck.authenticated auth key xs (evaluate v xs)) :
    ∃ issue, ∀ path : List F, path.length = d+(d+1)+2 →
      ∃ pkt, issued D d issue pkt path ∧ verify L d auth key a request reply pkt path = true := by
  refine ⟨fun x y r c prior =>
    encode D (CombinedCheck.honest L d v a (request x y) r c prior),?_⟩
  rintro (_|⟨x,_|⟨y,tail⟩⟩) len <;> simp at len
  have ok := CombinedCheck.complete_one valid opens (request x y) tail len
  rw [dots] at ok
  exact pack len ok

-- Prefix bit case. M=[1,2], S=[1,0], W=[3,0], r=2, scale=5.
-- The second value is outside the checked prefix. The honest quartic
-- 3 - 5x + 12x² + 5x³ - 15x⁴ gives -159 at x=2, with M(2)=3.
#guard Id.run do
  let L := ByteRound.prefixFor 2 (fun i : Nat => (i : Rat))
  let a := vector [1,0]
  let w := vector [3,0]
  let cs : List Rat := [3,12,5,-15]
  let packet : Packet Rat Nat := ⟨cs,3,some 17⟩
  let auth : Authenticator Rat Nat Nat := fun key zs y token =>
    key == token && zs == [2] && y == 3
  let check := verify L 1 auth 17 a (fun _ _ => w) ⟨3,0,0⟩
  let path : List Rat := [7,11,2,5,2]
  let g := CombinedCheck.honest L 1 (vector [1,2]) a w [2] 5 []
  return polynomial 3 cs 2 == -159 && g 2 == -159 && check packet path &&
    !check {packet with coefficients := cs.drop 1} path &&
    !check {packet with coefficients := cs ++ [0]} path &&
    !check {packet with coefficients := [3,12,6,-15]} path &&
    !check {packet with terminal := 4} path &&
    !check {packet with opening := none} path &&
    !check {packet with opening := some 18} path &&
    !check packet (path.drop 1) && !check packet (path ++ [2]) &&
    !check packet [7,11,2,6,2]

#print axioms endpoints
#print axioms compress
#print axioms quadratic
#print axioms quartic
#print axioms decoded_iff
#print axioms replay_iff
#print axioms verifyOne_iff
#print axioms verify_iff
#print axioms ordered_one
#print axioms ordered
#print axioms required
#print axioms bit_length
#print axioms complete_one
#print axioms complete
end No.CombinedPacket

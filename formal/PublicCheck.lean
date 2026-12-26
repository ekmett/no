import PublicOpening

/- Executable field-level checks for PublicOpening. Each round sends
   two field elements. The authenticator is a trusted verifier parameter,
   never supplied by the prover. No such primitive is installed here. -/
namespace No.PublicCheck
open WireSumcheck WireOpening PublicOpening InterleavedView PaddingMask
variable {F K A Ω : Type} [Lean.Grind.Field F] {p : Rows} {d q : Nat}

-- g(0) = a and g(0) + g(1) = target determine the linear coefficient
-- once the quadratic coefficient c is known.
def polynomial (target a c x : F) := a + x*((target-a-a-c) + x*c)

theorem endpoints (target a c : F) :
    Polynomial.Degree 2 (polynomial target a c) ∧
    target = polynomial target a c 0 + polynomial target a c 1 := by
  exact ⟨.step _ (.step _ (.constant _)),by unfold polynomial; grind⟩

def pair (g : F → F) : F × F := (g 0,(g 1 + g (-1) - g 0 - g 0)/2)

theorem canonical (odd : (2:F) ≠ 0) {g : F → F} {target : F}
    (deg : Polynomial.Degree 2 g) (sum : target = g 0 + g 1) :
    polynomial target (pair g).1 (pair g).2 = g := by
  subst target
  cases deg with
  | step a h =>
    cases h with
    | step b h =>
      cases h with
      | constant c =>
        funext x
        simp only [polynomial,pair]
        grind

structure Packet (F A : Type) where
  coefficients : List F
  terminal : F
  opening : Option A

def encode (proof : Proof F) (token : Option A) : Packet F A :=
  ⟨proof.rounds.flatMap (fun g => [(pair g).1,(pair g).2]),proof.terminal,token⟩

-- Only the running scalar is needed to evaluate the transmitted pairs.
-- A missing coefficient or extra scalar fails the exact shape check.
def replay (target : F) : List F → List F → Option F
  | [], [] => some target
  | a::c::cs, x::xs => replay (polynomial target a c x) cs xs
  | _, _ => none

-- Recover full functions for the correspondence proof only.
def expand (target : F) : List F → List F → Option (List (F → F))
  | [], [] => some []
  | a::c::cs, x::xs => do
    let g := polynomial target a c
    return g :: (← expand (g x) cs xs)
  | _, _ => none

theorem replay_iff (target y : F) (w : Vector F) (cs xs : List F) :
    replay target cs xs = some (evaluate w xs * y) ↔
    ∃ gs, expand target cs xs = some gs ∧ checks y w target gs xs := by
  induction xs generalizing target w cs with
  | nil =>
    cases cs with
    | nil => simp [expand,replay,checks,evaluate]
    | cons => simp [expand,replay]
  | cons x xs ih =>
    rcases cs with _|⟨a,_|⟨c,cs⟩⟩
    · simp [expand,replay]
    · simp [expand,replay]
    rw [replay,show evaluate w (x::xs) = evaluate (No.interpolate w x) xs from rfl,ih]
    simp [expand,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨gs,h,ok⟩
      exact ⟨_,⟨gs,h,rfl⟩,(endpoints target a c).1,(endpoints target a c).2,ok⟩
    · rintro ⟨_,⟨gs,h,rfl⟩,_,_,ok⟩
      exact ⟨gs,h,ok⟩

theorem encode_ok (odd : (2:F) ≠ 0) {target y : F} {w : Vector F}
    {gs : List (F → F)} {xs : List F} (ok : checks y w target gs xs) :
    expand target (gs.flatMap fun g => [(pair g).1,(pair g).2]) xs = some gs := by
  induction xs generalizing gs target w with
  | nil => cases gs <;> first | rfl | contradiction
  | cons x xs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      obtain ⟨deg,sum,next⟩ := ok
      simp [expand,canonical odd deg sum,ih next]

variable [DecidableEq F] (s : Schedule F)

-- Both profiles use the original declaration addresses. Only the
-- public row schedule determines the selector order and affine bias.
def layout (p : Rows) (d : Nat) (u : F) : Bool :=
  decide (s.roots.length = s.n ∧ s.roots.Nodup ∧
    (∀ x ∈ s.roots, x^s.n = 1) ∧ (No.Opening.count s.n : F) ≠ 0 ∧
    (∀ x ∈ s.points, x^s.n ≠ 1) ∧ s.points.eraseDups.length ≤ s.reserve.length ∧
    s.active.map s.selectors = MaskedWire.selectors p ∧ u ∈ s.points ∧
    p.plan.slots.length ≤ blockLength d ∧ s.reserve.length ≤ blockLength d)

theorem layout_iff (p : Rows) (d : Nat) (u : F) :
    layout s p d u = true ↔ Layout s p d u := by
  rw [layout,decide_eq_true_eq]
  constructor
  · rintro ⟨len,nd,roots,inv,away,enough,order,opening,words,reserve⟩
    exact ⟨⟨⟨len,nd,roots,inv⟩,away,enough⟩,order,opening,words,reserve⟩
  · rintro ⟨⟨⟨len,nd,roots,inv⟩,away,enough⟩,order,opening,words,reserve⟩
    exact ⟨len,nd,roots,inv,away,enough,order,opening,words,reserve⟩

abbrev Authenticator (F K A : Type) := K → List F → F → A → Bool

def verify (auth : Authenticator F K A) (key : K) (p : Rows) (cast : Nat → F)
    (d : Nat) (u : F) (claim : Extraction.Slot → F) (reply : Reply F)
    (packet : Packet F A) : List F → Bool
  | a::b::x::xs =>
    decide (x ≠ 0 ∧ xs.length = d+2) && layout s p d u &&
    Extraction.slots.all (fun j => decide (claim j = Rows.claims cast p s.n s.active u reply j)) &&
    packet.opening.any (auth key (x::xs) packet.terminal) &&
    decide (replay (combine a b reply) packet.coefficients (x::xs) =
      some (evaluate (publicWeights (coefficients s p cast d u a b)) (x::xs) * packet.terminal))
  | _ => false

variable (auth : Authenticator F K A) (key : K) (cast : Nat → F) {u : F}
  {claim : Extraction.Slot → F} {reply : Reply F} {packet : Packet F A} {path : List F}

def opening (token : Option A) : WireSumcheck.Opening F :=
  fun zs y => token.any (auth key zs y) = true

def decode (reply : Reply F) (packet : Packet F A) : List F → Option (Proof F)
  | a::b::xs => do
    let gs ← expand (combine a b reply) packet.coefficients xs
    return ⟨gs,packet.terminal⟩
  | _ => none

theorem verify_iff :
    verify s auth key p cast d u claim reply packet path = true ↔
    ∃ proof, decode reply packet path = some proof ∧
      PublicOpening.Accept s p cast d u claim reply (opening auth key packet.opening) proof path := by
  rcases path with _ | ⟨a,_|⟨b,_|⟨x,xs⟩⟩⟩
  · simp [verify,decode]
  · simp [verify,decode]
  · simp [verify,PublicOpening.Accept]
  have all (c : Extraction.Slot → F) :
      (Extraction.slots.all fun j => decide (claim j = c j)) = true ↔ claim = c := by
    rw [List.all_eq_true]
    exact ⟨fun h => funext fun j => of_decide_eq_true (h j (by cases j <;> simp [Extraction.slots])),
      fun h j _ => decide_eq_true (congrFun h j)⟩
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,layout_iff,all,replay_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨nz,len⟩,lay⟩,agree⟩,token⟩,gs,exp,ok⟩
    refine ⟨⟨gs,packet.terminal⟩,by simp [decode,exp],lay,agree,nz,len,token,ok⟩
  · rintro ⟨proof,read,accepted⟩
    simp [decode,Option.bind_eq_some_iff] at read
    obtain ⟨gs,exp,rfl⟩ := read
    obtain ⟨lay,agree,nz,len,token,ok⟩ := accepted
    exact ⟨⟨⟨⟨⟨nz,len⟩,lay⟩,agree⟩,token⟩,gs,exp,ok⟩

theorem complete (odd : (2:F) ≠ 0) {proof : Proof F} {token : Option A}
    (ok : PublicOpening.Accept s p cast d u claim reply (opening auth key token) proof path) :
    verify s auth key p cast d u claim reply (encode proof token) path = true := by
  apply (verify_iff ..).mpr
  refine ⟨proof,?_,ok⟩
  rcases path with _ | ⟨a,_|⟨b,_|⟨x,xs⟩⟩⟩ <;> try exact False.elim ok
  rw [PublicOpening.Accept] at ok
  have exp := encode_ok odd ok.2.2.2.2.2
  simp [decode,encode,exp]

omit [DecidableEq F] in
private theorem exact_length {cs xs : List F} {gs : List (F → F)} {target : F}
    (ok : expand target cs xs = some gs) : cs.length = 2*xs.length := by
  induction xs generalizing target cs gs with
  | nil => cases cs with
    | nil => rfl
    | cons a cs => cases cs <;> contradiction
  | cons x xs ih =>
    rcases cs with _|⟨a,_|⟨c,cs⟩⟩ <;> try contradiction
    simp [expand,Option.bind_eq_some_iff] at ok
    obtain ⟨_,run,_⟩ := ok
    simp [Nat.mul_succ,ih run]

-- No truncated or extra pairs, no zero lane, and no missing or
-- rejected terminal evidence can pass these checks.
theorem required (ok : verify s auth key p cast d u claim reply packet path = true) :
    packet.coefficients.length = 2*(d+3) ∧
    ∃ a b x xs token, path = a::b::x::xs ∧ x ≠ 0 ∧ xs.length = d+2 ∧
      packet.opening = some token ∧ auth key (x::xs) packet.terminal token = true := by
  obtain ⟨proof,exp,acc⟩ := (verify_iff ..).mp ok
  rcases path with _|⟨a,_|⟨b,_|⟨x,xs⟩⟩⟩ <;> try exact False.elim acc
  simp [decode,Option.bind_eq_some_iff] at exp
  obtain ⟨gs,read,rfl⟩ := exp
  obtain ⟨_,_,nz,len,token,_⟩ := acc
  cases h : packet.opening with
  | none => simp [opening,h] at token
  | some t =>
    refine ⟨by rw [exact_length read,List.length_cons,len],a,b,x,xs,t,rfl,nz,len,rfl,?_⟩
    exact (show auth key _ _ t = true by simpa [opening,h] using token)

-- A strategy can use the two batching draws and the earlier round
-- challenges. Its current coefficient pair precedes the next draw.
abbrev Issue (F : Type) := F → F → List F → F × F

def sent (issue : List F → F × F) : List F → List F
  | [] => []
  | x::xs => (issue []).1 :: (issue []).2 :: sent (fun ys => issue (x::ys)) xs

def strategy (target : F) (issue : List F → F × F) : Prover F
  | [] => polynomial target (issue []).1 (issue []).2
  | x::xs => strategy (polynomial target (issue []).1 (issue []).2 x)
      (fun ys => issue (x::ys)) xs

omit [DecidableEq F] in
theorem ordered (target : F) (issue : List F → F × F) (xs : List F) :
    expand target (sent issue xs) xs = some (messages (strategy target issue) xs) := by
  induction xs generalizing target issue with
  | nil => rfl
  | cons x xs ih =>
    have msg (g : Prover F) : messages g (x::xs) =
        g [] :: messages (fun ys => g (x::ys)) xs := by
      simp [messages,List.range_succ_eq_map,Function.comp_def]
    rw [sent,expand,msg]
    rw [ih]
    rfl

-- Wrong lengths already fail replay, so impose no strategy constraint
-- on the contents of a truncated or overlong message.
def issued (issue : Issue F) (packet : Packet F A) : List F → Prop
  | a::b::xs => packet.coefficients.length = 2*xs.length →
      packet.coefficients = sent (issue a b) xs
  | _ => False

def recovered (issue : Issue F) (reply : Reply F) (packet : Packet F A) :
    List F → Proof F
  | a::b::xs =>
    ⟨messages (strategy (combine a b reply) (issue a b)) xs,packet.terminal⟩
  | _ => ⟨[],packet.terminal⟩

omit [DecidableEq F] in
private theorem order {issue : Issue F} (ok : issued issue packet path) (reply : Reply F) :
    Causal (fun a b => strategy (combine a b reply) (issue a b)) (recovered issue reply packet path) path ∧
    (packet.coefficients.length = 2*(path.length-2) →
      decode reply packet path = some (recovered issue reply packet path)) := by
  rcases path with _|⟨a,_|⟨b,xs⟩⟩ <;> try exact False.elim ok
  rw [issued] at ok
  refine ⟨rfl,fun len => ?_⟩
  simp [decode,ok (by simpa using len),ordered,recovered]

-- A fixed verifier and key may see different evidence on each tape.
-- The binding premise ranges over every evidence value it could accept.
def authenticated : WireSumcheck.Opening F :=
  fun xs y => ∃ token, auth key xs y token = true

-- The evidence may depend on the completed challenge path. Choose it
-- only after the honest sumcheck has fixed its terminal value.
theorem honest (lay : Layout s p d u) (r : Rows.Witness p) (e : Air.Encoding F q)
    (odd : (2:F) ≠ 0) (coins : s.Coins) (R : Cells F (d+2))
    (opens : ∀ zs, zs.length = d+3 → authenticated auth key zs
      (evaluate (lanes (cells (data s p e.cast d r.block coins)) (cells R)) zs))
    (a b x : F) (nz : x ≠ 0) (xs : List F) (len : xs.length = d+2) :
    let reply := MaskedWire.respond s r e.cast coins u
    let claim := Rows.claims e.cast p s.n s.active u reply
    let proof := transcript (data s p e.cast d r.block coins) R
      (coefficients s p e.cast d u a b) (x::xs)
    ∃ token, verify s auth key p e.cast d u claim reply (encode proof (some token)) (a::b::x::xs) = true := by
  have ok := PublicOpening.complete s lay r e coins R opens a b x nz xs len
  obtain ⟨lay,matchClaims,nz,len,⟨token,hit⟩,steps⟩ := ok
  exact ⟨token,complete s auth key e.cast odd ⟨lay,matchClaims,nz,len,hit,steps⟩⟩

private theorem promote {issue : Issue F} (sentOk : issued issue packet path)
    (ok : verify s auth key p cast d u claim reply packet path = true) :
    PublicOpening.Accept s p cast d u claim reply (authenticated auth key)
      (recovered issue reply packet path) path := by
  obtain ⟨proof,exp,acc⟩ := (verify_iff ..).mp ok
  obtain ⟨len,_,_,_,xs,_,shape,_,size,_⟩ := required s auth key cast ok
  have exactSize : packet.coefficients.length = 2*(path.length-2) := by
    rw [len,shape]; simp [size]
  rw [Option.some.inj (((order sentOk reply).2 exactSize).symm.trans exp)]
  rcases path with _|⟨a,_|⟨b,_|⟨x,xs⟩⟩⟩ <;> try exact False.elim acc
  obtain ⟨lay,matchClaims,nz,len,validated,done⟩ := acc
  refine ⟨lay,matchClaims,nz,len,?_,done⟩
  cases h : packet.opening with
  | none => simp [opening,h] at validated
  | some t => exact ⟨t,by simpa [opening,h] using validated⟩

theorem sound (lay : Layout s p d u)
    (prior : (Nat → Encoding.Bytes) → Prop) (r : Rows.Witness p) (fixed : prior r.block)
    (e : Air.Encoding F q) (pos : 0 < q)
    (held : s.Coins → Cells F (d+2) → Prop) (coins : s.Coins) (R : Cells F (d+2))
    (later : held coins R)
    (binding : ∀ m, prior m → ∀ c z, held c z → ∀ zs y, zs.length = d+3 →
      ∀ token, auth key zs y token = true →
        y = evaluate (lanes (cells (data s p e.cast d m c)) (cells z)) zs)
    (wrong : reply ≠ MaskedWire.respond s r e.cast coins u)
    {tapes : List Ω} {points : Ω → List F} {packets : Ω → Packet F A}
    (issue : Issue F) (draws : Draws q (d+3+2) tapes points)
    (causal : ∀ ω ∈ tapes, issued issue (packets ω) (points ω))
    (claim : Extraction.Slot → F) :
    q * Distance.count tapes (fun ω =>
      verify s auth key p e.cast d u claim reply (packets ω) (points ω) = true) ≤
      (1+2*(d+3)) * tapes.length := by
  apply PublicOpening.sound (auth:=authenticated auth key)
    (proof:=fun ω => recovered issue reply (packets ω) (points ω))
    (prove:=fun a b => strategy (combine a b reply) (issue a b)) (claim:=claim)
    s lay prior r fixed e pos held coins R later _ wrong draws
  · exact fun ω h => (order (causal ω h) reply).1
  · exact fun ω h => promote s auth key e.cast (causal ω h)
  · rintro m h c z held zs y len ⟨token,ok⟩
    exact binding m h c z held zs y len token ok

#print axioms endpoints
#print axioms canonical
#print axioms replay_iff
#print axioms encode_ok
#print axioms layout_iff
#print axioms verify_iff
#print axioms complete
#print axioms honest
#print axioms required
#print axioms ordered
#print axioms sound
end No.PublicCheck

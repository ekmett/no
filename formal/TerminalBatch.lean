import TerminalWeights
import RoundTransfer

/- Conditional algebraic batching at the end of the masked sumcheck.
   A data key refers to the input fixed before field selection. A
   separate mask key can be chosen in the selected field and must be
   fixed before the sumcheck draws. This module neither constructs nor
   assumes a particular commitment format. -/
namespace No.TerminalBatch
open WireSumcheck (Vector vector evaluate Requests Draws combine)
open TerminalWeights (Layout Request Represents request answer mask)
open RoundMask (Tape flat)
open PublicCheck (Packet)
open WireOpening (Reply)
open Distance (count)
open SingleRun (Reveal)
open FreshDraw (Fresh)
variable {F K H B Ω : Type} [Lean.Grind.Field F] {D d q : Nat}

-- The token can contain multiple proofs. Binding is needed for one
-- linear equation, with the verifier supplying both prior keys.
abbrev Authenticator (F K H B : Type) :=
  K → H → Request F → F → B → Bool

def Binds (auth : Authenticator F K H B) (data : K) (prior : H)
    (l : Layout F) (raw : Vector F) (m : Tape F D d) :=
  ∀ zs : List F, zs.length = d → ∀ γ t token,
    auth data prior (request l D zs γ) t token = true →
    t = answer raw (vector (flat d m)) (request l D zs γ)

-- All of these fields precede the last draw. Only evidence can follow.
structure History (F : Type) where
  path : List F
  coefficients : List F
  y : F
  g : F

def History.point (h : History F) (d : Nat) := (h.path.drop 2).drop (d+1)

def History.packet (h : History F) : Packet F Unit :=
  ⟨h.coefficients,h.y,some ()⟩

def Correct (v : Vector F) (m : Tape F D d) (h : History F) :=
  h.y = evaluate v (h.point d) ∧ h.g = mask m (h.point d)

def Exception (v : Vector F) (m : Tape F D d) (h : History F) (γ : F) :=
  ¬ Correct v m h ∧
  h.y + γ*h.g = evaluate v (h.point d) + γ*mask m (h.point d)

theorem unique (v : Vector F) (m : Tape F D d) (h : History F) (a b : F)
    (ha : Exception v m h a) (hb : Exception v m h b) : a = b := by
  unfold Exception Correct at *
  grind

-- Full conditional freshness is essential. No acceptance filter is
-- applied to the histories on which the final draw is charged.
theorem exceptional (v : Vector F) (m : Tape F D d)
    {s : List Ω} {hist : Ω → History F} {γ : Ω → F}
    (later : Reveal hist (fun t _ => Fresh t γ q) s) :
    q * count s (fun ω => Exception v m (hist ω) (γ ω)) ≤ s.length := by
  induction later with
  | @split s l r perm _ _ left right =>
    have eq (P : Ω → Prop) : count s P = count (l++r) P := by
      rw [← Distance.filter_count,← Distance.filter_count]
      exact (perm.filter _).length_eq
    rw [eq,Proximity.count_append,Nat.mul_add,perm.length_eq,List.length_append]
    exact Nat.add_le_add left right
  | @answer t h same fresh =>
    have rare := FreshDraw.rare (bad:=Exception v m h) (limit:=1) fresh (by
      rintro (_|⟨a,_|⟨b,bs⟩⟩) sep all
      · simp
      · simp
      have hit := unique v m h a b (all _ (by simp)) (all _ (by simp))
      simp [hit] at sep)
    rw [Nat.one_mul] at rare
    apply Nat.le_trans _ rare
    apply Nat.mul_le_mul_left
    exact Distance.mono fun ω mem hit => same ω mem ▸ hit

variable [DecidableEq F]

def verify (L : ByteRound.Rule F D) (d : Nat)
    (auth : Authenticator F K H B) (data : K) (prior : H) (layout : Layout F)
    (support : Vector F) (requests : Requests F) (reply : Reply F)
    (h : History F) (γ : F) (token : B) : Bool :=
  match h.path with
  | x::y::path =>
    match path.drop d with
    | scale::zs =>
      decide (path.length = d+(d+1) ∧ h.coefficients.length = D*d) &&
      decide (CombinedPacket.replay D (combine x y reply) h.coefficients zs =
        some (RoundMask.closing L support (requests x y) (path.take d) zs scale h.y + h.g)) &&
      auth data prior (request layout D zs γ) (h.y + γ*h.g) token
    | [] => false
  | _ => false

-- Proof-only equalities to instantiate the two separate interfaces
-- of RoundTransfer. The verifier above receives neither private input.
private def matrix : PublicCheck.Authenticator F (Vector F) Unit :=
  fun v zs y _ => decide (y = evaluate v zs)

private def tape : PublicCheck.Authenticator F (Tape F D d) Unit :=
  fun m zs g _ => decide (g = mask m zs)

private theorem pinned (m : Tape F D d) :
    RoundTransfer.Fixed (PublicCheck.authenticated tape m) m := by
  rintro zs g len ⟨_,hit⟩
  subst d
  rw [← TerminalWeights.mask_eq]
  simp only [tape,decide_eq_true_eq] at hit
  grind

variable {v raw support : Vector F} {m : Tape F D d} {h : History F}
    {L : ByteRound.Rule F D} {layout : Layout F} {requests : Requests F}
    {reply : Reply F} {auth : Authenticator F K H B} {data : K} {prior : H}

private theorem transfer (layout_ok : Represents layout d raw v)
    (bind : Binds auth data prior layout raw m) {γ : F} {token : B}
    (pass : verify L d auth data prior layout support requests reply h γ token = true) :
    RoundTransfer.verify L d matrix v tape m support requests reply h.packet h.g () h.path = true ∨
      Exception v m h γ := by
  rw [verify] at pass
  cases hp : h.path with
  | nil => simp [hp] at pass
  | cons x xs =>
    cases xs with
    | nil => simp [hp] at pass
    | cons y path =>
      cases ht : path.drop d with
      | nil => simp [hp,ht] at pass
      | cons scale zs =>
        simp only [hp,ht,Bool.and_eq_true,decide_eq_true_eq] at pass
        obtain ⟨⟨⟨len,size⟩,run⟩,hit⟩ := pass
        have count := congrArg List.length ht
        simp only [List.length_drop,List.length_cons] at count
        have length : zs.length = d := by omega
        have point : h.point d = zs := by
          change (h.path.drop 2).drop (d+1) = zs
          rw [hp]
          change path.drop (d+1) = zs
          rw [← List.drop_drop (i:=1) (j:=d),ht]
          rfl
        by_cases good : Correct v m h
        · left
          rw [Correct,point] at good
          rw [RoundTransfer.verify,ht]
          simp [History.packet,matrix,tape,len,size,good.1,good.2] at run ⊢
          exact run
        · right
          refine ⟨good,?_⟩
          rw [point,← TerminalWeights.linear layout_ok m zs length]
          exact bind zs length _ _ _ hit

-- For correctly bound original openings, honest evidence for the
-- single linear answer suffices for the same path and coefficient list.
theorem complete {K₁ K₂ A₁ A₂ : Type}
    {left : PublicCheck.Authenticator F K₁ A₁} {key₁ : K₁}
    {right : PublicCheck.Authenticator F K₂ A₂} {key₂ : K₂}
    {pkt : Packet F A₁} {g γ : F} {proof : A₂} {path : List F}
    (layout_ok : Represents layout d raw v)
    (data_ok : ∀ zs y, zs.length = d → PublicCheck.authenticated left key₁ zs y → y = evaluate v zs)
    (mask_ok : RoundTransfer.Fixed (PublicCheck.authenticated right key₂) m)
    (pass : RoundTransfer.verify L d left key₁ right key₂ support requests reply pkt g proof path = true)
    (opens : ∀ zs : List F, zs.length = d → ∃ token,
      auth data prior (request layout D zs γ)
        (answer raw (vector (flat d m)) (request layout D zs γ)) token = true) :
    ∃ token, verify L d auth data prior layout support requests reply
      ⟨path,pkt.coefficients,pkt.terminal,g⟩ γ token = true := by
  rcases path with _|⟨x,_|⟨y,tail⟩⟩ <;> try contradiction
  rw [RoundTransfer.verify] at pass
  cases ht : tail.drop d with
  | nil => simp [ht] at pass
  | cons scale zs =>
    simp only [ht,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨⟨⟨len,size⟩,dataHit⟩,maskHit⟩,run⟩ := pass
    have count := congrArg List.length ht
    simp only [List.length_drop,List.length_cons] at count
    have length : zs.length = d := by omega
    have dataEq := data_ok zs pkt.terminal length (by
      cases op : pkt.opening with
      | none => simp [op] at dataHit
      | some t => exact ⟨t,by simpa [op] using dataHit⟩)
    have maskEq := mask_ok zs g length ⟨proof,maskHit⟩
    obtain ⟨token,ok⟩ := opens zs length
    rw [TerminalWeights.linear layout_ok m zs length,← dataEq] at ok
    have eq : g = mask m zs := by
      subst d
      rw [← TerminalWeights.mask_eq] at maskEq
      grind
    rw [← eq] at ok
    exact ⟨token,by simp [verify,ht,len,size,run,ok]⟩

-- The additional draw is fresh on every history, including rejections.
-- Apply the earlier sumcheck bound on the original population, never
-- on a population conditioned on passing the opening test.
theorem sound {s : List Ω} {hist : Ω → History F} {γ : Ω → F}
    {issue : CombinedPacket.Issuer F} {correct : Reply F} {out : Ω → Bool}
    (layout_ok : Represents layout d raw v)
    (bind : Binds auth data prior layout raw m)
    (dots : ∀ x y, Wiring.dot v (requests x y) (2^d) = combine x y correct)
    (wrong : (∃ i < 2^d, L.gate (v i) (support i) ≠ 0) ∨ reply ≠ correct)
    (pos : 0 < q) (draws : Draws q (d+(d+1)+2) s (fun ω => (hist ω).path))
    (later : Reveal hist (fun t _ => Fresh t γ q) s)
    (accept : ∀ ω ∈ s, out ω = true →
      CombinedPacket.issued D d issue (hist ω).packet (hist ω).path ∧
      ∃ token, verify L d auth data prior layout support requests reply (hist ω) (γ ω) token = true) :
    q * count s (fun ω => out ω = true) ≤ ((D+1)*d+2)*s.length := by
  let keep := fun ω => out ω && RoundTransfer.verify L d matrix v tape m support requests
    reply (hist ω).packet (hist ω).g () (hist ω).path
  have clean : q * count s (fun ω => keep ω = true) ≤ ((D+1)*d+1)*s.length := by
    apply RoundTransfer.sound (issue:=issue) (auth:=matrix) (key:=v)
      dots wrong _ (pinned m) pos draws
    · intro ω mem yes
      obtain ⟨ok,hit⟩ := Bool.and_eq_true_iff.mp yes
      exact ⟨_,_,_,(accept ω mem ok).1,hit⟩
    · rintro zs y _ ⟨_,hit⟩
      exact of_decide_eq_true hit
  have cover : count s (fun ω => out ω = true) ≤ count s (fun ω => keep ω = true) +
      count s (fun ω => Exception v m (hist ω) (γ ω)) := by
    apply Nat.le_trans _ (Distance.union _)
    apply Distance.mono
    intro ω mem yes
    obtain ⟨token,pass⟩ := (accept ω mem yes).2
    exact (transfer layout_ok bind pass).imp_left (fun hit => Bool.and_eq_true_iff.mpr ⟨yes,hit⟩)
  apply Nat.le_trans (Nat.mul_le_mul_left q cover)
  rw [Nat.mul_add,Nat.succ_mul]
  exact Nat.add_le_add clean (exceptional v m later)

-- Exact arithmetic control only. Here the two test keys contain the
-- vectors themselves. The same independently supplied mask contributes
-- -1 for both honest histories. The inconsistent history has the right
-- replay value but agrees with the joint scalar at only one challenge.
#guard Id.run do
  let L := ByteRound.prefixFor 2 (fun i : Nat => (i : Rat))
  let a := vector [1,0]
  let w := vector [3,0]
  let m : Tape Rat 4 1 := (fun i => [1,1,0,0][i.val]!, ())
  let auth : Authenticator Rat (Vector Rat) (Tape Rat 4 1) Nat := fun v t req y token =>
    token == 19 && y == answer v (vector (flat 1 t)) req
  let h : History Rat := ⟨[7,11,2,5,2],[4,13,5,-15],3,-1⟩
  let other := {h with coefficients := [4,1,0,0], y := 1}
  let inconsistent := {h with y := 0, g := -160}
  let check := fun v t => verify L 1 auth v t (TerminalWeights.direct 1) a
    (fun _ _ => w) ⟨3,0,0⟩
  let first := check (vector [1,2]) m
  return first h 3 19 && first h 0 19 && check (vector [1,1]) m other 3 19 &&
    !first other 3 19 && !first h 3 18 && !first {h with g := 0} 0 19 &&
    !first inconsistent 3 19 && first inconsistent (-1/53) 19

#print axioms unique
#print axioms exceptional
#print axioms complete
#print axioms sound
end No.TerminalBatch

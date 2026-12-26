import RoundMask

/- Conditional soundness for the masked coefficient stream. Both
   authenticators and their keys are fixed verifier parameters. A
   single extracted tape explains all accepted mask evaluations,
   including when the prover chose its masks adversarially. -/
namespace No.RoundTransfer
open RoundMask WireSumcheck
open PublicCheck (Packet Authenticator authenticated)
open CombinedPacket (Issuer issued issuedOne replay replay_iff rounds)
open WireOpening (Reply)
variable {F K H A B Ω : Type} [Lean.Grind.Field F] {D d q : Nat}

-- The correction polynomial uses only prior challenges and fixed masks.
-- The round at depth zero is never queried.
def correction : (d : Nat) → F → Tape F D d → Prover F
  | 0, _, _, _ => fun _ => 0
  | n+1, c, m, [] => fun x => 2^n * (c + eval 0 m.1 x)
  | n+1, c, m, z::zs => correction n (c + eval 0 m.1 z) m.2 zs

theorem correction_path (two : 2 ≤ D) (zs : List F) (m : Tape F D zs.length) (c : F)
    {last : Opening F} (done : last zs (value zs c m)) :
    PathCheck D last (correction zs.length c m) (cube zs.length c m) zs := by
  induction zs generalizing c last with
  | nil => exact done
  | cons z zs ih =>
    have head := centered two m.1
    rw [PathCheck]
    refine ⟨((Polynomial.const D c).add head.1).scale _,?_,?_⟩
    · change _ = 2^zs.length * (c + eval 0 m.1 0) + 2^zs.length * (c + eval 0 m.1 1)
      rw [cube_sum two,List.length_cons,Lean.Grind.Semiring.pow_succ]
      have zero := head.2
      grind
    · have tail := ih m.2 (c + eval 0 m.1 z) (last:=fun path => last (z::path)) done
      rw [cube_sum two] at tail
      exact tail

-- Subtraction is pointwise on strategies, before seeing the current
-- coordinate. There is no need to invert a randomly chosen mask.
theorem subtract {zs : List F} {P Q R : Opening F} {x y : F} {f g : Prover F}
    (left : PathCheck D P f x zs) (right : PathCheck D Q g y zs)
    (endpoints : ∀ a b, P zs a → Q zs b → R zs (a-b)) :
    PathCheck D R (fun prior z => f prior z - g prior z) (x-y) zs := by
  induction zs generalizing f g x y P Q R with
  | nil => exact endpoints x y left right
  | cons z zs ih =>
    obtain ⟨df,sf,lf⟩ := left
    obtain ⟨dg,sg,lg⟩ := right
    exact ⟨df.sub dg,by grind,ih lf lg (R:=fun path => R (z::path)) endpoints⟩

def Fixed (auth : Opening F) (m : Tape F D d) :=
  ∀ zs y (len : zs.length = d), auth zs y → y = value zs 0 (len.symm ▸ m)

def unmask (m : Tape F D d) (issue : Issuer F) (reply : Reply F) :
    CombinedCheck.Strategy F :=
  fun x y r scale prior z =>
    CombinedPacket.strategy issue reply x y r scale prior z - correction d 0 m prior z

-- The extra field element g and token b are distinct from the matrix
-- scalar and token. No original coefficient or mask seed is supplied.
variable [DecidableEq F]

def verify (L : ByteRound.Rule F D) (d : Nat)
    (auth : Authenticator F K A) (key : K) (checkMask : Authenticator F H B) (prior : H)
    (a : Vector F) (request : Requests F) (reply : Reply F)
    (pkt : Packet F A) (g : F) (b : B) : List F → Bool
  | x::y::path =>
    match path.drop d with
    | [] => false
    | scale::zs =>
      decide (path.length = d+(d+1) ∧ pkt.coefficients.length = D*d) &&
      pkt.opening.any (auth key zs pkt.terminal) && checkMask prior zs g b &&
      decide (replay D (combine x y reply) pkt.coefficients zs =
        some (closing L a (request x y) (path.take d) zs scale pkt.terminal + g))
  | _ => false

variable {L : ByteRound.Rule F D} {auth : Authenticator F K A} {key : K}
  {checkMask : Authenticator F H B} {prior : H} {a : Vector F} {request : Requests F}
  {reply : Reply F} {issue : Issuer F} {m : Tape F D d} {pkt : Packet F A}
  {path : List F} {g : F} {b : B}

-- For any accepted original packet, mask its chunks without changing
-- the matrix opening. The caller supplies evidence for the actual mask.
theorem mask_packet {x y scale : F} {r zs : List F} (m : Tape F D zs.length)
    (pass : CombinedPacket.verify L r.length auth key a request reply pkt
      (x::y::(r ++ scale::zs)) = true)
    (hit : checkMask prior zs (value zs 0 m) b = true) :
    ∃ t : Tape F D zs.length, flat zs.length t = pkt.coefficients ∧
      verify L r.length auth key checkMask prior a request reply
        {pkt with coefficients := (view zs t m).1} (value zs 0 m) b
        (x::y::(r ++ scale::zs)) = true := by
  simp [CombinedPacket.verify,CombinedPacket.verifyOne] at pass
  obtain ⟨⟨⟨len,_⟩,token⟩,run⟩ := pass
  obtain ⟨t,ht,last⟩ := original run
  refine ⟨t,ht,?_⟩
  simp [verify,view,token,hit,masked_replay L.two,size,last,closing,len]

omit [DecidableEq F] in
private theorem transfer {last : Opening F} {zs : List F} {target t : F}
    {source : CombinedPacket.Stream F}
    (two : 2 ≤ D) (len : zs.length = d)
    (fixed : Fixed (authenticated checkMask prior) m)
    (hit : checkMask prior zs g b = true)
    (sent : CombinedPacket.sent D source pkt.coefficients zs)
    (run : replay D target pkt.coefficients zs = some (t+g))
    (ok : last zs t) :
    PathCheck D last
      (fun prior z => rounds target source prior z - correction d 0 m prior z)
      target zs := by
  subst d
  have masked := ((replay_iff two sent target (fun _ u => u = t+g)).mp
    ⟨_,run,rfl⟩).2
  have mask := correction_path two zs m 0 (last:=fun _ u => u = g)
    (fixed zs g rfl ⟨b,hit⟩).symm
  have sub := subtract (R:=last) masked mask (by
    intro x y hx hy
    rw [show x-y = t by grind]
    exact ok)
  rw [zero_sum two,show target - 0 = target by grind] at sub
  exact sub

theorem ordered (fixed : Fixed (authenticated checkMask prior) m)
    (sent : issued D d issue pkt path)
    (pass : verify L d auth key checkMask prior a request reply pkt g b path = true) :
    CombinedCheck.Verify L d (authenticated auth key) a request reply (unmask m issue reply) path := by
  rcases path with _|⟨x,_|⟨y,tail⟩⟩ <;> try contradiction
  rw [issued,issuedOne] at sent
  rw [verify] at pass
  rw [CombinedCheck.Verify,CombinedCheck.VerifyOne]
  cases hh : tail.drop d with
  | nil => simp [hh] at pass
  | cons scale zs =>
    rw [hh] at pass sent
    simp only [Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨⟨⟨size,_⟩,token⟩,hit⟩,run⟩ := pass
    have len := congrArg List.length hh
    simp only [List.length_drop,List.length_cons] at len
    apply transfer L.two (by omega) fixed hit sent run
    refine ⟨pkt.terminal,?_,rfl⟩
    cases op : pkt.opening with
    | none => simp [op] at token
    | some t => exact ⟨t,by simpa [op] using token⟩

-- One common mask and one common prefix issuer across the experiment.
-- Only the final packet, the terminal mask value and their evidence can
-- be chosen separately on each completed path.
theorem sound {v : Vector F} {correct : Reply F} {s : List Ω}
    {out : Ω → Bool} {draw : Ω → List F}
    (dots : ∀ x y, Wiring.dot v (request x y) (2^d) = combine x y correct)
    (wrong : (∃ i < 2^d, L.gate (v i) (a i) ≠ 0) ∨ reply ≠ correct)
    (bound : ∀ zs y, zs.length = d → authenticated auth key zs y → y = evaluate v zs)
    (fixed : Fixed (authenticated checkMask prior) m)
    (pos : 0 < q) (draws : Draws q (d+(d+1)+2) s draw)
    (accept : ∀ ω ∈ s, out ω = true → ∃ pkt g b,
      issued D d issue pkt (draw ω) ∧
      verify L d auth key checkMask prior a request reply pkt g b (draw ω) = true) :
    q * Distance.count s (fun ω => out ω = true) ≤ ((D+1)*d+1) * s.length := by
  apply CombinedCheck.sound (issue:=unmask m issue reply) dots wrong bound pos draws
  intro ω h ok
  obtain ⟨_,_,_,orderedChunks,pass⟩ := accept ω h ok
  exact ordered fixed orderedChunks pass

-- One quartic round. The original polynomial evaluates to -159 at 2
-- and the fixed mask contributes -1. Replaying the original packet with
-- a false zero mask would satisfy the sum equation alone.
#guard Id.run do
  let L := ByteRound.prefixFor 2 (fun i : Nat => (i : Rat))
  let a := vector [1,0]
  let w := vector [3,0]
  let pkt : Packet Rat Nat := ⟨[4,13,5,-15],3,some 17⟩
  let auth : Authenticator Rat Nat Nat := fun key zs y token =>
    key == token && zs == [2] && y == 3
  let mask : Authenticator Rat Nat Nat := fun key zs g token =>
    key == token && zs == [2] && g == -1
  let check := verify L 1 auth 17 mask 19 a (fun _ _ => w) ⟨3,0,0⟩
  let path : List Rat := [7,11,2,5,2]
  let original := {pkt with coefficients := [3,12,5,-15]}
  return replay 4 3 pkt.coefficients [2] == some (-160) &&
    check pkt (-1) 19 path && !check pkt (-1) 17 path &&
    !check {pkt with opening := none} (-1) 19 path &&
    !check {pkt with coefficients := [4,13,5]} (-1) 19 path &&
    !check original 0 19 path && !check original (-1) 19 path

#print axioms correction_path
#print axioms subtract
#print axioms mask_packet
#print axioms ordered
#print axioms sound
end No.RoundTransfer

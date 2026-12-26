import CombinedPacket

/- Algebraic observation of degree-D sumcheck for a fixed public challenge
   path. Each round gets D fresh mask coefficients, independent of the
   original coefficient stream. The simulator is given the initial target
   and the unmasked terminal scalar. It simulates the transmitted chunks
   and the one terminal evaluation of the sum of the masks.

   This does not authenticate that evaluation or hide a commitment.
   A protocol needs a separate binding and hiding commitment to the masks
   fixed before the relevant challenges, and a consistent terminal opening. -/
namespace No.RoundMask
open CombinedPacket
variable {F : Type} [Lean.Grind.Field F] {D d : Nat}

abbrev Chunk (F : Type) (D : Nat) := Fin D → F

-- The stream has exactly d chunks in the order c₀,c₂,...,c_D.
def Tape (F : Type) (D : Nat) : Nat → Type
  | 0 => Unit
  | n+1 => Chunk F D × Tape F D n

def eval (target : F) (a : Chunk F D) := polynomial target (List.ofFn a)

theorem centered (two : 2 ≤ D) (a : Chunk F D) :
    Polynomial.Degree D (eval 0 a) ∧ eval 0 a 0 + eval 0 a 1 = 0 :=
  let h := CombinedPacket.endpoints 0 (List.ofFn a) two (List.length_ofFn ..)
  ⟨h.1,h.2.symm⟩

-- The carry sums masks at the coordinates already fixed. Both children
-- receive the same future masks.
def cube : (n : Nat) → F → Tape F D n → F
  | 0, c, _ => c
  | n+1, c, a => cube n (c + eval 0 a.1 0) a.2 + cube n (c + eval 0 a.1 1) a.2

theorem cube_sum (two : 2 ≤ D) (n : Nat) (c : F) (a : Tape F D n) :
    cube n c a = 2^n * c := by
  induction n generalizing c with
  | zero => simp [cube] <;> grind
  | succ n ih =>
    have zero := (centered two a.1).2
    rw [cube,ih,ih,Lean.Grind.Semiring.pow_succ]
    grind

theorem zero_sum (two : 2 ≤ D) (a : Tape F D d) : cube d 0 a = 0 := by
  rw [cube_sum two]
  grind

def send (n : Nat) (c : F) (a m : Chunk F D) : Chunk F D :=
  fun i => a i + 2^n * ((if i.val = 0 then c else 0) + m i)

def recover (n : Nat) (c : F) (a y : Chunk F D) : Chunk F D :=
  fun i => (y i - a i) / 2^n - (if i.val = 0 then c else 0)

private theorem powers (odd : (2:F) ≠ 0) (n : Nat) : (2:F)^n ≠ 0 := by
  induction n with
  | zero => grind
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ]; grind

theorem chunk_inverse (odd : (2:F) ≠ 0) (n : Nat) (c : F) (a : Chunk F D) :
    (∀ m, recover n c a (send n c a m) = m) ∧
    (∀ y, send n c a (recover n c a y) = y) := by
  have nz := powers odd n
  constructor <;> intro v <;> funext i <;> unfold send recover <;> grind

private theorem linear (s x : F) (a m : Chunk F D) :
    CombinedPacket.horner (List.ofFn fun i => a i + s * m i) x =
      CombinedPacket.horner (List.ofFn a) x + s * CombinedPacket.horner (List.ofFn m) x := by
  induction D with
  | zero => simp [CombinedPacket.horner] <;> grind
  | succ D ih =>
    simp only [List.ofFn_succ,CombinedPacket.horner]
    rw [ih (fun i => a i.succ) (fun i => m i.succ)]
    grind

theorem round (two : 2 ≤ D) (n : Nat) (target c x : F) (a m : Chunk F D) :
    eval (target + 2^(n+1)*c) (send n c a m) x =
      eval target a x + 2^n * (c + eval 0 m x) := by
  cases D with
  | zero => omega
  | succ D =>
    simp only [eval,send,List.ofFn_succ,polynomial,Fin.val_zero,Fin.val_succ,
      Nat.succ_ne_zero,if_true,if_false,Lean.Grind.Semiring.pow_succ]
    have step (z : F) :
        CombinedPacket.horner (List.ofFn (fun i : Fin D => a i.succ + 2^n * (0 + m i.succ))) z =
          CombinedPacket.horner (List.ofFn fun i : Fin D => a i.succ) z +
            2^n * CombinedPacket.horner (List.ofFn fun i : Fin D => m i.succ) z := by
      simp only [show ∀ y : F, 0 + y = y by intro; grind]
      exact linear _ _ _ _
    rw [step,step]
    grind

-- The masked round is the sum over all completions at x, even off
-- the Boolean cube. The mask contribution at the root is zero.
theorem masked_round (two : 2 ≤ D) (n : Nat) (target c x : F)
    (a m : Chunk F D) (future : Tape F D n) :
    eval (target + cube (n+1) c (m,future)) (send n c a m) x =
      eval target a x + cube n (c + eval 0 m x) future := by
  rw [cube_sum two,cube_sum two,round two]

-- The coefficient update is triangular. The next carry uses only the
-- current mask and newly supplied challenge, never a later challenge.
def forward : (zs : List F) → F → Tape F D zs.length → Tape F D zs.length →
    Tape F D zs.length
  | [], _, _, _ => ()
  | z::zs, c, a, m =>
    (send zs.length c a.1 m.1, forward zs (c + eval 0 m.1 z) a.2 m.2)

def backward : (zs : List F) → F → Tape F D zs.length → Tape F D zs.length →
    Tape F D zs.length
  | [], _, _, _ => ()
  | z::zs, c, a, y =>
    let m := recover zs.length c a.1 y.1
    (m, backward zs (c + eval 0 m z) a.2 y.2)

theorem inverse (odd : (2:F) ≠ 0) (zs : List F) (c : F) (a : Tape F D zs.length) :
    (∀ m, backward zs c a (forward zs c a m) = m) ∧
    (∀ y, forward zs c a (backward zs c a y) = y) := by
  induction zs generalizing c with
  | nil => constructor <;> intro t <;> cases t <;> rfl
  | cons z zs ih =>
    obtain ⟨l,r⟩ := chunk_inverse odd zs.length c a.1
    constructor
    · intro m
      simp only [forward,backward,l]
      rw [(ih _ a.2).1]
      rfl
    · intro y
      simp only [backward,forward,r]
      rw [(ih _ a.2).2]
      rfl

def flat : (n : Nat) → Tape F D n → List F
  | 0, _ => []
  | n+1, a => List.ofFn a.1 ++ flat n a.2

omit [Lean.Grind.Field F] in
theorem size (a : Tape F D d) : (flat d a).length = D*d := by
  induction d with
  | zero => simp [flat]
  | succ d ih => simp only [flat,List.length_append,List.length_ofFn,ih,Nat.mul_succ]; omega

def finalValue : (zs : List F) → F → Tape F D zs.length → F
  | [], target, _ => target
  | z::zs, target, a => finalValue zs (eval target a.1 z) a.2

theorem replay_eq (zs : List F) (target : F) (a : Tape F D zs.length) :
    replay D target (flat zs.length a) zs = some (finalValue zs target a) := by
  induction zs generalizing target with
  | nil => rfl
  | cons z zs ih =>
    rw [replay,
      show flat (z::zs).length a = List.ofFn a.1 ++ flat zs.length a.2 from rfl,finalValue]
    have head := @List.take_left F (List.ofFn a.1) (flat zs.length a.2)
    have tail := @List.drop_left F (List.ofFn a.1) (flat zs.length a.2)
    rw [List.length_ofFn] at head tail
    rw [head,tail,if_pos (by simp)]
    exact ih _ _

-- Evaluation of G at a point, with the contribution of any fixed prefix.
def value : (zs : List F) → F → Tape F D zs.length → F
  | [], c, _ => c
  | z::zs, c, m => value zs (c + eval 0 m.1 z) m.2

theorem terminal (two : 2 ≤ D) (zs : List F) (target c : F) (a m : Tape F D zs.length) :
    finalValue zs (target + 2^zs.length*c) (forward zs c a m) =
      finalValue zs target a + value zs c m := by
  induction zs generalizing c target with
  | nil => simp [finalValue,value] <;> grind
  | cons z zs ih =>
    rw [forward,finalValue,finalValue,value]
    dsimp only
    rw [List.length_cons,round two,ih]

theorem masked_replay (two : 2 ≤ D) (zs : List F) (target : F)
    (a m : Tape F D zs.length) :
    replay D target (flat zs.length (forward zs 0 a m)) zs =
      some (finalValue zs target a + value zs 0 m) := by
  rw [replay_eq,← terminal two]
  rw [show target + 2^zs.length * 0 = target by grind]

-- In particular the original chunks may be those selected by the
-- CombinedPacket encoder. No uniqueness of polynomial representations
-- over the field is needed.
theorem original {zs cs : List F} {target last : F}
    (ok : replay D target cs zs = some last) :
    ∃ a : Tape F D zs.length, flat zs.length a = cs ∧ finalValue zs target a = last := by
  induction zs generalizing cs target with
  | nil =>
    cases cs with
    | nil => exact ⟨(),rfl,Option.some.inj ok⟩
    | cons => simp [replay] at ok
  | cons z zs ih =>
    rw [replay] at ok
    split at ok
    next fits =>
      obtain ⟨a,ha⟩ : ∃ a : Chunk F D, List.ofFn a = cs.take D := by
        have len : (cs.take D).length = D := by simp [fits]
        generalize cs.take D = ds at *
        subst D
        refine ⟨fun i => ds.get i,?_⟩
        apply List.ext_getElem <;> simp
      obtain ⟨tail,h,t⟩ := ih ok
      refine ⟨(a,tail),?_,?_⟩
      · change List.ofFn a ++ flat zs.length tail = cs
        rw [ha,h,List.take_append_drop]
      · change finalValue zs (polynomial target (List.ofFn a) z) tail = last
        rw [ha,t]
    next => contradiction

-- Fix target, challenges and the original terminal computation. The
-- latter may depend on a separate opening of the underlying matrix.
def view (zs : List F) (a m : Tape F D zs.length) :=
  (flat zs.length (forward zs 0 a m), value zs 0 m)

def simulate (zs : List F) (target last : F) (y : Tape F D zs.length) :=
  (flat zs.length y, finalValue zs target y - last)

theorem coupled (two : 2 ≤ D) (zs : List F) (target : F) (a m : Tape F D zs.length) :
    view zs a m = simulate zs target (finalValue zs target a) (forward zs 0 a m) := by
  have eq := terminal two zs target 0 a m
  rw [show target + 2^zs.length * 0 = target by grind] at eq
  unfold view simulate
  rw [eq]
  congr 1
  grind

-- Exact equality of multiplicities over independent uniform masks,
-- including when a challenge is 0 or 1.
theorem uniform (two : 2 ≤ D) (odd : (2:F) ≠ 0) (zs : List F)
    (target : F) (a : Tape F D zs.length)
    (all : List (Tape F D zs.length)) (once : all.Nodup) (full : ∀ m, m ∈ all) :
    (all.map (view zs a)).Perm (all.map (simulate zs target (finalValue zs target a))) := by
  obtain ⟨left,right⟩ := inverse odd zs 0 a
  have perm := PaddingMask.Schedule.permute_coins all once full left right
  rw [show view zs a = fun m => simulate zs target (finalValue zs target a)
    (forward zs 0 a m) from funext (coupled two zs target a)]
  simpa only [List.map_map,Function.comp_def] using
    perm.map (simulate zs target (finalValue zs target a))

theorem packet (two : 2 ≤ D) (odd : (2:F) ≠ 0) {zs cs : List F} {target last : F}
    (ok : replay D target cs zs = some last)
    (all : List (Tape F D zs.length)) (once : all.Nodup) (full : ∀ m, m ∈ all) :
    ∃ a : Tape F D zs.length, flat zs.length a = cs ∧
      (∀ m, replay D target (view zs a m).1 zs = some (last + (view zs a m).2)) ∧
      (all.map (view zs a)).Perm (all.map (simulate zs target last)) := by
  obtain ⟨a,h,rfl⟩ := original ok
  exact ⟨a,h,masked_replay two zs target a,uniform two odd zs target a all once full⟩

-- On an accepted original packet, the terminal computation is public
-- given the opened matrix value y. This statement covers only the new
-- chunks and mask evaluation, conditional on that value.
def closing (L : ByteRound.Rule F D) (support request : WireSumcheck.Vector F)
    (r zs : List F) (scale y : F) : F :=
  open WireSumcheck in
  evaluate request zs * y + scale *
    (evaluate (ByteRound.eqWeights r) zs * L.gate y (evaluate support zs))

theorem combined {K A : Type} [DecidableEq F] (odd : (2:F) ≠ 0)
    {L : ByteRound.Rule F D} {auth : PublicCheck.Authenticator F K A} {key : K}
    {support request : WireSumcheck.Vector F} {target scale : F} {r zs : List F}
    {pkt : PublicCheck.Packet F A}
    (ok : verifyOne L r.length auth key support request target pkt (r ++ scale::zs) = true)
    (all : List (Tape F D zs.length)) (once : all.Nodup) (full : ∀ m, m ∈ all) :
    let last := closing L support request r zs scale pkt.terminal
    ∃ a : Tape F D zs.length, flat zs.length a = pkt.coefficients ∧
      (∀ m, replay D target (view zs a m).1 zs = some (last + (view zs a m).2)) ∧
      (all.map (view zs a)).Perm (all.map (simulate zs target last)) := by
  simp [verifyOne] at ok
  exact packet L.two odd ok.2 all once full

-- Two quartic rounds over the rationals. The first mask evaluates to
-- -1, so the second transmitted constant includes that carry. The
-- second mask evaluates to 12. Replay gains exactly 11 at the terminal.
#guard Id.run do
  let a : Tape Rat 4 2 := (fun i => [3,12,5,-15][i.val]!, fun i => [1,0,0,0][i.val]!, ())
  let m : Tape Rat 4 2 := (fun i => [1,1,0,0][i.val]!, fun i => [0,2,0,0][i.val]!, ())
  let z : List Rat := [2,3]
  let y := forward z 0 a m
  let obs := view z a m
  return cube 2 0 m == 0 && replay 4 3 (flat 2 a) z == some (-482) &&
    obs == ([5,14,5,-15,0,2,0,0],11) && replay 4 3 obs.1 z == some (-471) &&
    simulate z 3 (-482) y == obs && flat 2 (backward z 0 a y) == flat 2 m

#print axioms zero_sum
#print axioms masked_round
#print axioms inverse
#print axioms packet
#print axioms combined
end No.RoundMask

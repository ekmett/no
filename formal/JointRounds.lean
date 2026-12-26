import RoundMask
import WordTerminal

/- Joint observation on one fixed path. A prior view may use every
   reduced coin except the last supported lane. The simulated output
   includes that view, the opened matrix scalar, all masked coefficients
   and the mask scalar. Neither opening token nor a commitment occurs
   in the observation. -/
namespace No.JointRounds
open PrimeField RoundMask
open PublicCheck (Authenticator Packet)
variable {F A K B : Type} [Lean.Grind.Field F] {D d : Nat}

-- The prior view can determine both the linear request and its target.
structure Public (F A : Type) [Lean.Grind.Field F] (D : Nat) where
  rule : ByteRound.Rule F D
  support : WireSumcheck.Vector F
  request : A → WireSumcheck.Vector F
  target : A → F
  r : List F
  scale : F

variable (p : Public F A D) (z : List F)

-- The terminal scalar is the actual evaluation, not a free claim
-- chosen to make the sum equation hold.
def Accepted [DecidableEq F] (auth : Authenticator F K B) (key : K)
    (pair : A × F) (a : Tape F D z.length) : Prop :=
  ∃ opening, CombinedPacket.verifyOne p.rule p.r.length auth key p.support
    (p.request pair.1) (p.target pair.1) ⟨flat z.length a,pair.2,opening⟩
    (p.r ++ p.scale :: z) = true

def observe {C : Type} (pair : C → A × F) (coeff : C → Tape F D z.length)
    (m : Tape F D z.length) (c : C) :=
  (pair c, RoundMask.view z (coeff c) m)

def simulate (fresh : Tape F D z.length) (pair : A × F) :=
  let last := closing p.rule p.support (p.request pair.1) p.r z p.scale pair.2
  (pair, RoundMask.simulate z (p.target pair.1) last fresh)

-- This is uniqueness of the grouping of a concrete scalar stream,
-- independent of uniqueness of representations of polynomial functions.
omit [Lean.Grind.Field F] in
private theorem unique (a b : Tape F D d) (eq : flat d a = flat d b) : a = b := by
  induction d with
  | zero => cases a; cases b; rfl
  | succ d ih =>
    rw [flat,flat] at eq
    have split (c : RoundMask.Chunk F D) (t : Tape F D d) :
        (List.ofFn c ++ flat d t).take D = List.ofFn c ∧
        (List.ofFn c ++ flat d t).drop D = flat d t := by
      simp
    have left := split a.1 a.2
    have right := split b.1 b.2
    rw [eq] at left
    have head : a.1 = b.1 := by
      have same := left.1.symm.trans right.1
      funext i
      have := congrArg (fun cs : List F => cs[i.val]?) same
      simpa [List.getElem?_ofFn] using this
    exact Prod.ext head (ih _ _ (left.2.symm.trans right.2))

theorem conditional [DecidableEq F] {auth : Authenticator F K B} {key : K}
    (odd : (2:F) ≠ 0) (all : List (Tape F D z.length))
    (once : all.Nodup) (full : ∀ m, m ∈ all)
    {a : Tape F D z.length} {pair : A × F}
    (ok : Accepted p z auth key pair a) :
    (all.map fun m => (pair, RoundMask.view z a m)).Perm
      (all.map fun y => simulate p z y pair) := by
  obtain ⟨token,pass⟩ := ok
  obtain ⟨t,eq,_,perm⟩ := RoundMask.combined odd pass all once full
  obtain rfl := unique t a eq
  simpa only [List.map_map,Function.comp_def,simulate] using perm.map (pair,·)

-- Replace the chunks and mask scalar separately for each fixed matrix.
-- The original tape of chunks may depend on the entire private input.
theorem replaceAt [DecidableEq F] {C : Type} {auth : Authenticator F K B} {key : C → K}
    (odd : (2:F) ≠ 0) (all : List (Tape F D z.length))
    (once : all.Nodup) (full : ∀ m, m ∈ all)
    (cs : List C) (pair : C → A × F) (coeff : C → Tape F D z.length)
    (ok : ∀ c ∈ cs, Accepted p z auth (key c) (pair c) (coeff c)) :
    (FrameView.withMask all (observe z pair coeff) cs).Perm
      (FrameView.withMask all (simulate p z) (cs.map pair)) := by
  unfold FrameView.withMask
  simp only [List.map_map,Function.comp_def]
  apply (MaskedView.swap all cs (observe z pair coeff)).trans
  apply List.Perm.trans _ (MaskedView.swap all cs (fun m c => simulate p z m (pair c))).symm
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    exact (conditional p z odd all once full first).append (ih rest)

theorem replace [DecidableEq F] {C : Type} {auth : Authenticator F K B} {key : K}
    (odd : (2:F) ≠ 0) (all : List (Tape F D z.length))
    (once : all.Nodup) (full : ∀ m, m ∈ all)
    (cs : List C) (pair : C → A × F) (coeff : C → Tape F D z.length)
    (ok : ∀ c ∈ cs, Accepted p z auth key (pair c) (coeff c)) :
    (FrameView.withMask all (observe z pair coeff) cs).Perm
      (FrameView.withMask all (simulate p z) (cs.map pair)) :=
  replaceAt p z (key:=fun _ => key) odd all once full cs pair coeff ok

open LateMask (Close ideal)
open Encoding (Bytes)

-- In an ideal field experiment, both the matrix scalar and the new
-- chunks are fresh uniform choices, even given the entire prior view.
theorem exact_view {P : Modulus} (odd : (2 : Residue P) ≠ 0)
    (p : Public (Residue P) A D) (z : List (Residue P))
    (payload : Bytes) (k : Nat) (pos : 0 < k)
    (room : 8*payload.length + k ≤ 2^z.length)
    (nz : ByteRound.eqWeights z (8*payload.length+(k-1)) ≠ 0)
    (side : List (Residue P) → A)
    (coeff : List (Residue P) → Tape (Residue P) D z.length)
    {auth : Authenticator (Residue P) K B} {key : K}
    (ok : ∀ cs ∈ ideal P k, Accepted p z auth key
      (WordTerminal.view (encoding P).cast payload k z side cs) (coeff cs))
    (all : List (Tape (Residue P) D z.length)) (once : all.Nodup) (full : ∀ m, m ∈ all) :
    let pair := WordTerminal.view (encoding P).cast payload k z side
    (FrameView.withMask all (observe z pair coeff) (ideal P k)).Perm
      (FrameView.withMask all (simulate p z) (WordTerminal.reference P k side)) := by
  intro pair
  apply (replace p z odd all once full _ pair coeff ok).trans
  have base := WordTerminal.simulated payload k z side pos room nz
  unfold FrameView.withMask
  clear once full
  induction all with
  | nil => exact .nil
  | cons m ms ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (base.map _).append ih

-- Transfer on the same selection branch as WordTerminal.selected.
-- The independent round masks cause no extra reduction error.
theorem selected (header payload : Bytes) (rows : Rows) (h : Nat)
    (lane : 0 < (SupportFrame.shape rows h).positions.length)
    (sel : NativeProjection.Selection) (z : List (Residue sel.field))
    (len : z.length = PayloadBits.depth payload.length (SupportOpening.draws rows h))
    (nz : ByteRound.eqWeights z (8*payload.length+(SupportOpening.draws rows h-1)) ≠ 0)
    (side : List (Residue sel.field) → A) {copies : Nat} {worlds : LateMask.Worlds}
    (joint : LateMask.Joint (SupportOpening.draws rows h) copies
      (SupportFrame.input header payload) worlds)
    (p : Public (Residue sel.field) A D)
    (coeff : List (Residue sel.field) → Tape (Residue sel.field) D z.length)
    {auth : Authenticator (Residue sel.field) K B} {key : K}
    (ok : let k := SupportOpening.draws rows h
      let raw := LateMask.branch k (SupportFrame.input header payload) worlds (some sel)
      ∀ cs ∈ raw.map (LateMask.reduce sel.field), Accepted p z auth key
        (WordTerminal.view (encoding sel.field).cast payload k z side cs) (coeff cs))
    (all : List (Tape (Residue sel.field) D z.length)) (once : all.Nodup) (full : ∀ m, m ∈ all) :
    let k := SupportOpening.draws rows h
    let raw := LateMask.branch k (SupportFrame.input header payload) worlds (some sel)
    let pair := WordTerminal.view (encoding sel.field).cast payload k z side
    let real := FrameView.withMask all (observe z pair coeff) (raw.map (LateMask.reduce sel.field))
    let sim := FrameView.withMask all (simulate p z) (WordTerminal.reference sel.field k side)
    sel.field.q < 2^254 ∧ Close k sel.field.q real sim ∧ Close k sel.field.q sim real := by
  intro k raw pair real sim
  obtain ⟨short,_,near⟩ :=
    WordTerminal.selected header payload rows h lane sel z len nz side joint
  have move := replace p z (checked_odd sel.passed) all once full _ pair coeff ok
  have bound := FrameView.permute (FrameView.product near all (simulate p z)) move.symm
  exact ⟨short,bound.symm,bound⟩

#print axioms conditional
#print axioms replace
#print axioms exact_view
#print axioms selected
end No.JointRounds

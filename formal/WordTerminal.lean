import PayloadBits
import SupportBody

/- One terminal scalar for a logical table of payload bits and reduced
   512-bit coins. Opening that table against the original integer input
   is a separate authentication premise. No opening tokens, commitments
   or round packets occur in this view. -/
namespace No.WordTerminal
open Encoding PrimeField WireSumcheck ByteRound LateMask
variable {F Ω A : Type} [Lean.Grind.Field F] {P : Modulus}

section Path
open Classical SingleRun FreshDraw
variable {d q : Nat} {s : List Ω} {path : Ω → List F}

private theorem bad {out : Ω → Bool} {b : Prices} (den : b.N = q)
    (draws : Draws q d s path) (j : Nat)
    (fail : ∀ ω ∈ s, out ω = true → eqWeights (path ω) j = 0) :
    Covered b out s d := by
  induction d generalizing s path j with
  | zero =>
    apply Account.stop
    intro ω mem yes
    have eq := fail ω mem yes
    rw [draws ω mem,eqWeights] at eq
    exact Lean.Grind.Field.zero_ne_one eq.symm
  | succ d ih =>
    obtain ⟨x,fresh,tree⟩ := draws
    let forbidden : F := if j%2 = 0 then 1 else 0
    have charge : Charge b.N s (fun ω => x ω = forbidden) 1 :=
      ⟨1,q,den ▸ b.positive,by simp [den],by simpa using fresh forbidden⟩
    rw [Nat.add_comm]
    apply branch tree (· = forbidden) charge
    intro sub a next safe
    apply ih next.2.2 (j/2)
    intro ω mem yes
    have eq := fail ω (next.1 mem) yes
    rw [next.2.1 ω mem,eqWeights] at eq
    have nz : (if j%2 = 0 then 1-a else a) ≠ 0 := by
      unfold forbidden at safe
      split <;> grind
    have inv := Lean.Grind.Field.mul_inv_cancel nz
    grind

-- One forbidden challenge for each bit of the designated address.
theorem bad_path (draws : Draws q d s path) (pos : 0 < q) (j : Nat) :
    q * Distance.count s (fun ω => eqWeights (path ω) j = 0) ≤ d * s.length := by
  let b : Prices := ⟨q,0,0,1,q,pos,Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)⟩
  let fail := fun ω => decide (eqWeights (path ω) j = 0)
  have account : Covered b fail s d :=
    bad rfl draws j (fun _ _ hit => of_decide_eq_true hit)
  simpa only [b,fail,decide_eq_true_eq] using Account.mixed account
end Path

-- Numeric parity in this logical table has no significance. Place all
-- reserve words first and all supported lane words last, in body order.
def terminal (cast : Nat → F) (payload : Bytes) (k : Nat)
    (z : List F) (cs : List F) :=
  WireSumcheck.evaluate (PayloadBits.encode cast payload k (vector cs)) z

private theorem one_cell {v w : Vector F} (weights : Vector F) (j : Nat)
    (same : ∀ i, i ≠ j → v i = w i) {n : Nat} (live : j < n) :
    Wiring.dot v weights n = Wiring.dot w weights n + weights j * (v j - w j) := by
  have pre (k : Nat) (le : k ≤ j) : Wiring.dot v weights k = Wiring.dot w weights k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Wiring.dot,Wiring.dot,ih (by omega),same _ (by omega)]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Wiring.dot,Wiring.dot]
    by_cases eq : n = j
    · subst n
      rw [pre _ (by omega)]
      grind
    rw [same _ eq,ih (by omega)]
    grind

theorem affine (cast : Nat → F) (payload : Bytes) (cs z : List F)
    (room : 8*payload.length + cs.length < 2^z.length) (x : F) :
    let n := cs.length
    terminal cast payload (n+1) z (cs ++ [x]) =
      terminal cast payload (n+1) z (cs ++ [0]) +
        eqWeights z (8*payload.length+n) * x := by
  intro n
  let v := fun y => PayloadBits.encode cast payload (n+1) (vector (cs ++ [y]))
  let j := 8*payload.length+n
  have atJ (y : F) : v y j = y := by
    simp only [v,PayloadBits.encode,PayloadBits.withSuffix,j,
      if_neg (by omega : ¬ 8*payload.length+n < 8*payload.length),
      if_pos (by omega : 8*payload.length+n < 8*payload.length+(n+1)),Nat.add_sub_cancel_left,
      vector]
    rw [show n = cs.length from rfl,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  have other (i : Nat) (ne : i ≠ j) : v x i = v 0 i := by
    unfold j n at ne
    simp only [v,PayloadBits.encode,PayloadBits.withSuffix,n,vector]
    split <;> try split
    all_goals first | rfl | rw [List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega)]
  rw [terminal,terminal,← ByteRound.evaluate,← ByteRound.evaluate,
    one_cell (eqWeights z) j other room,atJ x,atJ 0]
  grind

-- The observer may use all previous reduced words, including every
-- reserve word. It must not also inspect the final supported lane.
def view (cast : Nat → F) (payload : Bytes) (k : Nat) (z : List F)
    (side : List F → A) (cs : List F) :=
  (side cs.dropLast,terminal cast payload k z cs)

abbrev field (P : Modulus) : List (Residue P) := List.finRange P.q

theorem uniform (payload : Bytes) (cs z : List (Residue P))
    (room : 8*payload.length + cs.length < 2^z.length)
    (nz : eqWeights z (8*payload.length+cs.length) ≠ 0) :
    ((field P).map fun x =>
      terminal (encoding P).cast payload (cs.length+1) z (cs ++ [x])).Perm (field P) := by
  let a := eqWeights z (8*payload.length+cs.length)
  let b := terminal (encoding P).cast payload (cs.length+1) z (cs ++ [0])
  have nd : (field P).Nodup := by
    change (List.finRange P.q).Nodup
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    rw [List.getElem_finRange,List.getElem_finRange] at eq
    exact (Nat.ne_of_lt lt) (congrArg Fin.val eq)
  have all (r : Residue P) : r ∈ field P := by
    apply List.mem_iff_getElem.mpr
    change ∃ i : Nat, ∃ hi, (List.finRange P.q)[i]'hi = (show Fin P.q from r)
    exact ⟨val P r,by simpa using val_lt P r,by rw [List.getElem_finRange]; rfl⟩
  have inv : a*a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel nz
  have eq : (fun x => terminal (encoding P).cast payload (cs.length+1) z (cs ++ [x])) =
      fun x => b + a*x := funext (affine _ _ _ _ room)
  rw [eq]
  exact PaddingMask.Schedule.permute_coins _ nd all
    (f:=fun x => b+a*x) (g:=fun y => (y-b)*a⁻¹) (by intro x; grind) (by intro y; grind)

noncomputable def reference (P : Modulus) (k : Nat) (side : List (Residue P) → A) :=
  (ideal P (k-1)).flatMap fun cs => (field P).map fun y => (side cs,y)

theorem simulated (payload : Bytes) (k : Nat) (z : List (Residue P))
    (side : List (Residue P) → A) (pos : 0 < k)
    (room : 8*payload.length+k ≤ 2^z.length)
    (nz : eqWeights z (8*payload.length+(k-1)) ≠ 0) :
    ((ideal P k).map (view (encoding P).cast payload k z side)).Perm
      (reference P k side) := by
  cases k with
  | zero => contradiction
  | succ k =>
    rw [ideal,FrameView.split_draws _ k 1,List.map_flatMap,reference,Nat.add_sub_cancel]
    change ((ideal P k).flatMap _).Perm _
    have sizes (cs) (mem : cs ∈ ideal P k) : cs.length = k :=
      (MaskSampler.mem_draws P k cs).mp mem
    generalize ideal P k = all at sizes ⊢
    induction all with
    | nil => exact .nil
    | cons cs rest ih =>
      obtain ⟨size,more⟩ := List.forall_mem_cons.mp sizes
      rw [List.flatMap_cons,List.flatMap_cons]
      apply List.Perm.append _ (ih more)
      have one : Sampling.draws (field P) 1 = (field P).map (fun a => [a]) := by
        rw [Sampling.draws,Sampling.draws]
        generalize field P = xs
        induction xs <;> simp_all only [List.flatMap_cons,List.map_cons,List.map_nil,
          List.singleton_append,List.flatMap_nil]
      have perm := (uniform payload cs z (by omega) (by rwa [size])).map fun y => (side cs,y)
      change (((Sampling.draws (field P) 1).map _).map _).Perm _
      rw [one]
      simpa only [List.map_map,Function.comp_def,view,List.dropLast_concat,size] using perm

-- A randomized postprocessing kernel may use the visible pair. A
-- separate packet theorem must justify the per-coin permutation.
theorem postprocess {C : Type} (payload : Bytes) (k : Nat) (z : List (Residue P))
    (side : List (Residue P) → A) (pos : 0 < k)
    (room : 8*payload.length+k ≤ 2^z.length)
    (nz : eqWeights z (8*payload.length+(k-1)) ≠ 0)
    (emit : List (Residue P) → List C) (kernel : A × Residue P → List C)
    (conditional : ∀ cs ∈ ideal P k, (emit cs).Perm
      (kernel (view (encoding P).cast payload k z side cs))) :
    ((ideal P k).flatMap emit).Perm ((reference P k side).flatMap kernel) := by
  apply List.Perm.trans _ ((simulated payload k z side pos room nz).flatMap_right kernel)
  rw [List.flatMap_map]
  generalize ideal P k = all at conditional ⊢
  induction all with
  | nil => exact .nil
  | cons cs rest ih =>
    obtain ⟨head,more⟩ := List.forall_mem_cons.mp conditional
    exact head.append (ih more)

variable {p : Rows} {h : Nat}

-- The last physical coin comes from the supported lane block exactly
-- when the public address list is nonempty. No payload values enter.
theorem last_lane :
    3*h < SupportOpening.draws p h ↔ 0 < (SupportFrame.shape p h).positions.length := by
  rw [← SupportOpening.draws_eq p (PublicMatrix.depth p.plan h)]
  simp [SupportFrame.shape,SupportOpening.shape]

theorem reserve_eq (s : PaddingMask.Schedule (Residue P)) (size : s.reserve.length = h)
    (cs : List (Residue P)) (long : 3*h < cs.length) :
    FrameView.reserve s h cs.dropLast = FrameView.reserve s h cs := by
  funext x
  let i := PublicMatrix.start h x.1 + s.reserve.idxOf x.2.val
  have lt : i < cs.length - 1 := by
    have mem := List.idxOf_lt_length_of_mem x.2.property
    unfold i
    cases x.1 <;> simp only [PublicMatrix.start] <;> omega
  change cs.dropLast[i]?.getD 0 = cs[i]?.getD 0
  rw [List.getElem?_dropLast,if_pos lt]

-- In particular the complete direct reply at any point is permissible
-- side information. It depends only on the retained record and reserve.
theorem reply_eq (header : Bytes) (r : Rows.Witness p) (s : PaddingMask.Schedule (Residue P))
    (size : s.reserve.length = h) (cs : List Coin)
    (len : cs.length = SupportOpening.draws p h)
    (lane : 0 < (SupportFrame.shape p h).positions.length) (u : Residue P) :
    MaskedWire.respond s r (encoding P).cast (FrameView.reserve s h (reduce P cs).dropLast) u =
      MaskedWire.respond s r (encoding P).cast
        (PublicMatrix.coins (SupportFrame.witness header r h cs) s (encoding P).cast size) u := by
  rw [reserve_eq s size _ (by rw [reduce,List.length_map,len]; exact last_lane.mpr lane)]
  exact congrArg (fun c => MaskedWire.respond s r (encoding P).cast c u)
    (Prod.mk.inj (SupportFrame.reduced header r s size cs)).1

-- The same fixed header, payload and preselection 64-byte coins are
-- used for selection. This is a joint event bound on a fixed branch.
theorem selected (header payload : Bytes) (p : Rows) (h : Nat)
    (lane : 0 < (SupportFrame.shape p h).positions.length)
    (sel : NativeProjection.Selection) (z : List (Residue sel.field))
    (len : z.length = PayloadBits.depth payload.length (SupportOpening.draws p h))
    (nz : eqWeights z (8*payload.length+(SupportOpening.draws p h-1)) ≠ 0)
    (side : List (Residue sel.field) → A) {copies : Nat} {worlds : Worlds}
    (joint : Joint (SupportOpening.draws p h) copies (SupportFrame.input header payload) worlds) :
    let k := SupportOpening.draws p h
    let raw := branch k (SupportFrame.input header payload) worlds (some sel)
    let real := (raw.map (reduce sel.field)).map (view (encoding sel.field).cast payload k z side)
    let sim := reference sel.field k side
    sel.field.q < 2^254 ∧ Close k sel.field.q real sim ∧ Close k sel.field.q sim real := by
  obtain ⟨short,near,_⟩ := LateMask.selected joint sel
    (view (encoding sel.field).cast payload (SupportOpening.draws p h) z side)
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (last_lane.mpr lane)
  have perm := simulated payload _ z side pos (by rw [len]; exact PayloadBits.fits ..) nz
  have close := FrameView.permute near perm
  exact ⟨short,close,close.symm⟩

-- One byte and seven coins put the final lane at the even logical
-- address 14. A bad path can suppress precisely this coefficient.
#guard Id.run do
  let table := terminal (fun n => (n : Rat)) [5] 7
  let z := [2,2,2,2]
  let zero := List.replicate 7 0
  let one := List.replicate 6 0 ++ [1]
  return eqWeights z 14 == -8 && table z one == table z zero - 8 &&
    table [1,2,2,2] one == table [1,2,2,2] zero &&
    PayloadBits.depth 10 6158 == 13

#print axioms affine
#print axioms uniform
#print axioms simulated
#print axioms postprocess
#print axioms last_lane
#print axioms reply_eq
#print axioms bad_path
#print axioms selected
end No.WordTerminal

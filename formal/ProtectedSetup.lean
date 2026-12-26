import ProtectedSamples
import GoldRate

/- Construct the late schedule and the early script at each point
   accepted by the executable prefix. The outside draw never changes
   the active selectors or the reserve and alignment layout. -/
namespace No.ProtectedSetup
open ProtectedPrefix GoldRequest
open NativeProjection (Selection)
open LinkedComplete (Field)
open ProtectedDraws.Profile (sizes)
noncomputable section

structure Limits (P : Record.Plan) : Prop where
  native : rows P ≤ 2^15
  early : scalarBytes P + 2048 < 2^18

variable {P : Record.Plan} {sel : Selection} {u : Field sel}

abbrev shift (P : Record.Plan) (sel : Selection) := (layout P).shift sel
abbrev scale (P : Record.Plan) (sel : Selection) :=
  TwoCoset.scale sel ((layout P).used sel) (shift P sel)

structure Chosen (P : Record.Plan) (sel : Selection) (u : Field sel) : Prop where
  nz : shift P sel ≠ 0
  apart : shift P sel ^ (4*rows P) ≠ 1
  ok : TwoCoset.eligible (rows P) (shift P sel) (scale P sel) u

theorem size_eq (P : Record.Plan) : active P + spares P = rows P := by
  have := (spares_spec P).1
  unfold spares rows at *
  omega

theorem padded (P : Record.Plan) : NativeProjection.size (rows P) = rows P := by
  rw [← size_eq]
  exact (spares_spec P).2

theorem rotation (P : Record.Plan) (sel : Selection) (s : Field sel) :
    GoldRotatedLate.rotation sel (4*rows P) s =
      TwoCoset.scale sel ((layout P).used sel) s := by
  have pos : 2 ≤ rows P := Nat.le_max_left ..
  have lo : 1 ≤ (rows P).log2 := (Nat.le_log2 (by omega)).mpr pos
  have log : (4*rows P).log2 = (rows P).log2+2 := by
    rw [show 4*rows P = 2*(2*rows P) by omega,Nat.log2_two_mul (by omega),
      Nat.log2_two_mul (by omega)]
  rw [GoldRotatedLate.rotation,TwoCoset.scale,(sizes P sel).1,padded,
    LinkedComplete.rounds,NativeProjection.depth,padded,log]
  split <;> congr 1 <;> omega

private theorem some_ok {A B : Type} {v : Except A B} {b : B}
    (ok : v.toOption = some b) : v = .ok b := by cases v <;> simp_all [Except.toOption]

theorem accepted (p : Prefix) {bits trace aux : SaltedBatch.Word}
    (hit : outside p P sel bits trace aux = some u) : Chosen P sel u := by
  obtain ⟨table,_,drawn⟩ := Option.bind_eq_some_iff.mp hit
  unfold draw at drawn
  obtain ⟨s,shifted,drawn⟩ := Option.bind_eq_some_iff.mp drawn
  obtain ⟨_,nz,drawn⟩ := Option.bind_eq_some_iff.mp drawn
  obtain ⟨v,hv,drawn⟩ := Option.bind_eq_some_iff.mp drawn
  obtain ⟨_,test,done⟩ := Option.bind_eq_some_iff.mp drawn
  cases done
  have eq : shift P sel = s := by simp [shift,layout,shifted]
  rw [← eq] at nz test hv
  rw [rotation] at test
  simp [guard] at nz test
  have apart : shift P sel ^ (4*rows P) ≠ 1 := by
    rw [eq]
    obtain ⟨i,_,valid⟩ := List.exists_of_findSome?_eq_some shifted
    dsimp only at valid
    split at valid
    · contradiction
    · rw [← Option.some.inj valid]; assumption
  obtain ⟨nonzero,away,off⟩ := NativeRetry.eligible (some_ok hv)
  dsimp only at away off
  rw [Nat.mul_div_cancel_left _ (by decide)] at away
  refine ⟨nz,apart,⟨nonzero,away,off⟩,?_⟩
  intro bad
  apply test.2.2.2
  rw [Lean.Grind.Field.div_eq_mul_inv,Coset.product_power,bad]
  have inv := congrArg (fun x : Field sel => x^(4*rows P))
    (Lean.Grind.Field.mul_inv_cancel test.1)
  dsimp only at inv
  have one (k : Nat) : (1 : Field sel)^k = 1 := by
    induction k with
    | zero => grind
    | succ k ih => rw [Lean.Grind.Semiring.pow_succ]; grind
  rw [Coset.product_power,one] at inv
  unfold scale
  grind

theorem count (P : Record.Plan) (sel : Selection) :
    ((layout P).late sel).n = rows P := by
  change NativeProjection.size ((layout P).used sel) = _
  rw [(sizes P sel).1,padded]

variable (limit : Limits P) (ok : Chosen P sel u)

include limit in
theorem schedule_specification (sel : Selection) :
    let s := (layout P).late sel
    s.Valid ∧ s.active.map s.selectors = MaskedWire.selectors (MaskedSound.layout P) := by
  have eq := (spares_spec P).2
  have low : NativeProjection.depth (active P + spares P) ≤ 127 := by
    rw [NativeProjection.depth,eq,size_eq]
    have := limit.native
    have lt : (rows P).log2 < 16 := by
      apply Nat.lt_of_not_ge
      intro bad
      have pos : 2 ≤ rows P := Nat.le_max_left ..
      have := (Nat.le_log2 (by omega : rows P ≠ 0)).mp bad
      omega
    omega
  have h := schedule_spec P _ sel (Nat.le_of_eq eq.symm) low
  exact ⟨h.1,h.2.1⟩

def late (limit : Limits P) (ok : Chosen P sel u) : ScaledView.Setup (Field sel) where
  s := (layout P).late sel
  b := (layout P).b sel
  u := u
  scale := scale P sel
  samples := []
  domain := CausalFri.extension ((layout P).late sel).n
    (LinkedComplete.generator sel ((layout P).used sel)) (shift P sel)
  weights := List.replicate 25 0
  layout := by
    obtain ⟨tail,first⟩ := (scalar_layout P sel).2
    have hit : (layout P).b sel ∈ ((layout P).late sel).reserve := by
      change firstRoot P (spares P) sel ∈ (schedule P (spares P) sel).reserve
      rw [first]; exact List.mem_cons_self
    refine ⟨(schedule_specification limit sel).1,hit,?_,by simp,by simp,?_⟩
    · rw [count]; exact ok.ok.1.2.1
    · simpa using List.length_pos_of_mem hit
  cosets := by
    have eq : NativeProjection.size ((layout P).used sel) = rows P := by
      rw [(sizes P sel).1,padded]
    rw [count,← eq]
    exact TwoCoset.geometry sel _ (by rw [eq]; exact limit.native) ok.nz
      (by rw [eq]; exact ok.apart) (by rw [eq]; exact ok.ok)
  onDomain := by simp
  width := by simp

def inclusion : EarlyMixedView.Inclusion Goldilocks.F GoldCubic.E :=
  ⟨GoldCubic.embed,GoldCubic.E.c0,fun _ => rfl,GoldCubic.embed_add,
    fun x y => (GoldCubic.embed_mul x y).symm⟩

def script (limit : Limits P) (ok : Chosen P sel u) :
    ScalarView.Script P sel Goldilocks.F GoldCubic.E where
  late := late limit ok
  order := (schedule_specification limit sel).2
  base := Goldilocks.encoding
  inclusion := inclusion
  reserve := 2048
  cols := GoldRate.columns
  rules := GoldRate.rules
  mix := []
  steps := 512
  limit := by change scalarBytes P ≤ 2^20; have := limit.early; omega
  room := by
    change max (scalarBytes P) 231 + 2048 < 2^30
    have := limit.early
    omega
  enough := Nat.le_refl _
  requests := Nat.le_refl _

end
#print axioms accepted
#print axioms late
#print axioms script
end No.ProtectedSetup

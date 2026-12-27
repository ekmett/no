import RangeReceipts

/- An extra probe starts in the intersection of its saved live key
   and the parked interval. Pad the larger lower endpoint with zeroes
   to the common precision, as in the ordinary decoder. -/
namespace No.RangeBound.Parked
set_option autoImplicit false
open DyadicExposure Exposure BitTape FrontierCut

local instance : Std.IsLinearOrder Bool where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  le_total := by decide
local instance : Std.LawfulOrderLT Bool where
  lt_iff := by decide

variable {α : Type} {key lo x : Key} {hi : Endpoint} {d : Nat}
  {ks : Leaves} {e : Observation α}

def saved (key lo : Key) (d : Nat) :=
  let k := if key < lo then lo else key
  k ++ List.replicate (d-k.length) false

private theorem lower (h : lo.length ≤ x.length) :
    lo ≤ x ↔ units x.length (some lo) ≤ number x := by
  let event : Observation Unit := ⟨some lo,none,none⟩
  have fit : digits event ≤ x.length := Nat.max_le.mpr ⟨h,Nat.zero_le _⟩
  have eq := Bool.eq_iff_iff.mp (owned fit)
  change (!decide (x < lo) && true) = true ↔
    decide (units x.length (some lo) ≤ number x ∧ number x < units x.length none) = true at eq
  have high : units x.length none = 2^x.length := by simp [units,places]
  simpa [Std.not_lt,high,(canonical x).1] using eq

private theorem upper (size : digits e ≤ d) : units d e.high ≤ 2^d := by
  have le := (Nat.max_le.mp size).2
  cases h : e.high with
  | none => simp [units,places]
  | some bs =>
    rw [h] at le
    change bs.length ≤ d at le
    have bound := Nat.mul_le_mul_right (2^(d-bs.length)) (Nat.le_of_lt (canonical bs).1)
    rw [← Nat.pow_add,Nat.add_sub_of_le le] at bound
    exact bound

theorem intersection (size : digits e ≤ d) (bottom : e.low = some lo)
    (live : Retry.live d [key] (aligned d e)) :
    let k := saved key lo d
    k.length = d ∧ key <+: k ∧ inside e.low e.high k := by
  obtain ⟨i,cell,pos⟩ := List.any_eq_true.mp live
  let z := encode d i
  have len : z.length = d := encode_length ..
  have pre : key <+: z := by
    obtain ⟨p,h,ok⟩ := List.countP_pos_iff.mp (of_decide_eq_true pos)
    cases List.mem_singleton.mp h
    exact List.isPrefixOf_iff_prefix.mp ok
  obtain ⟨a,b⟩ := of_decide_eq_true (mem_cells.mp cell)
  have value : number z = i := decode (Nat.lt_of_lt_of_le b (upper size))
  have lowLen := (Nat.max_le.mp size).1
  rw [bottom] at lowLen
  change lo.length ≤ d at lowLen
  have above : lo ≤ z := by
    rw [lower (by omega),len,value,← bottom]
    exact a
  let k := if key < lo then lo else key
  have span : key ≤ k ∧ k ≤ z ∧ lo ≤ k := by
    unfold k
    split
    next lt => exact ⟨Std.le_of_lt lt,above,Std.le_refl _⟩
    next ge => exact ⟨Std.le_refl _,pre.le,Std.not_lt.mp ge⟩
  have parent := LivePrefix.convex List.prefix_rfl pre span.1 span.2.1
  have bound : k.length ≤ d := by
    have := pre.length_le
    unfold k
    split <;> omega
  have full : (saved key lo d).length = d := by
    change (k ++ List.replicate (d-k.length) false).length = d
    simp; omega
  refine ⟨full,parent.trans (List.prefix_append ..),?_⟩
  rw [owned (Nat.le_trans size (Nat.le_of_eq full.symm)),full,owns,decide_eq_true_eq]
  constructor
  · change units d e.low ≤ number (saved key lo d)
    have le : lo ≤ saved key lo d := Std.le_trans span.2.2 (List.prefix_append ..).le
    simpa only [full,bottom] using (lower (lo:=lo) (x:=saved key lo d) (by omega)).mp le
  · have le := (lower (lo:=k) (x:=z) (by omega)).mp span.2.1
    rw [len,value] at le
    have padded : number (saved key lo d) = units d (some k) := by
      change number (k ++ List.replicate (d-k.length) false) = _
      rw [number_append,List.length_replicate,(number_padding _).1,Nat.add_zero]
      rfl
    rw [padded]
    exact Nat.lt_of_le_of_lt le b


private theorem includes (size : digits e ≤ key.length)
    (point : inside e.low e.high key) (sub : key <+: x) : inside e.low e.high x := by
  obtain ⟨tail,rfl⟩ := sub
  have fit : digits e ≤ (key ++ tail).length := by simp; omega
  rw [owned size,owns,decide_eq_true_eq] at point
  rw [owned fit,owns,decide_eq_true_eq]
  obtain ⟨l,r⟩ := Nat.max_le.mp size
  obtain ⟨lo,hi⟩ := point
  simp only [aligned,List.length_append,at_more l,at_more r,number_append]
  refine ⟨Nat.le_trans (Nat.mul_le_mul_right _ lo) (Nat.le_add_right ..),?_⟩
  have h := Nat.mul_le_mul_right (2^tail.length) hi
  rw [Nat.succ_mul] at h
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (canonical tail).1 _) h

private theorem inherited (live : 0 < visits key ks) (sub : key <+: x) : 0 < visits x ks := by
  obtain ⟨p,hp,atKey⟩ := List.countP_pos_iff.mp live
  exact List.countP_pos_iff.mpr ⟨p,hp,List.isPrefixOf_iff_prefix.mpr
    ((List.isPrefixOf_iff_prefix.mp atKey).trans sub)⟩

-- The saved cylinder lies outside the active round and is still live
-- in the persistent frontier immediately after the interval is parked.
theorem protected_key (size : digits e ≤ d) (bottom : e.low = some lo)
    (live : Retry.live d [key] (aligned d e)) {s : Watch Leaves}
    (active : key ∈ s.active) (sub : ∀ x, visits x s.active ≤ visits x s.persistent) :
    let k := saved key lo d
    0 < visits k s.persistent ∧
      ∀ x, k <+: x → visits x (s.park e.low e.high).active = 0 := by
  obtain ⟨len,pre,held⟩ := intersection size bottom live
  intro k
  have fit : digits e ≤ k.length := Nat.le_trans size (Nat.le_of_eq len.symm)
  constructor
  · apply Nat.lt_of_lt_of_le _ (sub k)
    exact List.countP_pos_iff.mpr ⟨_,active,List.isPrefixOf_iff_prefix.mpr pre⟩
  intro x extension
  obtain ⟨l,r⟩ := Nat.max_le.mp (Nat.le_trans fit extension.length_le)
  exact (removed l r s.active).trans (if_pos (includes fit held extension))

variable {D : Nat} {s : Watch Leaves}

-- Keep the whole saved cylinder live at a common precision. Later
-- cuts may subdivide its owning leaf, so the owner itself can change.
structure Protected (key : Key) (e : Observation α) (D : Nat) (s : Watch Leaves) : Prop where
  precision : digits e ≤ D
  length : key.length ≤ D
  within : ∀ i < 2^D, key <+: encode D i → owns i (aligned D e)
  hidden : ∀ i, owns i (aligned D e) → visits (encode D i) s.active = 0
  kept : ∀ i < 2^D, key <+: encode D i → 0 < visits (encode D i) s.persistent

theorem protected_park (size : digits e ≤ d) (bottom : e.low = some lo)
    (live : Retry.live d [key] (aligned d e)) (enough : d ≤ D)
    (active : key ∈ s.active) (sub : ∀ x, visits x s.active ≤ visits x s.persistent) :
    Protected (saved key lo d) e D (s.park e.low e.high) := by
  obtain ⟨len,_,held⟩ := intersection size bottom live
  have fit := Nat.le_trans size enough
  refine ⟨fit,by omega,?_,?_,?_⟩
  · intro i lt pre
    have point := includes (Nat.le_trans size (Nat.le_of_eq len.symm)) held pre
    rw [owned (by simpa [encode_length] using fit),encode_length,decode lt] at point
    exact point
  · intro i cell
    have lt := Nat.lt_of_lt_of_le (of_decide_eq_true cell).2 (upper fit)
    have wide : digits e ≤ (encode D i).length := by rwa [encode_length]
    obtain ⟨l,r⟩ := Nat.max_le.mp wide
    rw [Watch.park,removed l r,owned wide,encode_length,decode lt,if_pos cell]
  exact fun i _ pre => inherited (protected_key size bottom live active sub).1 pre


theorem Protected.pause (guarded : Protected key e D s) (l r) :
    Protected key e D (s.park l r) :=
  ⟨guarded.precision,guarded.length,guarded.within,fun i hit => Nat.eq_zero_of_le_zero
    (Nat.le_trans (removed_le ..) (Nat.le_of_eq (guarded.hidden i hit))),guarded.kept⟩

-- An active terminal, including a failed verdict, cannot consume
-- a saved cell. Derive this from a common deterministic client,
-- without assuming a partition of all terminal outcomes.
theorem Protected.finish (guarded : Protected key e D s) {next : Observation α}
    {σ : Type} {drive : σ → Receipts.Action σ α} {start pause last : σ}
    {past path : List Request}
    (parked : Receipts.Trace drive start past pause e)
    (complete : Receipts.Trace drive start path last next)
    (done : drive last = .stop next.answer)
    (size : digits next ≤ D) (active : Retry.live D s.active (aligned D next)) :
    Protected key e D (s.finish next) := by
  refine ⟨guarded.precision,guarded.length,guarded.within,
    (guarded.pause next.low next.high).hidden,?_⟩
  intro i lt pre
  have no : ¬owns i (aligned D next) := by
    intro h
    obtain ⟨j,cell,pos⟩ := List.any_eq_true.mp active
    have nested := parked.nested complete done guarded.precision size (guarded.within i lt pre) h
    have absent := guarded.hidden j (nested.2 j (mem_cells.mp cell))
    rw [absent] at pos
    contradiction
  have fit : digits next ≤ (encode D i).length := by rwa [encode_length]
  obtain ⟨l,r⟩ := Nat.max_le.mp fit
  rw [Watch.finish,debit,removed l r,owned fit,encode_length,decode lt,if_neg no]
  exact guarded.kept i lt pre

-- A yielding bonus leaves the active frontier unchanged.
-- Keep the original hidden interval even if this bonus stopped sooner
-- and its own receipt covers more than the original park.
theorem Protected.resave (guarded : Protected key e D s) {next : Observation α}
    (size : digits next ≤ d) (bottom : next.low = some lo)
    (live : Retry.live d [key] (aligned d next)) (enough : d ≤ D) :
    Protected (saved key lo d) e D s := by
  obtain ⟨len,pre,_⟩ := intersection size bottom live
  exact ⟨guarded.precision,by omega,
    fun i lt sub => guarded.within i lt (pre.trans sub),guarded.hidden,
    fun i lt sub => guarded.kept i lt (pre.trans sub)⟩

-- Apply this to the live singleton-key receipt supplied by
-- Traversal.replay_live or Traversal.preferred_live.
theorem Protected.bonus_live (guarded : Protected key e D s) {next : Observation α}
    (size : digits next ≤ D) (hit : Retry.live D [key] (aligned D next)) :
    Retry.live D s.persistent (aligned D next) ∧
      ∃ i, owns i (aligned D next) ∧ owns i (aligned D e) := by
  obtain ⟨i,cell,pos⟩ := List.any_eq_true.mp hit
  obtain ⟨a,mem,h⟩ := List.countP_pos_iff.mp (of_decide_eq_true pos)
  cases List.mem_singleton.mp mem
  have path := List.isPrefixOf_iff_prefix.mp h
  have loc := mem_cells.mp cell
  have lt := Nat.lt_of_lt_of_le (of_decide_eq_true loc).2 (upper size)
  exact ⟨List.any_eq_true.mpr ⟨_,cell,decide_eq_true (guarded.kept i lt path)⟩,
    i,loc,guarded.within i lt path⟩

#guard saved [true] [true,false,true] 5 == [true,false,true,false,false]
#guard saved [true,true] [true] 4 == [true,true,false,false]

#print axioms intersection
#print axioms protected_key
#print axioms protected_park
#print axioms Protected.pause
#print axioms Protected.resave
#print axioms Protected.finish
#print axioms Protected.bonus_live
end No.RangeBound.Parked

import NativeExposure
import NativeCharge

/- Charge the actual cache entry at a fixed prefix, including the
   possibility of no entry. Earlier semantic inputs stay fixed. -/
namespace No.NativeEntryCharge
open NativeAddress NativeExposure NativeProjection NativeRetry NativeFri
open FreshDraw PrimeField Encoding
open ResidualSweep (Mode)
variable {Ω : Type} {tapes : List Ω} {hash : Ω → Suite} {fuel : Nat}
  {p : Record.Plan} {m : Mode} {r : WireOpening.Bounded p} {sel : Selection}
  {sc : Scope} {tree : MerklePrefix.History} {b : SingleRun.Prices}

def Exceptional (o : Option (NativeExposure.Entry m p)) :=
  ∃ e, o = some e ∧ e.exceptional

private theorem dominates {ok bad : Ω → Prop} {N cost : Nat}
    (h : Charge N tapes bad cost) (cover : ∀ ω ∈ tapes, ok ω → bad ω) :
    Charge N tapes ok cost := by
  obtain ⟨num,den,pos,scale,rate⟩ := h
  exact ⟨num,den,pos,scale,Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono cover)) rate⟩

theorem outside (z : Residue sel.field) (t : Oracle m r sel)
    (width : sc.size = 4*rows m p)
    (raw : NativeRefusal.Counters hash fuel sel.field
      (NativeRefusal.pointMessage sel.field sc.pin ⟨none,sc.size,sc.table,[]⟩ z)
      (rows m p) z (List.range' 0 128) tapes)
    (prime : b.N * SingleRun.divisorCap (plan m p) ≤ b.prime * 2^124)
    (valid : b.valid (rows m p) Retry.L) :
    Charge b.N tapes (fun ω => Exceptional (outsideEntry (hash ω) fuel sc z t))
      (Retry.price b (rows m p) .outside) := by
  apply dominates (NativeCharge.outside (passed:=sel.passed) t sc.pin
    ⟨none,sc.size,sc.table,[]⟩ z width raw prime valid)
  rintro ω _ ⟨e,eq,bad⟩
  unfold outsideEntry outsideReply at eq
  cases hit : outsidePoint (hash ω) fuel sel.field sc.pin ⟨none,sc.size,sc.table,[]⟩ z with
  | error err => rw [hit] at eq; contradiction
  | ok u => rw [hit] at eq; cases eq; exact ⟨u,rfl,bad⟩

private theorem cell_bytes {bs tail : Bytes} {x : Residue sel.field}
    (read : BatchBytes.readCell sel.field.q (encoding sel.field).cast bs = some (x,tail)) :
    bs = cell x ++ tail := by
  have fit : sel.field.q ≤ 256^32 := Nat.le_of_lt (Nat.lt_trans
    (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1 (by decide))
  obtain ⟨v,lt,rfl,eq⟩ := (BatchBytes.cell_iff fit).mp read
  rwa [cell,val_cast,Nat.mod_eq_of_lt lt]

theorem canonical {c : Bytes} {claim : Air.Row (Residue sel.field)}
    (ok : unrow sel.field c = some claim) : row claim = c := by
  have read := BatchBytes.exact_iff.mp ok
  obtain ⟨⟨_,_⟩,x,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨_,_⟩,y,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨_,_⟩,z,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨_,_⟩,a,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨_,_⟩,m,read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  rw [cell_bytes x,cell_bytes y,cell_bytes z,cell_bytes a,cell_bytes m]
  rfl

private theorem never {bad : Ω → Prop} {N price : Nat} (no : ∀ ω ∈ tapes, ¬bad ω) :
    Charge N tapes bad price :=
  ⟨0,1,by decide,by simp,by rw [Distance.count_zero no]; simp⟩

theorem weights (z : Residue sel.field) (t : Oracle m r sel)
    (c : Bytes) (u : Option (Residue sel.field))
    (scopeOk : scope sc.pin ⟨none,sc.size,sc.table,[]⟩ z = sc)
    (fixed : ∀ ω ∈ tapes, outsideReply (hash ω) fuel sc z = u)
    (raw : NativeCharge.VectorWords hash sel.field fuel sc c (List.range 15) tapes)
    (valid : b.valid (rows m p) Retry.L) :
    Charge b.N tapes (fun ω => Exceptional (weightEntry (hash ω) fuel sc z t c))
      (Retry.price b (rows m p) .weights) := by
  cases u with
  | none =>
    apply never
    rintro ω mem ⟨e,eq,_⟩
    rw [weightEntry,fixed ω mem] at eq
    contradiction
  | some u =>
    cases parsed : unrow sel.field c with
    | none =>
      apply never
      rintro ω mem ⟨e,eq,_⟩
      simp [weightEntry,blend,fixed ω mem,parsed] at eq
    | some claim =>
      have wordLaw : NativeCharge.VectorWords hash sel.field fuel
          (scope sc.pin ⟨none,sc.size,sc.table,[]⟩ z) (row claim) (List.range 15) tapes := by
        rwa [scopeOk,canonical parsed]
      apply dominates (NativeCharge.mix_charge (passed:=sel.passed) t u sc.pin
        ⟨none,sc.size,sc.table,[]⟩ z claim wordLaw valid)
      rintro ω mem ⟨e,eq,bad⟩
      cases ok : mix (hash ω) fuel sel.field sc.pin ⟨none,sc.size,sc.table,[]⟩ z claim with
      | error _ => simp [weightEntry,blend,fixed ω mem,parsed,ok,Except.toOption] at eq
      | ok ws =>
        simp [weightEntry,blend,fixed ω mem,parsed,ok,Except.toOption] at eq
        subst e
        exact ⟨ws,rfl,bad⟩

private theorem squared_power {F : Type} [Lean.Grind.Field F] (g : F) (i : Nat) :
    squared g i = g^(2^i) := by
  induction i with
  | zero => rw [squared,Nat.pow_zero,Lean.Grind.Semiring.pow_one]
  | succ i ih =>
    rw [squared,ih,← Lean.Grind.Semiring.pow_add,Nat.pow_succ,Nat.mul_two]

theorem fold (z : Residue sel.field) (t : Oracle m r sel)
    (tree : MerklePrefix.History) (c : Bytes) (prior : Pairs) (d : Bytes)
    (key : (Address.fri sc c prior (.root d)).Valid)
    (width : 2*rows m p = 2^sc.depth)
    (dom : Extraction.Domain (rows m p)
      (Combined.domain (Coset.points (2*rows m p) (gen sel sc) z)))
    (raw : NativeRefusal.Words hash sel.field (Address.fri sc c prior (.root d)).bytes 0 fuel tapes)
    (prime : b.N * SingleRun.divisorCap (plan m p) ≤ b.prime * 2^124)
    (valid : b.valid (rows m p) Retry.L) :
    Charge b.N tapes
      (fun ω => Exceptional (foldEntry (hash ω) fuel sc tree (gen sel sc) z t c prior d))
      (Retry.price b (rows m p) .fold) := by
  let k := sc.depth-prior.length-1
  let g := squared (gen sel sc) prior.length
  let shift := squared z prior.length
  let pairs := Coset.points (2*2^k) g shift
  have lt : prior.length < sc.depth := key.2.2.2.2
  have big := dom.size
  have small : sc.depth ≤ 127 := by
    have bound := key.1.2.2.2.1
    unfold Scope.depth
    by_cases empty : sc.size = 0
    · simp [empty]
    have max : sc.size.log2 < 64 := Nat.lt_of_not_ge (fun h =>
      Nat.not_le_of_gt bound ((Nat.le_log2 empty).mp h))
    omega
  have cert : g^(2*2^k) = -1 := by
    unfold g gen
    rw [squared_power,Coset.power_power, Nat.mul_comm 2 (2^k), ← Nat.pow_succ, ← Nat.pow_add,
      show prior.length+(k+1) = sc.depth by unfold k; omega]
    exact checked_radix sel.passed small
  have nz : shift ≠ 0 := by
    have : z ≠ 0 := by
      apply dom.nonzero
      apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨0,List.mem_range.mpr (by omega),by grind⟩
    unfold shift
    induction prior.length with
    | zero => exact this
    | succ i ih => rw [squared]; grind
  have size : pairs.length = 2*2^k := Coset.length ..
  have geometry : pairs.length ≤ 2*rows m p ∧ (∀ x ∈ pairs, x ≠ 0) ∧
      (Sampling.square pairs).Nodup ∧ 2^k-1+3*(pairs.length/6) < pairs.length := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [size,width,Nat.mul_comm,← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
    · intro x hx
      apply Coset.nonzero cert t.odd nz
      rw [Coset.opposite _ cert]
      exact List.mem_append_left _ hx
    · unfold pairs
      rw [Coset.square_half]
      exact Coset.distinct (Coset.squared_certificate cert) t.odd (by grind)
    · have := Nat.two_pow_pos k
      omega
  let v := NativeMerkle.points tree (NativeMerkle.scalar sel.passed (k+2)).schema .raw d g shift
  apply dominates (NativeCharge.fold (passed:=sel.passed) t pairs v (2^k-1) geometry raw prime valid)
  rintro ω _ ⟨e,eq,bad⟩
  cases hit : challenge (hash ω) fuel sel.field (Address.fri sc c prior (.root d)).bytes with
  | error _ => simp [foldEntry,hit] at eq
  | ok beta =>
    simp [foldEntry,hit] at eq
    subst e
    exact ⟨beta,rfl,bad⟩

#print axioms canonical
#print axioms outside
#print axioms weights
#print axioms fold
end No.NativeEntryCharge

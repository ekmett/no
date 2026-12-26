import GoldPaddedStable
import GoldAvailable
import GoldFirst

/- The padded writer tests the rotated coset once, after a successful
   native outside draw. Count that extra refusal separately from both
   kinds of counter exhaustion on the original population. -/
namespace No.GoldPaddedOutside
open Encoding (Bytes little)
open SingleRelease (Source)
open NativeWorld (Tape hashes pool)
open NativeRaw (Agree Blind Support)
open NativeProjection (Selection)
open GoldPaddedTape (Prior)
open GoldPaddedScope (ctx key first late selected table Outside)
open ProtectedPrefix (rows layout)
open ProtectedSetup (shift)
open LinkedComplete (Field)
open Distance (count)
open Classical
noncomputable section

variable {P : Record.Plan} {support : Support} {horizon : Nat}

private theorem nz_pow {F : Type} [Lean.Grind.Field F] {x : F} (nz : x ≠ 0)
    (n : Nat) : x^n ≠ 0 := by
  induction n with
  | zero => grind
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ]; grind

private theorem size (src : Source P) : NativeOwnership.Size (4*rows P) := by
  have lo : 2 ≤ rows P := Nat.le_max_left ..
  have hi := src.limits.native
  have shape : rows P = 2*2^(NativeProjection.depth (GoldRequest.active P + 2049)) :=
    (LinkedComplete.dimensions _ hi).1
  refine ⟨by omega,by omega,?_⟩
  rw [shape,show ∀ n : Nat, 4*(2*2^n) = 2^(n+3) by
    intro n; rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ];omega,Nat.log2_two_pow]

def scale (P : Record.Plan) (a : Selection) :=
  GoldRotatedLate.rotation a (4*rows P) (shift P a)

private theorem geometry (src : Source P) (a : Selection) :
    let z := shift P a
    let rot := scale P a
    NativeFri.cosetShift a.field (4*rows P) = some z ∧ z ≠ 0 ∧
    rot ≠ 0 ∧ (rot*z)^(4*rows P) ≠ 1 ∧ (rot*z)^(4*rows P) ≠ z^(4*rows P) := by
  intro z rot
  obtain ⟨x,hx⟩ := NativeHeader.shift_exists a (Nat.lt_of_lt_of_le (by decide) (size src).1)
    (size src).2.1
  have eq : z = x := by simp [z,shift,layout,hx]
  rw [← eq] at hx
  have nz := (LinkedComplete.shifted src.limits.native hx).1
  have valid := TwoCoset.scale_ok a (rows P) z (by rw [ProtectedSetup.padded]; exact src.limits.native)
  rw [ProtectedSetup.padded] at valid
  have same : rot = TwoCoset.scale a (rows P) z := by
    rw [show rot = _ from ProtectedSetup.rotation P a z,(ProtectedDraws.Profile.sizes P a).1]
  rw [same,Coset.product_power]
  obtain ⟨nonzero,other,apart⟩ := valid
  refine ⟨hx,nz,nonzero,apart,?_⟩
  have power := nz_pow nz (4*rows P)
  grind

private def result (P : Record.Plan) (a : Selection) (p t : Bytes) (x : Tape) :=
  NativeFri.outsidePoint (hashes x) 256 a.field p ⟨none,4*rows P,t,[]⟩ (shift P a)

private def rotated (P : Record.Plan) (a : Selection) (p t : Bytes) (x : Tape) :=
  ∃ u, result P a p t x = .ok u ∧
    (u / scale P a) ^ (4*rows P) = shift P a ^ (4*rows P)

-- At most 4n points lie on the extra coset, out of at least q−1−5n
-- possible points after the ordinary exclusion tests.
private theorem scaled {q n x y : Nat} (min : 2^253 < q) (max : n ≤ 2^15)
    (mass : (q-1-5*n)*x ≤ 4*n*y) : 2^256*x ≤ (2^20+1)*y := by
  have compare : 2^256*(4*n) ≤ (2^20+1)*(q-1-5*n) := by omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < q-1-5*n)
  rw [Nat.mul_left_comm,Nat.mul_left_comm _ (2^20+1)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ mass)
  rw [← Nat.mul_assoc,← Nat.mul_assoc (2^20+1)]
  exact Nat.mul_le_mul_right _ compare

private def msg (P : Record.Plan) (a : Selection) (p t : Bytes) :=
  NativeRefusal.pointMessage a.field p ⟨none,4*rows P,t,[]⟩ (shift P a)

private def failure (P : Record.Plan) (a : Selection) (p t : Bytes) (x : Tape) :=
  (∃ e, result P a p t x = .error e) ∨ rotated P a p t x

private theorem price (space : GoldLocal.Space support horizon) (src : Source P)
    (a : Selection) (p t : Bytes) (s : List Tape) (hp : p.length = 32) (ht : t.length = 32)
    (blind : ∀ i < 128, Blind hashes (pool support horizon) s .blake (msg P a p t ++ little 4 i) 0) :
    2^256 * count s (failure P a p t) ≤ (2^20+4) * s.length := by
  obtain ⟨errors,counters⟩ :=
    GoldLocal.pointLaw space a p t (4*rows P) (shift P a) s hp ht (size src) blind
  rw [Nat.mul_div_cancel_left _ (by decide)] at counters
  have pos : 0 < rows P := Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 2 _)
  obtain ⟨yes,no,perm,fresh,ok,err⟩ := NativeRefusal.outside_law
    (integer:=p) (head:=⟨none,4*rows P,t,[]⟩) a.passed rfl pos (shift P a) counters
  have mass := FieldDraw.powers (GoldFirst.divided fresh (geometry src a).2.2.1)
    (shift P a ^ (4*rows P)) (by omega : 0 < 4*rows P)
  have extra : 2^256 * count s (rotated P a p t) ≤ (2^20+1)*s.length := by
    rw [← Distance.filter_count,(perm.filter _).length_eq,Distance.filter_count,
      Proximity.count_append,Distance.count_zero (xs:=no) (by
        rintro x mem ⟨u,hit,_⟩
        exact err x mem u hit),Nat.add_zero]
    apply scaled (PrimeCheck.range (PrimeCheck.test_iff.mp a.passed).1).1 src.limits.native
    apply Nat.le_trans _ (Nat.le_trans mass (Nat.mul_le_mul_left _ (by
      rw [perm.length_eq,List.length_append]; omega)))
    apply Nat.mul_le_mul_left
    apply Distance.mono
    rintro x mem ⟨u,hit,same⟩
    rw [Except.ok.inj (hit.symm.trans (ok x mem))] at same
    exact same
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Distance.union _))
  rw [Nat.mul_add,show 2^20+4=3+(2^20+1) by decide,Nat.add_mul]
  exact Nat.add_le_add errors extra

variable (src : Source P) (words : List Nat) (prior : Prior)
    (f : (s : Selection) → List (Field s))

private def ready (x : Tape) (k : Selection × Bytes × Bytes) :=
  selected src words prior k.1 x ∧ key src words prior x = k.2.1 ∧
    table src words prior f k.1 x = some k.2.2

private theorem unique {x : Tape} {a b : Selection × Bytes × Bytes}
    (ha : ready src words prior f x a) (hb : ready src words prior f x b) : a = b := by
  have ss := Option.some.inj (ha.1.symm.trans hb.1)
  have eq := ha.2.2
  rw [ss] at eq
  exact Prod.ext ss (Prod.ext (ha.2.1.symm.trans hb.2.1) (Option.some.inj (eq.symm.trans hb.2.2)))

private theorem stable {x y : Tape} {k : Selection × Bytes × Bytes} {m : Bytes}
    (hit : ready src words prior f x k)
    (addr : ∃ i < 128, m = msg P k.1 k.2.1 k.2.2 ++ little 4 i)
    (same : Agree (hashes x) (hashes y) .blake m 0) :
    ready src words prior f y k := by
  have role : GoldPlainStable.Sampler m := by
    obtain ⟨_,_,rfl⟩ := addr
    refine .inl ⟨GoldRoleSeparation.tag "No/trace/open/v1",by decide,?_,trivial⟩
    simp only [msg,NativeRefusal.pointMessage,List.append_assoc]
    exact List.prefix_append ..
  refine ⟨(GoldPaddedStable.selected src words prior _ role same).mp hit.1,
    (GoldPaddedStable.key_eq src words prior role same).symm.trans hit.2.1,
    (GoldPaddedStable.table_eq src words prior f _ role same).symm.trans hit.2.2⟩

private theorem cover (fuel : src.fuel = 256) (x : Tape) (stop : Outside src words prior f x) :
    ∃ k, ready src words prior f x k ∧ failure P k.1 k.2.1 k.2.2 x := by
  obtain ⟨a,pick,no⟩ := stop
  let p := ctx src prior x
  let b := key src words prior x
  let n := late src words prior f a x
  have size : NativeMerkle.Proper p.hash := fun _ => (NativeWorld.xof x).size .blake _ _
  obtain ⟨t,bound⟩ := GoldEnvelope.bound_live size P b
    (ProtectedPrefix.word n.trace) (ProtectedPrefix.word n.aux)
  refine ⟨(a,b,t),⟨pick,rfl,bound⟩,?_⟩
  cases eq : result P a b t x with
  | error e => exact .inl ⟨e,eq⟩
  | ok u =>
    refine .inr ⟨u,eq,?_⟩
    apply Classical.byContradiction
    intro miss
    obtain ⟨z,nz,rot,apart,other⟩ := geometry src a
    have draw : ProtectedPrefix.draw p P a b t = some u := by
      have done : NativeFri.outsidePoint p.hash p.fuel a.field b
          ⟨none,4*rows P,t,[]⟩ (shift P a) = .ok u := by
        rw [show p.fuel = 256 from fuel]
        exact eq
      unfold scale at rot apart other miss
      simp only [ProtectedPrefix.draw,z,guard,if_pos nz,Option.bind_eq_bind,Option.bind_some,
        done,Except.toOption,rot,apart,other,miss,ne_eq,not_false_eq_true,and_self,ite_true]
      rfl
    have actual : GoldPaddedScope.point src words prior f a x = some u := by
      change (table src words prior f a x >>= fun t => ProtectedPrefix.draw p P a b t) = _
      exact Option.bind_eq_some_iff.mpr ⟨t,bound,draw⟩
    rw [no] at actual
    contradiction

theorem bound (space : GoldLocal.Space support horizon)
    (fuel : src.fuel = 256) :
    2^256 * count (pool support horizon) (Outside src words prior f) ≤
      (2^20+4)*(pool support horizon).length := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono (fun x _ => cover src words prior f fuel x))) ?_
  refine GoldLocal.charge (support:=support) (horizon:=horizon) (K:=2^20+4)
    (ready src words prior f) (fun x k => failure P k.1 k.2.1 k.2.2 x)
    (fun k m => ∃ i < 128, m = msg P k.1 k.2.1 k.2.2 ++ little 4 i)
    (unique src words prior f) (stable src words prior f) ?_
  rintro ⟨a,p,t⟩ s ⟨x,hit⟩ blind
  have hp : p.length = 32 := (congrArg List.length hit.2.1.symm).trans
    (GoldPaddedStable.key_length src words prior x)
  have ht := GoldPaddedStable.table_length src words prior f a x hit.2.2
  exact price space src a p t s hp ht (fun i hi => blind _ ⟨i,hi,rfl⟩)

#print axioms geometry
#print axioms price
#print axioms bound
end
end No.GoldPaddedOutside

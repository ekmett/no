import GoldFirstDecode
import GoldLateDecode
import GoldPlainPins
import GoldPlainStop
import GoldRefusal
import NativeWorld

/- Local sampler exhaustion on arbitrary reached branches. The branch
   names the next stream without consulting any bytes from that stream.
   Earlier successful calls are allowed to determine the request. -/
namespace No.GoldLocal
open Encoding NativeWorld
open NativeRaw (Agree Blind Support)
open NativeProjection (Selection)
open GoldPlain (Source Data height shift)
open MerklePrefix (Pin)
open Distance (count)
open Classical
noncomputable section

structure Space (support : Support) (horizon : Nat) : Prop where
  blocks : 256 ≤ horizon
  messages : ∀ m : Bytes, m.length ≤ 8192 → (.blake,m) ∈ support

variable {P : Record.Plan} {support : Support} {horizon : Nat}

def Native (src : Source P) (d : Data P) (b : Pin) (x : Tape) :=
  let h := hashes x
  let key := GoldPlainPins.value src d b x
  ∃ sel, NativeProjection.select h key = some sel ∧
    GoldPlain.NativeStop h 256 key (GoldPlain.raw h src) (GoldPlain.compiled h P) d sel

def Cubic (src : Source P) (d : Data P) (b : Pin) (x : Tape) :=
  let h := hashes x
  let key := GoldPlainPins.value src d b x
  ∃ sel, NativeProjection.select h key = some sel ∧
    ∃ u ctx, GoldPlainLate.Reached h 256 key (GoldPlain.raw h src) (GoldPlain.compiled h P) d sel u ctx ∧
      GoldPlain.CubicStop h d sel u ctx

theorem charge {A : Type} {K : Nat}
    (reach : Tape → A → Prop) (stop : Tape → A → Prop) (reads : A → Bytes → Prop)
    (unique : ∀ {x a b}, reach x a → reach x b → a = b)
    (stable : ∀ {x y a m}, reach x a → reads a m →
      Agree (hashes x) (hashes y) .blake m 0 → reach y a)
    (price : ∀ a s, (∃ x, reach x a) →
      (∀ m, reads a m → Blind hashes (pool support horizon) s .blake m 0) →
      2^256 * count s (fun y => stop y a) ≤ K * s.length) :
    2^256 * count (pool support horizon) (fun x => ∃ a, reach x a ∧ stop x a) ≤
      K * (pool support horizon).length := by
  let key := fun x => if h : ∃ a, reach x a then some h.choose else none
  have iff (x : Tape) (a : A) : key x = some a ↔ reach x a := by
    unfold key
    split
    · rename_i h
      exact ⟨fun e => (Option.some.inj e : h.choose = a) ▸ h.choose_spec,
        fun hit => congrArg some (unique h.choose_spec hit)⟩
    · rename_i h
      exact ⟨fun e => (nomatch e),fun hit => False.elim (h ⟨a,hit⟩)⟩
  apply GoldCell.aggregate key none
  rintro x _ ⟨a,hit,_⟩
  rw [(iff _ _).mpr hit]
  have law := price a (NativeRaw.part (pool support horizon) key (some a)) ⟨x,hit⟩ (by
    intro m seen
    refine (NativeRaw.start ..).filter (Nat.le_refl _) _ ?_
    intro y z eq
    have rev : Agree (hashes z) (hashes y) .blake m 0 :=
      fun g msg n h => (eq g msg n h).symm
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,iff]
    exact ⟨fun h => stable h seen eq,fun h => stable h seen rev⟩)
  apply Nat.le_trans _ law
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro y mem ⟨b,other,bad⟩
  exact unique other ((iff _ _).mp (NativeRaw.member.mp mem).2) ▸ bad

variable (space : Space support horizon)
include space

private theorem uniform {n : Nat} {s : List Tape} {m : Bytes}
    (room : n ≤ 1024) (small : m.length ≤ 8192)
    (blind : Blind hashes (pool support horizon) s .blake m 0) :
    GoldSampler.Uniform s (fun x => (hashes x).b3 m (8*n)) n := by
  refine ⟨fun x _ => (xof x).size .blake _ _,?_⟩
  exact NativeWorld.uniform (space.messages m small) (by have := space.blocks; omega) blind

theorem weight (R : Tape → Bytes → Prop)
    (unique : ∀ {x a b}, R x a → R x b → a = b)
    (stable : ∀ {x y m}, R x m → Agree (hashes x) (hashes y) .blake m 0 → R y m)
    (short : ∀ {x m}, R x m → m.length ≤ 8192) :
    2^256 * count (pool support horizon) (fun x => ∃ m,
      R x m ∧ GoldSampler.challenges 177 ((hashes x).b3 m (8*1024)) = none) ≤
      (pool support horizon).length := by
  have cost := charge (support:=support) (horizon:=horizon) (K:=1) R
    (fun x m => GoldSampler.challenges 177 ((hashes x).b3 m (8*1024)) = none)
    Eq unique (by rintro x y m _ hit rfl; exact stable hit) (by
      rintro m s ⟨x,hit⟩ blind
      rw [Nat.one_mul]
      exact (uniform space (Nat.le_refl _) (short hit) (blind m rfl)).refusal
        (n:=177) (k:=256) (by decide) (by decide))
  rwa [Nat.one_mul] at cost

theorem fold (R : Tape → Bytes → Prop)
    (unique : ∀ {x a b}, R x a → R x b → a = b)
    (stable : ∀ {x y m}, R x m → Agree (hashes x) (hashes y) .blake m 0 → R y m)
    (short : ∀ {x m}, R x m → m.length ≤ 8192) :
    2^256 * count (pool support horizon) (fun x => ∃ m,
      R x m ∧ GoldSampler.challenge ((hashes x).b3 m (8*256)) = none) ≤
      (pool support horizon).length := by
  have cost := charge (support:=support) (horizon:=horizon) (K:=1) R
    (fun x m => GoldSampler.challenge ((hashes x).b3 m (8*256)) = none)
    Eq unique (by rintro x y m _ hit rfl; exact stable hit) (by
      rintro m s ⟨x,hit⟩ blind
      rw [Nat.one_mul]
      simpa only [GoldSampler.one,Option.map_eq_none_iff] using
        (uniform space (by decide : 256 ≤ 1024) (short hit) (blind m rfl)).refusal
          (n:=1) (k:=256) (by decide) (by decide))
  rwa [Nat.one_mul] at cost

theorem field (R : Tape → Selection → Bytes → Prop)
    (unique : ∀ {x a b m n}, R x a m → R x b n → a = b ∧ m = n)
    (stable : ∀ {x y a m}, R x a m → Agree (hashes x) (hashes y) .blake m 0 → R y a m)
    (short : ∀ {x a m}, R x a m → m.length ≤ 8192) :
    2^256 * count (pool support horizon) (fun x => ∃ a m,
      R x a m ∧ ∃ e, NativeFri.challenge (hashes x) 256 a.field m = .error e) ≤
      (pool support horizon).length := by
  have cost := charge (support:=support) (horizon:=horizon) (K:=1)
    (fun x a => R x a.1 a.2)
    (fun x a => ∃ e, NativeFri.challenge (hashes x) 256 a.1.field a.2 = .error e)
    (fun a m => a.2 = m) (fun h₁ h₂ => Prod.ext (unique h₁ h₂).1 (unique h₁ h₂).2)
    (by rintro x y a _ hit rfl; exact stable hit) (by
      rintro ⟨a,m⟩ s ⟨x,hit⟩ blind
      rw [Nat.one_mul]
      apply NativeRefusal.any_error a.passed
      exact GoldLateDecode.blocks (sel:=a) (space.messages m (short hit))
        (by have := space.blocks; omega) (blind m rfl))
  rw [Nat.one_mul] at cost
  apply Nat.le_trans _ cost
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro x _ ⟨a,m,hit,err⟩
  exact ⟨(a,m),hit,err⟩

open NativeRefusal (pointMessage)
open GoldLateHonest (header)

theorem pointLaw (a : Selection) (p t : Bytes) (N : Nat) (z : LinkedComplete.Field a)
    (s : List Tape) (hp : p.length = 32) (ht : t.length = 32)
    (sized : NativeOwnership.Size N)
    (blind : ∀ i < 128, Blind hashes (pool support horizon) s .blake
      (pointMessage a.field p ⟨none,N,t,[]⟩ z ++ little 4 i) 0) :
    let head : NativeFri.Public := ⟨none,N,t,[]⟩
    (2^256 * count s (fun x => ∃ e,
      NativeFri.outsidePoint (hashes x) 256 a.field p head z = .error e) ≤ 3*s.length) ∧
    NativeRefusal.Counters hashes 256 a.field
      (pointMessage a.field p head z) (N/4) z (List.range' 0 128) s := by
  -- The outside address reads only size and table, so every completion
  -- of the still absent initial root gives the same counter loop.
  let head : NativeFri.Public := ⟨none,N,t,t⟩
  let msg := pointMessage a.field p head z
  have parsed := NativeHeader.parse_render (h:=head) sized (fun _ h => nomatch h) ht ht
  have ok : NativeOwnership.Admitted (.outside (NativeAddress.scope p head z) 0) :=
    ⟨⟨⟨hp,little_length ..,little_length ..,Nat.lt_of_le_of_lt sized.2.1 (by decide),ht⟩,by decide⟩,sized⟩
  have eq : (List.range' 0 128).map (fun i => msg ++ little 4 i) =
      NativeJoint.blocks (.outside (NativeAddress.scope p head z) 0) := by
    rw [← List.range_eq_range']
    rfl
  suffices law : NativeRefusal.Counters hashes 256 a.field msg (N/4) z (List.range' 0 128) s from
    ⟨NativeRefusal.runtime a.passed parsed z law,law⟩
  apply GoldFirstDecode.counters (NativeWorld.laws_of_le support space.blocks)
  · rw [eq]
    exact NativeOwnership.nodup ok.1
  · intro m mem
    have seen := eq ▸ mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact ⟨space.messages _ (Nat.le_trans (Nat.le_of_eq
      (NativeRefusal.request_length parsed hp z i)) (by decide)),
      by rw [(NativeOwnership.blake_iff ok).mpr seen]; rfl,
      blind i (by simpa using List.mem_range'.mp hi)⟩

private theorem point (d : Data P) (a : Selection) (p t : Bytes) (s : List Tape)
    (hp : p.length = 32) (ht : t.length = 32)
    (blind : ∀ i < 128, Blind hashes (pool support horizon) s .blake
      (pointMessage a.field p (header t (height P)) (shift P a) ++ little 4 i) 0) :
    2^256 * count s (fun x => ∃ e, NativeFri.outsidePoint (hashes x) 256 a.field p
      (header t (height P)) (shift P a) = .error e) ≤ 3*s.length := by
  let head := header t (height P)
  have sized : NativeOwnership.Size head.size := by
    obtain ⟨lo,hi,_⟩ := GoldPlainLate.shape d a
    have low := Nat.pow_le_pow_right (by decide : 0 < 2) lo
    have high := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    unfold NativeOwnership.Size
    change 8 ≤ 4*2^height P ∧ 4*2^height P ≤ 2^17 ∧ 2^(4*2^height P).log2 = 4*2^height P
    rw [show 4*2^height P = 2^(height P+2) by rw [Nat.pow_succ,Nat.pow_succ]; omega,
      Nat.log2_two_pow,Nat.pow_succ,Nat.pow_succ]
    omega
  exact (pointLaw space a p t _ _ s hp ht sized blind).1

theorem outside (d : Data P) (R : Tape → Selection → Bytes → Bytes → Prop)
    (unique : ∀ {x a b p q t v}, R x a p t → R x b q v → a = b ∧ p = q ∧ t = v)
    (stable : ∀ {x y a p t i}, R x a p t → i < 128 →
      Agree (hashes x) (hashes y) .blake
        (pointMessage a.field p (header t (height P)) (shift P a) ++ little 4 i) 0 → R y a p t)
    (short : ∀ {x a p t}, R x a p t → p.length = 32 ∧ t.length = 32) :
    2^256 * count (pool support horizon) (fun x => ∃ a p t, R x a p t ∧
      ∃ e, NativeFri.outsidePoint (hashes x) 256 a.field p
        (header t (height P)) (shift P a) = .error e) ≤ 3*(pool support horizon).length := by
  have cost := charge (A:=Selection × Bytes × Bytes) (support:=support) (horizon:=horizon) (K:=3)
    (fun x a => R x a.1 a.2.1 a.2.2)
    (fun x a => ∃ e, NativeFri.outsidePoint (hashes x) 256 a.1.field a.2.1
      (header a.2.2 (height P)) (shift P a.1) = .error e)
    (fun a m => ∃ i < 128, m = pointMessage a.1.field a.2.1
      (header a.2.2 (height P)) (shift P a.1) ++ little 4 i)
    (by
      intro x a b ha hb
      obtain ⟨one,two,three⟩ := unique ha hb
      exact Prod.ext one (Prod.ext two three))
    (by rintro x y a m hit ⟨i,hi,rfl⟩ same; exact stable hit hi same) (by
      rintro ⟨a,p,t⟩ s ⟨x,hit⟩ blind
      exact point space d a p t s (short hit).1 (short hit).2
        (fun i hi => blind _ ⟨i,hi,rfl⟩))
  apply Nat.le_trans _ cost
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro x _ ⟨a,p,t,hit,err⟩
  exact ⟨(a,p,t),hit,err⟩

#print axioms field
#print axioms outside
#print axioms weight
#print axioms fold
end
end No.GoldLocal

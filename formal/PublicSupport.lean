import NativeRaw
import ProtectedSuite

/- A finite envelope of byte inputs, with both stream engines and a
   common bound on prefix lengths. This enumeration is for proofs. -/
namespace No.PublicSupport
open Encoding NativeJoint NativeFri

noncomputable def addresses (L : Nat) : NativeRaw.Support :=
  [Engine.blake,Engine.shake].flatMap fun g =>
    (List.range (L+1)).flatMap fun n =>
      (List.range (256^n)).map fun i => (g,little n i)

variable {L l : Nat} {base full : Suite}

theorem mem (g : Engine) (m : Bytes) (short : m.length ≤ L) :
    (g,m) ∈ addresses L :=
  List.mem_flatMap.mpr ⟨g,by cases g <;> simp,
    List.mem_flatMap.mpr ⟨m.length,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨decode m,List.mem_range.mpr (decode_lt m),by rw [little_decode]⟩⟩⟩

theorem mem_iff {g : Engine} {m : Bytes} : (g,m) ∈ addresses L ↔ m.length ≤ L := by
  refine ⟨fun hit => ?_,mem g m⟩
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨n,lt,hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hit
  cases eq
  rw [little_length]
  exact Nat.le_of_lt_succ (List.mem_range.mp lt)

theorem addresses_mono (le : l ≤ L) : addresses l ⊆ addresses L := by
  rintro ⟨g,m⟩ hit
  exact mem g m (Nat.le_trans (mem_iff.mp hit) le)

structure Agree (L : Nat) (base full : Suite) : Prop where
  left : Xof base
  right : Xof full
  streams : ∀ (g : Engine) (m : Bytes) (n : Nat), m.length ≤ L → n ≤ L →
    stream full g m n = stream base g m n

theorem Agree.mono (eq : Agree L base full) (le : l ≤ L) : Agree l base full :=
  ⟨eq.left,eq.right,fun g m n hm hn => eq.streams g m n (Nat.le_trans hm le) (Nat.le_trans hn le)⟩

theorem Agree.b3 (eq : Agree L base full) (m : Bytes) (n : Nat)
    (hm : m.length ≤ L) (hn : n ≤ L) : full.b3 m n = base.b3 m n :=
  eq.streams .blake m n hm hn

theorem Agree.shake (eq : Agree L base full) (m : Bytes) (n : Nat)
    (hm : m.length ≤ L) (hn : n ≤ L) : full.shake m n = base.shake m n :=
  eq.streams .shake m n hm hn

theorem of_width (a : Xof base) (b : Xof full) (room : L ≤ l)
    (same : ∀ g m, (g,m) ∈ addresses L → stream full g m l = stream base g m l) :
    Agree L base full := by
  refine ⟨a,b,?_⟩
  intro g m n hm hn
  rw [← a.coherent g m n l (Nat.le_trans hn room),← b.coherent g m n l (Nat.le_trans hn room),
    same g m (mem g m hm)]

theorem Agree.challenge (eq : Agree L base full) (fuel : Nat) (q : PrimeField.Modulus)
    (m : Bytes) (hm : m.length ≤ L) (limit : 32*fuel ≤ L) :
    NativeFri.challenge full fuel q m = NativeFri.challenge base fuel q m := by
  let call (h : Suite) (n : Nat) : Except NativeFri.Error Bytes :=
    let out := h.b3 m n
    if out.length = n then .ok out else .error .badLength
  have same (n : Nat) (le : n ≤ L) : call full n = call base n := by
    unfold call
    rw [eq.b3 m n hm le]
  suffices ∀ k off, off + 32*k ≤ L →
      NativeFri.draw full q m off k = NativeFri.draw base q m off k from
    this fuel 0 (by omega)
  intro k
  induction k with
  | zero => intro; intro; rfl
  | succ k ih =>
    intro off size
    rw [NativeFri.draw,NativeFri.draw]
    have one := same (off+32) (by omega)
    have tail := ih (off+32) (by omega)
    congr 1
    simp only [tail]

#print axioms mem_iff
#print axioms Agree.mono
#print axioms of_width
#print axioms Agree.challenge
end No.PublicSupport

import GoldPlainStable
import GoldPlainStop
import GoldPlainPins

/- The plain native draw addresses have different byte lengths.
   Within a FRI transcript each later address is longer by a root
   and one accepted challenge, even when an earlier draw retried. -/
namespace No.GoldNativeInputs
noncomputable section
open Encoding (Bytes little little_length)
open NativeAddress (Address scope row row_length cell)
open NativeWorld (Tape hashes xof)
open NativeRaw (Agree)
open GoldRoleSeparation (Issued tag)
open NativeProjection (Selection)
open GoldPlain (Data height shift gen foldInputs)
open GoldLateHonest (header scheme)
open LinkedComplete (Field)
open PrimeField (Modulus Residue)
variable {P : Record.Plan} {x y : Tape} {p t m : Bytes} {s : Selection}

def point (P : Record.Plan) (s : Selection) (p t : Bytes) (i : Nat) :=
  NativeRefusal.pointMessage s.field p (header t (height P)) (shift P s) ++ little 4 i

def weight (d : Data P) (s : Selection) (p t : Bytes) (u : Field s) (i : Nat) :=
  (Address.weight (scope p (header t (height P)) (shift P s)) (row (d.trace s u)) i).bytes

def quotient (d : Data P) (s : Selection) (t : Bytes) (u : Field s) :=
  tag "No/audit/masked-quotient/v1" ++ t ++ cell u ++ row (d.trace s u)

theorem point_role (P : Record.Plan) (s : Selection) (p t : Bytes) (i : Nat) :
    Issued .late (point P s p t i) := by
  refine ⟨tag "No/trace/open/v1",by decide,?_,trivial⟩
  simp only [point,NativeRefusal.pointMessage,List.append_assoc]
  exact List.prefix_append ..

theorem weight_role (d : Data P) (s : Selection) (p t : Bytes) (u : Field s) (i : Nat) :
    Issued .late (weight d s p t u i) := by
  refine ⟨tag "No/quotient/mix/v2",by decide,?_,trivial⟩
  simp only [weight,Address.bytes,List.append_assoc]
  exact List.prefix_append ..

theorem quotient_role (d : Data P) (s : Selection) (t : Bytes) (u : Field s) :
    Issued .late (quotient d s t u) := by
  refine ⟨tag "No/audit/masked-quotient/v1",by decide,?_,trivial⟩
  simp only [quotient,List.append_assoc]
  exact List.prefix_append ..

variable (hp : p.length = 32) (ht : t.length = 32)

include hp ht in
theorem point_size (P : Record.Plan) (s : Selection) (i : Nat) : (point P s p t i).length = 156 := by
  simp only [point,NativeRefusal.pointMessage,header,List.length_append,little_length,hp,ht]
  rfl

include hp ht in
theorem weight_size (d : Data P) (s : Selection) (u : Field s) (i : Nat) :
    (weight d s p t u i).length = 315 := by
  simp only [weight,Address.bytes,scope,cell,header,List.length_append,little_length,
    row_length,hp,ht,List.length_cons,List.length_nil]
  rfl

include ht in
theorem quotient_size (d : Data P) (s : Selection) (u : Field s) :
    (quotient d s t u).length = 251 := by
  simp only [quotient,cell,List.length_append,little_length,row_length,ht]
  rfl

private theorem challenge (agree : Agree (hashes x) (hashes y) .blake m 0)
    (q : Modulus) {input : Bytes} (ne : input.length ≠ m.length) :
    NativeFri.challenge (hashes x) 256 q input = NativeFri.challenge (hashes y) 256 q input := by
  apply NativeFri.challenge_eq
  intro n
  exact agree .blake _ _ (.inl (fun eq => ne (congrArg List.length (Prod.mk.inj eq).2)))

include hp ht in
theorem outside_eq (P : Record.Plan) (s : Selection)
    (long : 156 < m.length) (agree : Agree (hashes x) (hashes y) .blake m 0) :
    NativeFri.outsidePoint (hashes x) 256 s.field p (header t (height P)) (shift P s) =
      NativeFri.outsidePoint (hashes y) 256 s.field p (header t (height P)) (shift P s) := by
  rw [← NativeCalls.point_eq,← NativeCalls.point_eq]
  generalize List.range' 0 128 = js
  induction js with
  | nil => rfl
  | cons i js ih =>
    have eq := challenge agree s.field (input:=point P s p t i)
      (by rw [point_size hp ht]; omega)
    rw [NativeCalls.point]
    simp
    let message := (Address.outside (scope p (header t (height P)) (shift P s)) i).bytes
    have same : NativeFri.draw (hashes x) s.field message 0 256 =
        NativeFri.draw (hashes y) s.field message 0 256 := eq
    rw [same]
    apply congrArg (Bind.bind _)
    funext a
    split
    · rfl
    · simpa using ih

include hp ht in
theorem mix_eq (d : Data P) (s : Selection) (u : Field s)
    (ne : 315 ≠ m.length) (agree : Agree (hashes x) (hashes y) .blake m 0) :
    NativeFri.mix (hashes x) 256 s.field p (header t (height P)) (shift P s) (d.trace s u) =
      NativeFri.mix (hashes y) 256 s.field p (header t (height P)) (shift P s) (d.trace s u) := by
  exact congrArg (List.mapM · (List.range 15)) (funext (fun i =>
    challenge agree s.field (input:=weight d s p t u i) (by rw [weight_size hp ht]; exact ne)))

include ht in
theorem quotient_eq (d : Data P) (s : Selection) (u : Field s) (ws : List (Field s))
    (ne : 251 ≠ m.length) (agree : Agree (hashes x) (hashes y) .blake m 0) :
    GoldLate.quotientWeight (hashes x) 256 (GoldPlainLate.before P s t (d.trace s u) u ws) =
      GoldLate.quotientWeight (hashes y) 256 (GoldPlainLate.before P s t (d.trace s u) u ws) :=
  congrArg Except.toOption (challenge agree s.field (input:=quotient d s t u)
    (by rw [quotient_size ht]; exact ne))

private theorem folds {q : Modulus} {h : HonestFri.Hashes (Residue q)}
    (sized : ∀ k, HonestFri.Sized (h.scalar k)) {n i : Nat} {g z : Residue q}
    {msg : Bytes} {a : Array (Residue q)}
    (hit : (foldInputs (hashes x) 256 h n g z msg a)[i]? = some m) :
    m.length = msg.length + 64*i + 32 ∧ msg <+: m ∧
      ∀ y, Agree (hashes x) (hashes y) .blake m 0 →
        (foldInputs (hashes y) 256 h n g z msg a)[i]? = some m := by
  induction n generalizing g z msg a i with
  | zero => simp [foldInputs] at hit
  | succ j ih =>
    let input := msg ++ HonestFri.root (h.scalar (j+2)) (FriVector.lookup a) (j+2)
    have width : input.length = msg.length + 32 :=
      List.length_append.trans (congrArg (msg.length + ·) (FriSize.node_width (sized _) _ _ _))
    rw [foldInputs] at hit
    cases i with
    | zero =>
      have eq : input = m := Option.some.inj hit
      subst m
      exact ⟨by simpa using width,List.prefix_append ..,fun _ _ => by rw [foldInputs]; rfl⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at hit
      cases draw : NativeFri.challenge (hashes x) 256 q input with
      | error e =>
        rw [draw] at hit
        simp at hit
      | ok b =>
        rw [draw] at hit
        obtain ⟨size,pre,next⟩ := ih hit
        have total : m.length = msg.length + 64*(i+1) + 32 := by
          rw [List.length_append,CausalFri.emit,little_length] at size
          unfold input at width
          omega
        refine ⟨total,(List.prefix_append ..).trans ((List.prefix_append ..).trans pre),?_⟩
        intro y agree
        have stable := challenge agree q (input:=input) (by omega)
        rw [foldInputs,List.getElem?_cons_succ,← stable,draw]
        exact next y agree

def requests (d : Data P) (x : Tape) (s : Selection) (p t : Bytes)
    (u : Field s) (ws : List (Field s)) (c : Field s) :=
  let k := height P
  let g := gen s P
  let z := shift P s
  let claim := d.trace s u
  foldInputs (hashes x) 256 (scheme (hashes x) s.field p t k) (k+1) g z
    (NativeFri.start s.field p (header t k) z claim)
    (FriVector.tabulate (k+1) g z (GoldPlainLate.mixed d s t u ws c))

theorem requests_length (d : Data P) (x : Tape) (s : Selection) (p t : Bytes)
    (u : Field s) (ws : List (Field s)) (c : Field s) :
    (requests d x s p t u ws c).length ≤ 16 :=
  Nat.le_trans (GoldPlain.foldInputs_length ..) (Nat.succ_le_succ (GoldPlainLate.shape d s).2.1)

include hp ht in
theorem request (d : Data P) {u : Field s} {ws : List (Field s)} {c : Field s} {i : Nat}
    (hit : (requests d x s p t u ws c)[i]? = some m) :
    Issued .late m ∧ 315 < m.length ∧ m.length ≤ 8192 ∧
      ∀ y, Agree (hashes x) (hashes y) .blake m 0 →
        (requests d y s p t u ws c)[i]? = some m := by
  have lim : i < 16 := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hit).choose
    (requests_length ..)
  have proper : NativeMerkle.Proper (hashes x) := fun msg => (xof x).size .blake msg 32
  have sized (k) : HonestFri.Sized ((scheme (hashes x) s.field p t (height P)).scalar k) :=
    NativeHeader.sized proper s.field _ _ _
  obtain ⟨len,pre,stable⟩ := folds sized hit
  rw [← NativeAddress.base] at len pre
  have n : m.length = 357 + 64*i := by
    simp only [NativeAddress.Scope.base,scope,cell,header,List.length_append,little_length,
      hp,ht,row_length] at len
    rw [len,Nat.add_right_comm]
    rfl
  have role : Issued .late m := by
    refine ⟨tag "No/fri/radix2/half/v4",by decide,List.IsPrefix.trans ?_ pre,?_⟩
    · simp only [NativeAddress.Scope.base,List.append_assoc]
      exact List.prefix_append ..
    · change m.length % 64 = 37
      omega
  refine ⟨role,by omega,by omega,?_⟩
  intro y agree
  dsimp only [requests]
  rw [← GoldPlainStable.scheme _ _ _ _ (.inl role) agree]
  exact stable y agree

#print axioms outside_eq
#print axioms mix_eq
#print axioms quotient_eq
#print axioms request
end
end No.GoldNativeInputs

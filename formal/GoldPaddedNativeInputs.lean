import GoldPaddedNativeStable
import GoldNativeCost

/- After the outside draw, all 25 weight addresses are determined.
   The fold addresses additionally depend on the weight replies and
   on the earlier folds. Replacing one targeted stream preserves its
   own address. -/
namespace No.GoldPaddedNativeInputs
open Encoding (Bytes little little_length)
open NativeWorld (Tape hashes xof)
open NativeAddress (Address scope row cell row_length)
open NativeProjection (Selection)
open GoldPaddedTape (Prior)
open SingleRelease (Source)
open GoldPaddedScope
open GoldPaddedNativeStable (digest weights roots)
open GoldRoleSeparation (Issued tag)
open LinkedComplete (Field generator)
open ProtectedPrefix (layout rows height)
open GoldLateHonest (header scheme)
open NativeRaw (Agree)
noncomputable section

variable {P : Record.Plan} (src : Source P) (words : List Nat) (prior : Prior)
    (f : (s : Selection) → List (Field s)) {x y : Tape} {m : Bytes}

def head (s : Selection) (u : Field s) :=
  (GoldPaddedTrace.build P words s prior.keys (f s)).claim u

def message (s : Selection) (u : Field s) (b : Bytes) :=
  let a := head (P:=P) words prior f s u
  let r := GoldRotatedLate.rotation s (4*rows P) ((layout P).shift s)
  GoldRotatedLate.message b u r a.1 a.2

def array (x : Tape) (s : Selection) (u : Field s) :=
  let ws := (weights src words prior f s u x).getD ⟨List.replicate 25 0,List.length_replicate⟩
  GoldPaddedMix.vectorAt P s u (GoldPaddedTrace.build P words s prior.keys (f s))
    (head (P:=P) words prior f s u) ws.val

def folds (x : Tape) (s : Selection) (u : Field s) (p t : Bytes) :=
  let g := generator s (GoldRequest.active P+2049)
  let z := (layout P).shift s
  let c := (head (P:=P) words prior f s u).1
  GoldPlain.foldInputs (hashes x) 256 (scheme (hashes x) s.field p t (height P)) (height P+1)
    g z (NativeFri.start s.field p (header t (height P)) z c) (array src words prior f x s u)

inductive Stage where
  | mix (i : Nat)
  | extra (ij : UInt8 × UInt8)
  | scalar
  | fold (i : Nat)

def request (k : Stage) (x : Tape) (s : Selection) (p b t : Bytes) (u : Field s) : Option Bytes :=
  let c := row (head (P:=P) words prior f s u).1
  match k with
  | .mix i => some (Address.weight (scope p (header t (height P)) ((layout P).shift s)) c i).bytes
  | .extra ij => some (message (P:=P) words prior f s u b ++ [ij.1,ij.2])
  | .scalar => some (tag "No/audit/masked-quotient/v1" ++ t ++ cell u ++ c)
  | .fold i => (folds src words prior f x s u p t)[i]?

private theorem point_eq (s : Selection) (fuel : Nat) {p b : Bytes}
    (hp : p.length = 32) (hb : b.length = 32) (z : Field s)
    (long : 156 < m.length) (agree : Agree (hashes x) (hashes y) .blake m 0) :
    let h : NativeFri.Public := ⟨none,4*rows P,b,[]⟩
    NativeFri.outsidePoint (hashes x) fuel s.field p h z =
      NativeFri.outsidePoint (hashes y) fuel s.field p h z := by
  intro h
  rw [← NativeCalls.point_eq,← NativeCalls.point_eq]
  generalize List.range' 0 128 = js
  induction js with
  | nil => rfl
  | cons i js ih =>
    let a := (Address.outside (scope p h z) i).bytes
    have size : a.length = 156 := by
      simp only [a,Address.bytes,scope,h,cell,List.length_append,little_length,hp,hb]
      rfl
    have eq : NativeFri.challenge (hashes x) fuel s.field a =
        NativeFri.challenge (hashes y) fuel s.field a := by
      apply NativeFri.challenge_eq
      exact fun n => agree .blake _ _ (.inl (fun k =>
        (Nat.ne_of_lt long) (size.symm.trans (congrArg List.length (Prod.mk.inj k).2))))
    unfold NativeFri.challenge at eq
    rw [NativeCalls.point]
    simp
    rw [eq]
    apply congrArg (Bind.bind _)
    funext v
    split
    · rfl
    · exact ih

structure Fixed (x : Tape) (s : Selection) (p b t : Bytes) (u : Field s) : Prop where
  sel : selected src words prior s x
  pin : key src words prior x = p
  base : table src words prior f s x = some b
  chosen : ProtectedPrefix.draw (ctx src prior x) P s p b = some u
  bound : digest src words prior f s u x = some t

variable {s : Selection} {p b t : Bytes} {u : Field s}

theorem lengths (fixed : Fixed src words prior f x s p b t u) :
    p.length = 32 ∧ b.length = 32 ∧ t.length = 32 := by
  refine ⟨fixed.pin ▸ GoldPaddedStable.key_length src words prior x,
    GoldPaddedStable.table_length src words prior f s x fixed.base,?_⟩
  have done := fixed.bound
  unfold digest ProtectedDraws.table at done
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  exact (xof x).size .blake _ _

theorem transfer (fixed : Fixed src words prior f x s p b t u)
    (role : Issued .late m) (long : 156 < m.length)
    (same : Agree (hashes x) (hashes y) .blake m 0) :
    Fixed src words prior f y s p b t u := by
  refine ⟨(GoldPaddedStable.selection src words prior (.inl role) same).symm.trans fixed.sel,
    (GoldPaddedStable.key_eq src words prior (.inl role) same).symm.trans fixed.pin,
    (GoldPaddedStable.table_eq src words prior f s (.inl role) same).symm.trans fixed.base,?_,
    (GoldPaddedNativeStable.digest_eq src words prior f s u (.inl role) same).symm.trans fixed.bound⟩
  obtain ⟨hp,hb,_⟩ := lengths src words prior f fixed
  have hit := fixed.chosen
  simp only [ProtectedPrefix.draw,ctx,GoldPaddedWriter.context] at *
  simp only [point_eq (P:=P) s src.fuel hp hb _ long same] at hit
  exact hit

theorem folds_length (x : Tape) (s : Selection) (u : Field s) (p t : Bytes) :
    (folds src words prior f x s u p t).length ≤ 16 := by
  refine Nat.le_trans (GoldPlain.foldInputs_length ..) (Nat.succ_le_succ ?_)
  have cap := src.limits.native
  have pos : 2 ≤ rows P := Nat.le_max_left ..
  unfold height
  have lt : (rows P).log2 < 16 := by
    apply Nat.lt_of_not_ge
    intro h
    have := (Nat.le_log2 (by omega : rows P ≠ 0)).mp h
    omega
  omega

theorem issued {k : Stage} (fixed : Fixed src words prior f x s p b t u)
    (hit : request src words prior f k x s p b t u = some m) :
    Issued .late m ∧ 156 < m.length ∧ m.length ≤ 8192 ∧
      ∀ y, Agree (hashes x) (hashes y) .blake m 0 →
        request src words prior f k y s p b t u = some m := by
  obtain ⟨hp,hb,ht⟩ := lengths src words prior f fixed
  cases k with
  | mix i =>
    dsimp only [request] at hit
    cases hit
    refine ⟨⟨tag "No/quotient/mix/v2",by decide,?_,trivial⟩,?_,?_,fun _ _ => rfl⟩
    · simp only [Address.bytes,List.append_assoc]
      exact List.prefix_append ..
    all_goals
      simp only [Address.bytes,scope,cell,header,List.length_append,little_length,row_length,hp,ht,
        List.length_cons,List.length_nil]
      decide
  | scalar =>
    dsimp only [request] at hit
    cases hit
    refine ⟨⟨tag "No/audit/masked-quotient/v1",by decide,?_,trivial⟩,?_,?_,fun _ _ => rfl⟩
    · simp only [List.append_assoc]
      exact List.prefix_append ..
    all_goals
      simp only [cell,List.length_append,little_length,row_length,ht]
      decide
  | extra ij =>
    dsimp only [request] at hit
    cases hit
    let msg := message (P:=P) words prior f s u b
    let r := GoldRotatedLate.rotation s (4*rows P) ((layout P).shift s)
    let a := head (P:=P) words prior f s u
    have len : (msg ++ [ij.1,ij.2]).length = 380 := by
      have size : msg.length = 378 := GoldPaddedNativeStable.message_size s u b r a hb
      simp [size]
    exact ⟨⟨tag "No/gold/rotated-columns/v3",by decide,
      (GoldPaddedNativeStable.rotated s u b r a).trans (List.prefix_append ..),len⟩,
      by rw [len]; decide,by rw [len]; decide,fun _ _ => rfl⟩
  | fold i =>
    dsimp only [request] at hit
    have lim : i < 16 := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hit).choose
      (folds_length src words prior f x s u p t)
    have proper : NativeMerkle.Proper (hashes x) := fun msg => (xof x).size .blake msg 32
    have sized (k) : HonestFri.Sized ((scheme (hashes x) s.field p t (height P)).scalar k) :=
      NativeHeader.sized proper s.field _ _ _
    obtain ⟨len,pre,stable⟩ := GoldNativeInputs.folds sized hit
    rw [← NativeAddress.base] at len pre
    have n : m.length = 357 + 64*i := by
      simp only [NativeAddress.Scope.base,scope,cell,header,List.length_append,little_length,
        hp,ht,row_length] at len
      rw [len,Nat.add_right_comm]
      rfl
    have starts : tag "No/fri/radix2/half/v4" <+: m := by
      apply List.IsPrefix.trans _ pre
      simp only [NativeAddress.Scope.base,List.append_assoc]
      exact List.prefix_append ..
    have role : Issued .late m :=
      ⟨tag "No/fri/radix2/half/v4",by decide,starts,by change m.length % 64 = 37; omega⟩
    refine ⟨role,by omega,by omega,?_⟩
    intro y same
    dsimp only [request,folds,array]
    rw [← GoldPlainStable.scheme _ _ _ _ (.inl role) same,
      ← GoldPaddedNativeStable.stable src words prior f s u (.inl role) (.inr starts) same]
    exact stable y same

#print axioms transfer
#print axioms issued
end
end No.GoldPaddedNativeInputs

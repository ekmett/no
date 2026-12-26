import GoldLateParsed
import NativeExposure

/- Read the current root and complete prefix from the FRI address. The
   layer domain depends on the number of prior pairs, not their answers. -/
namespace No.GoldLateRecovery
open Encoding NativeAddress NativeExposure
open GoldLateRegistry (F Descriptor folds)
open GoldLateRoles (Framing parse parse_iff)
open NativeProjection (Selection)
open PrimeField

variable {p : LinkedRetry.Parameters} {s : Selection} {fuel : Nat} {pin : Bytes}
  {t : NativeFri.Transcript s.field}

theorem uncell_ok (x : F s) : uncell s.field (cell x) = x := by
  have lt : val s.field x < 256^32 :=
    Nat.lt_trans (val_lt _ x) (Nat.lt_trans
      (PrimeCheck.range (PrimeCheck.test_iff.mp s.passed).1).2.1 (by decide))
  rw [uncell,cell,roundtrip lt,cast_val]

def IsFold (p : LinkedRetry.Parameters) (s : Selection) (fuel : Nat)
    (pin : Bytes) (t : NativeFri.Transcript s.field) (d : Descriptor p) :=
  ∃ prior root,
    parse d.msg = some (.fri (scope pin t.header t.shift) (row t.claim) prior (.root root)) ∧
    d = ⟨s,d.msg,.fold (squared t.g prior.length) (squared t.shift prior.length) root
      (t.header.size.log2-1-prior.length-1) fuel⟩

def IsPath (s : Selection) (pin : Bytes) (t : NativeFri.Transcript s.field) :=
  ∃ prior, parse (GoldLateAgenda.last pin t) =
    some (.fri (scope pin t.header t.shift) (row t.claim) prior (.terminal (cell t.terminal))) ∧
    priorValues s.field prior = t.roots.zip t.betas

private theorem split (p : LinkedRetry.Parameters) (fuel : Nat) (good : Framing pin t)
    (prior : Pairs) (xs : List (Bytes × F s))
    (done : Blocks prior) (width : ∀ z ∈ xs, z.1.length = 32)
    (depth : prior.length + xs.length = t.header.size.log2-1)
    (values : priorValues s.field prior ++ xs = t.roots.zip t.betas) :
    let sc := scope pin t.header t.shift
    let next := GoldLateAgenda.chain s.field (sc.base (row t.claim) ++ flatten prior) xs
    (∀ d ∈ folds p fuel s (squared t.g prior.length) (squared t.shift prior.length) next.1 xs,
      IsFold p s fuel pin t d) ∧
    ∃ history, parse (next.2 ++ cell t.terminal) =
      some (.fri sc (row t.claim) history (.terminal (cell t.terminal))) ∧
      priorValues s.field history = t.roots.zip t.betas := by
  induction xs generalizing prior with
  | nil =>
    simp only [List.append_nil] at values
    rw [List.length_nil,Nat.add_zero] at depth
    exact ⟨by simp [GoldLateAgenda.chain,folds],prior,parse_iff.mpr
      ⟨⟨⟨good.valid,row_length _,done,little_length ..,depth⟩,good.size⟩,rfl⟩, values⟩
  | cons item xs ih =>
    obtain ⟨d,b⟩ := item
    obtain ⟨hd,rest⟩ := List.forall_mem_cons.mp width
    change d.length = 32 at hd
    rw [List.length_cons] at depth
    let more := prior ++ [(d,cell b)]
    have blocks : Blocks more := by
      unfold Blocks more
      rw [List.forall_mem_append]
      exact ⟨done,by simp [hd,cell,little_length]⟩
    have eq : priorValues s.field more ++ xs = t.roots.zip t.betas := by
      rw [← values]
      simp [priorValues,more,uncell_ok]
    have later := ih more blocks rest (by simp [more]; omega) eq
    have app : flatten more = flatten prior ++ d ++ cell b := by
      simp [more,flatten,List.append_assoc]
    simp only [app,← List.append_assoc,show more.length = prior.length+1 by simp [more],squared] at later
    simp only [GoldLateAgenda.chain,folds,List.forall_mem_cons]
    refine ⟨⟨?_,later.1⟩,later.2⟩
    refine ⟨prior,d,parse_iff.mpr ⟨⟨⟨good.valid,row_length _,done,hd,?_⟩,good.size⟩,rfl⟩,?_⟩
    · change prior.length < t.header.size.log2-1
      omega
    · rw [show t.header.size.log2-1-prior.length-1 = xs.length by omega]

theorem fold_shape (p : LinkedRetry.Parameters) (fuel : Nat) (good : Framing pin t) :
    (∀ d ∈ folds p fuel s t.g t.shift (GoldLateAgenda.seeds pin t).1 (t.roots.zip t.betas),
      IsFold p s fuel pin t d) ∧ IsPath s pin t := by
  have widths (z) (hz : z ∈ t.roots.zip t.betas) : z.1.length = 32 :=
    good.width z.1 (List.of_mem_zip hz).1
  unfold IsPath
  simpa only [GoldLateAgenda.seeds,GoldLateAgenda.last,NativeAddress.base,
    show flatten [] = [] from rfl,List.append_nil,List.length_nil,squared] using
    split p fuel good [] _ (by simp [Blocks]) widths (by simp [good.length]) rfl

#print axioms fold_shape
end No.GoldLateRecovery

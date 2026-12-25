import AnswerShuffle
import ComputedSupport
import SignedText

/- Enumeration uses exact integers and may admit a larger support than
   the selected word width. Apply the bound before forgetting witnesses. -/
namespace No.SignedText
open AnswerSupport

theorem enumerated {d : Problem} {rows} (ok : enumerate d.query = some rows) (row : List Int) :
    (build d row.toArray).isSome = true ↔ row ∈ rows ∧ Fits d.plan.k d.query row.toArray := by
  rw [succeeds,(exact ok).2]

-- This is a property of the chosen full witness. Another hidden
-- completion of this same key can have a different intermediate range.
theorem selected {d : Problem} {mask p draws key row} (ok : visible d.query mask = some p)
    (hit : (key,row) ∈ (AnswerShuffle.run p (AnswerShuffle.resolved p) draws).entries) :
    select mask row = key ∧
      ((∃ full, build d row.toArray = some full) ↔ Fits d.plan.k d.query row.toArray) := by
  obtain ⟨stmt,_,shown⟩ := AnswerShuffle.checked (visible_ok ok) hit
  refine ⟨shown,?_⟩
  rw [← Option.isSome_iff_exists,succeeds,and_iff_right stmt]

-- Adequacy can be established on the finite unprojected census. No
-- assumption that the sampled key has only one completion is needed.
theorem sufficient {d : Problem} {rows} (ok : enumerate d.query = some rows)
    (bound : ∀ row ∈ rows, Fits d.plan.k d.query row.toArray)
    {mask p} (shown : visible d.query mask = some p) (key : List Int) :
    (∃ i, p.key? i = some key ∧ p.accepts key = true) ↔
      ∃ row full, build d row.toArray = some full ∧ select mask row = key := by
  rw [rank_exact shown]
  constructor
  · rintro ⟨row,stmt,_,eq⟩
    obtain ⟨full,built⟩ := complete (d:=d) stmt (bound row (((exact ok).2 row).mpr stmt))
    exact ⟨_,full,built,eq⟩
  · rintro ⟨row,_,built,eq⟩
    exact ⟨row,(build_ok built).1,rfl,eq⟩

-- Bound children before applying the next arithmetic operation. A failed
-- private completion needs no expanded comparison or ring record.
private def word (k : Nat) (x : Int) : Option Int :=
  if (-(Signed.bias k : Int) ≤ x ∧ x < (Signed.bias k : Int)) then some x else none

private def checked (k : Nat) (a : Array Int) : Expr → Option Int
  | .arg i => word k (a[i]?.getD 0)
  | .lit x => word k x
  | .bin op l r => do word k (op.eval (← checked k a l) (← checked k a r))

private theorem word_iff {k x y} : word k x = some y ↔ Signed.Fits k x ∧ x = y := by
  unfold word Signed.Fits
  split <;> simp_all <;> omega

private theorem checked_iff {k a e y} :
    checked k a e = some y ↔ e.Fits k a ∧ e.eval a = y := by
  induction e generalizing y with
  | arg i => exact word_iff
  | lit x => exact word_iff
  | bin op l r ihl ihr =>
    simp [checked,Expr.Fits,Expr.eval,Option.bind_eq_some_iff,ihl,ihr,word_iff]
    grind

def within (d : Problem) (a : Array Int) :=
  (a.all fun x => (word d.plan.k x).isSome) &&
  (d.query.atoms.all fun t =>
    (checked d.plan.k a t.left).isSome && (checked d.plan.k a t.right).isSome)

theorem within_iff {d a} : within d a = true ↔ Fits d.plan.k d.query a := by
  simp only [within,Fits,Bool.and_eq_true,Array.all_eq_true_iff_forall_mem]
  simp [Option.isSome_iff_exists,checked_iff,word_iff]

-- A rank survives iff at least one completion has an actual record.
-- Each key can use its own fitting private completion.
private theorem key_iff {d : Problem} {mask : List Bool} {key : List Int} :
    (∃ row, Statement d.query row.toArray ∧ within d row.toArray = true ∧ select mask row = key) ↔
    ∃ row full, build d row.toArray = some full ∧ select mask row = key := by
  simp only [within_iff]
  constructor
  · rintro ⟨row,stmt,fit,eq⟩
    obtain ⟨full,built⟩ := complete (d:=d) stmt fit
    exact ⟨_,full,built,eq⟩
  · rintro ⟨row,full,built,eq⟩
    have h := (succeeds d row.toArray).mp (Option.isSome_iff_exists.mpr ⟨full,built⟩)
    exact ⟨row,h.1,h.2,eq⟩

theorem rank_iff {d : Problem} {mask p} (shown : visible d.query mask (within d) = some p)
    (key : List Int) :
    (∃ i, p.key? i = some key ∧ p.accepts key = true) ↔
      ∃ row full, build d row.toArray = some full ∧ select mask row = key :=
  (rank_exact shown).trans key_iff

theorem draw_exact {d : Problem} {mask p ts} (shown : visible d.query mask (within d) = some p)
    (valid : ts ∈ AnswerShuffle.transcripts p.size) :
    ∃ ks, AnswerShuffle.sample p ts = some ks ∧ ks.Nodup ∧
      ∀ key, key ∈ ks ↔ ∃ row full, build d row.toArray = some full ∧ select mask row = key := by
  obtain ⟨ks,run,nd,mem⟩ := AnswerShuffle.exhaustive (visible_ok shown) valid
  exact ⟨ks,run,nd,fun key => (mem key).trans key_iff⟩

private theorem checked_record {d : Problem} {row : List Int}
    (stmt : Statement d.query row.toArray) (fit : within d row.toArray = true) :
    ∃ full payload,
      build d row.toArray = some full ∧ Record.check d.ring full = true ∧
      recover d full = some row.toArray ∧
      ∀ data, Boundary.reconstruct d.ring data = some full ↔ data = payload := by
  obtain ⟨full,built⟩ := complete (d:=d) stmt (within_iff.mp fit)
  obtain ⟨ok,read⟩ := build_iff.mp built
  obtain ⟨cells,bind,range,_⟩ := Record.check_iff.mp ok
  have ready := Record.prepare_iff.mpr (And.intro bind range)
  exact ⟨full,Boundary.pack d.ring cells,built,ok,read,Boundary.unique_payload ready ok⟩

theorem draw_record {d : Problem} {mask p ts key row}
    (shown : visible d.query mask (within d) = some p)
    (hit : (key,row) ∈ (AnswerShuffle.run p (AnswerShuffle.resolved p) ts).entries) :
    select mask row = key ∧ ∃ full payload,
      build d row.toArray = some full ∧ Record.check d.ring full = true ∧
      recover d full = some row.toArray ∧
      ∀ data, Boundary.reconstruct d.ring data = some full ↔ data = payload := by
  obtain ⟨stmt,fit,eq⟩ := AnswerShuffle.checked (visible_ok shown) hit
  exact ⟨eq,checked_record stmt fit⟩

-- Apply the width filter before choosing a private preimage. The first
-- mathematical witness can overflow even though another one fits.
private theorem supported {d : Problem} {p}
    (ok : support d.call (within d) = some p) :
    Valid d.query (display d.call) (within d) p := by
  rw [d.source]
  exact support_ok ok

theorem support_iff {d : Problem} {p} (ok : support d.call (within d) = some p)
    (key : List Int) :
    key ∈ p.keys.filter p.accepts ↔
      ∃ a full, build d a = some full ∧ (d.call.shown a).toList = key := by
  rw [(supported ok).exact key,key_iff]
  simp only [display_eq]
  exact ⟨fun ⟨row,pair⟩ => ⟨row.toArray,pair⟩,fun ⟨a,pair⟩ => ⟨a.toList,by simpa using pair⟩⟩

theorem support_record {d : Problem} {p key row}
    (ok : support d.call (within d) = some p) (hit : p.witness key = some row) :
    key ++ (d.call.hidden row.toArray).toList = row ∧ ∃ full payload,
      build d row.toArray = some full ∧ Record.check d.ring full = true ∧
      recover d full = some row.toArray ∧
      ∀ data, Boundary.reconstruct d.ring data = some full ↔ data = payload := by
  obtain ⟨stmt,fit,eq⟩ := (supported ok).witness hit
  refine ⟨?_,checked_record stmt fit⟩
  rw [← eq,display_eq,← Array.toList_append,d.call.rejoin,List.toList_toArray]

#print axioms support_iff
#print axioms support_record

private theorem fits_mono {i j x} (width : i ≤ j) (fit : Signed.Fits i x) :
    Signed.Fits j x := by
  have le : Signed.bias i ≤ Signed.bias j := Nat.pow_le_pow_right (by decide) width
  unfold Signed.Fits at *
  omega

private theorem Expr.fits_mono {i j a} {e : Expr} (width : i ≤ j) (fit : e.Fits i a) :
    e.Fits j a := by
  induction e with
  | arg | lit => exact SignedText.fits_mono width fit
  | bin op x y ihx ihy =>
    exact ⟨ihx fit.1,ihy fit.2.1,SignedText.fits_mono width fit.2.2⟩

theorem Fits.mono {i j q a} (width : i ≤ j) (fit : Fits i q a) : Fits j q a :=
  ⟨fun _ h => fits_mono width (fit.1 _ h),fun _ h =>
    ⟨Expr.fits_mono width (fit.2 _ h).1,Expr.fits_mono width (fit.2 _ h).2⟩⟩

-- Both problems must compile. Reuse applies to the original tuple.
-- The two plans and their records have independent encodings.
theorem wider_record {d e : Problem} (same : d.query = e.query)
    (width : d.plan.width ≤ e.plan.width) {a full} (ok : build d a = some full) :
    ∃ expanded, build e a = some expanded ∧ recover e expanded = some a := by
  obtain ⟨stmt,fits⟩ := (succeeds d a).mp (Option.isSome_iff_exists.mpr ⟨_,ok⟩)
  rw [same] at stmt fits
  obtain ⟨expanded,built⟩ := complete (d:=e) stmt (fits.mono (Nat.sub_le_sub_right width 1))
  exact ⟨_,built,(build_iff.mp built).2⟩

theorem wider {d e : Problem} (same : d.query = e.query)
    (width : d.plan.width ≤ e.plan.width) {mask p r}
    (small : visible d.query mask (within d) = some p)
    (large : visible e.query mask (within e) = some r) :
    p.size = r.size ∧ p.key? = r.key? ∧
    (∀ key, p.accepts key = true → r.accepts key = true) ∧
    ∀ ts, AnswerShuffle.sample p ts = (AnswerShuffle.sample r ts).map (List.filter p.accepts) := by
  rw [← same] at large
  obtain ⟨sz,keys,keep⟩ := relax small large (by
    intro a _ pass
    apply within_iff.mpr
    rw [← same]
    exact (within_iff.mp pass).mono (Nat.sub_le_sub_right width 1))
  exact ⟨sz,keys,keep,AnswerShuffle.restrict sz keys keep⟩

theorem support_wider {d e : Problem} {w v source p r}
    (smallPlan : problem w source = some d) (largePlan : problem v source = some e)
    (width : d.plan.width ≤ e.plan.width)
    (small : support d.call (within d) = some p)
    (large : support e.call (within e) = some r) :
    p.size = r.size ∧ p.key? = r.key? ∧
    (∀ key, p.accepts key = true → r.accepts key = true) ∧
    ∀ ts, AnswerShuffle.sample p ts = (AnswerShuffle.sample r ts).map (List.filter p.accepts) := by
  have same := Option.some.inj ((problem_ok smallPlan).1.symm.trans (problem_ok largePlan).1)
  have eq : d.query = e.query := by rw [d.source,e.source,same]
  rw [← same] at large
  obtain ⟨sz,keys,keep⟩ := support_relax small large (by
    intro a _ pass
    apply within_iff.mpr
    rw [← eq]
    exact (within_iff.mp pass).mono (Nat.sub_le_sub_right width 1))
  exact ⟨sz,keys,keep,AnswerShuffle.restrict sz keys keep⟩

#print axioms support_wider
#print axioms Fits.mono
#print axioms wider_record
#print axioms wider

-- Both completions of x = 2 satisfy the integer equation. The first
-- reaches 128 before cancellation. At x = 1 there is no alternative.
#guard Id.run do
  let some d := problem "8" (
    "p : nat -> nat -> type = x h => lt x 4 & lt h 3 & lt h x & " ++
    "not (ne (sub (mul (sub 2 h) 64) (mul (sub 2 h) 64)) 0). %query p _ _.")
    | return false
  let some exact := visible d.query [true,false] | return false
  let some first := exact.witness [2] | return false
  let some narrow := visible d.query [true,false] (within d) | return false
  let some row := narrow.witness [2] | return false
  let some full := build d row.toArray | return false
  let some cells := Record.prepare d.ring full | return false
  let data := Boundary.pack d.ring cells
  return (build d first.toArray).isNone && row == [2,1] &&
    exact.accepts [1] && !narrow.accepts [1] && narrow.keys == exact.keys &&
    Record.check d.ring full && Boundary.reconstruct d.ring data == some full &&
    recover d full == some row.toArray

-- The width-filtered support retains the same displayed square. Its
-- chosen input changes because 126 - (-2) reaches 128 before cancellation.
#guard Id.run do
  let source := "p : int -> int -> type = x y => not (ne x 4) & not (ne y 0). " ++
    "%query p (int_mul X X) (sub (sub 126 X) (sub 126 X))."
  let some d := problem "8" source | return false
  let some e := problem "16" source | return false
  let some narrow := support d.call (within d) | return false
  let some wide := support e.call (within e) | return false
  let some row := narrow.witness [4,0] | return false
  let some full := build d row.toArray | return false
  return narrow.keys.filter narrow.accepts == [[4,0]] && wide.keys == narrow.keys &&
    row == [4,0,2] && wide.accepts [4,0] && recover d full == some #[4,0,2] &&
    (build d #[4,0,-2]).isNone && (build e #[4,0,-2]).isSome && (build e #[4,0,2]).isSome

#print axioms enumerated
#print axioms selected
#print axioms sufficient
#print axioms within_iff
#print axioms rank_iff
#print axioms draw_exact
#print axioms draw_record
end No.SignedText

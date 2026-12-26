import GoldSharedPadded

/- One public plan. One support and horizon, chosen before the
   assignment and valid under every further enlargement. The
   negative event ranges over all signed and unsigned query texts.
   Each enabled writer uses that very same uniform ideal suite. -/
namespace No.GoldShared
open Encoding (Bytes)
open NativeWorld (Tape hashes pool)
open NativeRaw (Support)
open GoldClaim (Query Agrees Satisfied verify FalseQuery)
open GoldFinish (Observer)
open GoldProtocol (Mode)
open GoldCorrect (completed)
open NativeCalls (Program Entry)
open Distance (count)
open SingleRelease (Source Space)
open SimulationVerify (after accepted)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} {text : String} {A B : Type} {q : Query}
  {support : Support} {horizon : Nat}

variable (obs : Observer) (prior : List Bytes) (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A) {Q N : Nat}
    (early : NativeIdeal.Budget before Q) (later : SimulationVerify.ProbeBudget before probe N)

abbrev PlainSource (P : Record.Plan) (text : String) :=
  {src : GoldPlain.Source P // src.text = text}

abbrev PaddedSource (P : Record.Plan) (text : String) :=
  {src : Source P // src.text = text ∧ src.fuel = 256}

private theorem one_plain (x y : PlainSource P text) : x = y := by
  obtain ⟨⟨_,_,_,_,_⟩,rfl⟩ := x
  obtain ⟨⟨_,_,_,_,_⟩,eq⟩ := y
  dsimp only at eq
  subst_vars
  rfl

private theorem one_padded (x y : PaddedSource P text) : x = y := by
  have txt := x.property.1.trans y.property.1.symm
  have fuel := x.property.2.trans y.property.2.symm
  apply Subtype.ext
  obtain ⟨⟨_,_,_,_,_,_⟩,_⟩ := x
  obtain ⟨⟨_,_,_,_,_,_⟩,_⟩ := y
  dsimp only at txt fuel
  subst_vars
  rfl

def Contains (names : Support) (blocks : Nat) (s : Support) (h : Nat) :=
  names ⊆ s ∧ blocks ≤ h

theorem contains (names : Support) (blocks : Nat) : Eventually (Contains names blocks) :=
  ⟨names,blocks,fun sub room => ⟨sub,room⟩⟩

def verifier (P : Record.Plan) (text : String) (m : Mode) :=
  let plan := NativeManifest.plan (completed P m 256 text obs)
  Contains plan.support (max (max 256 256) plan.blocks)

def observer (src : Source P) :=
  let plan := RawManifest.plan before (after src probe)
  Contains plan.support plan.W

-- Include the entire public products used by the individual results.
-- This covers even coordinates whose values do not affect the bounds.
structure Coverage (P : Record.Plan) (text : String) (s : Support) (h : Nat) : Prop where
  readers : ∀ m, verifier obs P text m s h
  direct : ∀ src : PlainSource P text, Contains (GoldPlainRate.supportFor src.val) 256 s h
  hidden : ∀ src : PaddedSource P text,
    Contains (PublicSupport.addresses (GoldPaddedRate.width src.val)) 256 s h ∧
      observer before probe src.val s h

theorem coverage (P : Record.Plan) (text : String) :
    Eventually (Coverage obs before probe P text) := by
  have readers (m) : Eventually (verifier obs P text m) := contains ..
  have direct := Eventually.optional one_plain
    (law:=fun src : PlainSource P text => Contains (GoldPlainRate.supportFor src.val) 256)
    (fun _ => contains ..)
  have hidden := Eventually.optional one_padded
    (law:=fun src : PaddedSource P text => fun s h =>
      Contains (PublicSupport.addresses (GoldPaddedRate.width src.val)) 256 s h ∧
        observer before probe src.val s h)
    (fun src => (contains _ _).both (show Eventually (observer before probe src.val) from contains ..))
  obtain ⟨a,n,ready⟩ := ((readers .plain).both (readers .padded)).both (direct.both hidden)
  refine ⟨a,n,?_⟩
  intro s h sub room
  obtain ⟨⟨plainLaw,paddedLaw⟩,directLaw,hiddenLaw⟩ := ready sub room
  exact ⟨fun m => by cases m <;> assumption,directLaw,hiddenLaw⟩

structure Correct (P : Record.Plan) (text : String)
    (s : Support) (h : Nat) : Prop where
  covered : Coverage obs before probe P text s h
  live : 0 < (pool s h).length
  claims : ∀ q, Agrees q text P → (Satisfied q text ↔ ∃ xs, Record.check P xs = true)
  sound : ∀ m, Sound P text obs m s h
  plain : ∀ src : PlainSource P text, Plain src.val s h
  padded : ∀ src : PaddedSource P text, Padded src.val prior before probe
    (SimulationVerify.profile src.val before probe early later) s h

theorem bounded (parsed : TextRecord.decodePlan text = some P) :
    Eventually (Correct obs prior before probe early later P text) := by
  have direct := Eventually.optional one_plain
    (law:=fun src : PlainSource P text => Plain src.val) (fun src => plain src.val)
  have hidden := Eventually.optional one_padded
    (law:=fun src : PaddedSource P text => Padded src.val prior before probe
      (SimulationVerify.profile src.val before probe early later))
    (fun src => padded src.val prior before probe src.property.2 _)
  obtain ⟨a,n,all⟩ := (coverage obs before probe P text).both
    ((soundness parsed obs).both (direct.both hidden))
  refine ⟨a,n,?_⟩
  intro s h sub room
  obtain ⟨fits,secure,honest,secret⟩ := all sub room
  exact ⟨fits,NativeWorld.live ..,fun _ agree => agree.exact,secure,honest,secret⟩

/-- Use the finite query bounds of the given programs. The probe
    runs after the prelude even on a refusal. Its verifier traffic
    is charged separately. The same threshold works for every
    matching query and every checked assignment. -/
theorem correct (parsed : TextRecord.decodePlan text = some P) :
    let limits := SimulationVerify.budgets before probe (RawManifest.plan before probe)
    Eventually (Correct obs prior before probe limits.1 limits.2 P text) :=
  let limits := SimulationVerify.budgets before probe (RawManifest.plan before probe)
  bounded obs prior before probe limits.1 limits.2 parsed

#print axioms coverage
#print axioms bounded
#print axioms correct
end
end No.GoldShared

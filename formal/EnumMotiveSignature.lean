import RefinementSignature
import SubjectFlow

/- Two concrete declarations over the refinement signature. Checked ties
   the generated family to the registered data and checks the written
   function before either new declaration is in scope. -/
namespace No.Foundation.Enum
set_option autoImplicit false
open EventText (DataBlock objectKey)
open EventText.Classes (Registration foundationKeys hiddenKey)
open EventText.Subject.Replay (Has)
open Eliminators (Signature Forward Scoped generated)
open Explicit (Raw)
open Usage (run)

def motiveKey (r : Registration) := objectKey (r.header.objects.length + 5)
def operatorKey (r : Registration) := objectKey (r.header.objects.length + 6)

-- The private dictionary eliminator is at n, followed by the four
-- foundation symbols. Both new slots are empty in all three tables.
def Vacant (σ : Signature) (i : Nat) :=
  σ.globals i = none ∧ σ.env.body i = none ∧ σ.env.elim i = none

private theorem vacant (r : Registration) (j : Nat) (late : r.header.objects.length + 4 < j) :
    Vacant (Foundation.signature r) (objectKey j) := by
  have above : hiddenKey r < objectKey j := by simp [hiddenKey,objectKey]; omega
  refine ⟨?_,?_,ClassEvaluation.elim_above r above⟩
  · conv => lhs; whnf
    simp [foundationKeys,objectKey] <;> grind
  · simp only [Foundation.signature,extend,ClassEvaluation.body_above r above]
    simp [foundationKeys,objectKey] <;> grind

theorem fresh (r : Registration) :
    Vacant (Foundation.signature r) (motiveKey r) ∧
    Vacant (Foundation.signature r) (operatorKey r) ∧
    motiveKey r < operatorKey r :=
  ⟨vacant r _ (by omega),vacant r _ (by omega),by simp [motiveKey,operatorKey,objectKey]⟩

def motiveType (d : DataBlock) := Raw.pi .zero d.head.dataRaw .universe

def motiveBody (r : Registration) (d : DataBlock) (f : Raw) :=
  Raw.lam (equal (foundationKeys r) d.head.dataRaw (.app f (.var 0)) (.var 0))

-- Keep the class and foundation declarations literally unchanged. The
-- dependent case has an eliminator entry, never a definition to unfold.
def signature (r : Registration) (d : DataBlock) (f : Raw) : Signature :=
  let σ := Foundation.signature r
  { σ with
    globals := fun i =>
      if i = motiveKey r then some (motiveType d) else
      if i = operatorKey r then some (generated d.family .dependent) else σ.globals i
    env := { σ.env with
      body := fun i => if i = motiveKey r then some (motiveBody r d f) else σ.env.body i
      elim := fun i => if i = operatorKey r then some (d.family,.dependent) else σ.env.elim i } }

variable {r : Registration} {d : DataBlock} {f : Raw}

theorem unchanged {i : Nat} (m : i ≠ motiveKey r) (op : i ≠ operatorKey r) :
    (signature r d f).globals i = (Foundation.signature r).globals i ∧
    (signature r d f).env.body i = (Foundation.signature r).env.body i ∧
    (signature r d f).env.elim i = (Foundation.signature r).env.elim i := by
  simp [signature,m,op]

theorem keep_global {i : Nat} {t : Raw} (old : (Foundation.signature r).globals i = some t) :
    (signature r d f).globals i = some t := by
  obtain ⟨⟨m,_⟩,⟨op,_⟩,_⟩ := fresh r
  simp only [signature]
  grind

theorem keep_body {i : Nat} {t : Raw} (old : (Foundation.signature r).env.body i = some t) :
    (signature r d f).env.body i = some t := by
  have m := (fresh r).1.2.1
  simp only [signature]
  grind

theorem keep_elim {i : Nat} {e : Eliminators.Family × Eliminators.Rule}
    (old : (Foundation.signature r).env.elim i = some e) :
    (signature r d f).env.elim i = some e := by
  have op := (fresh r).2.1.2.2
  simp only [signature]
  grind

theorem quotient : (signature r d f).env.quotient = (Foundation.signature r).env.quotient := rfl

theorem fuel : (signature r d f).fuel = 0 := rfl

theorem installed : Installed (foundationKeys r) (signature r d f).env :=
  fun op => keep_body (Foundation.installed r op)

theorem forward {t u : Raw} (step : Forward (Foundation.signature r).env t u) :
    Forward (signature r d f).env t u :=
  ClassEvaluation.forward_extend (fun _ _ => keep_body) (fun _ _ _ => keep_elim) rfl step

theorem motive_global : (signature r d f).globals (motiveKey r) = some (motiveType d) := by
  simp [signature]

theorem motive_body : (signature r d f).env.body (motiveKey r) = some (motiveBody r d f) := by
  simp [signature]

theorem operator_global :
    (signature r d f).globals (operatorKey r) = some (generated d.family .dependent) := by
  simp [signature,Nat.ne_of_gt (fresh r).2.2]

theorem operator_elim :
    (signature r d f).env.elim (operatorKey r) = some (d.family,.dependent) := by
  simp [signature]

theorem separate :
    (signature r d f).env.elim (motiveKey r) = none ∧
    (signature r d f).env.body (operatorKey r) = none := by
  obtain ⟨m,op,lt⟩ := fresh r
  simp [signature,Nat.ne_of_lt lt,Nat.ne_of_gt lt,m.2.2,op.2.1]

-- Check f before introducing either slot. Since it is closed, the
-- very same term appears under the erased binder of the written motive.
structure Checked (r : Registration) (d : DataBlock) (f : Raw) : Prop where
  declared : d ∈ r.header.data
  params : d.params = []
  nullary : ∀ c ∈ d.family.ctors, c.2 = d.head.dataRaw
  carrier : (Foundation.signature r).globals d.family.id = some .universe
  closed : Scoped 0 f
  typed : ∃ u, Has {Foundation.signature r with locals := [(.zero,d.head.dataRaw)]}
    f (action d.head.dataRaw) u

theorem Checked.of_source {p : EventText.Classes.Probe}
    (c : ModuleClassDeclarations.Certificate p) {a : Nat} (declared : d ∈ p.header.data)
    (head : d.head = .atom a) (named : p.header.atoms[a]? = some d.name)
    (params : d.params = []) (nullary : ∀ b ∈ d.family.ctors, b.2 = d.head.dataRaw)
    (closed : Scoped 0 f)
    (typed : ∃ u, Has {Foundation.signature c.registration with locals := [(.zero,d.head.dataRaw)]}
      f (action d.head.dataRaw) u) :
    Checked c.registration d f := by
  refine ⟨?_,params,nullary,datatype_global c head named,closed,typed⟩
  rw [EventText.Classes.registered_data c.registered]
  exact List.mem_append_left _ declared

theorem Checked.carrier_global (ok : Checked r d f) :
    (signature r d f).globals d.family.id = some .universe := keep_global ok.carrier

theorem Checked.ctors (ok : Checked r d f) :
    ∀ c ∈ d.family.ctors, (signature r d f).globals c.1 = some d.head.dataRaw := by
  intro c mem
  obtain ⟨i,atKey⟩ := List.mem_iff_getElem?.mp mem
  have lt : i < d.ctors.length := by
    simpa [DataBlock.family,EventText.dataFamily] using (List.getElem?_eq_some_iff.mp atKey).choose
  obtain ⟨name,ty,row⟩ : ∃ name ty, d.ctors[i]? = some (name,ty) :=
    ⟨_,_,List.getElem?_eq_some_iff.mpr ⟨lt,rfl⟩⟩
  have declared := (r.header.history.slots d ok.declared).ctorAt row
  rw [← ok.nullary c mem]
  rw [(d.constructorAt row).1] at atKey
  cases atKey
  exact keep_global (object_global declared)

private theorem constant {σ : Signature} {j : Nat} {t : Raw}
    (hit : σ.globals j = some t) : Has σ (.atom j) t .skip := by
  apply Has.spine
  simp [Signature.check,Signature.infer,hit,Signature.fit,Signature.agrees,
    Eliminators.Spine.ty,← Eliminators.serial_parallel [],Eliminators.serial]

-- The two uses of x occur in erased arguments of eq. In particular
-- neither a linear read nor a live use of an erased variable escapes.
theorem Checked.motive_formed (ok : Checked r d f) :
    (Foundation.signature r).formed (motiveType d) = some .kind ∧
    ∃ v, Has (Foundation.signature r) (motiveBody r d f) (motiveType d) v ∧
      ∀ rest, run v rest = some rest := by
  obtain ⟨u,typed⟩ := ok.typed
  unfold motiveType motiveBody
  rw [d.checkedCase.1] at typed ⊢
  let σ := {Foundation.signature r with locals := [(.zero,Raw.atom d.family.id)]}
  have carrier : σ.globals d.family.id = some .universe := ok.carrier
  have eq : σ.globals (foundationKeys r).eq = some (decl (foundationKeys r) .eq).1.1 :=
    foundation_global r .eq
  have x : Has σ (.var 0) (.atom d.family.id) .blocked := by
    apply Has.spine
    simp [σ,Signature.check,Signature.infer,Signature.fit,Signature.agrees,
      Eliminators.Spine.ty,Quantitative.lookup,Eliminators.instantiate,Eliminators.lift]
  have family := Has.app (constant eq) (constant carrier)
  have fx := Has.app typed x
  have proof := Has.app (Has.app family fx) x
  refine ⟨?_,_,.lam proof,fun _ => rfl⟩
  apply Signature.formed_pi.mpr
  refine ⟨⟨.object,?_,Or.inl rfl⟩,Signature.formed_universe _⟩
  simp [Signature.formed,Signature.shape,Signature.check,Signature.infer,ok.carrier,
    Signature.fit,Signature.agrees,Eliminators.Spine.ty,Eliminators.instantiate,Kernel.classify]

-- The declared domain agrees with the generated operator's first
-- argument. The operator itself is closed by DataBlock validation.
theorem Checked.products (ok : Checked r d f) :
    Eliminators.motive d.family .dependent = motiveType d ∧
    Scoped 0 (generated d.family .dependent) ∧ Scoped 0 (motiveBody r d f) := by
  refine ⟨?_,Eliminators.checked_closed d.valid_products .dependent,?_⟩
  · have empty : d.family.indices = [] :=
      List.length_eq_zero_iff.mp (by rw [d.indexCount,ok.params]; rfl)
    simp [Eliminators.motive,Eliminators.motiveArgs,Eliminators.Family.erased,
      Eliminators.Family.subject,empty,motiveType,d.checkedCase.1,Eliminators.products,
      Eliminators.variables,Eliminators.apps]
  · intro i hit
    simp [motiveBody,equal,Eliminators.apps,d.checkedCase.1,
      Eliminators.refs,Eliminators.refs_step] at hit
    exact Nat.lt_trans (Nat.lt_succ_self i) (ok.closed _ hit)

#print axioms fresh
#print axioms installed
#print axioms forward
#print axioms Checked.of_source
#print axioms Checked.ctors
#print axioms Checked.motive_formed
#print axioms Checked.products
end No.Foundation.Enum

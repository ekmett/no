import CallerSpine

/- A dependent case on a parameterless enumeration. The operator and the
   motive are explicit signature slots. The proof below concerns the raw
   application, independently of how a source reader fills those slots. -/
namespace No.EventText.Subject.Replay
set_option autoImplicit false
open Eliminators Usage
open Explicit (Raw)

def enum_payload (d : DataBlock) (proof : Nat → Raw) :=
  bundle (d.family.ctors.map fun c => proof c.1)

theorem enum_payload_singleton {d : DataBlock} {k : Nat} {t : Raw}
    (one : d.family.ctors = [(k,t)]) (proof : Nat → Raw) :
    enum_payload d proof = proof k := by
  rw [enum_payload,one]
  rfl

private theorem products_enum {d : DataBlock} (params : d.params = []) :
    generated d.family .dependent =
      .pi .zero (.pi .zero d.head.dataRaw .universe)
        (.pi .one d.head.dataRaw
          (.pi .one (handlers d.family .dependent) (.app (.var 2) (.var 1)))) := by
  have empty : d.family.indices = [] := List.length_eq_zero_iff.mp (by rw [d.indexCount,params]; rfl)
  simp [generated,motive,motiveArgs,Family.erased,Family.subject,empty,d.checkedCase.1,
    products,handlerGrade,result,variables,apps]

private theorem branches_enum {σ : Eliminators.Signature} {id M : Nat} {proof : Nat → Raw}
    {cs : List (Nat × Raw)} (nonempty : cs ≠ [])
    (nullary : ∀ c ∈ cs, c.2 = .atom id)
    (branches : ∀ c ∈ cs, ∃ v, Has σ (proof c.1) (.app (.atom M) (.atom c.1)) v ∧
      ∀ rest, run v (false::rest) = some (false::rest)) :
    ∃ v, Has σ (bundle (cs.map fun c => proof c.1))
      (instantiate [.var 0] 0
        (instantiate [.atom M] 1 (tuple (cs.map (arm .dependent id 0))))) v ∧
      ∀ rest, run v (false::rest) = some (false::rest) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    obtain ⟨v,head,used⟩ := branches c List.mem_cons_self
    obtain ⟨k,t⟩ := c
    have eq : t = .atom id := nullary (k,t) List.mem_cons_self
    subst t
    cases cs with
    | nil => exact ⟨v,head,used⟩
    | cons x xs =>
      obtain ⟨w,tail,kept⟩ := ih (by simp)
        (fun c mem => nullary c (List.mem_cons_of_mem _ mem))
        (fun c mem => branches c (List.mem_cons_of_mem _ mem))
      refine ⟨.alt v w,.pair head tail,?_⟩
      intro rest
      simp [run,used,kept]

-- The declared types separate the motive from the carrier, constructors
-- and dependent operator.
theorem enum_slots {σ : Eliminators.Signature} {d : DataBlock} {M op : Nat}
    (params : d.params = [])
    (carrier : σ.globals d.family.id = some .universe)
    (ctors : ∀ c ∈ d.family.ctors, σ.globals c.1 = some d.head.dataRaw)
    (motive : σ.globals M = some (.pi .zero d.head.dataRaw .universe))
    (operator : σ.globals op = some (generated d.family .dependent)) :
    M ∉ d.family.id :: op :: d.family.ctors.map Prod.fst ∧
    Has σ (.atom M) (.pi .zero d.head.dataRaw .universe) .skip ∧
    Has σ (.atom op) (generated d.family .dependent) .skip := by
  refine ⟨?_,of_global M motive,of_global op operator⟩
  simp only [List.mem_cons,List.mem_map]
  rintro (eq | eq | ⟨c,mem,eq⟩)
  · rw [eq,carrier] at motive
    cases motive
  · rw [eq,operator,products_enum params,d.checkedCase.1] at motive
    cases motive
  · rw [← eq,ctors c mem,d.checkedCase.1] at motive
    cases motive

-- Reading the linear subject changes its slot to false before any
-- branch runs. Keep the slot present so outer variables retain their indices.
theorem enum_elim {σ : Eliminators.Signature} {d : DataBlock} {M op : Nat}
    {proof : Nat → Raw} (params : d.params = [])
    (nullary : ∀ c ∈ d.family.ctors, c.2 = d.head.dataRaw)
    (carrier : σ.globals d.family.id = some .universe)
    (ctors : ∀ c ∈ d.family.ctors, σ.globals c.1 = some d.head.dataRaw)
    (motive : σ.globals M = some (.pi .zero d.head.dataRaw .universe))
    (operator : σ.globals op = some (generated d.family .dependent))
    (branches : ∀ c ∈ d.family.ctors, ∃ v,
      Has {σ with locals := (.one,d.head.dataRaw)::σ.locals}
        (proof c.1) (.app (.atom M) (.atom c.1)) v ∧
      ∀ rest, run v (false::rest) = some (false::rest)) :
    ∃ flow, Has σ (.lam (apps (.atom op) [.atom M,.var 0,enum_payload d proof]))
      (.pi .one d.head.dataRaw (.app (.atom M) (.var 0))) flow ∧
      ∀ rest, run flow rest = some rest := by
  let τ := {σ with locals := (.one,d.head.dataRaw)::σ.locals}
  have live : d.family.ctors ≠ [] := by
    obtain ⟨c,cs,eq,_⟩ := d.shape
    simp [DataBlock.family,dataFamily,eq]
  have subject : Has τ (.var 0) d.head.dataRaw (.read 0) := by
    apply Has.spine
    simp [τ,Signature.check,Signature.infer,Signature.fit,Signature.agrees,
      Quantitative.lookup,Spine.ty,d.checkedCase.1,instantiate,lift]
  obtain ⟨_,family,elim⟩ := enum_slots (σ := τ) (d := d) params carrier ctors motive operator
  rw [products_enum params] at elim
  have head := Has.app elim family
  have raw : instantiate [.atom M] 0 d.head.dataRaw = d.head.dataRaw := by
    rw [d.checkedCase.1]
    rfl
  have call := Has.app head (raw.symm ▸ subject : Has τ (.var 0)
    (instantiate [.atom M] 0 d.head.dataRaw) (.read 0))
  have size : d.family.indices.length = 0 := by rw [d.indexCount,params]; rfl
  obtain ⟨v,typed,paid⟩ := branches_enum live
    (fun c mem => (nullary c mem).trans d.checkedCase.1) branches
  have payload : Has τ (enum_payload d proof) (instantiate [.var 0] 0
      (instantiate [.atom M] 1 (handlers d.family .dependent))) v := by
    unfold handlers
    rw [size]
    exact typed
  have body := Has.app call payload
  exact ⟨_,.lam body,fun rest => by simp [Quantitative.scope,Quantitative.arg,run,paid]⟩

#print axioms enum_payload_singleton
#print axioms enum_slots
#print axioms enum_elim
end No.EventText.Subject.Replay

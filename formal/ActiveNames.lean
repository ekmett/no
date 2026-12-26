import GoldModulesSound

/- Only activated entries in the method and helper slice participate.
   Generated objects and private dictionary names need no uniqueness
   hypothesis. -/
namespace No.GoldModules
set_option autoImplicit false
open EventText EventText.Classes
open ModuleClassDeclarations (Certificate)

private theorem helper_names {p : Probe} {u : Nat} {hs : List (Helper × Nat)} {es : List Entry}
    (ok : hs.mapM (helperEntry p u) = some es) :
    es.map (fun e => e.1.1) = hs.map (fun h => h.1.name) := by
  induction hs generalizing es with
  | nil => cases ok; rfl
  | cons h hs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨e,found,rest,done,rfl⟩ := ok
    simp only [List.map_cons,(helperEntry_ok found).1,ih done]

private theorem positions {p : Probe} {r : Registration} {fields helpers dicts}
    (reg : Lowered p r fields helpers dicts) {j : Nat} {name : String}
    (active : ModuleClassHeads.Invokes r j)
    (indexed : (r.header.objects.map Prod.fst)[j]? = some name) :
    r.unpack + 1 ≤ j ∧
    (p.methods.map Prod.fst ++ p.helpers.map Helper.name)[j-(r.unpack+1)]? = some name := by
  let es := accessors p r.unpack ++ helpers
  have hit : ∃ e, (e,j) ∈ (accessors p r.unpack).zipIdx (r.unpack+1) ∨
      (e,j) ∈ helpers.zipIdx (r.unpack+1+r.methods.length) := by
    cases active with
    | method mem =>
      rw [reg.getters] at mem
      obtain ⟨⟨e,slot⟩,atSlot,eq⟩ := List.mem_map.mp mem
      cases eq
      exact ⟨e,.inl atSlot⟩
    | through mem _ _ _ _ =>
      rw [reg.helpersAt] at mem
      obtain ⟨⟨e,slot⟩,atSlot,eq⟩ := List.mem_map.mp mem
      cases eq
      exact ⟨e,.inr atSlot⟩
  obtain ⟨e,whereAt⟩ := hit
  rw [List.getElem?_map,reg.recorded whereAt] at indexed
  have pos : (e,j) ∈ es.zipIdx (r.unpack+1) := by
    unfold es
    rw [List.zipIdx_append,List.mem_append]
    simpa only [reg.getters,List.length_map,List.length_zipIdx] using whereAt
  have names : es.map (fun e => e.1.1) =
      p.methods.map Prod.fst ++ p.helpers.map Helper.name := by
    unfold es accessors accessorsAt
    rw [List.map_append,helper_names reg.functions]
    have methods := congrArg (List.map Prod.fst) (List.zipIdx_map_fst 0 p.methods)
    have functions := congrArg (List.map Helper.name) (List.zipIdx_map_fst 0 p.helpers)
    rw [← methods,← functions]
    simp only [List.map_map,Function.comp_def]
  obtain ⟨lo,atEntry⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp pos
  refine ⟨lo,?_⟩
  rw [← names,List.getElem?_map,atEntry]
  exact indexed

variable {src : ModuleSource.Source} {q : RefineSource.Request src}
    {c : Certificate q.assembly.probe} {dict j k : Nat} {name : String}

theorem Authorized.origin (a : Authorized q c dict j)
    (indexed : (c.registration.header.objects.map Prod.fst)[j]? = some name) :
    (q.assembly.probe.methods.map Prod.fst ++
      q.assembly.probe.helpers.map Helper.name)[j-(c.registration.unpack+1)]? = some name := by
  obtain ⟨_,_,_,reg⟩ := c.ordered
  exact (positions reg a.1.invokes indexed).2

private theorem distinct (q : RefineSource.Request src) :
    (q.assembly.probe.methods.map Prod.fst ++ q.assembly.probe.helpers.map Helper.name).Nodup := by
  obtain ⟨decl,read,_,_,methods,helpers,_⟩ := ModuleClassAssembly.declared q.assembled
  obtain ⟨_,_,_,_,_,_,_,_,parsed⟩ := read.readClass
  rw [methods,helpers]
  exact readClass_nodup parsed

theorem active_unique {snap : ModuleSnapshot.Snapshot}
    {r : ModuleApplications.RefinedProgram snap src}
    (a : Authorized r.request r.certificate r.inventory.dict j)
    (b : Authorized r.request r.certificate r.inventory.dict k)
    (left : (r.certificate.registration.header.objects.map Prod.fst)[j]? = some name)
    (right : (r.certificate.registration.header.objects.map Prod.fst)[k]? = some name) :
    j = k := by
  obtain ⟨_,_,_,reg⟩ := r.certificate.ordered
  obtain ⟨lj,atJ⟩ := positions reg a.1.invokes left
  obtain ⟨lk,atK⟩ := positions reg b.1.invokes right
  have eq := List.getElem?_inj (List.getElem?_eq_some_iff.mp atJ).choose
    (distinct r.request) (atJ.trans atK.symm)
  omega

#print axioms Authorized.origin
#print axioms active_unique
end No.GoldModules

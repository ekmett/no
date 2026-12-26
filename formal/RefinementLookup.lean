import RefinementSignature
import RefineClosed
import ClassCertificate

/- The method and its dictionary are real globals of the same public
   registration. Recover their declared types before specializing them. -/
namespace No.Foundation
set_option autoImplicit false
open EventText EventText.Classes
open EventText.ModuleClassAssembly (Assembly)
open ModuleClassHeads (Call)
open ModuleClassDeclarations (Certificate)

variable {a : Assembly} {c : Certificate a.probe} {m k d : Nat}

theorem method_global (call : Call a c m k d) :
    ∃ field, (∃ name, c.registration.header.objects[m]? =
        some (name,methodTy (.head a.probe.header.families.length) field)) ∧
      (signature c.registration).globals (objectKey m) =
        some (methodTy (.head a.probe.header.families.length) field).dataRaw := by
  obtain ⟨_,_,_,reg⟩ := c.ordered
  obtain ⟨raw,_,method|helper,_⟩ := call.typed
  · rw [reg.getters] at method
    obtain ⟨⟨e,slot⟩,pos,eq⟩ := List.mem_map.mp method
    obtain ⟨name,field,i,_,rfl⟩ := accessor_iff.mp (List.fst_mem_of_mem_zipIdx pos)
    cases eq
    have row := reg.recorded (.inl pos)
    exact ⟨field,⟨name,row⟩,object_global row⟩
  · rw [reg.helpersAt] at helper
    obtain ⟨⟨e,slot⟩,pos,eq⟩ := List.mem_map.mp helper
    cases eq
    obtain ⟨⟨h,i⟩,_,built⟩ := mapped_origin reg.functions (List.fst_mem_of_mem_zipIdx pos)
    have row := reg.recorded (.inr pos)
    rw [(helperEntry_ok built).1] at row
    exact ⟨h.result,⟨h.name,row⟩,object_global row⟩

-- Dictionary positions begin immediately after the methods and helpers.
private theorem dictionary_slot {p : Probe} {r : Registration} {fields helpers dicts}
    (reg : Lowered p r fields helpers dicts) {e : Entry}
    (pos : ((k,e),d) ∈ dicts.zipIdx (r.unpack+1+r.methods.length+r.helpers.length)) :
    r.header.objects[d]? = some e.1 := by
  let before := p.header.objects ++ r.block.ctors ++ [(r.block.name ++ "_case",r.block.caseType),
    ("@class::unpack::" ++ p.name,unpackTy (.head p.header.families.length) fields)] ++
    (accessors p r.unpack ++ helpers).map Prod.fst
  have width : before.length = r.unpack+1+r.methods.length+r.helpers.length := by
    simp [before,reg.ctor,reg.unpack,reg.first,reg.getters,reg.helpersAt]
    omega
  have entries : r.header.objects = before ++ dicts.map (fun d => d.2.1) := by
    simp [before,reg.entries,declarations,List.append_assoc]
  obtain ⟨le,slot⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp pos
  rw [entries,List.getElem?_append_right (width ▸ le),width,List.getElem?_map,slot]
  rfl

theorem dictionary_global (call : Call a c m k d) :
    (signature c.registration).globals (objectKey d) =
      some (Form.tyArg (.head a.probe.header.families.length) (.atom k)).dataRaw := by
  obtain ⟨_,_,_,reg⟩ := c.ordered
  obtain ⟨_,raw,_,lookup,_⟩ := call.typed
  have seen : (k,d,raw) ∈ c.registration.instances := by
    obtain ⟨_,_,split,_⟩ := List.lookup_eq_some_iff.mp lookup
    simp [split]
  rw [reg.terms] at seen
  obtain ⟨⟨⟨key,e⟩,slot⟩,pos,eq⟩ := List.mem_map.mp seen
  cases eq
  have row := dictionary_slot reg pos
  obtain ⟨inst,_,decl⟩ := mapped_origin reg.instances (List.fst_mem_of_mem_zipIdx pos)
  unfold dictionary at decl
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp decl
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  exact object_global row

#print axioms method_global
#print axioms dictionary_global
end No.Foundation

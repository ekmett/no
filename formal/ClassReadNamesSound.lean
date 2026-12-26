import ClassReadNames
import ModuleClassBundleSound

/- Tie every label offered to the proof printer to the scope of the
   original anonymous entry. No opening of an intermediate file gives
   the caller the right to print an indirect import. -/
namespace No.ClassReadNames
set_option autoImplicit false
open EventText
open ModuleApplications (ClassProgram GroupedProgram)
open ModuleSnapshot (Snapshot)
open ModuleAssembly (bind resolve qualifier qualify Scope)

variable {snap : Snapshot} {src : ModuleSource.Source}

private theorem external {x} (valid : LFReference.Valid x) : x ∉ ["nat","int","add","mul"] := by
  intro hit
  rcases valid with name | ⟨m,n,rfl,_,_⟩
  · simp at hit
    rcases hit with rfl|rfl|rfl|rfl <;> revert name <;> decide
  · have clean : ∀ y ∈ ["nat","int","add","mul"], ':' ∉ y.data := by simp
    apply clean _ hit
    simp [String.data_append]

theorem unary_authorized {c : ClassProgram snap src} {ns} (ok : unary c = some ns) :
    let r := c.certificate.registration
    ∃ st sc, src.files.foldlM ModuleClassAssembly.install {} = some st ∧
      bind st.exports src.entry = some sc ∧ ns.goal = c.assembly.probe.header.name ∧
      Authorized ns (fun x => ModuleClassAssembly.Visible src x ∧
        resolve sc (qualifier src.entry) x = some x) r.block.first ((r.methods ++ r.helpers).map Prod.fst) := by
  obtain ⟨st,loaded,finished⟩ := Option.bind_eq_some_iff.mp c.assembled
  obtain ⟨_,anon,rest⟩ := Option.bind_eq_some_iff.mp finished
  obtain ⟨sc,bound,_⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,_,layout⟩ := c.certificate.ordered
  refine ⟨st,sc,loaded,bound,ns.goalName.trans layout.goal.1,(authorized ok).mono ?_⟩
  intro x valid mem
  refine ⟨ModuleClassAssembly.assembled c.assembled _ mem,?_⟩
  exact ((ModuleClassAssembly.names c.assembled loaded bound).2 x mem (external valid)).2

namespace Ordered
open ModuleClassAssembly.Grouped
open Classes.Grouped (Sequence)

private def Clean (xs : Std.HashSet String) := ∀ x ∈ xs, LFSyntax.constantName x

private theorem added {xs : Std.HashSet String} {ys : List String}
    (old : Clean xs) (fresh : ∀ y ∈ ys, LFSyntax.constantName y) :
    Clean (xs.insertMany ys) := by
  intro x hit
  rcases Std.HashSet.mem_insertMany_list.mp hit with before|after
  · exact old x before
  exact fresh x (List.contains_iff_mem.mp after)

private theorem advance {pre s l d r} (step : next pre s l = some (d,r)) (old : Clean l.names) :
    Clean r.names := by
  unfold next at step
  split at step <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at step
  · obtain ⟨_,parsed,done⟩ := step
    cases done
    simp only [dataAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at parsed
    obtain ⟨_,read,_,_,eq⟩ := parsed
    cases eq
    exact added old (fun x h => (readSegment_names read).1 x (Std.HashSet.mem_toList.mp h))
  · obtain ⟨⟨_,_⟩,parsed,_,_,done⟩ := step
    cases done
    exact added old (Classes.Grouped.classAtIn_names parsed)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,done⟩ := step
    cases done
    exact old
  · obtain ⟨⟨_,_⟩,parsed,_,_,_,_,_,_,done⟩ := step
    cases done
    intro x h
    rcases Std.HashSet.mem_insert.mp h with eq|prior
    · exact (beq_iff_eq.mp eq) ▸ Classes.Grouped.helperAtIn_name parsed
    exact old _ prior

private theorem lexical {st u sc f} (input : read st u sc = some f) :
    Clean f.names ∧ ∀ p ∈ sc.2, p.2 ∉ f.names := by
  simp only [ModuleClassAssembly.Grouped.read,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at input
  obtain ⟨rows,_,_,_,_,final,_,_,_,openings,rfl⟩ := input
  have keep {pre s l r ds} (steps : Sequence (next pre s) l ds r) :
      Clean l.names → Clean r.names := by
    induction steps with
    | nil => exact id
    | cons step _ ih => exact fun old => ih (advance step old)
  refine ⟨added (keep rows.property (by simp [Clean])) ?_,?_⟩
  · exact fun x mem => (readSegment_names final).1 x (Std.HashSet.mem_toList.mp mem)
  · simpa [guard,Bool.eq_false_iff,← Std.HashSet.mem_iff_contains] using openings

private theorem imported {files : List ModuleSource.Unit} {st : State}
    (done : files.foldlM install {} = some st) :
    ∀ m x, x ∈ (st.exports.lookup m).getD [] →
      LFSyntax.identifier m ∧ LFSyntax.constantName x := by
  rw [← List.reverse_reverse files] at done
  generalize files.reverse = rev at done
  induction rev generalizing st with
  | nil => cases done; simp
  | cons unit rest ih =>
    rw [List.reverse_cons,List.foldlM_append] at done
    obtain ⟨before,loaded,last⟩ := Option.bind_eq_some_iff.mp done
    simp only [List.foldlM_cons,List.foldlM_nil,bind_pure] at last
    unfold install at last
    split at last <;> try contradiction
    rename_i owner who
    simp [guard,Option.bind_eq_some_iff] at last
    obtain ⟨valid,_,_,_,_,checked,_,rfl⟩ := last
    intro m x hit
    by_cases eq : m = owner
    · subst m
      exact ⟨valid.1,(lexical checked).1 x (by simpa using hit)⟩
    have ne : (m == owner) = false := by simp [eq]
    exact ih loaded m x (by simpa [List.lookup_cons,ne] using hit)


theorem authorized_at {a : Assembly} (built : assemble src = some a)
    {ns} (ok : ordered a = some ns) :
    let b := a.bundle
    ∃ st sc, src.files.foldlM install {} = some st ∧
      bind st.exports src.entry = some sc ∧ ns.goal = a.header.name ∧
      Authorized ns (fun x => Visible src x ∧ resolve sc (qualifier src.entry) x = some x)
        b.first (b.functions.map (·.slot)) := by
  obtain ⟨st,before,after⟩ := Option.bind_eq_some_iff.mp built
  unfold finish at after
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at after
  obtain ⟨_,anon,⟨q,o⟩,linked,file,checked,last⟩ := after
  simp [guard] at anon
  split at last <;> try contradiction
  rename_i name goal target
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at last
  obtain ⟨_,_,b,compiled,eq⟩ := last
  have layout : a.visible = ["nat","int","add","mul"] ++
      (file.names.erase name).toList ++ q.map qualify := by rw [←eq]
  have title : a.bundle.header.name = a.header.name := by
    rw [←eq]
    simp only [Classes.Grouped.register,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at compiled
    obtain ⟨_,_,_,_,_,_,rfl⟩ := compiled
    rfl
  refine ⟨st,(q,o),before,linked,ns.goalName.trans title,(authorized ok).mono ?_⟩
  intro x valid mem
  refine ⟨(assembled built).2.1 x mem,?_⟩
  rw [layout] at mem
  rcases List.mem_append.mp mem with own|foreign
  · have here : x ∈ file.names := by
      have written := (List.mem_append.mp own).resolve_left (external valid)
      exact (Std.HashSet.mem_erase.mp (Std.HashSet.mem_toList.mp written)).2
    have clean := (lexical checked).1 x here
    have closed : o.find? (·.2 == x) = none := by
      apply List.find?_eq_none.mpr
      intro p hit eq
      exact (lexical checked).2 p hit (beq_iff_eq.mp eq ▸ here)
    simp [resolve,LFReference.single clean,closed,qualifier,anon]
  · obtain ⟨⟨m,n⟩,hit,rfl⟩ := List.mem_map.mp foreign
    have available := (((Revision.boundNames linked).1 m n).mp hit).2
    obtain ⟨owner,clean⟩ := imported before m n available
    simp [resolve,qualify,LFReference.split owner clean,hit]

theorem grouped_authorized {c : GroupedProgram snap src} {ns} (ok : grouped c = some ns) :
    let b := c.assembly.bundle
    ∃ st sc, src.files.foldlM install {} = some st ∧
      bind st.exports src.entry = some sc ∧ ns.goal = c.assembly.header.name ∧
      Authorized ns (fun x => Visible src x ∧ resolve sc (qualifier src.entry) x = some x)
        b.first (b.functions.map (·.slot)) :=
  authorized_at c.assembled ok

#print axioms authorized_at
#print axioms unary_authorized
#print axioms grouped_authorized
end Ordered
end No.ClassReadNames

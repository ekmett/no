import GoldSpineWriter
import LFRelativeRoute

/- Single-file Gold issuance retains the original LF source bytes.
   The public reader and graph writer use the same selection. A bad
   graph or an unavailable arithmetic route cannot change the target. -/
namespace No.GoldRelative
set_option autoImplicit false
open GoldSpine (Original decode decode_iff)
open LFRelativeRoute (Selection select legacy_iff)

def plan (input : ByteArray) (path : String) : Option String := do
  LFRelativeRoute.planFile path (← decode input)

def project (path : String) (input graph : ByteArray) : Option (String × String) := do
  let src ← decode input
  let dag ← decode graph
  let t ← select path src
  return (t.text,← t.record dag)

variable {path text full : String} {input graph : ByteArray}

theorem plan_iff : plan input path = some text ↔
    ∃ src, Original input src ∧ ∃ t : Selection path src,
      select path src = some t ∧ text = t.text := by
  simp [plan,LFRelativeRoute.planFile,Option.map_eq_some_iff,Option.bind_eq_some_iff,decode_iff]
  grind

theorem project_iff : project path input graph = some (text,full) ↔
    ∃ src dag, Original input src ∧ Original graph dag ∧
      ∃ t : Selection path src,
        select path src = some t ∧ t.text = text ∧ t.record dag = some full := by
  simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff,decode_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨src,raw,dag,bytes,t,chosen,_,hit,rfl,rfl⟩
    exact ⟨src,dag,raw,bytes,t,chosen,rfl,hit⟩
  · rintro ⟨src,dag,raw,bytes,t,chosen,rfl,hit⟩
    exact ⟨src,raw,dag,bytes,t,chosen,_,hit,rfl,rfl⟩

theorem associated (ok : project path input graph = some (text,full)) :
    plan input path = some text := by
  obtain ⟨src,_,raw,_,t,chosen,rfl,_⟩ := project_iff.mp ok
  exact plan_iff.mpr ⟨src,raw,t,chosen,rfl⟩

theorem previous (ok : GoldSpine.plan input path = some text) :
    plan input path = some text ∧ project path input = GoldSpineWriter.project path input := by
  obtain ⟨src,raw,t,built,rfl⟩ := GoldSpine.plan_iff.mp ok
  have chosen := legacy_iff.mpr built
  refine ⟨plan_iff.mpr ⟨src,raw,_,chosen,rfl⟩,?_⟩
  funext dag
  simp only [project,GoldSpineWriter.project,decode_iff.mpr raw,Option.bind_eq_bind,
    Option.bind_some,chosen,built]
  rfl

theorem previous_project {result : String × String}
    (ok : GoldSpineWriter.project path input graph = some result) :
    project path input graph = some result := by
  obtain ⟨text,full⟩ := result
  obtain ⟨src,_,raw,_,built,_⟩ := GoldSpineWriter.project_iff.mp ok
  have file : GoldSpine.plan input path = some text := by
    rw [GoldSpine.plan,decode_iff.mpr raw]
    exact built
  rw [(previous file).2]
  exact ok

#print axioms previous_project
#print axioms plan_iff
#print axioms project_iff
#print axioms associated
#print axioms previous
end No.GoldRelative

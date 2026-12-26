import GoldSpineDispatch
import GoldOpenLawSound

/- The new route is disjoint from all previously compiled sources.
   Ordinary compiler results, errors and sampled jobs are unchanged. -/
namespace No.GoldSpineDispatch
set_option autoImplicit false
open GoldLFAdmission (Source)
open NativeFri (Suite)
open GoldProtocol (Mode)
open EventText.ModuleSnapshot (Snapshot)
open OpenLawRoute (dispatch dispatch_ordinary_iff dispatch_laws_iff)

variable {snap : Snapshot} {s : Source} (hash : Suite) (mode : Mode)

theorem prior {t : ModuleApplications.Target snap}
    (built : ModuleApplications.target snap = some t) :
    choose (.modules snap) = .prior t built := by
  rw [choose]
  split <;> rename_i h <;> cases h.symm.trans (dispatch_ordinary_iff.mpr built)
  rfl

theorem selected (p : GoldOpenLaw.Plan snap) : choose (.modules snap) = .laws p := by
  have chosen := dispatch_laws_iff.mpr p.service.chosen
  rw [choose]
  split <;> rename_i h <;> cases h.symm.trans chosen
  split <;> rename_i hit <;> cases hit.symm.trans p.active
  rfl

theorem direct (v : OpenLawRoute.Selected snap) (no : v.target = none) :
    choose (.modules snap) = .direct := by
  have chosen := dispatch_laws_iff.mpr v.chosen
  rw [choose]
  split <;> rename_i h <;> cases h.symm.trans chosen
  split <;> rename_i hit <;> cases hit.symm.trans no
  rfl

-- Include unsupported inputs as well as every earlier target.
def Previous : Source → Prop
  | .file .. => True
  | .modules snap => OpenLawRoute.select snap = none

theorem previous {t : ModuleApplications.Target snap}
    (built : ModuleApplications.target snap = some t) : Previous (.modules snap) := by
  rw [Previous,OpenLawRoute.select]
  split
  · rfl
  · rename_i no; rw [built] at no; contradiction

private theorem missing (no : Previous (.modules snap))
    (off : ModuleApplications.target snap = none) :
    choose (.modules snap) = .missing := by
  rw [choose]
  split
  · rfl
  · rename_i hit
    rw [dispatch_ordinary_iff.mp hit] at off
    contradiction
  · rename_i hit
    rw [Previous,dispatch_laws_iff.mp hit] at no
    contradiction

theorem reader_unchanged (old : Previous s) :
    (choose s).prepare hash mode =
      (GoldLFAdmission.prepare hash 256 mode s).map fun (c,r) => (.existing c,r) := by
  cases s with
  | file => rfl
  | modules snap =>
    cases built : ModuleApplications.target snap with
    | none => rw [missing old built,GoldLFAdmission.prepare,GoldLFAdmission.compile,built]; rfl
    | some t => rw [prior built,GoldLFAdmission.prepare,GoldLFAdmission.compile,built]; rfl

theorem graph_unchanged (old : Previous s) (graph : ByteArray) :
    (choose s).writer hash mode (some graph) = GoldLFAdmission.writer hash 256 mode s graph := by
  cases s with
  | file => rfl
  | modules snap =>
    rw [GoldLFAdmission.writer,GoldLFAdmission.project,GoldModulesWriter.project]
    cases built : ModuleApplications.target snap with
    | none =>
      rw [missing old built]
      cases GoldSpine.decode graph <;> rfl
    | some t =>
      rw [prior built,Route.writer]
      cases GoldSpine.decode graph with
      | none => rfl
      | some dag =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        cases t.record dag <;> rfl

theorem search_unchanged (old : Previous s) :
    (choose s).writer hash mode none = GoldLFSearch.writer hash mode s := by
  cases s with
  | file => rfl
  | modules snap =>
    cases built : ModuleApplications.target snap with
    | none => rw [missing old built,GoldLFSearch.writer,ModuleSearch.solve,Option.attach_eq_none_iff.mpr built]; rfl
    | some t => rw [prior built,GoldLFSearch.writer,ModuleSearch.solve_at built]; rfl

theorem notice_unchanged (old : Previous s) : (choose s).notice mode = none := by
  cases s with
  | file => rfl
  | modules snap =>
    cases built : ModuleApplications.target snap with
    | none => rw [missing old built]; rfl
    | some t => rw [prior built]; rfl

#print axioms reader_unchanged
#print axioms graph_unchanged
#print axioms search_unchanged
#print axioms notice_unchanged

theorem direct_refused (v : OpenLawRoute.Selected snap) (no : v.target = none)
    (graph : Option ByteArray) :
    (choose (.modules snap)).prepare hash mode = .error OpenLawRoute.determined ∧
      (choose (.modules snap)).writer hash mode graph = .error OpenLawRoute.determined := by
  rw [direct v no]
  exact ⟨rfl,rfl⟩

theorem picked (p : GoldOpenLaw.Plan snap) (graph : Option ByteArray) :
    (choose (.modules snap)).prepare hash mode = .ok (.openLaws,p.reader hash mode) ∧
      (choose (.modules snap)).writer hash mode graph = p.writer hash mode graph := by
  rw [selected p]
  exact ⟨rfl,rfl⟩

-- An equation verdict requires an actual, nontrivial prior selection.
-- A failed or unsupported input cannot acquire that verdict.
theorem report_iff {reader : GoldVerifierInput.Read} :
    (choose s).prepare hash mode = .ok (.openLaws,reader) ↔
      ∃ snap, s = .modules snap ∧ ∃ p : GoldOpenLaw.Plan snap, reader = p.reader hash mode := by
  constructor
  · intro ready
    by_cases old : Previous s
    · rw [reader_unchanged hash mode old] at ready
      cases h : GoldLFAdmission.prepare hash 256 mode s <;> simp [h,Except.map] at ready
    cases s with
    | file => exact (old trivial).elim
    | modules snap =>
      obtain ⟨v,_⟩ := Option.ne_none_iff_exists'.mp old
      cases out : v.target with
      | none =>
        rw [(direct_refused hash mode v out none).1] at ready
        contradiction
      | some t =>
        let p : GoldOpenLaw.Plan snap := ⟨v,t,out⟩
        rw [(picked hash mode p none).1] at ready
        exact ⟨snap,rfl,p,(Prod.mk.inj (Except.ok.inj ready)).2.symm⟩
  · rintro ⟨snap,rfl,p,rfl⟩
    exact (picked hash mode p none).1

open GoldFinish (Observer)
open NativeWorld (hashes)

theorem accepted (p : GoldOpenLaw.Plan snap) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (p.statement mode) mode obs) (fun ω =>
      ∃ proof ∈ obs.value (hashes ω), ∃ c reader,
        (choose (.modules snap)).prepare (hashes ω) mode = .ok (c,reader) ∧
          reader.run proof = true ∧ ¬ (c = .openLaws ∧ p.Established)) := by
  have bound := p.sound mode obs
  refine ⟨bound.1,Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono ?_)) bound.2⟩
  rintro ω _ ⟨b,issued,c,r,ready,pass,bad⟩
  rw [(picked _ mode p none).1] at ready
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ready)
  exact ⟨⟨b,issued,pass⟩,fun ok => bad ⟨rfl,ok⟩⟩

#print axioms direct_refused
#print axioms picked
#print axioms report_iff
#print axioms accepted
end No.GoldSpineDispatch

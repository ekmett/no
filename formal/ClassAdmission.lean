import ChoiceAdmission
import GoldLFSearchSound

/- Ordinary class calls use a tagged choice tape. The public plan alone
   determines whether the padded route can keep that tape unchanged. -/
namespace No.ClassAdmission
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target target)
open GoldProtocol (Mode)
open NativeFri (Suite)
open GoldLFSearch (Available)
open GoldModules (classify)

variable {snap : Snapshot} {t : Target snap}

def Dispatch (t : Target snap) := classify t = .classes ∨ classify t = .grouped

private theorem Dispatch.front (h : Dispatch t) :
    (∃ c, t.front = .classes c) ∨ (∃ g, t.front = .grouped g) :=
  h.imp (GoldModules.classify_classes t).mp (GoldModules.classify_grouped t).mp

def Small {s a} (b : PlanTree.Block s a 0) :=
  ∃ (G : Index.Proof → Prop) (r : TypedPlan.Route s a (TypedPlan.full s) G)
    (out : TypedPlan.Block s a 0 G), TypedPlan.emit r 0 = some out ∧ out.toBlock = b ∧
    ∀ n ∈ r.bases, n ≤ 2^248

def Narrow (t : Target snap) :=
  match t.front with
  | .classes c => Small c.program.tree
  | .grouped g => Small g.program.tree
  | _ => False

structure Bounds (t : Target snap) : Prop where
  supported : Compare.supported t.tape
  limits : ProtectedSetup.Limits t.tape
  cap : GoldTrial.cap t.tape ≤ 1
  zero : GoldTrial.cap t.tape = 0 ↔ Narrow t

private theorem framed {h} (p : PlanTree.Program h)
    (same : t.program.tape = p.plan (ModuleFrame.frame snap))
    (narrow : Narrow t ↔ Small p.tree) (emitted : ModuleClassPlan.Emitted p.tree) :
    Bounds t := by
  obtain ⟨checked,xs,ready,_⟩ := ClassAssignment.framed p (ModuleFrame.frame snap) emitted
  rw [← same] at ready checked
  have proof := t.checked.mpr checked
  have data := ModuleTag.prepared t.valid ready
  rw [← t.tagged] at data
  have layout : t.tape.slots = p.tree.slots ++
      (Compare.publicWords (ModuleFrame.frame snap) ++ [some (ModuleApplications.size snap),some 1]) ∧
      t.tape.gates = p.tree.gates ∧ t.tape.width = 256 := by
    rw [t.tagged,show t.front.program.tape = _ from same,ModuleTag.slots,ModuleTag.gates,
      PlanTree.Program.plan,List.append_assoc]
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨slots,gates,width⟩ := layout
  have row {G : Index.Proof → Prop} {r : TypedPlan.Route _ _ (TypedPlan.full _) G}
      {out} (built : TypedPlan.emit r 0 = some out) (eq : out.toBlock = p.tree) :
      FlowBound.Simple t.tape.gates ∧ GoldTrial.cap t.tape ≤ 1 ∧
      (GoldTrial.cap t.tape = 0 ↔ ∀ n ∈ r.bases, n ≤ 2^248) := by
    simp only [TypedPlan.emit,Option.pbind_eq_some_iff,Option.some.injEq] at built
    obtain ⟨b,hit,rfl⟩ := built
    rw [← eq] at slots gates data proof
    exact ChoiceTape.admission hit slots gates width data proof
  obtain ⟨G,r,out,built,eq⟩ := emitted
  obtain ⟨simple,cap,zero⟩ := row built eq
  have ok := FlowBound.supported (p:=t.tape) simple (by rw [← t.rendered]; exact t.decoded)
  refine ⟨ok,FlowBound.limits ok width,cap,?_⟩
  rw [narrow]
  constructor
  · exact fun h => ⟨G,r,out,built,eq,zero.mp h⟩
  rintro ⟨_,_,_,hit,same,small⟩
  exact (row hit same).2.2.mpr small

theorem bounds (h : Dispatch t) : Bounds t := by
  rcases h.front with ⟨c,f⟩ | ⟨g,f⟩
  · exact framed c.program (by rw [Target.program,f]; rfl) (by rw [Narrow,f])
      (ModuleClassPlan.emitted c.built)
  · exact framed g.program (by rw [Target.program,f]; rfl) (by rw [Narrow,f])
      (ModuleGroupedPlan.emitted g.built)

-- This speaks only about the native route. A wider row can still be
-- admitted by the padded compiler with a different arithmetic plan.
theorem native_iff (h : Dispatch t) (mode : Mode) :
    (∃ r, GoldAdmission.select mode t.text = some r ∧ r.lowered = false) ↔
      mode = .plain ∨ Narrow t := by
  have b := bounds h
  constructor
  · rintro ⟨r,_,orig⟩
    rcases r.policy with ⟨_,ok,_⟩|⟨bad,_⟩
    · have same := Option.some.inj (r.parsed.symm.trans t.decoded)
      rw [same] at ok
      exact ok.imp_right b.zero.mp
    simp [orig] at bad
  rintro (rfl|small)
  · exact GoldAdmission.select_plain t.decoded
  exact GoldRelative.native_route t.decoded ⟨b.supported,b.limits,b.zero.mpr small⟩ mode

private theorem available (h : Dispatch t) (mode : Mode) :
    Available mode t.text ↔ (GoldAdmission.select mode t.text).isSome := by
  cases mode with
  | padded => rfl
  | plain =>
    have b := bounds h
    obtain ⟨_,hit⟩ := GoldLFSearch.plain_source t.decoded b.supported b.limits
    obtain ⟨_,found,_⟩ := GoldAdmission.select_plain t.decoded
    simp [Available,hit,found]

variable (built : target snap = some t) (h : Dispatch t)
include built h

-- All modes, including a possible lowered assignment, use one public
-- admission decision. The graph keeps its own projected words.
theorem search_iff (hash : Suite) (mode : Mode) :
    (∃ job, GoldLFSearch.writer hash mode (.modules snap) = .ok job) ↔
      (GoldAdmission.select mode t.text).isSome := by
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ((ClassAssignment.supported t).mpr h.front)
  rw [GoldLFSearch.writer_eq hash mode (ModuleSearch.assigned built hit)]
  exact (GoldLFSearch.admitted_iff t.decoded (ClassAssignment.checked hit) hash mode).trans
    (available h mode)

theorem graph_iff (hash : Suite) (mode : Mode) (graph : ByteArray) :
    (∃ job, GoldLFAdmission.writer hash 256 mode (.modules snap) graph = .ok job) ↔
      (∃ text full, GoldLFAdmission.project (.modules snap) graph = some (text,full)) ∧
      (GoldAdmission.select mode t.text).isSome := by
  rw [GoldLFAdmission.writer]
  cases hit : GoldLFAdmission.project (.modules snap) graph with
  | none => simp
  | some pair =>
    obtain ⟨text,full⟩ := pair
    obtain ⟨_,_,plan,values⟩ := GoldModulesWriter.project_iff.mp hit
    obtain ⟨_,ws,p⟩ := GoldModules.projected values
    cases Option.some.inj (built.symm.trans p.built)
    simp [ModuleApplications.planText,built] at plan
    subst text
    rw [p.spelling]
    refine Iff.trans ?_ (and_iff_right ⟨_,_,rfl⟩).symm
    exact (GoldLFSearch.admitted_iff t.decoded p.checked hash mode).trans (available h mode)

structure Prepared (snap : Snapshot) (hash : Suite) (mode : Mode) : Prop where
  search : ∃ job, GoldLFSearch.writer hash mode (.modules snap) = .ok job
  graph : ∀ dag, (∃ job, GoldLFAdmission.writer hash 256 mode (.modules snap) dag = .ok job) ↔
    ∃ text full, GoldLFAdmission.project (.modules snap) dag = some (text,full)

private theorem ready (hash : Suite) {mode : Mode} (ok : mode = .plain ∨ Narrow t) :
    Prepared snap hash mode := by
  obtain ⟨r,hit,_⟩ := (native_iff h mode).mpr ok
  have found := Option.isSome_iff_exists.mpr ⟨r,hit⟩
  exact ⟨(search_iff built h hash mode).mpr found,fun dag =>
    (graph_iff built h hash mode dag).trans (and_iff_left found)⟩

theorem plain (hash : Suite) : Prepared snap hash .plain :=
  ready built h hash (.inl rfl)

theorem padded (small : Narrow t) (hash : Suite) : Prepared snap hash .padded :=
  ready built h hash (.inr small)

#print axioms bounds
#print axioms native_iff
#print axioms search_iff
#print axioms graph_iff
#print axioms plain
#print axioms padded
end No.ClassAdmission

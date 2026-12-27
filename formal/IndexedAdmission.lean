import ChoiceShape
import FlowAdmission
import GoldLFSearchSound
import ApplicationAssignment

/- Admission for ordinary single-file indexed applications. The same
   public plan serves source-only search and a graph's own projection. -/
namespace No.IndexedAdmission
set_option autoImplicit false
open Record
open GoldProtocol (Mode)
open NativeFri (Suite)
open Applications (Target target)

def Ring (gs : List Gate) := ∀ g ∈ gs, Compare.Ring g

theorem Ring.append {gs hs} (l : Ring gs) (r : Ring hs) : Ring (gs ++ hs) :=
  List.forall_mem_append.mpr ⟨l,r⟩

private theorem chain_ring (target i x : Nat) (xs : List Nat) :
    Ring (PermutationTape.chain target i x xs) := by
  induction xs generalizing i x with
  | nil => simp [PermutationTape.chain,Ring,Compare.Ring]
  | cons y ys ih =>
    cases ys with
    | nil => simp [PermutationTape.chain,Ring,Compare.Ring]
    | cons z zs =>
      rw [PermutationTape.chain,Ring,List.forall_mem_cons]
      exact ⟨trivial,ih _ _⟩

private theorem sums_ring {i n j ss gs} (shape : PermutationTape.Sums i n j ss gs) :
    Ring gs := by
  induction shape with
  | done => simp [Ring]
  | group _ _ _ ih => exact Ring.append (chain_ring _ _ _ _) ih

theorem perm_ring {α} [DecidableEq α] {xs ys : List α} {i b}
    (hit : PermutationTape.build xs ys i = some b) : Ring b.gates := by
  rcases PermutationTape.shape hit with ⟨_,e⟩|⟨_,_,_,_,e,shape,_⟩
  · simp [Ring,e]
  rw [e]
  refine Ring.append ?_ (sums_ring shape)
  intro g mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  trivial

theorem choice_ring {ns i b} (hit : ChoiceTape.build ns i = some b) : Ring b.gates := by
  intro g mem
  obtain ⟨_,_,_,_,rfl,_⟩ := (ChoiceTape.row_shape hit).1 g mem
  trivial

theorem rings {i ss gs term draft} (origin : PlanTree.Placement i ss gs term draft) :
    Ring gs := by
  induction origin with
  | leaf _ h b => exact (choice_ring h).append (perm_ring b)
  | both _ _ l r => exact l.append r
  | bind _ _ ih => exact ih

variable {path src : String} {t : Target src path} {p : PlanTree.Program t.header}

structure Bounds (t : Target src path) : Prop where
  unchanged : Compare.compile t.program.tape = t.program.tape
  supported : Compare.supported t.program.tape
  limits : ProtectedSetup.Limits t.program.tape
  cap : GoldTrial.cap t.program.tape ≤ 2

theorem bounds (mixed : t.program = .mixed p) : Bounds t := by
  have made := t.origin
  rw [mixed,Applications.Starts] at made
  obtain ⟨_,shape,_⟩ := made
  have ring : Ring t.program.tape.gates := by rw [mixed]; exact rings shape
  have same := Compare.compile_ring (p:=t.program.tape) ring
  have decoded := t.decoded
  obtain ⟨_,_,_,_,slots,gates⟩ := TextRecord.decoded_layout decoded
  have ok : Compare.supported t.program.tape := by
    simp [Compare.supported,same,slots,gates,← t.rendered,decoded]
  refine ⟨same,ok,FlowBound.limits ok t.program.width,?_⟩
  apply Nat.le_trans (RetainedBound.cap_le_expanded ..)
  apply Nat.le_trans (FirstFailure.cap_le ..)
  have le : Bridge.bits (Compare.compile t.program.tape).width
      (ForwardSweep.chosen .expanded (Compare.compile t.program.tape)) ≤ 512 := by
    apply Bridge.bits_least.mpr
    intro g _
    rw [same,t.program.width]
    cases g <;> simp [Bridge.exponent]
  omega

-- A nonzero cap needs the lowerer's actual layout to round-trip,
-- including its packed suffix, slot, gate and serialization limits.
def Ready (t : Target src path) (mode : Mode) : Prop :=
  mode = .plain ∨ GoldTrial.cap t.program.tape = 0 ∨
    let q := LimbCompiler.layout t.text t.program.tape
    TextRecord.decodePlan (Compare.render q) = some q

theorem available_tape {text : String} {tape : Plan}
    (decoded : TextRecord.decodePlan text = some tape)
    (ok : Compare.supported tape) (size : ProtectedSetup.Limits tape)
    (same : Compare.compile tape = tape) (mode : Mode) :
    GoldLFSearch.Available mode text ↔
      mode = .plain ∨ GoldTrial.cap tape = 0 ∨
        let q := LimbCompiler.layout text tape
        TextRecord.decodePlan (Compare.render q) = some q := by
  cases mode with
  | plain =>
    obtain ⟨_,eq⟩ := GoldLFSearch.plain_source decoded ok size
    simp [GoldLFSearch.Available,eq]
  | padded =>
    rw [GoldLFSearch.Available,Option.isSome_iff_exists]
    by_cases zero : GoldTrial.cap tape = 0
    · obtain ⟨r,found,_⟩ := GoldRelative.native_route decoded
        ⟨ok,size,zero⟩ .padded
      exact iff_of_true ⟨r,found⟩ (.inr (.inl zero))
    rw [GoldAdmission.select_positive_iff decoded (Nat.pos_of_ne_zero zero)]
    simp [ok,same,zero]

theorem available (mixed : t.program = .mixed p) (mode : Mode) :
    GoldLFSearch.Available mode t.text ↔ Ready t mode := by
  have b := bounds mixed
  exact available_tape t.decoded b.supported b.limits b.unchanged mode

variable (built : target src path = some t) (mixed : t.program = .mixed p)
include built mixed

theorem search_iff (hash : Suite) (mode : Mode) :
    (∃ job, GoldLFSearch.writer hash mode (.file path src.toUTF8) = .ok job) ↔
      Ready t mode := by
  obtain ⟨solution,ok,same,_⟩ := LFRelativeSearch.mixed_solved built mixed
  have text : solution.t.text = t.text := congrArg LFRelativeRoute.Selection.text same
  rw [GoldLFSearch.file_ready_iff (GoldSpine.bounded_source t)]
  simp [ok,text,available mixed]

theorem graph_iff (hash : Suite) (mode : Mode) (graph : ByteArray) :
    (∃ job, GoldLFAdmission.writer hash 256 mode (.file path src.toUTF8) graph = .ok job) ↔
    (∃ text full, GoldLFAdmission.project (.file path src.toUTF8) graph = some (text,full)) ∧
      Ready t mode := by
  unfold GoldLFAdmission.writer
  cases hit : GoldLFAdmission.project (.file path src.toUTF8) graph with
  | none => simp
  | some pair =>
    obtain ⟨text,full⟩ := pair
    change GoldRelative.project path src.toUTF8 graph = some (text,full) at hit
    have raw := GoldSpine.bounded_source t
    obtain ⟨_,dag,bytes,_,_,sel,rfl,rec⟩ := GoldRelative.project_iff.mp hit
    obtain rfl := Option.some.inj ((GoldSpine.decode_iff.mpr raw).symm.trans
      (GoldSpine.decode_iff.mpr bytes))
    cases Option.some.inj (sel.symm.trans (LFRelativeRoute.legacy_iff.mpr built))
    obtain ⟨ws,proj⟩ := GoldRelative.projected (LFRelativeRoute.legacy_iff.mpr built) rec
    change GoldSpine.Projection dag full t ws at proj
    rw [proj.spelling]
    refine Iff.trans ?_ (and_iff_right ⟨_,_,rfl⟩).symm
    exact (GoldLFSearch.admitted_iff t.decoded proj.checked hash mode).trans (available mixed mode)

structure Prepared (path src : String) (hash : Suite) (mode : Mode) : Prop where
  search : ∃ job, GoldLFSearch.writer hash mode (.file path src.toUTF8) = .ok job
  graph : ∀ dag, (∃ job, GoldLFAdmission.writer hash 256 mode (.file path src.toUTF8) dag = .ok job) ↔
    ∃ text full, GoldLFAdmission.project (.file path src.toUTF8) dag = some (text,full)

theorem prepared (hash : Suite) {mode : Mode} (ok : Ready t mode) : Prepared path src hash mode :=
  ⟨(search_iff built mixed hash mode).mpr ok,
    fun dag => (graph_iff built mixed hash mode dag).trans (and_iff_left ok)⟩

theorem plain (hash : Suite) : Prepared path src hash .plain :=
  prepared built mixed hash (.inl rfl)

#print axioms bounds
#print axioms search_iff
#print axioms graph_iff
#print axioms plain
end No.IndexedAdmission

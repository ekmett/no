import GoldOpenLawSound
import ChoiceAdmission

/- Every physical row chooses a single catalog member. The width bound
   follows from the producer's shared work allowance, independently of
   the total number of callers obtainable by combining different rows. -/
namespace No.GoldOpenLaw
set_option autoImplicit false
open OpenLaw
open EventText.ModuleSnapshot (Snapshot)
open NativeFri (Suite)
open GoldProtocol (Mode)

private theorem schedule_bound {q : Request} {s : Service q} {d n a fuel m left}
    (hit : schedule (OpenLawRoute.supply s) d n a fuel = some (m,left)) :
    ∀ k ∈ m.bases, k ≤ fuel := by
  induction d,n,a,fuel using schedule.induct generalizing m left with
  | case1 | case2 | case7 =>
    rw [schedule] at hit <;> first | contradiction | assumption
  | case3 => cases hit; simp [Menu.bases]
  | case4 _ _ _ _ l r | case5 _ _ _ _ _ _ l r =>
    rw [schedule] at hit
    obtain ⟨⟨x,i⟩,one,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨y,j⟩,two,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    intro k mem
    have less := (schedule_ok one).1
    rcases List.mem_append.mp mem with h | h
    · exact Nat.le_succ_of_le (l one k h)
    · exact Nat.le_succ_of_le (Nat.le_trans (r _ two k h) (Nat.le_of_lt less))
  | case6 _ _ _ no =>
    rw [schedule.eq_6 _ _ _ _ no] at hit
    obtain ⟨⟨⟨c,k⟩,spent⟩,supplied,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    simp only [OpenLawRoute.supply,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Subtype.mk.injEq] at supplied
    obtain ⟨⟨v,ok⟩,_,same⟩ := supplied
    change v = _ at same
    subst v
    have small := catalog_bounded ok
    unfold Catalog.menu
    split
    · contradiction
    · simp [Menu.bases]
    · rename_i _ _ _ shape
      rw [shape] at small
      simp only [Menu.bases,List.mem_singleton]
      rintro _ rfl
      exact Nat.le_succ_of_le small

private theorem plan_bound {src : EventText.ModuleSource.Source} {c : Constraints src} {r : Recipe c}
    (built : plan c (OpenLawRoute.supply c.frame) = some r) :
    ∀ n ∈ r.menu.bases, n ≤ Eliminators.Signature.revealLimit := by
  unfold plan at built
  obtain ⟨⟨⟨m,left⟩,scheduled⟩,_,rest⟩ := Option.bind_eq_some_iff.mp built
  dsimp only at rest
  split at rest <;> cases rest
  exact schedule_bound scheduled

variable {snap : Snapshot} (p : Plan snap)

theorem Plan.row_bound : ∀ n ∈ p.service.recipe.menu.bases,
    n ≤ Eliminators.Signature.revealLimit := plan_bound p.service.built

theorem Plan.bounds :
    Compare.supported p.target.tape ∧ ProtectedSetup.Limits p.target.tape ∧
      GoldTrial.cap p.target.tape = 0 := by
  let t := p.target
  have shape : t.tape.width = 256 ∧ t.tape.slots = t.block.slots ++ trailer snap ∧
      t.tape.gates = t.block.gates := by rw [t.layout]; exact ⟨rfl,rfl,rfl⟩
  obtain ⟨width,slots,gates⟩ := shape
  obtain ⟨_,bind,range,_⟩ := Record.check_iff.mp t.first_checked
  obtain ⟨simple,_,cap⟩ := ChoiceTape.admission t.built slots gates width
    (Record.prepare_iff.mpr ⟨bind,range⟩) t.first_checked
  have supported := FlowBound.supported (p:=t.tape) simple (by rw [← t.rendered]; exact t.decoded)
  exact ⟨supported,FlowBound.limits supported width,cap.mpr
    (fun n hit => Nat.le_trans (p.row_bound n hit) (by decide))⟩

theorem Plan.native (mode : Mode) :
    ∃ r, GoldAdmission.select mode p.target.text = some r ∧ r.lowered = false :=
  GoldRelative.native_route p.target.decoded p.bounds mode

theorem Plan.original (mode : Mode) : p.statement mode = some p.target.text := by
  obtain ⟨r,sel,same⟩ := p.native mode
  simp [statement,sel,r.native same]

theorem Plan.ready (hash : Suite) (mode : Mode) (request : Option ByteArray) :
    (∃ job, p.writer hash mode request = .ok job) ↔ (p.assignment request).isSome := by
  rw [p.ready_iff]
  have available : GoldLFSearch.Available mode p.target.text := by
    cases mode with
    | plain =>
      obtain ⟨_,hit⟩ := GoldLFSearch.plain_source p.target.decoded p.bounds.1 p.bounds.2.1
      simp [GoldLFSearch.Available,hit]
    | padded =>
      obtain ⟨_,hit,_⟩ := p.native .padded
      simp [GoldLFSearch.Available,hit]
  simp [available]

theorem Plan.first_ready (hash : Suite) (mode : Mode) :
    ∃ job, p.writer hash mode none = .ok job :=
  (p.ready hash mode none).mpr rfl


-- A graph job needs exactly a bounded original file, its checked open
-- equations and membership of that caller in this source's catalog.
theorem Plan.graph_ready_iff (hash : Suite) (mode : Mode) (graph : ByteArray) :
    (∃ job, p.writer hash mode (some graph) = .ok job) ↔
      ∃ dag, GoldSpine.Original graph dag ∧
        ∃ r : Reading p.service.laws.request dag,
          OpenLaw.read p.service.laws.request dag = some r ∧
            ∃ words, p.target.decode words = some r.raw.term := by
  rw [p.ready,Option.isSome_iff_exists]
  constructor
  · rintro ⟨ws,hit⟩
    obtain ⟨dag,original,r,checked,same⟩ := p.graph_iff.mp hit
    exact ⟨dag,original,r,checked,ws,same⟩
  · rintro ⟨dag,original,r,checked,ws,same⟩
    exact ⟨ws,p.graph_iff.mpr ⟨dag,original,r,checked,same⟩⟩

#print axioms Plan.graph_ready_iff
#print axioms Plan.row_bound
#print axioms Plan.bounds
#print axioms Plan.original
#print axioms Plan.ready
#print axioms Plan.first_ready
end No.GoldOpenLaw

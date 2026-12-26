import SimulationBranch
import ReleaseSupport

/- One public simulation, retaining both programs' logs and results.
   The populations below state the laws. A single draw needs only the
   indicated function on a label tape and a background oracle, followed
   on success by its selected continuation. -/
namespace No.SimulationRelease
open Encoding NativeCalls
open ProtectedPrefix (Prefix field outside)
open ProtectedOracle (parents)
open ProtectedSetup (Chosen script)
open OrdinaryPrivacy (Setup)
open SaltedBatch (Word Key)
open SimulationStep (trees table words reductions)
open SingleRelease (Source Space Index Observation)
open DependentMixture (mix)

variable {P : Record.Plan} {p : Prefix} {A B : Type}

-- The public selector determines the type of the remaining tape.
abbrev Selected (P : Record.Plan) := Σ sel : NativeProjection.Selection,
  {u : LinkedComplete.Field sel // Chosen P sel u}

inductive Request (I : Type) (input : I → Type) (A : Type) where
  | done (result : A)
  | draw (i : I) (send : List Word → input i → A)

abbrev Action (d : Setup p P) (A : Type) := Request (Selected P)
  (fun s => SimulationTape.Tape (script d.plan.limits s.2.property)) A

def Action.map {d : Setup p P} (f : A → B) : Action d A → Action d B
  | .done result => .done (f result)
  | .draw s send => .draw s fun salt t => f (send salt t)

noncomputable def Action.law {d : Setup p P} : Action d A → List A
  | .done result => [result]
  | .draw s send => (words P).flatMap fun salt =>
    (SimulationTape.population (script d.plan.limits s.2.property)).map (send salt)

theorem Action.map_law {d : Setup p P} (f : A → B) (x : Action d A) :
    (x.map f).law = x.law.map f := by
  cases x <;> simp only [map,law,List.map_cons,List.map_nil,List.map_flatMap,List.map_map,
    Function.comp_def]

abbrev World := List Word × SaltedOracle.Oracle

variable (d : Setup p P) {n : Nat} (observe : ProtectedPrivacy.Observer A n)

-- An early refusal still invokes the observer on the background.
-- Only a selected branch consumes salts and the field-dependent tape.
private def start (labels : SaltedBatch.Salts) (bg : SaltedOracle.Oracle)
    (roots : SaltedBatch.Schedule.Roots) : Action d A :=
  let bits := roots[0]?.getD 0
  match field p P bits with
  | none => .done ((observe none).run bg)
  | some sel =>
    match h : outside p P sel bits (roots[1]?.getD 0) (roots[2]?.getD 0) with
    | none => .done ((observe none).run bg)
    | some _ =>
      let ok := ProtectedSetup.accepted p h
      .draw ⟨_,_,ok⟩ (SimulationBranch.one d observe labels bg ok roots)

def prepare (w : World) : Action d A :=
  let labels := table P w.1
  start d observe labels w.2 ((reductions (parents p) labels P).map Prod.fst)

def World.read (P : Record.Plan) (w : World) : SaltedOracle.Tape := (table P w.1,w.2)

theorem prepare_perm (w : World) :
    (prepare d observe w).law.Perm (OrdinaryPrivacy.modelAt d observe (w.read P)) := by
  simp only [prepare,SimulationStep.roots_eq]
  simp only [start,OrdinaryPrivacy.modelAt,OrdinaryPrivacy.select,OrdinaryPrivacy.point,
    OrdinaryPrivacy.atRoots,World.read,ProtectedCausal.base,trees]
  cases choice : field p P (((trees P).roots (table P w.1) (parents p))[0]?.getD 0)
  · exact List.Perm.refl _
  rename_i sel
  dsimp only
  split <;> split
  · exact List.Perm.refl _
  · rename_i failed _ hit
    cases failed.symm.trans hit
  · rename_i hit failed
    cases failed.symm.trans hit
  · rename_i u hit v also
    obtain rfl := Option.some.inj (hit.symm.trans also)
    exact SimulationBranch.branch_perm d observe _ _ (ProtectedSetup.accepted p hit)

noncomputable def worlds (P : Record.Plan) (ks : List Key) :=
  (words P).flatMap fun xs => (SaltedOracle.backgrounds ks).map (xs,·)

theorem population (P : Record.Plan) (ks : List Key) :
    (worlds P ks).map (World.read P) = SaltedOracle.population (trees P) ks := by
  rw [SaltedOracle.population,← SimulationStep.tables]
  simp only [worlds,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,World.read]

-- Equal multiplicities within each conditional branch preserve its
-- normalization, even when different fields give different lengths.
private theorem lift {I J : Type} {is : List I} (index : I → J)
    {f : I → List A} {g : J → List A} (eq : ∀ i, (f i).Perm (g (index i))) :
    (mix is f).Perm (mix (is.map index) g) := by
  simpa only [List.map_id] using
    SimulationStep.mixture is index f g id (by simpa only [List.map_id] using eq)

noncomputable def ordinary (ks : List Key) :=
  mix (worlds P ks) fun w => (prepare d observe w).law

theorem ordinary_perm (ks : List Key) :
    (ordinary d observe ks).Perm (OrdinaryPrivacy.model d observe ks) := by
  unfold ordinary OrdinaryPrivacy.model
  rw [← population]
  exact lift (World.read P) (prepare_perm d observe)

variable (post : RawPrivacy.Observer A) (budget : Nat)

def raw (w : World) : Action d (RawPrivacy.Result A) :=
  prepare d (RawPrivacy.compile p P post budget) w

theorem raw_perm (ks : List Key) :
    (mix (worlds P ks) fun w => (raw d post budget w).law).Perm
      (RawPrivacy.model d post budget ks) :=
  ordinary_perm d (RawPrivacy.compile p P post budget) ks

variable (before : Program B) (after : List Entry × B → RawPrivacy.Observer A)

-- Carry the actual earlier transcript into the continuation, including
-- when the simulation has no frame to supply.
def run (w : World) : Action d (Observation B A) :=
  let first := before.run p.hash
  (raw d (after first) budget w).map (first,·)

variable (c : Source P) (s : Space P)

noncomputable def fiber (i : Index) :=
  mix (worlds P (s.keys i.2)) fun w => (run (c.setup i) budget before after w).law

theorem fiber_perm (i : Index) :
    (fiber budget before after c s i).Perm (SingleRelease.model c s i before after budget) := by
  let first := before.run (c.start i).hash
  let f := fun w => (raw (c.setup i) (after first) budget w).law
  let g := fun w => (run (c.setup i) budget before after w).law
  have eq (w : World) : (g w).Perm ((f w).map (first,·)) :=
    List.Perm.of_eq (Action.map_law _ _)
  have same := SimulationStep.mixture (worlds P (s.keys i.2)) id g f (first,·) eq
  rw [List.map_id] at same
  exact same.trans ((raw_perm (c.setup i) (after first) budget (s.keys i.2)).map (first,·))

noncomputable def ideal := mix s.indices (fiber budget before after c s)

theorem ideal_perm :
    (ideal budget before after c s).Perm (SingleRelease.ideal c s before after budget) := by
  have h := lift (is := s.indices) (g := fun i => SingleRelease.model c s i before after budget)
    id (fiber_perm budget before after c s)
  rw [List.map_id] at h
  exact h

open SingleRelease (Allocated Conclusion Stable Original Verified real)
set_option exponentiation.threshold 520

variable {before after} (history : List Bytes) (f : RawManifest.Profile before after)

-- The same source witness and installed-suite verification conclusions
-- as SingleRelease, now with the one-tape observer on the right.
def Bound :=
  ∀ xs, Record.check P xs = true → ∃ r : OrdinaryPrivacy.RecordInput P,
    Original r xs ∧ Verified c s (pre:=before) history r ∧
    0 < (real c s before after r).length ∧ 0 < (ideal f.N before after c s).length ∧
    LateMask.Close 1 (3*2^254 + 2^256*f.N + 2^256*(f.Q + history.length))
      (real c s before after r) (ideal f.N before after c s)

theorem transfer (law : Conclusion c s history f) : Bound c s history f := by
  intro xs valid
  obtain ⟨r,source,verified,live,pos,near⟩ := law.2.2.2 xs valid
  have same := ideal_perm f.N before after c s
  exact ⟨r,source,verified,live,same.length_eq.symm ▸ pos,FrameView.permute near same.symm⟩

/-- Use an independently proved budget. Neither the support nor the
    manifest is needed to run an individual continuation. -/
theorem complete :
    ∃ L s, Allocated c s (f.support ++ PublicSupport.addresses L) (max f.W L) ∧
      Conclusion c s history f ∧ Stable c s before after ∧ Bound c s history f := by
  obtain ⟨L,s,ok,law,stable⟩ := SingleRelease.complete c history f
  exact ⟨L,s,ok,law,stable,transfer c s history f law⟩

/-- Specialize the bound to the symbolic profile of the two programs
    in the finite single-release experiment. -/
theorem finite (before : Program B) (after : List Entry × B → RawPrivacy.Observer A) :
    let profile := RawManifest.plan before after
    ∃ L s, Allocated c s (profile.support ++ PublicSupport.addresses L) (max profile.W L) ∧
      Conclusion c s history profile ∧ Stable c s before after ∧ Bound c s history profile :=
  complete c history (RawManifest.plan before after)

#print axioms prepare_perm
#print axioms ordinary_perm
#print axioms raw_perm
#print axioms fiber_perm
#print axioms ideal_perm
#print axioms transfer
#print axioms complete
#print axioms finite
end No.SimulationRelease

import SimulationRelease
import SimulationBackground
import SimulationCoverage

/- Deferred background reads for one complete release. The branch
   population may depend on the selected field. Weight each label and
   each outer index as in the original finite experiment. -/
namespace No.SimulationDemand
open Distance (count)
open DependentMixture (mix pad width)
open LateMask (Close)
set_option exponentiation.threshold 520

variable {A B I X Y Q : Type} {n : Nat}

private theorem sum (a b : Nat) (is : List I) (f g : I → List A) (event : A → Prop)
    (eq : ∀ i ∈ is, a * count (f i) event = b * count (g i) event) :
    a * count (is.flatMap f) event = b * count (is.flatMap g) event := by
  induction is with
  | nil => simp [count,Distance.total]
  | cons i is ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp eq
    rw [List.flatMap_cons,List.flatMap_cons,Proximity.count_append,Proximity.count_append,
      Nat.mul_add,Nat.mul_add,first,ih rest]

private def pairs (is : List I) (xs : List X) := is.flatMap fun i => xs.map (i,·)

private theorem size (is : List I) (xs : List X) :
    (pairs is xs).length = is.length * xs.length := by
  simp [pairs,List.length_flatMap,List.map_const',List.sum_replicate_nat]

-- For one label, move the background to the inner loop. Each background
-- sees the same number of observer programs, even on selector failure.
private theorem row (is : List I) (xs : List X) (qs : I → List Q)
    (f : Q → X → A) (i : I) (hi : i ∈ is) (event : A → Prop) :
    let read := fun z : I × X => (qs z.1).map fun q => f q z.2
    let w := width (pairs is xs) read
    (qs i).length * count ((xs.map (i,·)).flatMap fun z => pad w (read z)) event =
      w * count ((qs i).flatMap fun q => xs.map (f q)) event := by
  intro read w
  have swap := MaskedView.swap (qs i) xs f
  have e := (swap.filter (fun a => @decide (event a) (Classical.propDecidable _))).length_eq
  rw [Distance.filter_count,Distance.filter_count] at e
  rw [e,List.flatMap_map]
  apply sum
  intro x hx
  have z : (i,x) ∈ pairs is xs :=
    List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨x,hx,rfl⟩⟩
  have h := (DependentMixture.fiber read z).2 event
  simp only [read,List.length_map] at h
  rw [Nat.mul_comm]
  exact h

-- A zero error budget allows the outer mixture to combine exact laws.
private theorem product (is : List I) (xs : List X) (ys : List Y)
    (qs : I → List Q) (f : Q → X → A) (g : Q → Y → A)
    (live : ∀ i, 0 < (qs i).length)
    (eq : ∀ i, ∀ q ∈ qs i, ∀ event,
      ys.length * count (xs.map (f q)) event = xs.length * count (ys.map (g q)) event) :
    Close 1 0
      (mix (pairs is xs) fun z => (qs z.1).map fun q => f q z.2)
      (mix (pairs is ys) fun z => (qs z.1).map fun q => g q z.2) := by
  intro event
  simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
  apply Nat.le_of_eq
  apply congrArg (LateMask.B * ·)
  rw [DependentMixture.size,DependentMixture.size,size,size,Nat.mul_assoc is.length,
    Nat.mul_assoc is.length,Nat.mul_assoc is.length,Nat.mul_assoc is.length]
  apply congrArg (is.length * ·)
  unfold mix
  rw [pairs,pairs,List.flatMap_assoc,List.flatMap_assoc]
  apply sum
  intro i hi
  have lhs := row is xs qs f i hi event
  have rhs := row is ys qs g i hi event
  dsimp only [pairs] at lhs rhs
  have mid := sum ys.length xs.length (qs i) (fun q => xs.map (f q)) (fun q => ys.map (g q))
    event (fun q h => eq i q h event)
  apply Nat.eq_of_mul_eq_mul_left (live i)
  rw [Nat.mul_left_comm (qs i).length, Nat.mul_left_comm (qs i).length, lhs, rhs]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at mid ⊢
  grind

open Encoding (Bytes)
open NativeCalls (Program Entry)
open ProtectedPrefix (Prefix field outside)
open ProtectedOracle (parents)
open SaltedBatch (Key Word Schedule)
open SimulationRelease (Action)
open SimulationStep (table words reductions)
open SimulationBackground (seeds)
open SingleRelease (Source Space Index Observation)

variable {P : Record.Plan} {p : Prefix} (d : OrdinaryPrivacy.Setup p P)
    (observe : ProtectedPrivacy.Observer A n)

private def branch (labels : SaltedBatch.Salts) (roots : Schedule.Roots) :
    Action d (Schedule.Reads A n) :=
  let bits := roots[0]?.getD 0
  match field p P bits with
  | none => .done (observe none)
  | some sel =>
    match h : outside p P sel bits (roots[1]?.getD 0) (roots[2]?.getD 0) with
    | none => .done (observe none)
    | some _ =>
      let ok := ProtectedSetup.accepted p h
      .draw ⟨_,_,ok⟩ (SimulationBranch.requests d observe labels ok roots)

private def requests (xs : List Word) :=
  let labels := table P xs
  branch d observe labels ((reductions (parents p) labels P).map Prod.fst)

abbrev World := List Word × (Nat → Word)

def prepare (w : World) : Action d A :=
  (requests d observe w.1).map fun q => SimulationBackground.run q w.2

variable (budget : Nat) (before : Program B)
    (after : List Entry × B → RawPrivacy.Observer A)

def run (w : World) : Action d (Observation B A) :=
  let first := before.run p.hash
  (prepare d (RawPrivacy.compile p P (after first) budget) w).map (first,·)

-- The supported key list has no role in execution. Agreement on the
-- bounded draw prefix gives the same continuation on every branch.
theorem prefix_eq (labels : List Word) (draw other : Nat → Word)
    (same : ∀ j < budget, draw j = other j) :
    run d budget before after (labels,draw) = run d budget before after (labels,other) := by
  have eq (q : Schedule.Reads (RawPrivacy.Result A) budget) :
      SimulationBackground.run q draw = SimulationBackground.run q other := by
    obtain ⟨a,b⟩ := SimulationBackground.work q draw
    unfold SimulationBackground.run
    rw [SimulationBackground.prefix_eq q draw other fun j h =>
      same j (Nat.lt_of_lt_of_le h (Nat.le_trans a b))]
  simp only [run,prepare,eq]

variable (c : Source P) (s : Space P)

noncomputable def fiber (i : Index) :=
  mix (pairs (words P) (seeds budget)) fun w => (run (c.setup i) budget before after w).law

noncomputable def ideal := mix s.indices (fiber budget before after c)

private theorem replay (xs : List Word) (bg : SaltedOracle.Oracle) :
    ((requests d observe xs).map fun q => q.run bg) =
      SimulationRelease.prepare d observe (xs,bg) := by
  simp only [requests,SimulationRelease.prepare,branch,SimulationRelease.start]
  generalize (reductions (parents p) (table P xs) P).map Prod.fst = roots
  cases field p P (roots[0]?.getD 0)
  · rfl
  dsimp only
  split <;> split
  · rfl
  · rename_i failed _ hit
    cases failed.symm.trans hit
  · rename_i hit failed
    cases failed.symm.trans hit
  · rename_i u h v h'
    obtain rfl := Option.some.inj (h.symm.trans h')
    dsimp only [SimulationRelease.Action.map]
    congr 1
    funext salt t
    exact SimulationBranch.requests_run ..

private theorem supported {ks : List Key} (h : OrdinaryPrivacy.Supported observe ks)
    (xs : List Word) (q : Schedule.Reads A n) (hit : q ∈ (requests d observe xs).law) :
    OrdinaryPrivacy.queries q ⊆ ks := by
  unfold requests branch at hit
  dsimp only at hit
  split at hit
  · simp only [SimulationRelease.Action.law,List.mem_singleton] at hit
    exact hit ▸ h none (by simp)
  · split at hit
    · simp only [SimulationRelease.Action.law,List.mem_singleton] at hit
      exact hit ▸ h none (by simp)
    · obtain ⟨salt,_,rest⟩ := List.mem_flatMap.mp hit
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp rest
      obtain ⟨v,short,inc⟩ := SimulationBranch.requests_subset d observe _ _ _ salt t
      exact List.Subset.trans inc (h v short)

private theorem words_live (P : Record.Plan) : 0 < (words P).length := by
  rw [words,Sampling.total,List.length_finRange]
  exact Nat.pow_pos (Nat.two_pow_pos _)

private theorem live (a : Action d A) : 0 < a.law.length := by
  cases a with
  | done => exact Nat.zero_lt_succ _
  | draw s _ =>
    obtain ⟨sel,u,ok⟩ := s
    apply SaltedBatch.Schedule.positive_flat (words_live P)
    intro _
    rw [List.length_map]
    have enough := (ProtectedPrivacy.run p d.plan.limits ok).c.positive.2
    have eq := (SimulationTape.exact (ProtectedSetup.script d.plan.limits ok)).length_eq
    rw [List.length_map] at eq
    rw [eq]
    exact enough

private theorem paired_live (is : List I) (xs : List X) (li : 0 < is.length) (lx : 0 < xs.length) :
    0 < (pairs is xs).length := by
  rw [size]
  exact Nat.mul_pos li lx

theorem fiber_live (i : Index) :
    0 < (fiber budget before after c i).length ∧
    0 < (SimulationRelease.fiber budget before after c s i).length := by
  have bg : 0 < (SaltedOracle.backgrounds (s.keys i.2)).length := by
    rw [SaltedOracle.background_length]
    exact Nat.pow_pos (Nat.two_pow_pos _)
  constructor
  · exact DependentMixture.positive
      (paired_live _ _ (words_live P) (SimulationBackground.live budget))
      (fun w _ => live (c.setup i) _)
  · exact DependentMixture.positive (paired_live _ _ (words_live P) bg)
      (fun w _ => live (c.setup i) _)

private theorem distribution (i : Index)
    (nd : (s.keys i.2).Nodup)
    (covered : OrdinaryPrivacy.Supported
      (RawPrivacy.compile (c.start i) P (after (before.run (c.start i).hash)) budget)
        (s.keys i.2)) :
    Close 1 0 (fiber budget before after c i)
      (SimulationRelease.fiber budget before after c s i) := by
  let first := before.run (c.start i).hash
  let obs := RawPrivacy.compile (c.start i) P (after first) budget
  let action := requests (c.setup i) obs
  let post := fun a : RawPrivacy.Result A => (first,a)
  let f (q : Schedule.Reads (RawPrivacy.Result A) budget) b := post (SimulationBackground.run q b)
  let g (q : Schedule.Reads (RawPrivacy.Result A) budget) b := post (q.run b)
  have new (w : World) : (run (c.setup i) budget before after w).law =
      (action w.1).law.map (fun q => f q w.2) := by
    simp only [run,prepare,SimulationRelease.Action.map_law,List.map_map]
    rfl
  have old (w : SimulationRelease.World) :
      (SimulationRelease.run (c.setup i) budget before after w).law =
        (action w.1).law.map (fun q => g q w.2) := by
    change ((SimulationRelease.prepare (c.setup i) obs (w.1,w.2)).map post).law = _
    rw [← replay,SimulationRelease.Action.map_law,SimulationRelease.Action.map_law,List.map_map]
    rfl
  simp only [fiber,SimulationRelease.fiber,new,old]
  apply product (words P) (seeds budget) (SaltedOracle.backgrounds (s.keys i.2))
    (fun xs => (action xs).law) f g (fun _ => live _ _)
  intro xs q hit event
  have incl := supported (c.setup i) obs covered xs q hit
  have perm := (SimulationBackground.exact q _ nd incl).map post
  have eq := (perm.filter (fun z => @decide (event z) (Classical.propDecidable _))).length_eq
  rw [Distance.filter_count,Distance.filter_count,Proximity.count_map,Proximity.count_map,
    ProtectedCounts.count_copies,ProtectedCounts.count_copies,Proximity.count_map,
    Proximity.count_map] at eq
  rw [Proximity.count_map,Proximity.count_map]
  exact eq

open SingleRelease (Allocated Logs Original Verified real Conclusion Stable)
variable {before after} (history : List Bytes) (f : RawManifest.Profile before after)

theorem ideal_live : 0 < (ideal budget before after c s).length :=
  DependentMixture.positive s.live (fun i _ => (fiber_live budget before after c s i).1)

private theorem normalized {as bs : List A} (h : Close 1 0 as bs) (event : A → Prop) :
    bs.length * count as event = as.length * count bs event := by
  have one := h event
  have two := h.symm event
  simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at one two
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.le_antisymm one two)

-- The populations can differ in size. Every event on the joint result
-- has the same probability with either source of background words.
theorem ideal_eq {a k} (ok : Allocated c s a k) (logs : Logs f s)
    (event : Observation B A → Prop) :
    let lazy := ideal f.N before after c s
    let full := SimulationRelease.ideal f.N before after c s
    full.length * count lazy event = lazy.length * count full event := by
  apply normalized _ event
  apply DependentMixture.combine s.indices _ _ (fun i _ => fiber_live f.N before after c s i)
  intro i hi
  apply distribution f.N before after c s i
  · exact (ok.table _ (s.nonce i hi)).1
  · exact SimulationCoverage.covered f ok hi logs

theorem replace {r u v : List A} {e : Nat} (live : 0 < v.length)
    (near : Close 1 e r v)
    (eq : ∀ event, v.length * count u event = u.length * count v event) :
    Close 1 e r u := by
  intro event
  apply Nat.le_of_mul_le_mul_left _ live
  have h := Nat.mul_le_mul_left u.length (near event)
  rw [Nat.mul_add] at h ⊢
  have rescale : v.length * (LateMask.B * (r.length * count u event)) =
      u.length * (LateMask.B * (r.length * count v event)) := by
    calc
      _ = LateMask.B * r.length * (v.length * count u event) := by ac_rfl
      _ = _ := by rw [eq]; ac_rfl
  rw [rescale]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

def Bound :=
  ∀ xs, Record.check P xs = true → ∃ r : OrdinaryPrivacy.RecordInput P,
    Original r xs ∧ Verified c s (pre:=before) history r ∧
    0 < (real c s before after r).length ∧ 0 < (ideal f.N before after c s).length ∧
    Close 1 (3*2^254 + 2^256*f.N + 2^256*(f.Q + history.length))
      (real c s before after r) (ideal f.N before after c s)

theorem transfer {a k} (ok : Allocated c s a k) (law : Conclusion c s history f) :
    Bound c s history f := by
  intro xs valid
  obtain ⟨r,source,verified,live,pos,near⟩ := SimulationRelease.transfer c s history f law xs valid
  exact ⟨r,source,verified,live,ideal_live _ c s,replace pos near (ideal_eq c s f ok law.2.1)⟩

theorem complete :
    ∃ L s, Allocated c s (f.support ++ PublicSupport.addresses L) (max f.W L) ∧
      Conclusion c s history f ∧ Stable c s before after ∧ Bound c s history f := by
  obtain ⟨L,s,ok,law,stable⟩ := SingleRelease.complete c history f
  exact ⟨L,s,ok,law,stable,transfer c s history f ok law⟩

theorem finite (before : Program B) (after : List Entry × B → RawPrivacy.Observer A) :
    let profile := RawManifest.plan before after
    ∃ L s, Allocated c s (profile.support ++ PublicSupport.addresses L) (max profile.W L) ∧
      Conclusion c s history profile ∧ Stable c s before after ∧ Bound c s history profile :=
  complete c history (RawManifest.plan before after)

#print axioms prefix_eq
#print axioms ideal_eq
#print axioms transfer
#print axioms complete
#print axioms finite
end No.SimulationDemand

import MixedMethod

/- Open a checked definition once at a demanded application. A body
   checked in the global signature is moved under the caller's actual
   lexical binders. The caller's fields retain their original grades. -/
namespace No.EventText.MixedReduct
open Index IndexEvents Usage
open Explicit (Raw)
open Eliminators (apps instantiate)

variable {h : Header} {dag : String} {g : Graph}
  {Γ : Context} {objects : List Ty} {slot : Nat} {body : Raw} {e : Proof}

def underRoles (ks : Roles) (e : Proof) := ks.foldr Proof.push e

structure Definition (objects : List Ty) (slot : Nat) (body : Raw) (e : Proof) : Prop where
  fixed : Eliminators.lift 1 0 body = body
  view : View [] body e
  checked : ∃ t, objects[slot]? = some t ∧ Index.verify objects t e

private structure Installed (Γ : Context) (slot : Nat) (body : Raw) (e : Proof) : Prop where
  read : View Γ.roles body (underRoles Γ.roles e)
  typed : ∃ t, Γ.lookup slot = some t ∧ Index.check Γ.objects t (underRoles Γ.roles e)
  scope : Γ.fitsTerm (underRoles Γ.roles e)
  unused : Footprint.Uses ((underRoles Γ.roles e).flow Γ.grades) Footprint.zero
  free : Γ.free slot

private theorem Definition.installed (d : Definition objects slot body e)
    (path : Extension ⟨[],objects,Index.signature objects⟩ Γ) : Installed Γ slot body e := by
  induction path with
  | here =>
    obtain ⟨t,hit,ok⟩ := d.checked
    simp only [Index.verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨_,fit⟩,checked⟩,paid⟩ := ok
    refine ⟨d.view,⟨t,by simpa [Context.lookup] using hit,checked⟩,fit,
      (Footprint.exhausts 0 _).mp paid,?_⟩
    intro n
    simpa using CaseFlow.lookup hit n
  | @obj ctx q a _ ih =>
    obtain ⟨t,hit,checked⟩ := ih.typed
    have view := ih.read.push .proof
    rw [d.fixed] at view
    refine ⟨view,⟨t,?_,Index.push_obj checked a⟩,?_,Proof.push_empty ih.unused _ _,?_⟩
    · simpa [Context.lookup,Nat.succ_add] using hit
    · simpa [Context.fitsTerm,Context.motives,Context.types,Context.indices,underRoles] using
        Proof.push_fits .proof ih.scope
    · intro n
      simp [Nat.succ_add,Index.use]
      exact ih.free _
  | @enter ctx k q ne _ ih =>
    obtain ⟨t,hit,checked⟩ := ih.typed
    have view := ih.read.push k
    rw [d.fixed] at view
    refine ⟨view,⟨_,?_,Index.push_other checked k ne⟩,?_,Proof.push_empty ih.unused _ _,?_⟩
    · unfold Context.lookup at hit ⊢
      simp [ne,hit]
    · have moved := Proof.push_fits k ih.scope
      cases k <;> simp_all only [Context.fitsTerm,Context.motives,Context.types,
        Context.indices,underRoles,List.foldr_cons,List.count_cons] <;>
        first | contradiction | simpa using moved
    · intro n
      simp [ne,Index.use]
      exact ih.free _

private theorem spine_origin {xs t u} (read : Spine g Γ slot xs t u) (empty : xs = []) :
    Γ.lookup slot = some t ∧ u = .skip := by
  cases read with
  | start hit => exact ⟨hit,rfl⟩
  | push => simp at empty

def replaceGlobal (ks : Roles) (e : Proof) : Proof → Option Proof :=
  fun _ => some (underRoles ks e)

private theorem Definition.openAt {env : Layout} {ctx gs}
    (graph : readGraph h dag = some g)
    (d : Definition objects slot body e)
    (path : Extension ⟨[],objects,Index.signature objects⟩ ⟨env.roles,ctx,gs⟩) :
    LocalAction g env (.atom (objectKey slot)) body (replaceGlobal env.roles e) ctx gs := by
  intro goal p _ rep ok fit
  have ready := d.installed path
  obtain ⟨a,decl,checked⟩ := ready.typed
  cases rep with
  | source exp read =>
    obtain ⟨hit,paid⟩ := spine_origin (from_graph (xs:=[]) graph ready.free read ok fit exp) rfl
    obtain rfl := Option.some.inj (decl.symm.trans hit)
    refine ⟨_,rfl,ready.read,checked,ready.scope,Simulates.of_eq ?_⟩
    rw [paid]
    exact ready.unused.run_eq .skip

def specializeDefinition (ks : Roles) (e : Proof) (vs : List Field) (rest : List Raw) :=
  (rest.map Demand.arg).reverse.foldr frame (applyFrom (replaceGlobal ks e) vs)

-- The initial action unfolds the global. Consume exactly the visible
-- binder prefix and return all residual applications to their frames.
theorem Definition.consume {env : Layout} {ctx gs b xs vs}
    (graph : readGraph h dag = some g)
    (d : Definition objects slot (closeLams xs.length b) e)
    (path : Extension ⟨[],objects,Index.signature objects⟩ ⟨env.roles,ctx,gs⟩)
    (read : Inputs env xs vs) (rest : List Raw) :
    LocalAction g env (apps (.atom (objectKey slot)) (xs ++ rest))
      (apps (instantiate xs.reverse 0 b) rest)
      (specializeDefinition env.roles e vs rest) ctx gs := by
  have active : ¬ MethodStep.inert false (.atom (objectKey slot)) := by
    simp [MethodStep.inert,objectKey]
  have hot : ¬ MethodStep.inert true (apps (.atom (objectKey slot)) xs) := by
    cases xs with
    | nil => exact active
    | cons x xs => exact MixedReduct.active xs active
  have head : LocalAction g env (apps (.atom (objectKey slot)) xs)
      (instantiate xs.reverse 0 b) (applyFrom (replaceGlobal env.roles e) vs) ctx gs :=
    consume_from graph read (fun _ => active) (d.openAt graph path)
  rw [show apps (.atom (objectKey slot)) (xs ++ rest) =
        Demand.plug (rest.map Demand.arg).reverse (apps (.atom (objectKey slot)) xs) by
        rw [Demand.plug_args]; simp [apps,List.foldl_append],
      ← Demand.plug_args (instantiate xs.reverse 0 b) rest]
  intro a p slots rep ok fit
  exact LocalAction.frames graph hot head (rest.map Demand.arg).reverse slots rep ok fit

theorem verified_definition {env : Layout} {b xs vs n rest fs t goal}
    (graph : readGraph h dag = some g)
    (d : Definition objects slot (closeLams xs.length b) e)
    (roles : bodyLayout n (layout objects) goal = some env)
    (read : Inputs env xs vs)
    (src : Represents g (closeLams n (Demand.plug fs
      (apps (.atom (objectKey slot)) (xs ++ rest)))) t)
    (ok : Index.verify objects goal t) :
    ∃ out, applyIn (specializeDefinition env.roles e vs rest) n fs t = some out ∧
      View [] (closeLams n (Demand.plug fs (apps (instantiate xs.reverse 0 b) rest))) out ∧
      Index.verify objects goal out ∧
      run (out.flow (Index.signature objects)) = run (t.flow (Index.signature objects)) := by
  have hot : ¬ MethodStep.inert true (apps (.atom (objectKey slot)) (xs ++ rest)) := by
    have base : ¬ MethodStep.inert false (.atom (objectKey slot)) := by
      simp [MethodStep.inert,objectKey]
    cases xs ++ rest with
    | nil => exact base
    | cons a ys => exact active ys base
  apply verified_local graph roles hot _ src ok
  intro ctx gs path
  exact d.consume graph path read rest

#print axioms verified_definition

#print axioms Definition.installed
#print axioms Definition.consume
end No.EventText.MixedReduct

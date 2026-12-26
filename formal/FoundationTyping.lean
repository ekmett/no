import RefinementSignature
import FoundationSamplesSound
import SubjectFlow

/- The family binds one function from the input atom to the output atom.
   Each leaf tests equality at the output. The erased evidence retains
   the shape of the sample tree. -/
namespace No.Foundation
set_option autoImplicit false
open EventText.Classes (foundationKeys)
open RefineSource (Request)
open ModuleClassDeclarations (Certificate)
open EventText.Subject.Replay (Has)
open Eliminators (Signature instantiate lift)
open Explicit (Raw)
open Usage (Flow run)

private theorem constant {s : Signature} {j : Nat} {t : Raw}
    (hit : s.globals j = some t) : Has s (.atom j) t .skip := by
  apply Has.spine
  simp [Signature.check,Signature.infer,hit,Signature.fit,Signature.agrees,
    Eliminators.Spine.ty,← Eliminators.serial_parallel [],Eliminators.serial]

private theorem action_sort {s : Signature} {a b : Nat}
    (domain : s.globals a = some .universe) (codomain : s.globals b = some .universe) :
    s.formed (.pi .one (.atom a) (.atom b)) = some .object := by
  simp [Signature.formed,Signature.shape,Signature.check,Signature.infer,domain,codomain,
    Signature.fit,Signature.agrees,Eliminators.Spine.ty,instantiate,Kernel.classify]

structure PairContext (σ : Signature) (k : Keys) (a b : Nat) : Prop where
  fuel : σ.fuel = 0
  domain : σ.globals a = some .universe
  codomain : σ.globals b = some .universe
  library : ∀ op, σ.globals (k.key op) = some (decl k op).1.1

def PairPoints (σ : Signature) (a b : Nat) (s : Samples Nat) :=
  ∀ xy ∈ s.pairs, σ.globals xy.1 = some (.atom a) ∧ σ.globals xy.2 = some (.atom b)

variable {σ : Signature} {k : Keys} {a b : Nat} {s : Samples Nat} {f : Raw}
  {i : Samples.Intro (s.map Raw.atom)}

private theorem predicate_body (ctx : PairContext σ k a b) (pts : PairPoints σ a b s) :
    Signature.Small {σ with locals := (.many,.pi .one (.atom a) (.atom b))::σ.locals}
      ((s.map Raw.atom).body k (.atom b) (.var 0)) := by
  induction s with
  | both l r ih il =>
    obtain ⟨left,right⟩ := List.forall_mem_append.mp pts
    exact .both (ih left) (il right)
  | leaf x y =>
    obtain ⟨input,output⟩ := pts (x,y) List.mem_cons_self
    have eq : σ.globals k.eq = some (decl k .eq).1.1 := ctx.library .eq
    dsimp only at input output
    apply Signature.Small.formed
    apply Signature.formed_of_check
    simp [Samples.map,Samples.body,Signature.check,Signature.infer,Signature.push,Signature.fit,
      Signature.agrees,ctx.codomain,input,output,eq,equal,decl,Quotient.expected,
      Eliminators.apps,Eliminators.Spine.ty,instantiate,Eliminators.read,lift,Eliminators.aliases,
      ctx.fuel,Eliminators.expose]
    rfl

private theorem leaf_sort (ctx : PairContext σ k a b) (i : Intro) {y : Nat}
    (output : σ.globals y = some (.atom b)) :
    σ.formed (i.proofTy k (.atom b) (.atom y)) = some .object := by
  have eq : σ.globals k.eq = some (decl k .eq).1.1 := ctx.library .eq
  unfold Intro.proofTy
  split <;> simp [Signature.formed,Signature.shape,Kernel.classify,transportTy,equal,
    Signature.check,Signature.infer,Signature.push,Signature.fit,Signature.agrees,
    ctx.codomain,output,eq,decl,Quotient.expected,Eliminators.apps,
    Eliminators.Spine.ty,instantiate,Eliminators.read,lift,Eliminators.aliases,ctx.fuel,Eliminators.expose]

-- The proof uses the same declaration context as the predicate.
-- Before pairing, establish both object sorts in that context.
private theorem evidence_tree (ctx : PairContext σ k a b) (pts : PairPoints σ a b s)
    (i : Samples.Intro (s.map Raw.atom)) :
    σ.Small (i.proofTy k (.atom b)) ∧
    Has σ (i.proof k (.atom b)) (i.proofTy k (.atom b)) i.proofFlow := by
  induction s with
  | leaf x y =>
    obtain ⟨church,bits⟩ := i
    change Bool at bits
    let branch := Intro.mk false bits
    have output : σ.globals y = some (.atom b) := (pts (x,y) List.mem_cons_self).2
    have checked := branch.checked_proof (k := k) (s := σ) (a := b) (y := y)
      (fun _ => ⟨ctx.codomain,output,ctx.library .refl⟩)
    rw [← ctx.fuel] at checked
    exact ⟨.formed (leaf_sort ctx branch output),.spine checked⟩
  | both l r ih il =>
    obtain ⟨church,bits⟩ := i
    obtain ⟨left,right⟩ := List.forall_mem_append.mp pts
    let lhs : Samples.Intro (l.map Raw.atom) := ⟨church,bits.1⟩
    let rhs : Samples.Intro (r.map Raw.atom) := ⟨church,bits.2⟩
    obtain ⟨la,lt⟩ := ih left lhs
    obtain ⟨ra,rt⟩ := il right rhs
    exact ⟨.both la ra,.pair lt rt⟩

theorem PairContext.goal (ctx : PairContext σ k a b) (pts : PairPoints σ a b s) :
    ∃ u, Has σ ((s.map Raw.atom).goalAt k (.atom a) (.atom b)).1 .universe u ∧ run u [] = some [] := by
  have sort := action_sort ctx.domain ctx.codomain
  have head := Has.productArg (constant (ctx.library .refine)) sort
  exact ⟨_,Has.familyArg head (.formed sort) (predicate_body ctx pts),rfl⟩

private theorem PairContext.evidence {p : Eliminators.Prefix}
    (ctx : PairContext σ k a b) (pts : PairPoints σ a b s) (env : σ.env = extend k p)
    (h : Samples.CorrectIntroAt (s := s) i k p a b f) (locals : Eliminators.Telescope) :
    Has {σ with locals} (i.proof k (.atom b))
      (.app ((s.map Raw.atom).predicate k (.atom b)) f) i.proofFlow := by
  have localCtx : PairContext {σ with locals} k a b :=
    ⟨ctx.fuel,ctx.domain,ctx.codomain,ctx.library⟩
  have typed := (evidence_tree localCtx pts i).2
  refine .convert typed ⟨_,.refl,?_⟩
  change Eliminators.Forward σ.env _ _
  rw [env]
  exact h.obligation

private theorem pred_lift (s : Samples Nat) (k : Keys) (a d n : Nat) :
    lift n d ((s.map Raw.atom).predicate k (.atom a)) = (s.map Raw.atom).predicate k (.atom a) :=
  Eliminators.lift_fixed ((Samples.predicate_closed s k a).mono (Nat.zero_le _)).no_bound

private theorem pred_subst (s : Samples Nat) (k : Keys) (a d : Nat) (vs : List Raw) :
    instantiate vs d ((s.map Raw.atom).predicate k (.atom a)) =
      (s.map Raw.atom).predicate k (.atom a) :=
  ((Samples.predicate_closed s k a).mono (Nat.zero_le _)).instantiate_fixed vs

private theorem apply_predicate {fn cod : Raw} {flow : Flow}
    (ctx : PairContext σ k a b) (pts : PairPoints σ a b s)
    (head : Has σ fn (.pi .zero (.pi .many (.pi .one (.atom a) (.atom b)) .universe) cod) flow) :
    let pred := (s.map Raw.atom).predicate k (.atom b)
    Has σ (.app fn pred) (instantiate [pred] 0 cod) (.seq flow (.erased .skip)) :=
  .familyArg head (.formed (action_sort ctx.domain ctx.codomain)) (predicate_body ctx pts)

private theorem packed {p : Eliminators.Prefix}
    (ctx : PairContext σ k a b) (pts : PairPoints σ a b s) (env : σ.env = extend k p)
    (h : Samples.CorrectIntroAt (s := s) i k p a b f) (explicit : i.church = false)
    {v : Flow} (check : σ.check (.pi .one (.atom a) (.atom b)) f = some v) :
    ∃ u, Has σ (i.termAt k (.atom a) (.atom b) f).1
      ((s.map Raw.atom).goalAt k (.atom a) (.atom b)).1 u ∧ run u = run v := by
  have head := Has.productArg (constant (ctx.library .pack)) (action_sort ctx.domain ctx.codomain)
  have first := apply_predicate ctx pts head
  have payload := Has.app first (Has.spine check)
  have proof := ctx.evidence pts env h σ.locals
  simp [refined,Eliminators.apps,pred_subst,pred_lift,instantiate,Eliminators.read,lift] at payload
  have applied := Has.app payload proof
  simp [instantiate,pred_subst] at applied
  simp [Samples.Intro.termAt,explicit]
  exact ⟨_,applied,preserves k .skip .skip v i.proofFlow⟩

private theorem church {p : Eliminators.Prefix}
    (ctx : PairContext σ k a b) (pts : PairPoints σ a b s) (env : σ.env = extend k p)
    (h : Samples.CorrectIntroAt (s := s) i k p a b f) (expanded : i.church = true)
    {v : Flow} (check : {σ with locals := (.one,(s.map Raw.atom).continuationAt k (.atom a) (.atom b)) ::
      (.zero,.universe) :: σ.locals}.check (.pi .one (.atom a) (.atom b)) f = some v) :
    Has σ (i.termAt k (.atom a) (.atom b) f).1
      ((s.map Raw.atom).goalAt k (.atom a) (.atom b)).1 (i.flow k v) := by
  let cont := (s.map Raw.atom).continuationAt k (.atom a) (.atom b)
  let locals := (Kernel.Grade.one,cont) :: (.zero,Raw.universe) :: σ.locals
  have root : Has {σ with locals} (.var 0) (lift 1 0 cont) (.read 0) := by
    apply Has.spine
    simp [locals,Signature.check,Signature.infer,Signature.fit,Signature.agrees,
      Quantitative.lookup,Eliminators.Spine.ty,← Eliminators.serial_parallel [],Eliminators.serial]
  have applied := Has.app root (Has.spine check)
  have proof := ctx.evidence pts env h locals
  simp [pred_lift,pred_subst,instantiate,Eliminators.read,lift] at applied
  have body := Has.app applied proof
  have exactProof : lift 2 0 (i.proof k (.atom b)) = i.proof k (.atom b) :=
    Eliminators.lift_fixed (Samples.Intro.proof_closed i k b).no_bound
  simp only [Samples.Intro.termAt,expanded,↓reduceIte,h.uncaptured,exactProof,Samples.Intro.flow]
  apply Has.convert (a := (s.map Raw.atom).churchTyAt k (.atom a) (.atom b))
  · exact .lam (.lam body)
  · rw [env]
    exact ⟨_,.refl,h.goalType⟩

-- Check the payload once, in the telescope of the chosen introduction.
theorem PairContext.introduced {p : Eliminators.Prefix}
    (ctx : PairContext σ k a b) (pts : PairPoints σ a b s) (env : σ.env = extend k p)
    (correct : Samples.CorrectIntroAt (s := s) i k p a b f)
    (payload : ∃ v, {σ with locals := if i.church then
        (.one,(s.map Raw.atom).continuationAt k (.atom a) (.atom b)) ::
          (.zero,.universe) :: σ.locals else σ.locals}.check
        (.pi .one (.atom a) (.atom b)) f = some v ∧ run v [] = some []) :
    ∃ u, Has σ (i.termAt k (.atom a) (.atom b) f).1
      ((s.map Raw.atom).goalAt k (.atom a) (.atom b)).1 u ∧ run u [] = some [] := by
  obtain ⟨v,body,used⟩ := payload
  cases intro : i.church with
  | false =>
    simp only [intro,Bool.false_eq_true,↓reduceIte] at body
    obtain ⟨u,typed,eq⟩ := packed ctx pts env correct intro body
    exact ⟨u,typed,by rw [eq,used]⟩
  | true =>
    simp only [intro,↓reduceIte] at body
    exact ⟨_,church ctx pts env correct intro body,
      (congrFun (correct.usage v used) []).trans used⟩

variable {src : EventText.ModuleSource.Source} (q : Request src) (c : Certificate q.assembly.probe)

private theorem context :
    PairContext (signature c.registration) (foundationKeys c.registration)
      q.data.family.id q.data.family.id :=
  ⟨rfl,carrier_global q c,carrier_global q c,foundation_global _⟩

private theorem points :
    PairPoints (signature c.registration) q.data.family.id q.data.family.id q.keys := by
  have valid := samples_global q c
  rw [q.color_eq] at valid
  exact valid

-- The only product supplied as an operand here is a closed arrow
-- over a single declared carrier. Its formation uses no family call.
theorem action_formed :
    (signature c.registration).formed (action q.color) = some .object ∧
      Eliminators.Scoped 0 (action q.color) := by
  rw [q.color_eq]
  exact ⟨action_sort (carrier_global q c) (carrier_global q c),
    by simp [action,Eliminators.Scoped,Eliminators.refs]⟩

-- Every leaf sees the same bound variable in the same context. The
-- body retains every occurrence, even when the same equality recurs.
theorem predicate_formed :
    Signature.Small {signature c.registration with locals := [(.many,action q.color)]}
      (q.points.body (foundationKeys c.registration) q.color (.var 0)) := by
  rw [q.color_eq]
  exact predicate_body (context q c) (points q c)

theorem goal_formed :
    ∃ u, Has (signature c.registration)
      (q.points.goal (foundationKeys c.registration) q.color).1 .universe u ∧
      run u [] = some [] := by
  rw [q.color_eq]
  exact (context q c).goal (points q c)

theorem evidence_formed (i : q.points.Intro) :
    let k := foundationKeys c.registration
    let σ := signature c.registration
    σ.Small (i.proofTy k q.color) ∧ Has σ (i.proof k q.color) (i.proofTy k q.color) i.proofFlow ∧
      ∀ rest, run i.proofFlow rest = some rest := by
  rw [q.color_eq]
  obtain ⟨small,typed⟩ := evidence_tree (context q c) (points q c) i
  exact ⟨small,typed,i.proof_usage⟩

-- The inspected function occurs once in the package. All observations
-- share it, including repeated leaves under different associations.
theorem introduced {i : q.points.Intro}
    (correct : Samples.CorrectIntro (s := q.keys) i (foundationKeys c.registration)
      (ClassEvaluation.environment c.registration) q.data.family.id f)
    (payload : ∀ locals : Eliminators.Telescope, ∃ v,
      {signature c.registration with locals}.check (action q.color) f = some v ∧
      run v [] = some []) :
    ∃ u, Has (signature c.registration)
      (i.term (foundationKeys c.registration) q.color f).1
      (q.points.goal (foundationKeys c.registration) q.color).1 u ∧ run u [] = some [] := by
  rw [q.color_eq] at payload ⊢
  exact (context q c).introduced (points q c) rfl correct.at_same (payload _)

-- Specialize to the original one-equation syntax, including the exact
-- caller and the independently chosen equality and outer introductions.
theorem introduced_leaf {x y : Nat} {intro : Intro} (leaf : q.keys = .leaf x y)
    (correct : CorrectIntro intro (foundationKeys c.registration)
      (ClassEvaluation.environment c.registration) q.data.family.id x y f)
    (payload : ∀ locals : Eliminators.Telescope, ∃ v,
      {signature c.registration with locals}.check (action q.color) f = some v ∧
      run v [] = some []) :
    ∃ u, Has (signature c.registration)
      (intro.term (foundationKeys c.registration) q.color (.atom x) (.atom y) f).1
      (goal (foundationKeys c.registration) q.color (.atom x) (.atom y)).1 u ∧
      run u [] = some [] := by
  rw [q.color_eq] at payload ⊢
  have declared := points q c
  rw [leaf] at declared
  let one := Samples.Intro.single (.atom x) (.atom y) intro
  exact (context q c).introduced declared rfl
    ((Samples.leaf_iff.mpr correct.original).intro one).at_same (payload _)

#print axioms PairContext.goal
#print axioms PairContext.introduced
#print axioms introduced_leaf
#print axioms action_formed
#print axioms predicate_formed
#print axioms goal_formed
#print axioms evidence_formed
#print axioms introduced

-- Use the constructor slot of the declared carrier.
-- Type the original equality before reducing its left operand. Then
-- convert either reflexivity proof back to that same equality.
theorem Intro.class_equality (i : Intro) {p : EventText.Classes.Probe}
    (c : Certificate p) {d : EventText.DataBlock} {a j fuel : Nat} {name : String}
    {t : Raw} {u : Flow} (declared : d ∈ p.header.data)
    (head : d.head = .atom a) (named : p.header.atoms[a]? = some d.name)
    (ctor : d.ctors[j]? = some (name,.atom a))
    (checked : (signature c.registration).check (EventText.Form.atom a).dataRaw t = some u)
    (closed : run u [] = some [])
    (computed : ClassEvaluation.reduce (ClassEvaluation.environment c.registration) fuel t =
      some (.atom (EventText.objectKey (d.first+j)))) :
    let σ := signature c.registration
    let k := foundationKeys c.registration
    let carrier := (EventText.Form.atom a).dataRaw
    let y := Raw.atom (EventText.objectKey (d.first+j))
    let goal := equal k carrier t y
    Has σ t carrier u ∧ run u [] = some [] ∧ Eliminators.Forward σ.env t y ∧
    (∃ v, Has σ goal .universe v ∧ run v [] = some []) ∧
      Has σ (i.proof k carrier y) goal i.proofFlow ∧ ∀ rest, run i.proofFlow rest = some rest := by
  intro σ k carrier y goal
  have atom : carrier = .atom d.family.id := by
    unfold carrier
    rw [← head,d.checkedCase.1]
  have ty := datatype_global c head named
  have output := source_global c ((p.header.history.slots d declared).ctorAt ctor)
  change σ.globals (EventText.objectKey (d.first+j)) = some carrier at output
  have typed : Has σ t carrier u := .spine checked
  have step : Eliminators.Forward σ.env t y := class_forward (ClassEvaluation.forward computed)
  refine ⟨typed,closed,step,?_,?_,?_⟩
  · have eq := constant (foundation_global c.registration .eq)
    have base := Has.app eq (constant ty)
    unfold goal
    rw [atom] at typed output ⊢
    exact ⟨_,Has.app (Has.app base typed) (constant output),rfl⟩
  · unfold goal
    rw [atom] at output ⊢
    have proof := i.checked_proof (s := σ) (k := k)
      (fun _ => ⟨ty,output,foundation_global c.registration .refl⟩)
    have same : Eliminators.Forward σ.env (equal k (.atom d.family.id) t y)
        (equal k (.atom d.family.id) y y) := .app (.app .refl step) .refl
    apply Has.convert (Has.spine proof)
    refine ⟨_,.refl,?_⟩
    unfold Intro.proofTy
    split
    · exact .trans same (expose_eq (installed c.registration) _ _ _)
    exact same
  · intro rest
    unfold Intro.proofFlow
    split <;> rfl

#print axioms Intro.class_equality
end No.Foundation

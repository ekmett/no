import RefinementSignature
import FoundationSamplesSound
import SubjectFlow

/- The family argument has one shared function binder. Every equality
   and every erased evidence pair follows the original sample tree. -/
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

private theorem action_sort {s : Signature} {a : Nat}
    (carrier : s.globals a = some .universe) :
    s.formed (action (.atom a)) = some .object := by
  simp [action,Signature.formed,Signature.shape,Signature.check,Signature.infer,carrier,
    Signature.fit,Signature.agrees,Eliminators.Spine.ty,instantiate,Kernel.classify]

private structure Context (σ : Signature) (k : Keys) (a : Nat) : Prop where
  fuel : σ.fuel = 0
  carrier : σ.globals a = some .universe
  library : ∀ op, σ.globals (k.key op) = some (decl k op).1.1

private def Points (σ : Signature) (a : Nat) (s : Samples Nat) :=
  ∀ xy ∈ s.pairs, σ.globals xy.1 = some (.atom a) ∧ σ.globals xy.2 = some (.atom a)

variable {σ : Signature} {k : Keys} {a : Nat} {s : Samples Nat} {f : Raw}
  {i : Samples.Intro (s.map Raw.atom)}

private theorem predicate_body (ctx : Context σ k a) (declared : Points σ a s) :
    Signature.Small {σ with locals := (.many,action (.atom a))::σ.locals}
      ((s.map Raw.atom).body k (.atom a) (.var 0)) := by
  induction s with
  | both l r ih il =>
    obtain ⟨left,right⟩ := List.forall_mem_append.mp declared
    exact .both (ih left) (il right)
  | leaf x y =>
    obtain ⟨input,output⟩ := declared (x,y) List.mem_cons_self
    have eq : σ.globals k.eq = some (decl k .eq).1.1 := ctx.library .eq
    dsimp only at input output
    apply Signature.Small.formed
    apply Signature.formed_of_check
    simp [Samples.map,Samples.body,Signature.check,Signature.infer,Signature.push,Signature.fit,
      Signature.agrees,ctx.carrier,input,output,eq,action,equal,decl,Quotient.expected,
      Eliminators.apps,Eliminators.Spine.ty,instantiate,Eliminators.read,lift,Eliminators.aliases,
      ctx.fuel,Eliminators.expose]
    rfl

private theorem leaf_sort (ctx : Context σ k a) (i : Intro) {y : Nat}
    (output : σ.globals y = some (.atom a)) :
    σ.formed (i.proofTy k (.atom a) (.atom y)) = some .object := by
  have eq : σ.globals k.eq = some (decl k .eq).1.1 := ctx.library .eq
  unfold Intro.proofTy
  split <;> simp [Signature.formed,Signature.shape,Kernel.classify,transportTy,equal,
    Signature.check,Signature.infer,Signature.push,Signature.fit,Signature.agrees,
    ctx.carrier,output,eq,decl,Quotient.expected,Eliminators.apps,
    Eliminators.Spine.ty,instantiate,Eliminators.read,lift,Eliminators.aliases,ctx.fuel,Eliminators.expose]

-- The proof uses the same declaration context as the predicate.
-- Before pairing, establish both object sorts in that context.
private theorem evidence_tree (ctx : Context σ k a) (declared : Points σ a s)
    (i : Samples.Intro (s.map Raw.atom)) :
    σ.Small (i.proofTy k (.atom a)) ∧
    Has σ (i.proof k (.atom a)) (i.proofTy k (.atom a)) i.proofFlow := by
  induction s with
  | leaf x y =>
    obtain ⟨church,b⟩ := i
    change Bool at b
    let branch := Intro.mk false b
    have output : σ.globals y = some (.atom a) := (declared (x,y) List.mem_cons_self).2
    have checked := branch.checked_proof (k := k) (s := σ) (a := a) (y := y)
      (fun _ => ⟨ctx.carrier,output,ctx.library .refl⟩)
    rw [← ctx.fuel] at checked
    exact ⟨.formed (leaf_sort ctx branch output),.spine checked⟩
  | both l r ih il =>
    obtain ⟨church,b⟩ := i
    obtain ⟨left,right⟩ := List.forall_mem_append.mp declared
    let lhs : Samples.Intro (l.map Raw.atom) := ⟨church,b.1⟩
    let rhs : Samples.Intro (r.map Raw.atom) := ⟨church,b.2⟩
    obtain ⟨la,lt⟩ := ih left lhs
    obtain ⟨ra,rt⟩ := il right rhs
    exact ⟨.both la ra,.pair lt rt⟩

private theorem Context.goal (ctx : Context σ k a) (declared : Points σ a s) :
    ∃ u, Has σ ((s.map Raw.atom).goal k (.atom a)).1 .universe u ∧ run u [] = some [] := by
  have head := Has.productArg (constant (ctx.library .refine)) (action_sort ctx.carrier)
  exact ⟨_,Has.familyArg head (.formed (action_sort ctx.carrier)) (predicate_body ctx declared),rfl⟩

private theorem Context.evidence {p : Eliminators.Prefix}
    (ctx : Context σ k a) (declared : Points σ a s) (env : σ.env = extend k p)
    (h : Samples.CorrectIntro (s := s) i k p a f) (locals : Eliminators.Telescope) :
    Has {σ with locals} (i.proof k (.atom a))
      (.app ((s.map Raw.atom).predicate k (.atom a)) f) i.proofFlow := by
  have localCtx : Context {σ with locals} k a := ⟨ctx.fuel,ctx.carrier,ctx.library⟩
  have typed := (evidence_tree localCtx declared i).2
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
    (ctx : Context σ k a) (declared : Points σ a s)
    (head : Has σ fn (.pi .zero (.pi .many (action (.atom a)) .universe) cod) flow) :
    let pred := (s.map Raw.atom).predicate k (.atom a)
    Has σ (.app fn pred) (instantiate [pred] 0 cod) (.seq flow (.erased .skip)) :=
  .familyArg head (.formed (action_sort ctx.carrier)) (predicate_body ctx declared)

private theorem packed {p : Eliminators.Prefix}
    (ctx : Context σ k a) (declared : Points σ a s) (env : σ.env = extend k p)
    (h : Samples.CorrectIntro (s := s) i k p a f) (explicit : i.church = false)
    {v : Flow} (check : σ.check (action (.atom a)) f = some v) :
    ∃ u, Has σ (i.term k (.atom a) f).1
      ((s.map Raw.atom).goal k (.atom a)).1 u ∧ run u = run v := by
  have head := Has.productArg (constant (ctx.library .pack)) (action_sort ctx.carrier)
  have first := apply_predicate ctx declared head
  have payload := Has.app first (Has.spine check)
  have proof := ctx.evidence declared env h σ.locals
  simp [refined,Eliminators.apps,pred_subst,pred_lift,instantiate,Eliminators.read,lift] at payload
  have applied := Has.app payload proof
  simp [instantiate,pred_subst] at applied
  simp [Samples.Intro.term,explicit]
  exact ⟨_,applied,preserves k .skip .skip v i.proofFlow⟩

private theorem church {p : Eliminators.Prefix}
    (ctx : Context σ k a) (declared : Points σ a s) (env : σ.env = extend k p)
    (h : Samples.CorrectIntro (s := s) i k p a f) (expanded : i.church = true)
    {v : Flow} (check : {σ with locals := (.one,(s.map Raw.atom).continuation k (.atom a)) ::
      (.zero,.universe) :: σ.locals}.check (action (.atom a)) f = some v) :
    Has σ (i.term k (.atom a) f).1
      ((s.map Raw.atom).goal k (.atom a)).1 (i.flow k v) := by
  let cont := (s.map Raw.atom).continuation k (.atom a)
  let locals := (Kernel.Grade.one,cont) :: (.zero,Raw.universe) :: σ.locals
  have root : Has {σ with locals} (.var 0) (lift 1 0 cont) (.read 0) := by
    apply Has.spine
    simp [locals,Signature.check,Signature.infer,Signature.fit,Signature.agrees,
      Quantitative.lookup,Eliminators.Spine.ty,← Eliminators.serial_parallel [],Eliminators.serial]
  have applied := Has.app root (Has.spine check)
  have proof := ctx.evidence declared env h locals
  simp [pred_lift,pred_subst,instantiate,Eliminators.read,lift] at applied
  have body := Has.app applied proof
  have exactProof : lift 2 0 (i.proof k (.atom a)) = i.proof k (.atom a) :=
    Eliminators.lift_fixed (Samples.Intro.proof_closed i k a).no_bound
  simp only [Samples.Intro.term,expanded,↓reduceIte,h.uncaptured,exactProof,Samples.Intro.flow]
  apply Has.convert (a := (s.map Raw.atom).churchTy k (.atom a))
  · exact .lam (.lam body)
  · rw [env]
    exact ⟨_,.refl,h.goalType⟩

private theorem introduce_at {p : Eliminators.Prefix}
    (ctx : Context σ k a) (declared : Points σ a s) (env : σ.env = extend k p)
    (correct : Samples.CorrectIntro (s := s) i k p a f)
    (payload : ∀ locals : Eliminators.Telescope, ∃ v,
      {σ with locals}.check (action (.atom a)) f = some v ∧ run v [] = some []) :
    ∃ u, Has σ (i.term k (.atom a) f).1 ((s.map Raw.atom).goal k (.atom a)).1 u ∧
      run u [] = some [] := by
  cases intro : i.church with
  | false =>
    obtain ⟨v,body,used⟩ := payload σ.locals
    obtain ⟨u,typed,eq⟩ := packed ctx declared env correct intro body
    exact ⟨u,typed,by rw [eq,used]⟩
  | true =>
    let cont := (s.map Raw.atom).continuation k (.atom a)
    obtain ⟨v,body,used⟩ := payload ((.one,cont)::(.zero,.universe)::σ.locals)
    exact ⟨_,church ctx declared env correct intro body,
      (congrFun (correct.usage v used) []).trans used⟩

variable {src : EventText.ModuleSource.Source} (q : Request src) (c : Certificate q.assembly.probe)

private theorem context :
    Context (signature c.registration) (foundationKeys c.registration) q.data.family.id :=
  ⟨rfl,carrier_global q c,foundation_global _⟩

private theorem points : Points (signature c.registration) q.data.family.id q.keys := by
  have valid := samples_global q c
  rw [q.color_eq] at valid
  exact valid

-- The only product supplied as an operand here is a closed arrow
-- over a single declared carrier. Its formation uses no family call.
theorem action_formed :
    (signature c.registration).formed (action q.color) = some .object ∧
      Eliminators.Scoped 0 (action q.color) := by
  rw [q.color_eq]
  exact ⟨action_sort (carrier_global q c),by simp [action,Eliminators.Scoped,Eliminators.refs]⟩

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
  exact introduce_at (context q c) (points q c) rfl correct payload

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
  exact introduce_at (context q c) declared rfl
    ((Samples.leaf_iff.mpr correct.original).intro one) payload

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

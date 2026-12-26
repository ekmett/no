import RefinementSignature
import SubjectFlow

/- Derive both introductions in the mixed LF judgment. The carrier
   and constructor types come from the parsed source, and only the
   original closed payload needs the class erasure theorem. -/
namespace No.Foundation
set_option autoImplicit false
open EventText (objectKey)
open EventText.Classes (foundationKeys)
open EventText.Subject.Replay (Has)
open RefineSource (Request)
open ModuleClassDeclarations (Certificate)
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

private theorem predicate_sort {s : Signature} {k : Keys} {a x y : Nat}
    (zero : s.fuel = 0)
    (carrier : s.globals a = some .universe)
    (input : s.globals x = some (.atom a)) (output : s.globals y = some (.atom a))
    (eq : s.globals k.eq = some (decl k .eq).1.1) :
    ∃ v, Has s (predicate k (.atom a) (.atom x) (.atom y))
      (.pi .many (action (.atom a)) .universe) v := by
  suffices (s.check (.pi .many (action (.atom a)) .universe)
      (predicate k (.atom a) (.atom x) (.atom y))).isSome from by
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp this
    exact ⟨_,Has.spine hit⟩
  simp [Signature.check,Signature.infer,Signature.push,Signature.fit,Signature.agrees,
    carrier,input,output,eq,action,predicate,equal,decl,Quotient.expected,Eliminators.apps,
    Eliminators.Spine.ty,instantiate,Eliminators.read,lift,Eliminators.aliases,zero,Eliminators.expose]

private structure Context (s : Signature) (k : Keys) (a x y : Nat) : Prop where
  fuel : s.fuel = 0
  carrier : s.globals a = some .universe
  input : s.globals x = some (.atom a)
  output : s.globals y = some (.atom a)
  library : ∀ op, s.globals (k.key op) = some (decl k op).1.1

variable {s : Signature} {k : Keys} {a x y : Nat} {i : Intro} {f : Raw}

private theorem Context.predicate (ctx : Context s k a x y) :
    ∃ v, Has s (Foundation.predicate k (.atom a) (.atom x) (.atom y))
      (.pi .many (action (.atom a)) .universe) v :=
  predicate_sort ctx.fuel ctx.carrier ctx.input ctx.output (ctx.library .eq)

private theorem Context.goal (ctx : Context s k a x y) :
    ∃ u, Has s (Foundation.goal k (.atom a) (.atom x) (.atom y)).1 .universe u ∧
      run u [] = some [] := by
  obtain ⟨v,valid⟩ := ctx.predicate
  have family := constant (ctx.library .refine)
  have partialApp := Has.productArg family (action_sort ctx.carrier)
  have applied := Has.app partialApp valid
  exact ⟨_,applied,rfl⟩

private theorem Context.evidence {p : Eliminators.Prefix}
    (ctx : Context s k a x y) (env : s.env = extend k p)
    (h : CorrectIntro i k p a x y f) (locals : Eliminators.Telescope) :
    Has {s with locals} (i.proof k (.atom a) (.atom y))
      (.app (Foundation.predicate k (.atom a) (.atom x) (.atom y)) f) i.proofFlow := by
  have checked := i.checked_proof (k := k) (s := {s with locals}) (a := a) (y := y)
    (fun _ => ⟨ctx.carrier,ctx.output,ctx.library .refl⟩)
  rw [← ctx.fuel] at checked
  refine .convert (.spine checked) ⟨_,.refl,?_⟩
  change Eliminators.Forward s.env _ _
  rw [env]
  exact h.obligation

variable {src : EventText.ModuleSource.Source} (q : Request src) (c : Certificate q.assembly.probe)

private theorem context :
    Context (signature c.registration) (foundationKeys c.registration) q.data.family.id
      (objectKey (q.data.first+q.input)) (objectKey (q.data.first+q.output)) := by
  have eq := q.origin.2.2.2.2.2.2.1
  exact ⟨rfl,carrier_global q c,by rw [← eq]; exact start_global q c,
    by rw [← eq]; exact finish_global q c,foundation_global _⟩

-- The only product supplied as an operand here is a closed arrow
-- over a single declared carrier. Its formation uses no family call.
theorem action_formed :
    (signature c.registration).formed (action q.color) = some .object ∧
      Eliminators.Scoped 0 (action q.color) := by
  rw [q.origin.2.2.2.2.2.2.1]
  exact ⟨action_sort (carrier_global q c),by simp [action,Eliminators.Scoped,Eliminators.refs]⟩

theorem goal_formed :
    ∃ u, Has (signature c.registration)
      (goal (foundationKeys c.registration) q.color q.x q.y).1 .universe u ∧ run u [] = some [] := by
  rw [q.origin.2.2.2.2.2.2.1]
  exact (context q c).goal

#print axioms action_formed
#print axioms goal_formed

private theorem packed {p : Eliminators.Prefix}
    (ctx : Context s k a x y) (env : s.env = extend k p)
    (h : CorrectIntro i k p a x y f) (explicit : i.church = false)
    {v : Flow} (check : s.check (action (.atom a)) f = some v) :
    ∃ u, Has s (i.term k (.atom a) (.atom x) (.atom y) f).1
      (goal k (.atom a) (.atom x) (.atom y)).1 u ∧ run u = run v := by
  obtain ⟨w,valid⟩ := ctx.predicate
  have head := Has.productArg (constant (ctx.library .pack)) (action_sort ctx.carrier)
  have first := Has.app head valid
  have payload := Has.app first (Has.spine check)
  have proof := ctx.evidence env h s.locals
  simp [refined,predicate,equal,Eliminators.apps,instantiate,Eliminators.read,lift] at payload
  have applied := Has.app payload proof
  simp [Intro.term,explicit]
  exact ⟨_,applied,preserves k .skip w v i.proofFlow⟩

private theorem church {p : Eliminators.Prefix}
    (ctx : Context s k a x y) (env : s.env = extend k p)
    (h : CorrectIntro i k p a x y f) (expanded : i.church = true)
    {v : Flow} (check : {s with locals := (.one,continuation k (.atom a) (.atom x) (.atom y)) ::
      (.zero,.universe) :: s.locals}.check (action (.atom a)) f = some v) :
    Has s (i.term k (.atom a) (.atom x) (.atom y) f).1
      (goal k (.atom a) (.atom x) (.atom y)).1 (i.flow k v) := by
  let cont := continuation k (.atom a) (.atom x) (.atom y)
  let locals := (Kernel.Grade.one,cont) :: (.zero,Raw.universe) :: s.locals
  have root : Has {s with locals} (.var 0) (lift 1 0 cont) (.read 0) := by
    apply Has.spine
    simp [locals,Signature.check,Signature.infer,Signature.fit,Signature.agrees,
      Quantitative.lookup,Eliminators.Spine.ty,← Eliminators.serial_parallel [],Eliminators.serial]
  have applied := Has.app root (Has.spine check)
  have proof := ctx.evidence env h locals
  simp [predicate,equal,Eliminators.apps,instantiate,Eliminators.read,lift] at applied
  have body := Has.app applied proof
  have exactProof : lift 2 0 (i.proof k (.atom a) (.atom y)) = i.proof k (.atom a) (.atom y) := by
    unfold Intro.proof
    split <;> rfl
  simp only [Intro.term,expanded,↓reduceIte,h.uncaptured,exactProof,Intro.flow]
  apply Has.convert (a := churchTy k (.atom a) (.atom x) (.atom y))
  · exact .lam (.lam body)
  · rw [env]
    exact ⟨_,.refl,h.goalType⟩

-- The proof uses the inspected package, with no conversion of the
-- payload to an eta-expanded term. In particular the bare head stays
-- a bare head in both the explicit and the Church introductions.
theorem introduced
    (correct : CorrectIntro i (foundationKeys c.registration) (ClassEvaluation.environment c.registration)
      q.data.family.id (objectKey (q.data.first+q.input)) (objectKey (q.data.first+q.output)) f)
    (payload : ∀ locals : Eliminators.Telescope, ∃ v,
      {signature c.registration with locals}.check (action q.color) f = some v ∧
      run v [] = some []) :
    ∃ u, Has (signature c.registration)
      (i.term (foundationKeys c.registration) q.color q.x q.y f).1
      (goal (foundationKeys c.registration) q.color q.x q.y).1 u ∧ run u [] = some [] := by
  rw [q.origin.2.2.2.2.2.2.1] at payload ⊢
  cases intro : i.church with
  | false =>
    obtain ⟨v,body,used⟩ := payload []
    obtain ⟨u,typed,eq⟩ := packed (context q c) rfl correct intro body
    exact ⟨u,typed,by rw [eq,used]⟩
  | true =>
    let cont := continuation (foundationKeys c.registration) (.atom q.data.family.id) q.x q.y
    obtain ⟨v,body,used⟩ := payload [(.one,cont),(.zero,.universe)]
    exact ⟨_,church (context q c) rfl correct intro body,
      (congrFun (correct.usage v used) []).trans used⟩

#print axioms introduced
end No.Foundation

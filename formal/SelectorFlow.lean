import SubjectTagProof
import SubjectReplay

/- A computed predicate uses an ordinary case in its argument.
   Check the case itself under the motive's erased grade. Only an
   actual constructor at its own indices can expose a numeral. -/
namespace No.EventText.Subject.Tag
open Eliminators Usage Replay
open Explicit (Raw)

-- The result type of the ordinary case supplies the products of
-- the selector arms, including lambdas inside an additive bundle.
private def bundleUse (σ : Eliminators.Signature) (a : Raw) : Raw → Option Flow
  | .pair l r => do
    let .both u v := a | failure
    return .alt (← bundleUse σ u l) (← bundleUse σ v r)
  | t => σ.check a t

private theorem bundle_ok (σ : Eliminators.Signature) {a t u}
    (ok : bundleUse σ a t = some u) : Has σ t a u := by
  induction a,t using bundleUse.induct generalizing u with
  | case1 l r x y ih ik =>
    simp [bundleUse,Option.bind_eq_some_iff] at ok
    obtain ⟨_,first,_,last,rfl⟩ := ok
    exact .pair (ih first) (ik last)
  | case2 t l r miss => cases t <;> simp_all [bundleUse]
  | case3 a t miss =>
    rw [bundleUse.eq_3 σ a t miss] at ok
    exact .spine ok

private def bundleRules : Rules := {intro := bundleUse}

private theorem bundleRules_ok (p : Prefix) : bundleRules.Sound p :=
  ⟨fun a => ⟨a,⟨_,.refl,.refl⟩,.refl⟩,fun ok => bundle_ok _ ok⟩

private def motiveUse (σ : Eliminators.Signature) (a : Raw) : Raw → Option Flow
  | .lam b => do
    let .pi q x y := a | failure
    return Quantitative.scope q (← motiveUse {σ with locals := (q,x)::σ.locals} y b)
  | t => test bundleRules σ a t

private theorem motive_ok {σ : Eliminators.Signature} {a t u}
    (ok : motiveUse σ a t = some u) : Has σ t a u := by
  induction σ,a,t using motiveUse.induct generalizing u with
  | case1 σ body q x y ih =>
    simp [motiveUse,Option.bind_eq_some_iff] at ok
    obtain ⟨_,inner,rfl⟩ := ok
    exact .lam (ih inner)
  | case2 t σ b miss => cases t <;> simp_all [motiveUse]
  | case3 a σ t miss =>
    rw [motiveUse.eq_3 σ a t miss] at ok
    exact tested (bundleRules_ok _) ok

private def Computes (env : Prefix) (a b : Raw) := ∃ mid, CaseReduction env a mid b

private theorem unchanged (env a) : Computes env a a :=
  ⟨a,⟨_,.refl,.refl⟩,.refl⟩

variable (s : Source)

-- Do not infer a label from a numeral appearing elsewhere in the
-- target. Recover the specific field application in this selector.
private def lookupTag (t : Raw) : Option {k : Nat //
    Computes (installed s.h.data) t (.num k)} := do
  let args := (spine t).2
  let x ← args[s.d.params.length+1]?
  let (.atom head,xs) := spine x | failure
  let j := head/3 - s.d.first
  let ⟨c,slot⟩ ← (s.d.family.ctors[j]?).attach
  let ⟨k,entry⟩ ← (s.labels[j]?).attach
  let is := (args.drop 1).take s.d.params.length
  if ok : xs.length = (telescope c.2).1.length ∧
      is.map indexKey = (indicesAt c xs).map indexKey ∧
      t = select s.d s.labels is (apps (.atom c.1) xs) then
    have here : s.d ∈ s.h.data := by simp [s.only]
    return ⟨k,by rw [ok.2.2]; exact selected here s.count slot entry ok.1 ok.2.1⟩
  failure

-- Inspect predicate arguments and the product types that contain
-- them. In particular a selector on an open child stays as written.
private def normalize : Raw → Raw
  | .both a b => .both (normalize a) (normalize b)
  | .pi q a b => .pi q (normalize a) (normalize b)
  | .app (.atom p) x =>
    if p = predicateKey s.h then
      match lookupTag s x with
      | some k => .app (.atom p) (.num k)
      | none => .app (.atom p) x
    else .app (.atom p) x
  | t => t

private theorem normalized (a : Raw) :
    Computes (installed s.h.data) a (normalize s a) := by
  induction a using normalize.induct s with
  | case1 a b left right =>
    obtain ⟨_,⟨_,f,g⟩,h⟩ := left
    obtain ⟨_,⟨_,u,v⟩,w⟩ := right
    exact ⟨_,⟨_,.both f u,.both g v⟩,.both h w⟩
  | case2 q a b left right =>
    obtain ⟨_,⟨_,f,g⟩,h⟩ := left
    obtain ⟨_,⟨_,u,v⟩,w⟩ := right
    exact ⟨_,⟨_,.pi f u,.pi g v⟩,.pi h w⟩
  | case3 x k hit =>
    obtain ⟨_,⟨_,u,v⟩,w⟩ := k.property
    simp [normalize,hit]
    exact ⟨_,⟨_,.app .refl u,.app .refl v⟩,.app .refl w⟩
  | case4 x hit | case5 _ x hit =>
    simp [normalize,hit]
    exact unchanged ..
  | case6 t h i j => rw [normalize.eq_4 s t h i j]; exact unchanged ..

def rules : Rules := ⟨normalize s,motiveUse⟩

theorem sound : (rules s).Sound (installed s.h.data) :=
  ⟨normalized s,fun ok => motive_ok ok⟩

theorem recover : (rules s).Recover := by
  intro σ a t u neutral hit
  change motiveUse σ a t = some u at hit
  rw [motiveUse.eq_3 _ _ _ neutral] at hit
  obtain ⟨ty,checked,_⟩ := test_result hit
  exact ⟨_,ty,bundleRules_ok _,checked⟩

#print axioms recover
#print axioms sound
end No.EventText.Subject.Tag

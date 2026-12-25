import MethodBeta
import IndexBounds

/- Match a prefix of handler binders against the application evidence,
   preserving each term grade and every erased type operand. -/
namespace No.EventText.CoreReduct
open Core
open Explicit (Raw)
open Eliminators (apps instantiate lift)

-- From the head to the result, in application order. The raw field
-- sequence and its erased term sequence refer to the same arguments.
inductive Fields (s : Signature) (g : Graph) (cs : Explicit.Ctx) (Γ : Ctx) :
    Ty → Evidence → List Raw → Ty → Evidence → List (Option Term) → Prop where
  | stop : Fields s g cs Γ a e [] a e []
  | term : At s g cs x t → check Γ a t →
      Fields s g cs Γ b (.app q a e t) xs r u ys →
      Fields s g cs Γ (.arr a b q) e (x::xs) r u (some (erase t)::ys)
  | type : g.expand n i = some x → (g.statement s).argument cs i = some a →
      Fields s g cs Γ (inst b a) (.elimTy b a e) xs r u ys →
      Fields s g cs Γ (.allTy b) e (x::xs) r u (none::ys)

section
variable {s : Signature} {g : Graph} {cs : Explicit.Ctx} {Γ : Ctx}
  {a r : Ty} {xs : List Raw} {ys : List (Option Term)} {f b : Raw} {e u : Evidence}

theorem At.fields (rep : At s g cs (apps f xs) u) (ok : check Γ r u) :
    ∃ a e ys, At s g cs f e ∧ check Γ a e ∧ Fields s g cs Γ a e xs r u ys := by
  induction xs generalizing f with
  | nil => exact ⟨_,_,_,rep,ok,.stop⟩
  | cons x xs ih =>
    obtain ⟨_,_,_,call,typed,rest⟩ := ih (f:=.app f x) rep
    cases call.application with
    | term fn arg =>
      simp only [check,Bool.and_eq_true] at typed
      exact ⟨_,_,_,fn,typed.1,.term arg typed.2 rest⟩
    | inst fn read hit =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at typed
      obtain ⟨rfl,head⟩ := typed
      exact ⟨_,_,_,fn,head,.type read hit rest⟩

theorem Fields.actual (fields : Fields s g cs Γ a e xs r u ys) :
    Actual (cs.map Option.isSome) xs ys ∧ applyArgs (erase e) ys = erase u := by
  induction fields with
  | stop => exact ⟨.nil,rfl⟩
  | term arg _ _ ih => exact ⟨.term arg.erasure ih.1,ih.2⟩
  | type _ _ _ ih => exact ⟨.type ih.1,ih.2⟩

-- Inside an erased abstraction the head's own type is still open.
-- The instantiations already supplied by the caller affect only its
-- expected type. The next binder must still have the declared role.
private theorem Fields.binders {ds Δ t p σ}
    (fields : Fields s g cs Γ a e xs r u ys)
    (rep : At s g ds (closeLams xs.length b) p) (ok : check Δ t p)
    (same : replaceTy σ t = a) :
    Formal (ds.map Option.isSome) (ys.map Option.isSome) (closeLams xs.length b) (erase p) := by
  induction fields generalizing ds Δ t p σ with
  | stop => exact .stop rep.erasure
  | term _ _ _ ih =>
    rcases rep.binder with ⟨_,_,body,rfl⟩ | ⟨_,_,rfl⟩
    · cases t <;> simp [check] at ok
      obtain ⟨_,rfl,_⟩ := Ty.arr.inj same
      exact .term (ih body ok rfl)
    · cases t <;> simp [check] at ok
      contradiction
  | type _ _ _ ih =>
    rcases rep.binder with ⟨_,_,_,rfl⟩ | ⟨_,body,rfl⟩
    · cases t <;> simp [check] at ok
      contradiction
    · cases t <;> simp [check] at ok
      obtain rfl := Ty.allTy.inj same
      have inside := ih body ok (sub_comp _ _ _).symm
      rw [slots_under] at inside
      exact .type inside

theorem Fields.formal (fields : Fields s g cs Γ a e xs r u ys)
    (rep : At s g cs (closeLams xs.length b) e) (ok : check Γ a e) :
    Formal (cs.map Option.isSome) (ys.map Option.isSome) (closeLams xs.length b) (erase e) :=
  fields.binders rep ok (sub_identity a)

private theorem lift_binders (x b : Raw) (d n : Nat) :
    instantiate [x] d (closeLams n b) = closeLams n (instantiate [x] (d+n) b) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp [closeLams,instantiate,ih,show d+1+n=d+(n+1) by omega]

-- Serial beta may traverse the same substituted fields many times.
-- The observer performs one simultaneous, capture-avoiding replacement.
theorem beta_parallel (xs : List Raw) (b : Raw) :
    betaRaw (closeLams xs.length b) xs = some (instantiate xs.reverse 0 b) ∧
    ∀ env, Eliminators.Forward env (apps (closeLams xs.length b) xs) (instantiate xs.reverse 0 b) := by
  induction xs generalizing b with
  | nil =>
    simp [betaRaw,← Eliminators.serial_parallel,Eliminators.serial,closeLams,apps]
    exact fun _ => .refl
  | cons x xs ih =>
    have inner := ih (instantiate [x] (0+xs.length) b)
    have enter : instantiate xs.reverse 0 (instantiate [x] (0+xs.length) b) =
        instantiate (x::xs).reverse 0 b := by
      simpa only [List.length_reverse,List.reverse_cons] using Eliminators.instantiate_last xs.reverse x b 0
    rw [enter] at inner
    rw [List.length_cons,closeLams,betaRaw,lift_binders]
    refine ⟨inner.1,fun env => .trans ?_ (inner.2 env)⟩
    have step : Eliminators.Forward env (.app (.lam (closeLams xs.length b)) x)
        (instantiate [x] 0 (closeLams xs.length b)) := .beta
    rw [lift_binders] at step
    have under := Demand.map_forward step (xs.map Demand.arg).reverse
    rw [Demand.plug_args,Demand.plug_args] at under
    exact under

end

-- Synchronize the erased computation with the checked input syntax.
-- At the focus, Fields determines every position of the term list.
-- Above it, the remaining demand frames and outer binders determine
-- which subterm of the erased program changes.
inductive Sync (s : Signature) (g : Graph) (body : Raw) (args : List Raw) :
    Explicit.Ctx → Nat → List Demand → Evidence → Term → Prop where
  | focus {cs Γ r head a original fields t} :
      At s g cs (closeLams args.length body) head → check Γ a head →
      Fields s g cs Γ a head args r original fields →
      betaTerm (erase head) fields = some t →
      Sync s g body args cs 0 [] original t
  | arg : Sync s g body args cs 0 fs e t → At s g cs x z →
      Sync s g body args cs 0 (.arg x::fs) (.app q a e z) (.app t (erase z))
  | inst : Sync s g body args cs 0 fs e t → g.expand n i = some x →
      (g.statement s).argument cs i = some a →
      Sync s g body args cs 0 (.arg x::fs) (.elimTy d a e) t
  | subject : At s g cs f z → Sync s g body args cs 0 fs e t →
      Sync s g body args cs 0 (.subject f::fs) (.app q a z e) (.app (erase z) t)
  | fst : Sync s g body args cs 0 fs e t →
      Sync s g body args cs 0 (.proj true::fs) (.fst a e) (.proj true t)
  | snd : Sync s g body args cs 0 fs e t →
      Sync s g body args cs 0 (.proj false::fs) (.snd a e) (.proj false t)
  | cases : Sync s g body args cs 0 fs e t → At s g cs l x → At s g cs r y →
      Sync s g body args cs 0 (.cases l r::fs) (.cases a d e x y) (.cases t (erase x) (erase y))
  | lam : Sync s g body args (some a::cs) n fs e t →
      Sync s g body args cs (n+1) fs (.lam e) (.lam t)
  | intro : Sync s g body args (Explicit.under cs) n fs e t →
      Sync s g body args cs (n+1) fs (.introTy e) t

variable {s : Signature} {g : Graph} {cs : Explicit.Ctx} {Γ : Ctx}
  {a r : Ty} {xs : List Raw} {ys : List (Option Term)} {f b : Raw} {e u : Evidence}

-- Splitting the actual input evidence at the same number of fields
-- determines both the head and the erased arguments, independently
-- of type equality and of any readback of the result.
private def splitEvidence : Nat → Evidence → Option (Evidence × List (Option Term))
  | 0,e => some (e,[])
  | n+1,e => do
    let (outer,args) ← splitEvidence n e
    match outer with
    | .app _ _ f x => return (f,some (erase x)::args)
    | .elimTy _ _ f => return (f,none::args)
    | _ => failure

private theorem Fields.split (fields : Fields s g cs Γ a e xs r u ys) :
    splitEvidence xs.length u = some (e,ys) := by
  induction fields with
  | stop => rfl
  | term _ _ _ ih | type _ _ _ ih => simp [splitEvidence,ih]

theorem Sync.unique {n fs t v ds} (left : Sync s g b xs cs n fs e t)
    (right : Sync s g b xs ds n fs e v) : t = v := by
  induction left generalizing v ds with
  | focus _ _ given beta =>
    cases right with
    | focus _ _ other first =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (given.split.symm.trans other.split))
      exact Option.some.inj (beta.symm.trans first)
  | arg _ _ ih | subject _ _ ih | cases _ _ _ ih | lam _ ih | fst _ ih | snd _ ih =>
    cases right
    congr 1
    exact ih (by assumption)
  | inst _ _ _ ih | intro _ ih =>
    cases right
    exact ih (by assumption)

private theorem through {t v} (steps : Steps t v) (f : Term → Term)
    (lift : ∀ {a b}, Reduce a b → Reduce (f a) (f b)) : Steps (f t) (f v) := by
  induction steps with
  | refl => exact .refl
  | more h _ ih => exact .more (lift h) ih

theorem Sync.effect {n fs t} (sync : Sync s g b xs cs n fs e t) :
    Erasure (cs.map Option.isSome)
      (closeLams n (Demand.plug fs (instantiate xs.reverse 0 b))) t ∧ Steps (erase e) t := by
  induction sync with
  | focus src ok fields term =>
    obtain ⟨args,head⟩ := fields.actual
    obtain ⟨_,_,raw,got,out,steps⟩ := (fields.formal src ok).apply args
    rw [head] at steps
    rw [(beta_parallel xs b).1] at raw
    rw [term] at got
    cases raw
    cases got
    exact ⟨out,steps⟩
  | arg _ arg ih => exact ⟨.app ih.1 arg.erasure,through ih.2 (.app · _) (fun h => .app h .same)⟩
  | inst _ _ _ ih => exact ⟨.inst ih.1,ih.2⟩
  | subject fn _ ih => exact ⟨.app fn.erasure ih.1,through ih.2 (.app _ ·) (fun h => .app .same h)⟩
  | fst _ ih | snd _ ih => exact ⟨.proj ih.1,through ih.2 (.proj _ ·) (fun h => .proj h)⟩
  | cases _ l r ih =>
    exact ⟨.cases ih.1 l.erasure r.erasure,through ih.2 (.cases · _ _) (fun h => .cases h .same .same)⟩
  | lam _ ih => exact ⟨.lam ih.1,through ih.2 .lam (fun h => .lam h)⟩
  | intro _ ih =>
    rw [slots_under] at ih
    exact ⟨.intro ih.1,ih.2⟩

-- A Core type application cannot hide the syntactic handler binders.
private theorem needed {fs} (nonempty : xs ≠ []) :
    ¬ MethodStep.inert false (Demand.plug fs (apps (closeLams xs.length b) xs)) := by
  have keep (t : Raw) (fs : List Demand) (none : ¬ MethodStep.inert false t) :
      ¬ MethodStep.inert false (Demand.plug fs t) := by
    induction fs with
    | nil => exact none
    | cons f _ ih => cases f <;> simp [Demand.plug_cons,Demand.fill,MethodStep.inert,ih]
  apply keep
  rw [← Demand.plug_args]
  apply keep
  cases xs with
  | nil => contradiction
  | cons => simp [closeLams,MethodStep.inert]

private theorem At.in_frames {fs} (nonempty : xs ≠ [])
    (rep : At s g cs (Demand.plug fs (apps (closeLams xs.length b) xs)) e)
    (ok : check Γ r e) : ∃ t, Sync s g b xs cs 0 fs e t := by
  induction fs generalizing e r with
  | nil =>
    obtain ⟨_,_,_,src,typed,fields⟩ := At.fields (f:=closeLams xs.length b) (xs:=xs) rep ok
    obtain ⟨_,_,_,term,_⟩ := (fields.formal src typed).apply fields.actual.1
    exact ⟨_,.focus src typed fields term⟩
  | cons frame fs ih =>
    rw [Demand.plug_cons] at rep
    cases frame with
    | arg x =>
      cases rep.application with
      | term fn arg =>
        obtain ⟨_,step⟩ := ih fn (Bool.and_eq_true_iff.mp ok).1
        exact ⟨_,.arg step arg⟩
      | inst fn read hit =>
        obtain ⟨_,step⟩ := ih fn (Bool.and_eq_true_iff.mp ok).2
        exact ⟨_,.inst step read hit⟩
    | subject f =>
      cases rep.application with
      | term fn arg =>
        obtain ⟨_,step⟩ := ih arg (Bool.and_eq_true_iff.mp ok).2
        exact ⟨_,.subject fn step⟩
      | inst _ read hit => exact (needed nonempty (MethodStep.core_inert hit read)).elim
    | proj side =>
      obtain ⟨_,_,arg,rfl⟩ := rep.projection
      cases side
      · rw [if_neg (by decide),check] at ok
        obtain ⟨_,step⟩ := ih arg ok
        exact ⟨_,.snd step⟩
      · rw [if_pos rfl,check] at ok
        obtain ⟨_,step⟩ := ih arg ok
        exact ⟨_,.fst step⟩
    | cases l r =>
      obtain ⟨_,_,_,_,_,subject,left,right,rfl⟩ := rep.branches
      simp only [check,Bool.and_eq_true] at ok
      obtain ⟨_,step⟩ := ih subject ok.1.1
      exact ⟨_,.cases step left right⟩

theorem At.contract {fs n} (nonempty : xs ≠ [])
    (rep : At s g cs (closeLams n (Demand.plug fs (apps (closeLams xs.length b) xs))) e)
    (ok : check Γ r e) : ∃ t, Sync s g b xs cs n fs e t := by
  induction n generalizing e r cs Γ with
  | zero => exact rep.in_frames nonempty ok
  | succ n ih =>
    rcases rep.binder with ⟨_,_,body,rfl⟩ | ⟨_,body,rfl⟩
    · cases r <;> simp [check] at ok
      obtain ⟨_,step⟩ := ih body ok
      exact ⟨_,.lam step⟩
    · cases r <;> simp [check] at ok
      obtain ⟨_,step⟩ := ih body ok
      exact ⟨_,.intro step⟩

-- A successful source run is enough to reconstruct one certificate
-- for every admissible budget, including open handler applications.
theorem At.recheck {fs n gs i o} (nonempty : xs ≠ [])
    (rep : At s g cs (closeLams n (Demand.plug fs (apps (closeLams xs.length b) xs))) e)
    (ok : Quantitative.verify Γ gs r e i = some o) :
    ∃ u, Sync s g b xs cs n fs e (erase u) ∧ check Γ r u ∧
      Quantitative.verify Γ gs r u = Quantitative.verify Γ gs r e := by
  unfold Quantitative.verify at ok
  split at ok <;> try contradiction
  rename_i valid
  obtain ⟨_,sync⟩ := rep.contract nonempty valid.2.2
  obtain ⟨_,used,_⟩ := Footprint.extract ok
  obtain ⟨u,rfl,checked,same⟩ := Quantitative.same_verifier valid.2.2 used sync.effect.2
  exact ⟨u,sync,checked,same⟩

-- Compute the size of the open result before copying any argument.
-- A local under the handler body still occupies one variable node.
open Index.Dimensions (Dim next join)

private def extent (weights : List Dim) (d : Nat) : Raw → Dim
  | .var i => if i < d then (1,1) else weights[i-d]?.getD (1,1)
  | .pi _ a b => join (extent weights d a) (extent weights (d+1) b)
  | .lam b => next (extent weights (d+1) b)
  | .proj _ x | .inj _ x | .neg x => next (extent weights d x)
  | .app x y | .ann x y | .both x y | .pair x y | .cut x y | .counter x y | .unpack x y =>
    join (extent weights d x) (extent weights d y)
  | .cases x y z =>
    let a := extent weights d x
    let b := extent weights d y
    let c := extent weights d z
    (a.1+b.1+c.1+1,max a.2 (max b.2 c.2)+1)
  | _ => (1,1)

def dimensions := extent [] 0

private theorem lift_size (x : Raw) (n d k) : extent [] k (lift n d x) = dimensions x := by
  suffices ∀ j, extent [] (j+k) (lift n d x) = extent [] j x by simpa [dimensions] using this 0
  intro j
  induction x generalizing d j with
  | var i => by_cases low : i < d <;> simp [lift,low,extent]
  | _ => simp_all [extent,lift,show ∀ i, i+k+1=i+1+k by omega]

private theorem size_exact (env : List Raw) (b : Raw) (d k) :
    extent [] k (instantiate env d b) = extent (env.map dimensions) d b := by
  induction b generalizing d k with
  | var i =>
    by_cases low : i < d
    · simp [instantiate,extent,low]
    · rw [instantiate,if_neg low,lift_size,extent,if_neg low,List.getElem?_map,Eliminators.read]
      cases env[i-d]? <;> simp [dimensions,extent]
  | _ => simp_all [extent,instantiate]

-- Later fields stay pending when only a prefix is consumed.
-- Count their complete applications before expanding any copies.
private def pending (initial : Dim) (xs : List Raw) :=
  xs.foldl (fun acc t => join acc (dimensions t)) initial

private theorem pending_apps (t : Raw) (xs) :
    dimensions (apps t xs) = pending (dimensions t) xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons x _ ih => exact ih (.app t x)

def fitsFields (b : Raw) (xs : List Raw) (rest : List Raw := []) : Bool :=
  let (size,depth) := pending (extent (xs.reverse.map dimensions) 0 b) rest
  size ≤ 32768 && depth ≤ 256

theorem fitsFields_iff (b xs) (rest : List Raw := []) : fitsFields b xs rest ↔
    let out := dimensions (apps (instantiate xs.reverse 0 b) rest)
    out.1 ≤ 32768 ∧ out.2 ≤ 256 := by
  rw [pending_apps]
  simp [fitsFields,dimensions,size_exact]

#print axioms At.fields
#print axioms Fields.formal
#print axioms beta_parallel
#print axioms Sync.effect
#print axioms Sync.unique
#print axioms At.contract
#print axioms At.recheck
#print axioms fitsFields_iff
end No.EventText.CoreReduct

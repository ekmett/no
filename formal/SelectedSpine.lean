import SubjectReplay
import MethodStep

/- Resolve an additive projection in the already charged method
   application. Every later operand is the same checked term in the
   same mixed telescope. -/
namespace No.EventText.Subject.Replay
open Eliminators Usage
open Explicit (Raw)
open Kernel (Grade)

variable {σ : Eliminators.Signature} {r : Rules} {x y a : Raw} {u v : Flow}

def Keeps (u v : Flow) := ∀ {i o}, run u i = some o → run v i = some o

private theorem both {u v : Flow} : Keeps (.alt u v) u ∧ Keeps (.alt u v) v := by
  constructor <;> intro i o paid <;> simp [run,Option.bind_eq_some_iff] at paid <;>
    obtain ⟨_,left,_,right,rfl,rfl⟩ := paid <;> assumption

-- This also applies if the unchosen arm uses caller resources. In
-- that case the successful additive check is essential.
theorem take_head (pick : Selection x y) (hit : synth r σ x = some (a,u)) :
    ∃ v, synth r σ y = some (a,v) ∧ Keeps u v := by
  induction pick generalizing a u with
  | same => exact ⟨_,hit,fun h => h⟩
  | left _ _ arm rest | right _ _ arm rest =>
    rw [synth] at hit
    obtain ⟨⟨ty,w⟩,head,ok⟩ := Option.bind_eq_some_iff.mp hit
    cases ty <;> try contradiction
    cases ok
    obtain ⟨v,typed,step⟩ := arm head
    simp [synth,Option.bind_eq_some_iff] at typed
    obtain ⟨_,_,left,_,_,right,_,⟨rfl,rfl⟩,rfl⟩ := typed
    first
    | exact (rest left).imp fun z hyp => ⟨hyp.1,fun paid => hyp.2 (both.1 (step paid))⟩
    | exact (rest right).imp fun z hyp => ⟨hyp.1,fun paid => hyp.2 (both.2 (step paid))⟩

-- Each substitution uses the written argument. In particular the
-- incoming child and the separately graded recursive call remain
-- separate positions, even when their indices or tags coincide.
inductive Operands (σ : Eliminators.Signature) :
    Raw → List Raw → Raw → List (Grade × Flow) → Prop where
  | done {a} : Operands σ a [] a []
  | arg {x a u} : Has σ x a u → Operands σ (instantiate [x] 0 b) xs t us →
      Operands σ (.pi q a b) (x::xs) t ((q,u)::us)

def charge (u : Flow) (us : List (Grade × Flow)) :=
  us.foldl (fun acc x => .seq acc (Quantitative.arg x.1 x.2)) u

theorem Keeps.charge {u v : Flow} (k : Keeps u v) (us) :
    Keeps (Replay.charge u us) (Replay.charge v us) := by
  induction us generalizing u v with
  | nil => exact k
  | cons x xs ih =>
    refine ih ?_
    intro i o hit
    obtain ⟨rest,first,last⟩ := Option.bind_eq_some_iff.mp hit
    exact Option.bind_eq_some_iff.mpr ⟨rest,k first,last⟩

theorem Operands.apply {xs a t us}
    (args : Operands σ a xs t us) (head : Has σ x a u) :
    Has σ (apps x xs) t (charge u us) := by
  induction args generalizing x u with
  | done => exact head
  | arg term _ ih => exact ih (.app head term)

theorem operands {xs} (sound : r.Sound σ.env) (ok : synth r σ (apps x xs) = some (a,u)) :
    ∃ p w us, synth r σ x = some (p,w) ∧ Operands σ p xs a us ∧ u = charge w us ∧
      ∀ h z, synth r σ h = some (p,z) → synth r σ (apps h xs) = some (a,charge z us) := by
  induction xs generalizing x with
  | nil => exact ⟨_,_,[],ok,.done,rfl,fun _ _ read => read⟩
  | cons t xs ih =>
    obtain ⟨_,_,us,fn,args,rfl,replay⟩ := ih (x:=.app x t) ok
    obtain ⟨q,dom,cod,w,v,head,arg,_,rfl,rfl,feed⟩ := synth_application sound fn
    exact ⟨_,_,(q,v)::us,head,.arg arg args,rfl,fun h z start => replay _ _ (feed h z start)⟩

#print axioms take_head
#print axioms operands


private theorem Keeps.wrap (keep : Keeps u v) (bs : Telescope) :
    Keeps (Replay.wrap bs u) (Replay.wrap bs v) := by
  induction bs with
  | nil => exact keep
  | cons d ds ih =>
    obtain ⟨q,a⟩ := d
    cases q
    · exact ih
    · intro i o ok
      have hit := ih (open_binder ok)
      change run (.bind (Replay.wrap ds v)) i = some o
      simp [run,hit]
    · exact ih

private theorem closed {bs : Telescope} (hit : test r
    {σ with locals := bs.reverse ++ σ.locals} a x = some u) :
    Signature.under (act r) σ (products bs a) (closeLams bs.length x) =
      some (closeLams bs.length x,wrap bs u) := by
  induction bs generalizing σ with
  | nil =>
    have neutral : ∀ b, x ≠ .lam b := by
      rintro b rfl
      obtain ⟨_,ok,_⟩ := test_result hit
      simp [synth,Signature.infer] at ok
    change test r σ a x = some u at hit
    change Signature.under _ _ a x = some (x,u)
    rw [Signature.under.eq_3 _ _ _ _ neutral]
    simp [act,hit]
  | cons d bs ih =>
    obtain ⟨q,dom⟩ := d
    have next := ih (σ:={σ with locals := (q,dom)::σ.locals}) (by simpa using hit)
    simp only [List.length_cons,closeLams]
    change Signature.under _ _ (.pi q dom (products bs a)) _ = _
    rw [Signature.under,next]
    rfl

theorem at_method {i} (route : Selection x (.atom i)) (xs) :
    selectMethod (apps x xs) = apps (.atom i) xs := by
  have head : spine x = (x,[]) := by cases route <;> rfl
  simp only [selectMethod,spine_apps,head,List.nil_append,route.complete (by simp)]

private def grades (a : Raw) := (telescope a).1.map Prod.fst

-- Substituting a field can expose additional products at the tail but
-- cannot change the grades of the binders already in the declaration.
private theorem existing (t x : Raw) (depth : Nat) :
    ∃ extra, grades (instantiate [x] depth t) = grades t ++ extra := by
  induction t generalizing depth with
  | pi q a b _ ih =>
    obtain ⟨extra,same⟩ := ih (depth+1)
    exact ⟨extra,congrArg (List.cons q) same⟩
  | _ => exact ⟨_,rfl⟩

theorem Operands.grades_at {t xs us} (args : Operands σ a xs t us)
    (full : xs.length = (telescope a).1.length) :
    us.map Prod.fst = (telescope a).1.map Prod.fst := by
  suffices ∀ qs extra, xs.length = List.length qs → grades a = qs ++ extra →
      us.map Prod.fst = qs from
    this _ [] (by simpa [grades]) (by simp [grades])
  clear full
  induction args with
  | done =>
    intro qs _ len _
    cases qs <;> simp_all
  | @arg b xs rest us q x a u src args ih =>
    intro qs extra len pref
    cases qs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨rfl,eq⟩ : q = v ∧ grades b = vs ++ extra := List.cons.inj pref
      obtain ⟨tail,expanded⟩ := existing b x 0
      rw [eq,List.append_assoc] at expanded
      exact congrArg (List.cons q) (ih _ _ (Nat.succ.inj len) expanded)

#print axioms Operands.grades_at

-- The declaration remains at the head, and the original and selected
-- terms pass precisely the same list of operand charges.
def Picked (r : Rules) (σ : Eliminators.Signature) (bs : Telescope)
    (goal fn : Raw) (xs : List Raw) (e : Global) (u : Flow) :=
  let localSig := {σ with locals := bs.reverse ++ σ.locals}
  let selected := apps (.atom e.key) xs
  Selection fn (.atom e.key) ∧ selectMethod (apps fn xs) = selected ∧
    ∃ result us old,
      synth r localSig fn = some (e.ty,old) ∧
      Operands localSig e.ty xs result us ∧
      us.map Prod.fst = (telescope e.ty).1.map Prod.fst ∧
      u = wrap bs (charge old us) ∧
      let v := wrap bs (charge .skip us)
      InScope σ bs goal selected v ∧ run u = run v

theorem pick {bs : Telescope} {h t e xs}
    (sound : r.Sound σ.env)
    (typed : under r σ (products bs (.app h t)) (closeLams bs.length (apps x xs)) = some u)
    (paid : ∀ tail, run u tail = some tail)
    (route : Selection x (.atom e.key))
    (decl : σ.globals e.key = some e.ty)
    (full : List.length xs = (telescope e.ty).1.length) :
    Picked r σ bs (.app h t) x xs e u := by
  let localSig := {σ with locals := bs.reverse ++ σ.locals}
  have localSound : r.Sound localSig.env := sound
  obtain ⟨⟨out,_⟩,read,rfl⟩ := Option.map_eq_some_iff.mp typed
  obtain ⟨_,_,_,rfl,body⟩ := enteredWith sound read
  obtain ⟨_,raw,goal⟩ := test_result body
  obtain ⟨ty,old,us,head,args,rfl,applyAt⟩ := operands localSound raw
  obtain ⟨z,known,step⟩ := take_head route head
  have atom : synth r localSig (.atom e.key) = some (e.ty,.skip) := by
    simp [synth,Signature.infer,Spine.ty,localSig,decl,←serial_parallel [],serial]
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (known.symm.trans atom))
  have selected := goal _ _ (applyAt _ _ known)
  have free : Keeps (wrap bs (charge old us)) (wrap bs (charge .skip us)) :=
    Keeps.wrap (Keeps.charge step us) bs
  have live := fun i => free (paid i)
  refine ⟨route,at_method route _,_,us,old,head,args,args.grades_at full,rfl,scoped_with sound ?_ live,?_⟩
  · exact Option.map_eq_some_iff.mpr ⟨_,closed selected,rfl⟩
  · exact funext fun i => (paid i).trans (live i).symm

#print axioms at_method
#print axioms pick
end No.EventText.Subject.Replay

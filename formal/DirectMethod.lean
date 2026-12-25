import MethodBody
import MethodSubstitution

/- Direct predicates retain their full LF result. A source can
   reserve a prefix of opaque premises between predicate and methods.
   The caller may omit unused premises from its DAG. The body sees
   those declarations at their original, earlier keys. -/
namespace No.EventText.Subject
open Eliminators Usage Replay
open Explicit (Raw)

namespace Method

private def lookup (s : Site) (key : Nat) : Option Raw := do
  let e ← s.premises[key/3-s.h.objects.length]?
  guard (key = e.key)
  return e.ty

def environment (s : Site) (g : Graph) : Eliminators.Signature :=
  {s.signature g with globals := fun k => g.globals k <|> lookup s k}

theorem extends_caller (s : Site) (g : Graph) :
    Extends (s.signature g).globals (environment s g).globals := by
  intro k ty hit
  change g.globals k = some ty at hit
  simp [environment,hit]

-- Check opaque premises against the predicate and earlier object
-- signature. No later method or generated projection can be a premise
-- of its own declaration. The product domains use the actual lexical
-- prefix, including every erased field.
def earlierSignature (s : Site) (g : Graph) : Eliminators.Signature :=
  {s.signature g with
    globals := fun k => if k % 3 = 2 ∧ s.h.objects.length ≤ k/3 then none else g.globals k}

def sorts (σ : Eliminators.Signature) (endTy : Raw) : Telescope → Bool
  | [] => (Replay.check σ .universe endTy).isSome
  | b::bs => (Replay.check σ .universe b.2).isSome &&
    sorts {σ with locals := b::σ.locals} endTy bs

theorem sorts_ok {σ : Eliminators.Signature} {t bs} (ok : sorts σ t bs) :
    (∀ (i : Nat) b, bs[i]? = some b →
      ∃ u, Has {σ with locals := (bs.take i).reverse ++ σ.locals} b.2 .universe u) ∧
    ∃ u, Has {σ with locals := bs.reverse ++ σ.locals} t .universe u := by
  induction bs generalizing σ with
  | nil =>
    obtain ⟨u,done⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨by simp,_,Replay.checked done⟩
  | cons b bs ih =>
    obtain ⟨hit,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u,term⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨domains,final⟩ := ih rest
    refine ⟨?_,by simpa using final⟩
    rintro (_|i) a slot
    · cases slot; exact ⟨_,Replay.checked term⟩
    · simpa using domains i a slot

def premisesOK (s : Site) (g : Graph) :=
  s.premises.all fun e =>
    let (bs,t) := telescope e.ty
    (g.globals e.key).all (· == e.ty) && sorts (earlierSignature s g) t bs

theorem premise_at {s : Source} {g : Graph} {i : Nat} {e : Global}
    (formed : premisesOK (site s) g) (slot : s.premises[i]? = some e) :
    e.key = methodKey s.h i ∧ s.ledger[i+1]? = some e ∧
    (environment (site s) g).globals e.key = some e.ty ∧
    sorts (earlierSignature (site s) g) (telescope e.ty).2 (telescope e.ty).1 := by
  have key := s.premiseKey slot
  have bounds := (List.getElem?_eq_some_iff.mp slot).choose
  have admitted := List.all_eq_true.mp formed e (List.mem_of_getElem? slot)
  obtain ⟨same,typed⟩ := Bool.and_eq_true_iff.mp admitted
  refine ⟨key,by simpa [Source.ledger,List.getElem?_append_left bounds],?_,typed⟩
  change (g.globals e.key <|> lookup (site s) e.key) = _
  cases found : g.globals e.key with
  | some t =>
    change (g.globals e.key).all (· == e.ty) at same
    simp [found] at same
    exact congrArg some same
  | none =>
    have pos : e.key/3-s.h.objects.length = i := by rw [key,methodKey,objectKey]; omega
    simp [lookup,site,pos,slot,guard]

#print axioms sorts_ok
#print axioms premise_at

-- A monomorphic Core declaration has one codomain, independent of
-- which object argument was supplied. It cannot witness changing
-- subject indices by assigning different result atoms at each call.
theorem fixed_codomain {Γ : Core.Ctx} {i q r a b x y u v}
    (first : Core.check Γ u (.app q a (.var i) x))
    (second : Core.check Γ v (.app r b (.var i) y)) : u = v := by
  simp [Core.check] at first second
  exact (Core.Ty.arr.inj (Option.some.inj (first.1.symm.trans second.1))).2.1

-- The tagged bridge only recognizes predicate applications to
-- concrete numerals. A constructor-headed subject cannot be a tag.
theorem no_tag (pred k : Nat) (head : Raw) (xs : List Raw) :
    simple pred (.app head (apps (.atom k) xs)) = none := by
  have apart : ∀ n, apps (.atom k) xs ≠ .num n := by
    intro n eq
    have impossible := congrArg (fun t => (spine t).1) eq
    simp [spine_apps,spine] at impossible
  cases head <;> try simp [simple]
  generalize apps (.atom k) xs = subject at *
  cases subject <;> first | rfl | exact False.elim (apart _ rfl)

#print axioms fixed_codomain
#print axioms no_tag

variable {s : Site} {g : Graph} {src dag immediate real raw after : String}

-- Check only the declaration. Its applicative body may mention open
-- formal parameters and earlier globals whose own products are closed.
structure Direct (s : Site) (g : Graph) (out : Raw) (src real raw after : String)
    extends Attachment s g out src real raw after where
  flow : Flow
  formed : premisesOK s g
  supported : applicable (environment s g).globals body
  typed : under {} (environment s g) method.ty (closeLams fields.length body) = some flow
  paid : run flow [] = some []

-- Check each opened declaration once at its original product.
def bodyFlow (σ : Eliminators.Signature) (ty : Raw) (n : Nat) (body : Raw) :
    Option {u // applicable σ.globals body ∧
      under {} σ ty (closeLams n body) = some u ∧ run u [] = some []} := do
  let ⟨u,checked⟩ ← (under {} σ ty (closeLams n body)).attach
  if ok : applicable σ.globals body ∧ run u [] = some [] then
    return ⟨u,ok.1,checked,ok.2⟩
  failure

def direct (s : Site) (g : Graph) (out : Raw) (src real raw after : String) :
    Option (Direct s g out src real raw after) := do
  let ⟨_,formed⟩ ← (guard (premisesOK s g) : Option Unit).attach
  let d ← attach s g out src real raw after
  let ⟨u,supported,typed,paid⟩ ← bodyFlow (environment s g) d.method.ty d.fields.length d.body
  return ⟨d,u,by simpa [guard] using formed,supported,typed,paid⟩

private theorem same_result {a b : Raw} (bs : Telescope)
    (eq : products bs a = products bs b) : a = b := by
  induction bs with
  | nil => exact eq
  | cons x xs ih => exact ih (Raw.pi.inj eq).2.2

variable {count : Nat} {mode : Rule}

structure Realizes (p : Replay.Program src dag immediate mode count)
    (d : Direct (site p.s) p.g p.r.term src real raw after) : Prop where
  premises : ∀ {i : Nat} {e : Global}, p.s.premises[i]? = some e →
    e.key = methodKey p.s.h i ∧ p.s.ledger[i+1]? = some e ∧
    (environment (site p.s) p.g).globals e.key = some e.ty ∧
    sorts (earlierSignature (site p.s) p.g) (telescope e.ty).2 (telescope e.ty).1
  declaration : DefinitionAt p.s.h p.s.ledger p.g d.method raw d.definition
  closed : Scoped 0 d.definition
  earlier : Earlier d.registry d.method.key d.definition
  step : ∃ selected, p.step.selected = some selected ∧ Forward d.registry selected d.reduced.term
  declared : Has (environment (site p.s) p.g) d.definition d.method.ty d.flow
  resultClosed : Scoped 0 d.reduced.term
  specialized :
    let σ := environment (site p.s) p.g
    let localSig := {σ with locals := p.s.scope.reverse ++ σ.locals}
    let value := instantiate d.fields.reverse 0 d.body
    ∃ caller uses v,
      p.left = wrap p.s.scope caller ∧
      Supplied localSig [] (telescope d.method.ty).1 d.fields uses ∧
      Has localSig value (result d.method d.fields) v ∧
      Continuation localSig d.body value (Replay.conclusion p.s) v ∧
      run caller = run (charge .skip uses) ∧ run caller = run v ∧
      InScope σ p.s.scope (Replay.conclusion p.s) (apps d.definition d.fields)
        (wrap p.s.scope (charge d.flow uses)) ∧
      InScope σ p.s.scope (Replay.conclusion p.s) value (wrap p.s.scope v) ∧
      Has σ d.reduced.term p.g.goal (wrap p.s.scope v) ∧
      run (wrap p.s.scope v) = run p.left

theorem Direct.realizes (p : Replay.Program src dag immediate mode count)
    (d : Direct (site p.s) p.g p.r.term src real raw after)
    (ok : Record.check p.plan inputs) : Realizes p d := by
  let σ := environment (site p.s) p.g
  let localSig := {σ with locals := p.s.scope.reverse ++ σ.locals}
  have goal : p.g.goal = products p.s.scope (Replay.conclusion p.s) :=
    p.origin.2.1.aligned.2.1
  obtain ⟨caller,us,frame,terms,same,len,actual,mid,written,conv⟩ :=
    d.arguments (p.passed ok) p.step.actual
  have target : actual = Replay.conclusion p.s := same_result p.s.scope (written.symm.trans goal)
  subst actual
  have args : Operands localSig d.method.ty d.fields (result d.method d.fields) us :=
    extend_operands terms (extends_caller (site p.s) p.g)
  have supplied := args.supplied len
  have paid := (p.step.charges ok).1.run_eq .skip
  rw [frame] at paid
  have live := unbind (congrFun paid [])
  rw [same] at live
  have input := d.typed
  rw [←rebuild d.method.ty, len] at input
  obtain ⟨fn,v,term,moved⟩ := method_continuation (σ:=localSig) supplied rfl d.supported input d.paid live
  have declared : Has σ d.definition d.method.ty d.flow := by
    rw [rebuild] at fn
    rw [Attachment.definition,len]
    exact fn
  have lifted : Has localSig d.definition d.method.ty d.flow := by
    simpa [localSig,σ,environment,Site.signature,site] using
      weaken_has declared p.s.scope.reverse (more:=σ.globals) (fun hit => hit)
  have used := same.trans (charge_same (Usage.reusable d.paid) us).symm
  have afterUse := same.trans moved.symm
  have continued := term.convert (goal:=Replay.conclusion p.s) (fun h => to_goal h conv)
  have result := carry (σ:=σ) (bs:=p.s.scope) continued.typed (congrFun paid) afterUse
  have finished : Has σ d.reduced.term p.g.goal (wrap p.s.scope v) := by
    rw [d.answer,goal]
    exact result.full
  refine ⟨fun slot => premise_at d.formed slot,d.declared,d.closed.1,d.closed.2,
    d.forward,declared,finished.closed_at,caller,us,v,frame,supplied,term.typed,continued,same,afterUse,
    carry (to_goal (args.apply lifted) conv) (congrFun paid) used,result,finished,?_⟩
  rw [Program.left,frame]
  exact wrap_same afterUse.symm _

#print axioms Direct.realizes
end Method

variable {src dag immediate real raw after tape record : String} {count : Nat} {mode : Rule}

def Replay.Program.opensDirect (p : Replay.Program src dag immediate mode count)
    (tape record real raw after : String) : Bool :=
  p.step.opens tape record && (Method.direct (site p.s) p.g p.r.term src real raw after).isSome

theorem Replay.Program.direct_body (p : Replay.Program src dag immediate mode count)
    (ok : p.opensDirect tape record real raw after) :
    ∃ d, Method.direct (site p.s) p.g p.r.term src real raw after = some d ∧ Method.Realizes p d := by
  obtain ⟨original,linked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,_,_,valid⟩ := p.step.opened original
  obtain ⟨d,hit⟩ := Option.isSome_iff_exists.mp linked
  exact ⟨d,hit,d.realizes p valid⟩

#print axioms Replay.Program.direct_body
end No.EventText.Subject

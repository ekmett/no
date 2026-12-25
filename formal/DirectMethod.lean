import MethodBody

/- Open direct predicates retain their full LF result. A source can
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

-- Opening a checked abstraction at the entire lexical telescope
-- computes capture-avoiding substitution, with no missing variables.
theorem instantiate_vars {n t} (limited : Scoped n t) :
    instantiate (variables n 0).reverse 0 t = t := by
  refine (agree (b:=[]) ?_).trans (serial_parallel [] t).symm
  intro i hit
  have bound := limited i hit
  simp [Eliminators.read,variables,bound]

theorem reopen {n body} (closed : Scoped 0 (closeLams n body)) :
    instantiate (variables n 0).reverse 0 body = body := by
  have limited : Scoped n body := by
    induction n generalizing body with
    | zero => exact closed
    | succ n ih =>
      have moved : closeLams (n+1) body = closeLams n (.lam body) := by
        clear closed ih
        induction n with
        | zero => rfl
        | succ n ih => exact congrArg Raw.lam ih
      rw [moved] at closed
      have old := ih closed
      intro i hit
      cases i with
      | zero => omega
      | succ i =>
        have := old i ((refs_step 0 i body).mpr hit)
        omega
  exact instantiate_vars limited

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

-- Check the closed body at its own declaration. No LF check of the
-- observed substitution is required.
structure Direct (s : Site) (g : Graph) (out : Raw) (src real raw after : String)
    extends Attachment s g out src real raw after where
  flow : Flow
  formed : premisesOK s g
  openScope : s.scope ≠ []
  typed : under {} (environment s g) method.ty (closeLams fields.length body) = some flow
  paid : run flow [] = some []

def direct (s : Site) (g : Graph) (out : Raw) (src real raw after : String) :
    Option (Direct s g out src real raw after) := do
  let ⟨_,formed⟩ ← (guard (premisesOK s g) : Option Unit).attach
  let d ← attach s g out src real raw after
  let ⟨u,hit⟩ ← (under {} (environment s g) d.method.ty d.definition).attach
  if ok : s.scope ≠ [] ∧ run u [] = some [] then
    return ⟨d,u,by simpa [guard] using formed,ok.1,hit,ok.2⟩
  failure

-- Specializing the generated motive cannot introduce a caller variable.
private theorem arm_local {m n d t} (use : ArmUse m n d t) (p : Nat) :
    Scoped d (instantiate [.atom p] (n+1+d) t) := by
  induction use with
  | field closed =>
    rw [(closed.mono (Nat.le_add_left ..)).instantiate_fixed]; exact closed
  | @applied d xs len args =>
    rw [instantiate_apps_at]
    apply Scoped.apps
    · simp [instantiate,Eliminators.read,lift]
    · intro x mem
      obtain ⟨y,bound,rfl⟩ := List.mem_map.mp mem
      have valid := args y bound
      rw [(valid.mono (Nat.le_add_left ..)).instantiate_fixed]
      exact valid
  | pi _ _ l r => simpa [instantiate,Nat.add_assoc] using And.intro l r
  | both _ _ l r =>
    simpa [instantiate,Scoped,refs,or_imp,forall_and] using And.intro l r

private theorem terminal_scoped {bs : Telescope} {t : Raw} {n}
    (closed : Scoped n (products bs t)) : Scoped (n+bs.length) t := by
  induction bs generalizing n with
  | nil => exact closed
  | cons b bs ih =>
    have tail : Scoped (n+1) (products bs t) := by
      change Scoped n (.pi b.1 b.2 (products bs t)) at closed
      simp at closed
      exact closed.2
    simpa [Nat.add_assoc,Nat.add_comm 1 bs.length] using ih tail

private theorem direct_scope {s : Source} {j name f xs}
    (openScope : s.scope ≠ [])
    (slot : s.d.ctors[j]? = some (name,f))
    (head : s.subject = apps (.atom (objectKey (s.d.first+j))) xs) :
    xs = variables s.scope.length 0 ∧ (telescope f.dataRaw).1 = s.scope := by
  rcases s.goal_ok with ⟨_,_,stuck⟩ | ⟨_,c,mem,shape,value⟩ | ⟨closed,_⟩
  · have bad := congrArg (fun t => (spine t).1) (stuck.symm.trans head)
    simp [spine_apps,spine] at bad
  · obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_,_,prior,rfl⟩ := actual_slot hit
    have matching := congrArg spine (head.symm.trans value)
    simp [spine_apps,spine,objectKey] at matching
    have eq : j = k := by omega
    subst k
    cases Option.some.inj (prior.symm.trans slot)
    exact ⟨matching.2,congrArg Prod.fst shape⟩
  · exact (openScope closed).elim

variable {count : Nat} (p : Replay.Program src dag immediate .dependent count)
  (d : Direct (site p.s) p.g p.r.term src real raw after)

-- For a direct open case the goal reader requires the constructor at
-- its own variables. Recover that argument list at the selected head.
theorem Direct.specialization (ok : Record.check p.plan inputs) :
    d.fields = variables p.s.scope.length 0 ∧ d.method.ty = p.g.goal := by
  obtain ⟨mode,_,_⟩ := p.origin
  obtain ⟨j,name,f,xs,row,e,_,_,_,_,_,_,_,_,_,slot,_,head,atRow,_,entry,sym,_,_,chosen,
    _,_,_,_,_,_,_,one,_⟩ := p.passed ok
  rw [(one mode).1,sym] at chosen
  have same := congrArg (strip (site p.s).scope.length) (Option.some.inj (chosen.symm.trans d.selected))
  rw [strip_lams,strip_lams] at same
  have args := congrArg spine (Option.some.inj same)
  simp [Global.symbol,spine_apps,spine] at args
  obtain ⟨vars,dom⟩ := direct_scope (s:=p.s) d.openScope slot head
  have types : d.method.ty = row.symbol.ty := by
    have first := p.step.actual _ (List.mem_of_getElem? entry)
    rw [args.1] at first
    rw [sym]
    exact Option.some.inj ((p.step.actual _ d.active).symm.trans first)
  have full := atRow.fields slot
  have grades := atRow.grades
  rw [mode] at full grades
  have telescopeEq : (telescope d.method.ty).1 = p.s.scope :=
    types.symm ▸ (full.one_layer grades (p.s.d.constructorAt slot).2).trans dom
  have closed : Scoped 0 d.method.ty := by
    obtain ⟨_,_,_,_,registered,_,ty⟩ := atRow
    rw [types,registered,Global.symbol]
    simp only [ty,methodType]
    exact arm_local (arm_use _ (p.s.d.constructorAt slot).2) _
  have lexical : d.fields = variables p.s.scope.length 0 := args.2.symm.trans vars
  refine ⟨lexical,?_⟩
  rw [←rebuild d.method.ty,telescopeEq] at closed
  have fixed : Scoped p.s.scope.length (telescope d.method.ty).2 := by simpa using terminal_scoped closed
  rw [d.target,result,lexical,instantiate_vars fixed]
  exact (rebuild d.method.ty).symm.trans (by rw [telescopeEq]; rfl)

private theorem same_result {a b : Raw} (bs : Telescope)
    (eq : products bs a = products bs b) : a = b := by
  induction bs with
  | nil => exact eq
  | cons x xs ih => exact ih (Raw.pi.inj eq).2.2

structure Realizes (p : Replay.Program src dag immediate .dependent count)
    (d : Direct (site p.s) p.g p.r.term src real raw after) : Prop where
  premises : ∀ {i : Nat} {e : Global}, p.s.premises[i]? = some e →
    e.key = methodKey p.s.h i ∧ p.s.ledger[i+1]? = some e ∧
    (environment (site p.s) p.g).globals e.key = some e.ty ∧
    sorts (earlierSignature (site p.s) p.g) (telescope e.ty).2 (telescope e.ty).1
  declaration : DefinitionAt p.s.h p.s.ledger p.g d.method raw d.definition
  closed : Scoped 0 d.definition
  earlier : Earlier d.registry d.method.key d.definition
  fields : d.fields = variables p.s.scope.length 0
  step : ∃ selected, p.step.selected = some selected ∧ Forward d.registry selected d.reduced.term
  openBody : InScope (environment (site p.s) p.g) p.s.scope (Replay.conclusion p.s) d.body d.flow
  specialized : Has (environment (site p.s) p.g) d.reduced.term p.g.goal d.flow
  same : run d.flow = run p.left
  applied : ∃ u v,
    InScope (environment (site p.s) p.g) p.s.scope (Replay.conclusion p.s)
      (apps d.definition d.fields) (wrap p.s.scope u) ∧
    p.left = wrap p.s.scope v ∧ run v = run u

theorem Direct.realizes (ok : Record.check p.plan inputs) : Realizes p d := by
  let σ := environment (site p.s) p.g
  have goal : p.g.goal = products p.s.scope (Replay.conclusion p.s) :=
    p.origin.2.1.aligned.2.1
  obtain ⟨names,exactGoal⟩ := d.specialization p ok
  have len : d.fields.length = p.s.scope.length := by simp [names,variables]
  have scope := d.typed
  rw [exactGoal,goal,len] at scope
  have paid := Usage.reusable d.paid
  have typed : InScope σ p.s.scope (Replay.conclusion p.s) d.body d.flow :=
    scoped_with (plain _) scope (congrFun paid)
  have exact : d.reduced.term = d.definition := by
    have closed := d.closed.1
    unfold Attachment.definition at closed
    rw [len] at closed
    rw [d.answer,Attachment.definition,len,names,reopen closed]
    rfl
  have body : Has σ d.definition p.g.goal d.flow := by
    rw [Attachment.definition,len,goal]
    exact typed.full
  have paidBefore := (p.step.charges ok).1.run_eq .skip
  refine ⟨fun slot => premise_at d.formed slot,d.declared,d.closed.1,d.closed.2,names,d.forward,typed,exact.symm ▸ body,
    paid.trans paidBefore.symm,?_⟩
  obtain ⟨v,uses,frame,terms,matchUse⟩ := d.arguments (p.passed ok) p.step.actual
  have lifted : Has {σ with locals := p.s.scope.reverse ++ σ.locals} d.definition d.method.ty d.flow := by
    rw [exactGoal]
    simpa [σ,environment,Site.signature,site] using
      weaken_has body p.s.scope.reverse (more:=σ.globals) (fun hit => hit)
  have applied := (extend_operands terms (extends_caller (site p.s) p.g)).apply lifted
  have same := same_result p.s.scope (d.target.symm.trans goal)
  rw [same] at applied
  have cost := matchUse.trans (charge_same paid uses).symm
  rw [frame] at paidBefore
  exact ⟨_,v,carry applied (congrFun paidBefore) cost,frame,cost⟩

#print axioms Direct.specialization
#print axioms Direct.realizes
end Method

variable {src dag immediate real raw after tape record : String} {count : Nat}

def Replay.Program.opensDirect (p : Replay.Program src dag immediate .dependent count)
    (tape record real raw after : String) : Bool :=
  p.step.opens tape record && (Method.direct (site p.s) p.g p.r.term src real raw after).isSome

theorem Replay.Program.direct_body (p : Replay.Program src dag immediate .dependent count)
    (ok : p.opensDirect tape record real raw after) :
    ∃ d, Method.direct (site p.s) p.g p.r.term src real raw after = some d ∧ Method.Realizes p d := by
  obtain ⟨original,linked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,_,_,valid⟩ := p.step.opened original
  obtain ⟨d,hit⟩ := Option.isSome_iff_exists.mp linked
  exact ⟨d,hit,d.realizes p valid⟩

#print axioms Replay.Program.direct_body
end No.EventText.Subject

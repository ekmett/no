import DirectMethod

/- A definition may expose another saturated global at the head.
   Reuse its typed actuals and the earlier source slot. Declaration
   order justifies descent only for heads written in the definition. -/
namespace No.EventText.Subject.Method
open Eliminators Replay Usage
open Explicit (Raw)

structure Cursor where
  source : String
  method : Global
  fields : List Raw
  body : Raw
  later : Bindings
  fits : CoreReduct.fitsFields body fields

def Cursor.code (c : Cursor) := closeLams c.fields.length c.body
def Cursor.value (c : Cursor) := instantiate c.fields.reverse 0 c.body
def Cursor.bindings (c : Cursor) := (c.method,c.code)::c.later
def Cursor.args (c : Cursor) := (spine c.value).2

variable {s : Site} {g : Graph} {out : Raw} {c : Cursor}
  {src dag immediate real raw after next : String}

def Direct.start (d : Direct s g out src real raw after) : Cursor :=
  ⟨real,d.method,d.fields,d.body,[],CoreReduct.fitsClosed.fits d.fits⟩

-- A new source inserts just one body into the already checked
-- statement. The selected slot and all later declarations stay put.
structure Move (s : Site) (g : Graph) (c : Cursor) (next : String) where
  j : Nat
  method : Global
  body : Raw
  args : List Raw
  current : args = c.args
  defn : Text s j method c.source next
  flow : Flow
  head : (spine c.body).1 = .atom method.key
  entry : s.ledger[j+1]? = some method
  key : method.key = methodKey s.h j
  declared : (environment s g).globals method.key = some method.ty
  arity : c.args.length = (telescope method.ty).1.length
  written : text s j method c.source next = some defn
  parsed : defn.term = some (closeLams c.args.length body)
  fits : CoreReduct.fitsClosed s.scope.length body c.args
  prior : Delta.earlier (s.h.objects.length+j) (closeLams c.args.length body)
  supported : applicable (environment s g).globals body
  typed : under {} (environment s g) method.ty (closeLams c.args.length body) = some flow
  paid : run flow [] = some []

def Move.result (d : Move s g c next) : Cursor :=
  ⟨next,d.method,d.args,d.body,c.bindings,by rw [d.current]; exact CoreReduct.fitsClosed.fits d.fits⟩

private theorem Move.result_eq (d : Move s g c next) :
    d.result = ⟨next,d.method,c.args,d.body,c.bindings,CoreReduct.fitsClosed.fits d.fits⟩ := by
  simp [result,d.current]

def move (s : Site) (g : Graph) (c : Cursor) (next : String) : Option (Move s g c next) := do
  let .atom k := (spine c.body).1 | failure
  let j := k/3 - s.h.objects.length
  let ⟨e,entry⟩ ← s.ledger[j+1]?.attach
  let ⟨defn,written⟩ ← (text s j e c.source next).attach
  let ⟨term,parsed⟩ ← defn.term.attach
  -- Materialize the preceding guarded value once. Retain its operands
  -- for the next cursor instead of expanding the same value again.
  let args := c.args
  let ⟨body,peeled⟩ ← (strip args.length term).attach
  let ⟨_,room⟩ ← (guard (CoreReduct.fitsClosed s.scope.length body args) : Option Unit).attach
  guard (CoreReduct.fitsFields term [] args)
  let σ := environment s g
  let ⟨u,supported,typed,paid⟩ ← bodyFlow σ e.ty args.length body
  if ok : (spine c.body).1 = .atom e.key ∧ e.key = methodKey s.h j ∧
      σ.globals e.key = some e.ty ∧ args.length = (telescope e.ty).1.length ∧
      Delta.earlier (s.h.objects.length+j) term then
    have eq := strip_exact peeled
    let ⟨head,key,known,len,early⟩ := ok
    return ⟨j,e,body,args,rfl,defn,u,head,entry,key,known,len,written,parsed.trans (congrArg some eq),
      by simpa [guard] using room,eq ▸ early,supported,typed,paid⟩
  failure

-- The library is indexed by source keys, independent of DAG addresses.
def EarlierBodies (defs : Bindings) :=
  defs.Pairwise (fun a b => a.1.key < b.1.key)

def Contains (env : Prefix) (defs : Bindings) :=
  ∀ pair ∈ defs, env.body pair.1.key = some pair.2

def registry (s : Site) (defs : Bindings) : Prefix :=
  { installed s.h.data with body := fun k =>
      (defs.find? (fun d => d.1.key == k)).map Prod.snd }

theorem contains (s : Site) {defs : Bindings} (order : EarlierBodies defs) :
    Contains (registry s defs) defs := by
  induction defs with
  | nil => simp [Contains]
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    intro y hit
    rcases List.mem_cons.mp hit with rfl|mem
    · simp [registry]
    · simpa [registry,Nat.ne_of_lt (first _ mem)] using ih rest y mem

-- Each checked declaration agrees with its occurrence in the lexical
-- statement, and extends the same table of typed earlier objects.
inductive Definitions (s : Site) (g : Graph) (src : String) : String → Bindings → Prop
  | empty : Definitions s g src src []
  | add {before after prior j e body u}
      (old : Definitions s g src before prior)
      (defn : Text s j e before after)
      (registered : s.ledger[j+1]? = some e) (key : e.key = methodKey s.h j)
      (written : text s j e before after = some defn) (parsed : defn.term = some body)
      (known : (environment s g).globals e.key = some e.ty)
      (early : Delta.earlier (s.h.objects.length+j) body)
      (typed : Has (environment s g) body e.ty u) (paid : run u [] = some []) :
      Definitions s g src after ((e,body)::prior)

private theorem head_ref {t : Raw} {k} (head : (spine t).1 = .atom k) (n d : Nat) :
    Ref.global k ∈ refs d (closeLams n t) := by
  induction n generalizing d with
  | zero =>
    rw [closeLams,←spine_eq t,refs_apps,head]
    simp [refs]
  | succ n ih => exact ih (d+1)

-- One reusable state for both the initial method and each continuation.
structure Live (s : Site) (g : Graph) (src : String) (out goal : Raw) (left : Flow)
    (c : Cursor) : Prop where
  definitions : Definitions s g src c.source c.bindings
  ordered : EarlierBodies c.bindings
  bounded : CoreReduct.fitsClosed s.scope.length c.body c.fields
  reached : ∀ env, Contains env c.bindings → ∃ selected, s.selection out = some selected ∧
    Forward env selected (closeLams s.scope.length c.value)
  continuation :
    let σ := environment s g
    ∃ caller u, left = wrap s.scope caller ∧ run caller = run u ∧
      Continuation {σ with locals := s.scope.reverse ++ σ.locals} c.body c.value goal u

variable {goal : Raw} {left : Flow}

theorem Live.descend (valid : Live s g src out goal left c) (d : Move s g c next) :
    d.method.key/3 < c.method.key/3 := by
  have prior := valid.definitions
  unfold Cursor.bindings at prior
  cases prior with
  | add _ _ _ key _ _ _ early _ _ =>
    have bound := List.all_eq_true.mp early _ (head_ref d.head c.fields.length 0)
    rw [key,d.key]
    rw [d.key] at bound
    simp [methodKey,objectKey] at bound ⊢
    omega

theorem Live.advance (valid : Live s g src out goal left c) (d : Move s g c next)
    (paid : ∀ r, run left r = some r) :
    Live s g src out goal left d.result := by
  rw [d.result_eq]
  obtain ⟨caller,u,eq,same,continued⟩ := valid.continuation
  rw [eq] at paid
  have live := unbind (paid [])
  rw [same] at live
  obtain ⟨head,closed,v,resume,usage⟩ := continued.resume d.head d.declared d.arity rfl d.supported
    d.typed d.paid live
  refine ⟨.add valid.definitions d.defn d.entry d.key d.written d.parsed d.declared d.prior
    closed d.paid,?_,d.fits,?_,caller,v,eq,same.trans usage.symm,resume⟩
  · have lt : d.method.key < c.method.key := by have := valid.descend d; omega
    have rest := (List.pairwise_cons.mp valid.ordered).1
    exact List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr
      ⟨lt,fun x mem => Nat.lt_trans lt (rest _ mem)⟩,valid.ordered⟩
  · intro env library
    obtain ⟨selected,used,before⟩ := valid.reached env
      (fun x mem => library x (List.mem_cons_of_mem _ mem))
    have expand : Forward env (.atom d.method.key) (closeLams c.args.length d.body) :=
      .delta (library _ List.mem_cons_self)
    refine ⟨selected,used,.trans before (close_forward ?_ _)⟩
    have current : apps (.atom d.method.key) c.args = c.value := by
      rw [←head]; exact spine_eq _
    rw [←current]
    exact .trans (applied expand c.args) ((CoreReduct.beta_parallel c.args d.body).2 env)

def follow (s : Site) (g : Graph) (c : Cursor) (sources : List String) :=
  sources.foldlM (fun here text => (move s g here text).map Move.result) c

-- Each additional source opens a strictly earlier slot. There is no
-- fixed reduction depth, and no annotation for any intermediate term.
theorem Live.followed {sources last} (valid : Live s g src out goal left c)
    (paid : ∀ r, run left r = some r) (done : follow s g c sources = some last) :
    Live s g src out goal left last ∧ last.source = sources.getLastD c.source ∧
    last.method.key/3 + sources.length ≤ c.method.key/3 := by
  induction sources generalizing c with
  | nil => cases done; exact ⟨valid,rfl,Nat.le_refl _⟩
  | cons text rest ih =>
    obtain ⟨_,first,tail⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨step,_,rfl⟩ := Option.map_eq_some_iff.mp first
    obtain ⟨result,source,remaining⟩ := ih (valid.advance step paid) tail
    have lt := valid.descend step
    simp only [Move.result] at remaining
    exact ⟨result,by rw [List.getLastD_cons]; exact source,by simp only [List.length_cons]; omega⟩

-- An arbitrary successful prefix satisfies both the source-slot
-- bound and the expansion limit, including the enclosing caller.
theorem Live.prefix_bounds {before after : List String} {last}
    (valid : Live s g src out goal left c)
    (paid : ∀ r, run left r = some r)
    (done : follow s g c (before ++ after) = some last) :
    ∃ reached, follow s g c before = some reached ∧
      reached.method.key/3 + before.length ≤ c.method.key/3 ∧
      let size := CoreReduct.dimensions (closeLams s.scope.length reached.value)
      size.1 ≤ 32768 ∧ size.2 ≤ 256 := by
  rw [follow,List.foldlM_append] at done
  obtain ⟨reached,hit,_⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨atPrefix,_,limit⟩ := valid.followed (sources:=before) paid hit
  exact ⟨reached,hit,limit,(CoreReduct.fitsClosed_iff ..).mp atPrefix.bounded⟩

#print axioms Live.prefix_bounds

variable {mode : Rule} {count : Nat}
  (p : Replay.Program src dag immediate mode count)
  (d : Direct (site p.s) p.g p.r.term src real raw after)

theorem Direct.live (ok : Record.check p.plan inputs) :
    Live (site p.s) p.g src p.r.term (Replay.conclusion p.s) p.left d.start := by
  have initial := d.realizes p ok
  obtain ⟨caller,_,u,eq,_,_,keep,_,same,_⟩ := initial.specialized
  refine ⟨.add .empty d.defn d.entry d.key d.written d.parsed
    (extends_caller (site p.s) p.g (p.step.actual _ d.active))
    d.prior initial.declared d.paid,by simp [EarlierBodies,start,Cursor.bindings],
    d.fits,?_,caller,u,eq,same,keep⟩
  intro env library
  exact d.forward_at (library _ List.mem_cons_self)

-- Bind both observed graphs to the full set of source definitions.
-- The original caller must contain every declaration opened along
-- this route. The final graph can omit those that are now unreachable.
def Observed (s : Site) (g : Graph) (c : Cursor) (original final : String) :=
  ∃ first last, readBound s.h s.ledger c.bindings original = some first ∧
    readBound s.h s.ledger c.bindings final = some last ∧
    (∀ b ∈ c.bindings, b.1.name ∈ first.uses) ∧
    first.name = g.name ∧ first.goal = g.goal ∧ first.binders = g.binders ∧
    first.term = g.term ∧ first.termBinders = g.termBinders ∧
    last.name = g.name ∧ last.goal = g.goal ∧ last.binders = g.binders ∧
    last.term = closeLams s.scope.length c.value ∧ last.termBinders = []

def observe (s : Site) (g : Graph) (c : Cursor) (original final : String) : Bool :=
  (readBound s.h s.ledger c.bindings original).any fun first =>
    (readBound s.h s.ledger c.bindings final).any fun last =>
      c.bindings.all (fun b => first.uses.contains b.1.name) &&
      decide (first.name = g.name ∧ first.goal = g.goal ∧ first.binders = g.binders ∧
        first.term = g.term ∧ first.termBinders = g.termBinders ∧
        last.name = g.name ∧ last.goal = g.goal ∧ last.binders = g.binders ∧
        last.term = closeLams s.scope.length c.value ∧ last.termBinders = [])

theorem observation_iff {original final} :
    observe s g c original final ↔ Observed s g c original final := by
  simp [observe,Observed,Option.any_eq_true,List.all_eq_true]

structure Finished (p : Replay.Program src dag immediate mode count)
    (c : Cursor) (original final : String) : Prop where
  observed : Observed (site p.s) p.g c original final
  live : Live (site p.s) p.g src p.r.term (Replay.conclusion p.s) p.left c
  steps : ∃ chosen, p.step.selected = some chosen ∧
    Forward (registry (site p.s) c.bindings) chosen (closeLams p.s.scope.length c.value)
  endpoint :
    let σ := environment (site p.s) p.g
    ∃ u, InScope σ p.s.scope (Replay.conclusion p.s) c.value u ∧
      Has σ (closeLams p.s.scope.length c.value) p.g.goal u ∧ run u = run p.left

theorem finish {original final} (ok : Record.check p.plan inputs)
    (live : Live (site p.s) p.g src p.r.term (Replay.conclusion p.s) p.left c)
    (seen : observe (site p.s) p.g c original final) : Finished p c original final := by
  obtain ⟨caller,u,eq,same,continued⟩ := live.continuation
  refine ⟨observation_iff.mp seen,live,live.reached _ (contains _ live.ordered),?_⟩
  have paid := (p.step.charges ok).1.run_eq .skip
  change run p.left = _ at paid
  rw [eq] at paid
  have body := carry (σ:=environment (site p.s) p.g) (bs:=p.s.scope)
    continued.typed (congrFun paid) same
  refine ⟨_,body,?_,?_⟩
  · rw [p.origin.2.1.aligned.2.1]; exact body.full
  · rw [eq]
    exact wrap_same same.symm _

#print axioms Live.descend
#print axioms Live.advance
#print axioms Live.followed
#print axioms Direct.live
#print axioms finish
end No.EventText.Subject.Method

namespace No.EventText.Subject.Replay.Program
open Method
variable {src dag immediate tape record real raw after original final : String}
    {mode : Eliminators.Rule} {count : Nat} (p : Program src dag immediate mode count)

-- Each extra statement supplies one earlier definition. The original
-- opening is used once. The full statement's two native graphs are
-- checked at the original root and at the end of the requested path.
def follows (tape record real raw after : String) (sources : List String)
    (original final : String) : Bool :=
  p.step.opens tape record &&
    (direct (site p.s) p.g p.r.term src real raw after).any fun d =>
      (follow (site p.s) p.g d.start sources).any fun last =>
        Method.observe (site p.s) p.g last original final

theorem followed {sources}
    (ok : p.follows tape record real raw after sources original final) :
    ∃ d last, direct (site p.s) p.g p.r.term src real raw after = some d ∧
      follow (site p.s) p.g d.start sources = some last ∧
      last.source = sources.getLastD real ∧ last.method.key/3 + sources.length ≤ d.method.key/3 ∧
      Realizes p d ∧ Finished p last original final := by
  simp only [follows,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨first,d,hit,last,done,seen⟩ := ok
  obtain ⟨_,_,_,_,valid⟩ := p.step.opened first
  have start := d.live p valid
  obtain ⟨live,source,bound⟩ := start.followed (congrFun ((p.step.charges valid).1.run_eq .skip)) done
  exact ⟨d,last,hit,done,source,bound,d.realizes p valid,finish p valid live seen⟩

#print axioms followed
end No.EventText.Subject.Replay.Program

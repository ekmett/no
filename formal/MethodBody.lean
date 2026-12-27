import MethodReplay
import DefinitionCase

/- A selected method can have one explicit, closed body. Keep the
   remaining declarations unchanged and forbid references forward
   across the definition, including to its own slot. -/
namespace No.EventText.Subject.Method
open Eliminators Replay Usage
open Explicit (Raw)
variable {σ : Eliminators.Signature}

-- A later graph can materialize an earlier declaration omitted by
-- the caller. All existing lookups and lexical positions must agree.
def Extends (old more : Nat → Option Raw) :=
  ∀ {k a}, old k = some a → more k = some a

private theorem weaken (σ : Eliminators.Signature) (tail : Telescope) (t : Raw)
    {moreGlobals : Nat → Option Raw} (extendsAt : Extends σ.globals moreGlobals) :
    let more := {σ with locals := σ.locals ++ tail, globals := moreGlobals}
    (∀ z, σ.infer t = some z → more.infer t = some z) ∧
    ∀ a u, σ.check a t = some u → more.check a t = some u := by
  have both (s : Eliminators.Signature) (x : Raw) (neutral : ∀ b, x ≠ .lam b)
      (kept : ∀ z, s.infer x = some z →
        Signature.infer {s with locals := s.locals ++ tail, globals := moreGlobals} x = some z) :
      ∀ a u, s.check a x = some u →
        Signature.check {s with locals := s.locals ++ tail, globals := moreGlobals} a x = some u := by
    intro a u hit
    rw [Signature.check.eq_2 _ _ _ _ neutral] at hit ⊢
    obtain ⟨z,found,ok⟩ := Option.bind_eq_some_iff.mp hit
    rw [kept z found]
    exact ok
  induction t generalizing σ with
  | lam t ih =>
    refine ⟨fun z hit => by simp [Signature.infer] at hit,?_⟩
    intro a u hit
    obtain ⟨q,x,y,v,entry,body,rfl⟩ := Signature.lambda hit
    rw [Signature.check]
    dsimp only
    simp only [entry]
    exact Option.bind_eq_some_iff.mpr ⟨v,(ih {σ with locals := (q,x)::σ.locals} extendsAt).2 _ _ body,rfl⟩
  | atom k =>
    have kept (z) (hit : σ.infer (.atom k) = some z) :
        Signature.infer {σ with locals := σ.locals ++ tail, globals := moreGlobals}
          (.atom k) = some z := by
      rw [Signature.infer] at hit ⊢
      obtain ⟨ty,found,done⟩ := Option.bind_eq_some_iff.mp hit
      exact Option.bind_eq_some_iff.mpr ⟨ty,extendsAt found,done⟩
    exact ⟨kept,both _ _ (by simp) kept⟩
  | var i =>
    have kept (z) (hit : σ.infer (.var i) = some z) :
        Signature.infer {σ with locals := σ.locals ++ tail, globals := moreGlobals} (.var i) = some z := by
      rw [Signature.infer] at hit ⊢
      obtain ⟨⟨q,a⟩,found,done⟩ := Option.bind_eq_some_iff.mp hit
      cases done
      have room := (List.getElem?_eq_some_iff.mp found).choose
      have inside : i < (σ.locals.map Prod.fst).length := by simpa using room
      simp [List.getElem?_append_left room,found,Quantitative.lookup,List.getElem?_map,
        List.getElem?_append_left inside,List.take_append_of_le_length (Nat.le_of_lt inside)]
    exact ⟨kept,both _ _ (by simp) kept⟩
  | app f x ih ik =>
    have kept (z) (hit : σ.infer (.app f x) = some z) :
        Signature.infer {σ with locals := σ.locals ++ tail, globals := moreGlobals} (.app f x) = some z := by
      rw [Signature.infer] at hit ⊢
      obtain ⟨head,found,push⟩ := Option.bind_eq_some_iff.mp hit
      rw [(ih σ extendsAt).1 _ found]
      simp only [Option.bind_eq_bind,Option.bind_some]
      simp only [Signature.view_strict,Signature.argument_strict] at push ⊢
      unfold Signature.push at push ⊢
      split at push <;> try contradiction
      next q a b eq =>
        obtain ⟨v,read,done⟩ := Option.bind_eq_some_iff.mp push
        exact Option.bind_eq_some_iff.mpr ⟨v,(ik σ extendsAt).2 _ _ read,done⟩
    exact ⟨kept,both _ _ (by simp) kept⟩
  | _ =>
    constructor
    · simp only [Signature.infer]; exact fun _ h => h
    · apply both _ _ (by simp)
      simp only [Signature.infer]; exact fun _ h => h

private theorem weaken_formed {t c} (ok : σ.formed t = some c) (tail : Telescope)
    {more} (add : Extends σ.globals more) :
    {σ with locals := σ.locals ++ tail, globals := more}.formed t = some c := by
  refine Signature.formed_induction (P := fun s x d => Extends s.globals more →
    {s with locals := s.locals ++ tail, globals := more}.formed x = some d) ?_ ?_ ?_ ok add
  · exact fun _ _ => Signature.formed_universe _
  · exact fun s x _ hit keep => Signature.formed_of_check ((weaken s tail x keep).2 _ _ hit)
  · exact fun _ _ _ _ _ _ grade dom body keep =>
      Signature.formed_pi.mpr ⟨⟨_,dom keep,grade⟩,body keep⟩

private theorem weaken_small {t} (ok : σ.Small t) (tail : Telescope)
    {more} (add : Extends σ.globals more) :
    Eliminators.Signature.Small {σ with locals := σ.locals ++ tail, globals := more} t := by
  induction ok with
  | formed h => exact .formed (weaken_formed h tail add)
  | both _ _ left right => exact .both left right

theorem weaken_has {t a u} (ok : Has σ t a u) (tail : Telescope)
    {more} (add : Extends σ.globals more) :
    Has {σ with locals := σ.locals ++ tail, globals := more} t a u := by
  induction ok with
  | decision d => exact .decision d
  | spine hit => exact .spine ((weaken _ tail _ add).2 _ _ hit)
  | productArg _ formed fn => exact .productArg (fn add) (weaken_formed formed tail add)
  | familyArg _ dom body fn =>
    exact .familyArg (fn add) (weaken_small dom tail add) (weaken_small body tail add)
  | lam _ ih => exact .lam (ih add)
  | project _ ih => exact .project (ih add)
  | pair _ _ l r => exact .pair (l add) (r add)
  | app _ _ l r => exact .app (l add) (r add)
  | convert _ conv ih => exact .convert (ih add) conv

theorem extend_operands {a xs t us} (args : Operands σ a xs t us)
    {more} (add : Extends σ.globals more) :
    Operands {σ with globals := more} a xs t us := by
  induction args with
  | done => exact .done
  | arg arg _ ih =>
    apply Operands.arg _ ih
    simpa only [List.append_nil] using weaken_has arg [] add

#print axioms weaken_has
#print axioms extend_operands

variable {s : Site} {g : Graph} {out : Raw} {src real raw after : String}

-- Bind one full source definition to the corresponding method in the
-- opaque statement. Keep all earlier and later tokens. A named pi can
-- contain dots, so the checked heading delimits the type.
structure Text (s : Site) (j : Nat) (e : Global) (src real : String) where
  prior : List String
  ty : List String
  rhs : List String
  rest : List String
  shadow : Tag.tokens src = prior ++ [e.name,":"] ++ ty ++ [";"] ++ rest
  original : Tag.tokens real = prior ++ [e.name,":"] ++ ty ++ ["="] ++ rhs ++ [";"] ++ rest

def Text.term {j e} (defn : Text s j e src real) :=
  let names := s.h.objects.map Prod.fst ++ (s.ledger.tail.take j).map Global.name
  SourceOverlay.readBodyIn names defn.rhs

def text (s : Site) (j : Nat) (e : Global) (src real : String) : Option (Text s j e src real) := do
  guard (real.utf8ByteSize ≤ 262144 ∧ src.utf8ByteSize ≤ 262144)
  let tokens := Tag.tokens real
  let start := tokens.takeWhile (· != "=")
  let "=" :: rest := tokens.drop start.length | failure
  let body := rest.takeWhile (· != ";")
  let ";" :: suffix := rest.drop body.length | failure
  let pos := ((start.zip start.tail).zip start.tail.tail).idxOf ((";",e.name),":") + 1
  let prior := start.take pos
  let ty := start.drop (pos+2)
  let family ← s.extra.head?
  let table ← dictionary s.h [family]
  let (heading,[]) ← declaration s.h table family.binders ([e.name,":"] ++ ty ++ [";"]) | failure
  guard (heading.atKey (methodKey s.h j) = e)
  let intro := prior ++ [e.name,":"] ++ ty
  if ok : Tag.tokens src = intro ++ [";"] ++ suffix ∧
      Tag.tokens real = intro ++ ["="] ++ body ++ [";"] ++ suffix then
    return ⟨prior,ty,body,suffix,ok.1,ok.2⟩
  failure

def context (s : Site) (g : Graph) (j : Nat) : Context :=
  ⟨predicateKey s.h,g,s.scope,s.h.objects.length+j⟩

def result (e : Global) (xs : List Raw) :=
  instantiate xs.reverse 0 (telescope e.ty).2

-- Suspended recursive calls may retain the selected definition inside
-- their handler tuple. An opaque occurrence cannot replace a definition.
def observation (s : Site) (method : Global) (body : Raw) (after : String) :
    Option {g : Graph // (read s.h s.ledger after = some g ∧ method.name ∉ g.uses) ∨
      DefinitionAt s.h s.ledger g method after body} := do
  if let some ⟨g,hit⟩ := (read s.h s.ledger after).attach then
    if free : method.name ∉ g.uses then return ⟨g,.inl ⟨hit,free⟩⟩
    failure
  else
    let ⟨(g,t),site⟩ ← withDefinition s.h s.ledger method after
    if eq : t = body then return ⟨g,.inr (eq ▸ site)⟩
    failure

-- A definition is linked to the exact selected application. The
-- reduced graph observes the computed substitution without supplying
-- evidence for it.
structure Attachment (s : Site) (g : Graph) (out : Raw) (src real raw after : String) where
  j : Nat
  method : Global
  fields : List Raw
  body : Raw
  defn : Text s j method src real
  reduced : Graph
  selected : s.selection out =
    some (closeLams s.scope.length (apps (.atom method.key) fields))
  entry : s.ledger[j+1]? = some method
  active : method ∈ s.extra
  key : method.key = methodKey s.h j
  written : text s j method src real = some defn
  parsed : defn.term = some (closeLams fields.length body)
  declared : DefinitionAt s.h s.ledger g method raw (closeLams fields.length body)
  fits : CoreReduct.fitsClosed s.scope.length body fields
  prior : Delta.earlier (s.h.objects.length+j) (closeLams fields.length body)
  observed : (read s.h s.ledger after = some reduced ∧ method.name ∉ reduced.uses) ∨
    DefinitionAt s.h s.ledger reduced method after (closeLams fields.length body)
  goal : reduced.name = g.name ∧ reduced.goal = g.goal ∧ reduced.binders = g.binders
  answer : reduced.term = closeLams s.scope.length (instantiate fields.reverse 0 body)

def attach (s : Site) (g : Graph) (out : Raw) (src real raw after : String) :
    Option (Attachment s g out src real raw after) := do
  let ⟨selected,picked⟩ ← (s.selection out).attach
  let t ← strip s.scope.length selected
  let (.atom k,xs) := spine t | failure
  let j := k/3 - s.h.objects.length
  let ⟨e,entry⟩ ← s.ledger[j+1]?.attach
  let ⟨defn,written⟩ ← (text s j e src real).attach
  let ⟨term,parsed⟩ ← defn.term.attach
  let ⟨body,peeled⟩ ← (strip xs.length term).attach
  let ⟨_,room⟩ ← (guard (CoreReduct.fitsClosed s.scope.length body xs) : Option Unit).attach
  guard (CoreReduct.fitsFields term [] xs)
  have eq := strip_exact peeled
  let ⟨value,site⟩ ← methodBody s.h s.ledger g e raw
  let ⟨actual,readback⟩ ← observation s e (closeLams xs.length body) after
  if ok : selected = closeLams s.scope.length (apps (.atom e.key) xs) ∧
      e ∈ s.extra ∧ e.key = methodKey s.h j ∧
      value = closeLams xs.length body ∧
      Delta.earlier (s.h.objects.length+j) (closeLams xs.length body) ∧
      (actual.name = g.name ∧ actual.goal = g.goal ∧ actual.binders = g.binders) ∧
      actual.term = closeLams s.scope.length (instantiate xs.reverse 0 body) then
    let ⟨chosen,active,key,installed,free,header,answer⟩ := ok
    return ⟨j,e,xs,body,defn,actual,picked.trans (congrArg some chosen),
      entry,active,key,written,parsed.trans (congrArg some eq),
      installed ▸ site,by simpa [guard] using room,free,readback,header,answer⟩
  failure

section
variable {left : Flow} {subject : Raw} {method : Nat → Form → Declaration → Prop}
  (d : Attachment s g out src real raw after)

def Attachment.definition := closeLams d.fields.length d.body

def Attachment.registry : Prefix :=
  { (installed s.h.data) with body := fun i => if i = d.method.key then some d.definition else none }

theorem Attachment.closed : Scoped 0 d.definition ∧ Earlier d.registry d.method.key d.definition := by
  constructor
  · intro i hit
    have := List.all_eq_true.mp d.prior (.bound i) hit
    contradiction
  · intro i hit
    have bound : i < methodKey s.h d.j := of_decide_eq_true (List.all_eq_true.mp d.prior (.global i) hit)
    change (installed s.h.data).rank i < (installed s.h.data).rank d.method.key
    rw [d.key]
    simp [installed,methodKey,objectKey] at bound ⊢
    split <;> omega

theorem Attachment.forward_at {env : Prefix} (installed : env.body d.method.key = some d.definition) :
    ∃ selected, s.selection out = some selected ∧
      Forward env selected (closeLams s.scope.length (instantiate d.fields.reverse 0 d.body)) := by
  refine ⟨_,d.selected,close_forward ?_ _⟩
  exact .trans (applied (.delta installed) d.fields) ((CoreReduct.beta_parallel d.fields d.body).2 env)

theorem Attachment.forward :
    ∃ selected, s.selection out = some selected ∧ Forward d.registry selected d.reduced.term := by
  rw [d.answer]
  exact d.forward_at (by simp [Attachment.registry])

theorem Attachment.arguments (pass : s.Passed g left out subject method)
    (decl : ∀ e ∈ s.extra, g.globals e.key = some e.ty) :
    let localSig := {s.signature g with locals := s.scope.reverse ++ (s.signature g).locals}
    ∃ caller uses, left = wrap s.scope caller ∧
      Operands localSig d.method.ty d.fields (result d.method d.fields) uses ∧
      run caller = run (charge .skip uses) ∧
      d.fields.length = (telescope d.method.ty).1.length ∧
      ∃ goal mid, g.goal = products s.scope goal ∧
        CaseReduction (s.signature g).env goal mid (result d.method d.fields) := by
  obtain ⟨_,_,_,_,row,e,_,_,v,_,_,us,_,_,_,_,_,_,_,_,entry,sym,goal,_,chosen,_,wrapped,
    _,_,_,_,_,_,args,_,_,_,same,_,_,_,arity,_,compatible⟩ := pass
  have eq := congrArg (strip s.scope.length) (Option.some.inj (chosen.symm.trans d.selected))
  rw [strip_lams,strip_lams,sym] at eq
  have heads := congrArg spine (Option.some.inj eq)
  simp [Global.symbol,spine_apps,spine] at heads
  obtain ⟨key,fields⟩ := heads
  have types : e.ty = d.method.ty := by
    have a := decl _ (List.mem_of_getElem? entry)
    rw [key] at a
    exact Option.some.inj (a.symm.trans (decl _ d.active))
  rw [sym,Global.symbol] at args arity compatible
  dsimp only at args arity compatible
  rw [fields,types] at args arity compatible
  exact ⟨v,us,wrapped,args,same,arity,_,_,goal,compatible⟩


end

-- The fixed-tag bridge adds the checked Core application to the shared
-- LF attachment. A dependent result uses a separate substitution law.
structure Link (s : Site) (g : Graph) (out : Raw) (src real raw after : String)
    extends Attachment s g out src real raw after where
  flow : Flow
  target : g.goal = products s.scope (result method fields)
  core : Application (context s g j) method.ty (result method fields) body fields
  typed : (s.signature g).check method.ty (closeLams fields.length body) = some flow
  paid : run flow [] = some []
  replay : application (context s g j) method.ty (result method fields) body fields = some core

def link (s : Site) (g : Graph) (out : Raw) (src real raw after : String) :
    Option (Link s g out src real raw after) := do
  let d ← attach s g out src real raw after
  let ⟨core,replay⟩ ← (application (context s g d.j) d.method.ty
    (result d.method d.fields) d.body d.fields).attach
  let ⟨u,typed⟩ ← ((s.signature g).check d.method.ty d.definition).attach
  if ok : g.goal = products s.scope (result d.method d.fields) ∧ run u [] = some [] then
    return ⟨d,u,ok.1,core,typed,ok.2,replay⟩
  failure

variable {left : Flow} {subject : Raw} {method : Nat → Form → Declaration → Prop}
  (d : Link s g out src real raw after)

theorem wrap_same {u v : Flow} (same : run u = run v) (bs : Telescope) :
    run (wrap bs u) = run (wrap bs v) := by
  induction bs with
  | nil => exact same
  | cons b bs ih =>
    obtain ⟨q,a⟩ := b
    cases q <;> first | exact ih | funext i; simp [wrap,Quantitative.scope,run] at ih ⊢; rw [ih]

theorem Link.in_scope (pass : s.Passed g left out subject method)
    (decl : ∀ e ∈ s.extra, g.globals e.key = some e.ty)
    (paid : ∀ r, run left r = some r) :
    ∃ u, InScope (s.signature g) s.scope (result d.method d.fields)
      (apps d.definition d.fields) (wrap s.scope u) ∧ run (wrap s.scope u) = run left ∧
      run (Quantitative.flow (context s g d.j).grades d.core.target d.core.proof) = run u := by
  obtain ⟨caller,uses,eq,terms,same,_⟩ := d.arguments pass decl
  have lifted : Has {s.signature g with locals := s.scope.reverse ++ (s.signature g).locals} d.definition d.method.ty d.flow :=
    by
      simpa [Site.signature] using weaken_has (.spine d.typed) s.scope.reverse
        (more:=(s.signature g).globals) (fun h => h)
  have agree := same.trans (charge_same (Usage.reusable d.paid) uses).symm
  rw [eq] at paid
  refine ⟨_,carry (x:=apps d.definition d.fields) (terms.apply lifted) paid agree,?_,?_⟩
  case refine_2 =>
    apply d.core.use.run_eq
    apply (Footprint.exhausts ..).mp
    rw [←agree]
    simpa using unbind (paid [])
  rw [eq]
  exact wrap_same agree.symm _

-- The open Core application is checked independently. Its reduct
-- needs neither a new annotation nor another successful verification.
structure Verified (d : Link s g out src real raw after) (left : Flow) : Prop where
  site : DefinitionAt s.h s.ledger g d.method raw d.definition
  closed : Scoped 0 d.definition
  earlier : Earlier d.registry d.method.key d.definition
  declared : Has (s.signature g) d.definition d.method.ty d.flow
  openCall : ∃ u, InScope (s.signature g) s.scope (result d.method d.fields)
    (apps d.definition d.fields) (wrap s.scope u) ∧ run (wrap s.scope u) = run left ∧
    run (Quantitative.flow (context s g d.j).grades d.core.target d.core.proof) = run u
  step : ∃ selected, s.selection out = some selected ∧ Forward d.registry selected d.reduced.term
  evidence : ∃ body proof,
    strip s.scope.length d.reduced.term = some body ∧
    CoreReduct.Erasure (List.replicate s.scope.length true) body (Core.erase proof) ∧
    Core.Steps (Core.erase d.core.proof) (Core.erase proof) ∧
    Core.check d.core.types d.core.target proof ∧
    Quantitative.verify d.core.types (context s g d.j).grades d.core.target proof =
      Quantitative.verify d.core.types (context s g d.j).grades d.core.target d.core.proof

theorem Link.verified (pass : s.Passed g left out subject method)
    (decl : ∀ e ∈ s.extra, g.globals e.key = some e.ty)
    (paid : ∀ r, run left r = some r) : Verified d left := by
  obtain ⟨proof,erased,steps,valid,same⟩ := d.core.reduce
  exact ⟨d.declared,d.closed.1,d.closed.2,.spine d.typed,d.in_scope pass decl paid,d.forward,
    _,proof,by rw [d.answer,strip_lams],erased,steps,valid,same⟩

#print axioms Link.verified
end No.EventText.Subject.Method

namespace No.EventText.Subject
variable {src dag immediate real raw after : String} {mode : Eliminators.Rule}

variable {s : Replay.Site} {g : Graph} {tape record : String}

-- A public opening still names the original caller and method step.
-- The definition and its specialization are checked alongside it.
def Replay.Receipt.opensBody (p : Replay.Receipt src dag immediate s g)
    (tape record real raw after : String) : Bool :=
  p.opens tape record && (Method.link s g p.r.term src real raw after).isSome

private theorem Replay.Receipt.body (p : Replay.Receipt src dag immediate s g)
    {subject methods}
    (transport : ∀ {inputs}, Record.check p.plan inputs → p.Passed subject methods)
    (ok : p.opensBody tape record real raw after) :
    ∃ d, Method.link s g p.r.term src real raw after = some d ∧ Method.Verified d p.left := by
  obtain ⟨original,linked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,_,_,valid⟩ := p.opened original
  obtain ⟨d,hit⟩ := Option.isSome_iff_exists.mp linked
  exact ⟨d,hit,d.verified (transport valid) p.actual (congrFun ((p.charges valid).1.run_eq .skip))⟩

theorem Tag.Program.body (p : Tag.Program src dag immediate mode)
    (ok : p.step.opensBody tape record real raw after) :
    ∃ d, Method.link (Tag.site p.s p.g) p.g p.step.r.term src real raw after = some d ∧
      Method.Verified d p.step.left :=
  p.step.body p.passed ok

#print axioms Tag.Program.body
end No.EventText.Subject

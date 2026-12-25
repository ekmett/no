import MethodReplay
import DefinitionCase

/- A selected method can have one explicit, closed body. Keep the
   remaining declarations unchanged and forbid references forward
   across the definition, including to its own slot. -/
namespace No.EventText.Subject.Method
open Eliminators Replay Usage
open Explicit (Raw)
variable {σ : Eliminators.Signature}

private theorem append_locals (σ : Eliminators.Signature) (tail : Telescope) (t : Raw) :
    let more := {σ with locals := σ.locals ++ tail}
    (∀ z, σ.infer t = some z → more.infer t = some z) ∧
    ∀ a u, σ.check a t = some u → more.check a t = some u := by
  have both (s : Eliminators.Signature) (x : Raw) (neutral : ∀ b, x ≠ .lam b)
      (kept : ∀ z, s.infer x = some z →
        Signature.infer {s with locals := s.locals ++ tail} x = some z) :
      ∀ a u, s.check a x = some u →
        Signature.check {s with locals := s.locals ++ tail} a x = some u := by
    intro a u hit
    rw [Signature.check.eq_2 _ _ _ neutral] at hit ⊢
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
    exact Option.bind_eq_some_iff.mpr ⟨v,(ih {σ with locals := (q,x)::σ.locals}).2 _ _ body,rfl⟩
  | var i =>
    have kept (z) (hit : σ.infer (.var i) = some z) :
        Signature.infer {σ with locals := σ.locals ++ tail} (.var i) = some z := by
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
        Signature.infer {σ with locals := σ.locals ++ tail} (.app f x) = some z := by
      rw [Signature.infer] at hit ⊢
      obtain ⟨head,found,push⟩ := Option.bind_eq_some_iff.mp hit
      rw [(ih σ).1 _ found]
      simp only [Option.bind_eq_bind,Option.bind_some]
      unfold Signature.push at push ⊢
      split at push <;> try contradiction
      next q a b eq =>
        obtain ⟨v,read,done⟩ := Option.bind_eq_some_iff.mp push
        exact Option.bind_eq_some_iff.mpr ⟨v,(ik σ).2 _ _ read,done⟩
    exact ⟨kept,both _ _ (by simp) kept⟩
  | _ =>
    constructor
    · simp only [Signature.infer]; exact fun _ h => h
    · apply both _ _ (by simp)
      simp only [Signature.infer]; exact fun _ h => h

variable {s : Site} {g : Graph} {out : Raw} {src real raw after : String}

-- Bind one full source definition to the corresponding method in the
-- opaque statement. Keep all earlier and later tokens. A named pi can
-- contain dots, so the checked heading delimits the type.
structure Text (s : Site) (j : Nat) (e : Global) (src real : String) where
  prior : List String
  ty : List String
  rhs : List String
  rest : List String
  shadow : Tag.tokens src = prior ++ [e.name,":"] ++ ty ++ ["."] ++ rest
  original : Tag.tokens real = prior ++ [e.name,":"] ++ ty ++ ["="] ++ rhs ++ ["."] ++ rest

def Text.term {j e} (defn : Text s j e src real) :=
  let names := s.h.objects.map Prod.fst ++ (s.extra.tail.take j).map Global.name
  SourceOverlay.readBodyIn names defn.rhs

def text (s : Site) (j : Nat) (e : Global) (src real : String) : Option (Text s j e src real) := do
  guard (real.utf8ByteSize ≤ 262144 ∧ src.utf8ByteSize ≤ 262144)
  let tokens := Tag.tokens real
  let start := tokens.takeWhile (· != "=")
  let "=" :: rest := tokens.drop start.length | failure
  let body := rest.takeWhile (· != ".")
  let "." :: suffix := rest.drop body.length | failure
  let pos := ((start.zip start.tail).zip start.tail.tail).idxOf ((".",e.name),":") + 1
  let prior := start.take pos
  let ty := start.drop (pos+2)
  let family ← s.extra.head?
  let table ← dictionary s.h [family]
  let (heading,[]) ← declaration s.h table family.binders ([e.name,":"] ++ ty ++ ["."]) | failure
  guard (heading.atKey (methodKey s.h j) = e)
  let intro := prior ++ [e.name,":"] ++ ty
  if ok : Tag.tokens src = intro ++ ["."] ++ suffix ∧
      Tag.tokens real = intro ++ ["="] ++ body ++ ["."] ++ suffix then
    return ⟨prior,ty,body,suffix,ok.1,ok.2⟩
  failure

def context (s : Site) (g : Graph) (j : Nat) : Context :=
  ⟨predicateKey s.h,g,s.scope,s.h.objects.length+j⟩

def result (e : Global) (xs : List Raw) :=
  instantiate xs.reverse 0 (telescope e.ty).2

-- A definition is linked to the exact selected application. The
-- reduced graph observes the computed substitution without supplying
-- evidence for it.
structure Link (s : Site) (g : Graph) (out : Raw) (src real raw after : String) where
  j : Nat
  method : Global
  fields : List Raw
  body : Raw
  flow : Flow
  defn : Text s j method src real
  reduced : Graph
  core : Application (context s g j) method.ty (result method fields) body fields
  selected : s.selection out =
    some (closeLams s.scope.length (apps (.atom method.key) fields))
  entry : s.extra[j+1]? = some method
  key : method.key = methodKey s.h j
  target : g.goal = products s.scope (result method fields)
  written : text s j method src real = some defn
  parsed : defn.term = some (closeLams fields.length body)
  declared : DefinitionAt s.h s.extra g method raw (closeLams fields.length body)
  prior : Delta.earlier (s.h.objects.length+j) (closeLams fields.length body)
  typed : (s.signature g).check method.ty (closeLams fields.length body) = some flow
  paid : run flow [] = some []
  replay : application (context s g j) method.ty (result method fields) body fields = some core
  observed : read s.h s.extra after = some reduced
  goal : reduced.name = g.name ∧ reduced.goal = g.goal ∧ reduced.binders = g.binders
  answer : reduced.term = closeLams s.scope.length (instantiate fields.reverse 0 body)

def link (s : Site) (g : Graph) (out : Raw) (src real raw after : String) :
    Option (Link s g out src real raw after) := do
  let ⟨selected,picked⟩ ← (s.selection out).attach
  let t ← strip s.scope.length selected
  let (.atom k,xs) := spine t | failure
  let j := k/3 - s.h.objects.length
  let ⟨e,entry⟩ ← s.extra[j+1]?.attach
  let ⟨defn,written⟩ ← (text s j e src real).attach
  let ⟨term,parsed⟩ ← defn.term.attach
  let ⟨body,peeled⟩ ← (strip xs.length term).attach
  guard (CoreReduct.fitsFields body xs && CoreReduct.fitsFields (apps term xs) [])
  have eq := strip_exact peeled
  let ⟨value,site⟩ ← methodBody s.h s.extra g e raw
  let ⟨core,replay⟩ ← (application (context s g j) e.ty (result e xs) body xs).attach
  let ⟨u,typed⟩ ← ((s.signature g).check e.ty (closeLams xs.length body)).attach
  let ⟨actual,readback⟩ ← (read s.h s.extra after).attach
  if ok : selected = closeLams s.scope.length (apps (.atom e.key) xs) ∧
      e.key = methodKey s.h j ∧ g.goal = products s.scope (result e xs) ∧
      value = closeLams xs.length body ∧
      Delta.earlier (s.h.objects.length+j) (closeLams xs.length body) ∧ run u [] = some [] ∧
      (actual.name = g.name ∧ actual.goal = g.goal ∧ actual.binders = g.binders) ∧
      actual.term = closeLams s.scope.length (instantiate xs.reverse 0 body) then
    let ⟨chosen,key,goal,installed,free,zero,header,answer⟩ := ok
    return ⟨j,e,xs,body,u,defn,actual,core,picked.trans (congrArg some chosen),
      entry,key,goal,written,parsed.trans (congrArg some eq),
      installed ▸ site,free,typed,zero,replay,readback,header,answer⟩
  failure

variable {left : Flow} {subject : Raw} {method : Nat → Form → Declaration → Prop}
  (d : Link s g out src real raw after)

def Link.definition := closeLams d.fields.length d.body

def Link.registry : Prefix :=
  { (installed s.h.data) with body := fun i => if i = d.method.key then some d.definition else none }

theorem Link.closed : Scoped 0 d.definition ∧ Earlier d.registry d.method.key d.definition := by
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

theorem Link.forward :
    ∃ selected, s.selection out = some selected ∧ Forward d.registry selected d.reduced.term := by
  refine ⟨_,d.selected,?_⟩
  rw [d.answer]
  apply close_forward
  have head : Forward d.registry (.atom d.method.key) d.definition :=
    .delta (by simp [Link.registry])
  exact .trans (applied head d.fields) ((CoreReduct.beta_parallel d.fields d.body).2 d.registry)

private theorem Link.arguments (pass : s.Passed g left out subject method)
    (decl : ∀ e ∈ s.extra, g.globals e.key = some e.ty) :
    let localSig := {s.signature g with locals := s.scope.reverse ++ (s.signature g).locals}
    ∃ caller uses, left = wrap s.scope caller ∧
      Operands localSig d.method.ty d.fields (result d.method d.fields) uses ∧
      run caller = run (charge .skip uses) := by
  obtain ⟨_,_,_,_,row,e,_,_,v,_,_,us,_,_,_,_,_,_,_,_,entry,sym,_,_,chosen,_,wrapped,
    _,_,_,_,_,_,args,_,_,_,same,_⟩ := pass
  have eq := congrArg (strip s.scope.length) (Option.some.inj (chosen.symm.trans d.selected))
  rw [strip_lams,strip_lams,sym] at eq
  have heads := congrArg spine (Option.some.inj eq)
  simp [Global.symbol,spine_apps,spine] at heads
  obtain ⟨key,fields⟩ := heads
  have types : e.ty = d.method.ty := by
    have a := decl _ (List.mem_of_getElem? entry)
    rw [key] at a
    exact Option.some.inj (a.symm.trans (decl _ (List.mem_of_getElem? d.entry)))
  rw [sym,Global.symbol] at args
  dsimp only at args
  rw [fields,types] at args
  exact ⟨v,us,wrapped,args,same⟩

theorem Link.in_scope (pass : s.Passed g left out subject method)
    (decl : ∀ e ∈ s.extra, g.globals e.key = some e.ty)
    (paid : ∀ r, run left r = some r) :
    ∃ u, InScope (s.signature g) s.scope (result d.method d.fields)
      (apps d.definition d.fields) (wrap s.scope u) ∧ run (wrap s.scope u) = run left ∧
      run (Quantitative.flow (context s g d.j).grades d.core.target d.core.proof) = run u := by
  obtain ⟨caller,uses,eq,terms,same⟩ := d.arguments pass decl
  have lifted : Has {s.signature g with locals := s.scope.reverse ++ (s.signature g).locals} d.definition d.method.ty d.flow :=
    .spine (by simpa [Site.signature] using (append_locals (s.signature g) s.scope.reverse _).2 _ _ d.typed)
  have agree := same.trans (charge_same (Usage.reusable d.paid) uses).symm
  rw [eq] at paid
  refine ⟨_,carry (x:=apps d.definition d.fields) (terms.apply lifted) paid agree,?_,?_⟩
  case refine_2 =>
    apply d.core.use.run_eq
    apply (Footprint.exhausts ..).mp
    rw [←agree]
    simpa using unbind (paid [])
  rw [eq]
  funext r
  have keep : ∀ bs, run (wrap bs (charge d.flow uses)) = run (wrap bs caller) := by
    intro bs
    induction bs with
    | nil => exact agree.symm
    | cons b bs ih =>
      obtain ⟨q,a⟩ := b
      cases q <;> first | exact ih | funext i; simp [wrap,Quantitative.scope,run] at ih ⊢; rw [ih]
  exact congrFun (keep _) r

-- The open Core application is checked independently. Its reduct
-- needs neither a new annotation nor another successful verification.
structure Verified (d : Link s g out src real raw after) (left : Flow) : Prop where
  site : DefinitionAt s.h s.extra g d.method raw d.definition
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

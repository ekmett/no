import LFRelativeGrammar
import LFRelativeTapeSound

namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open EventText.Subject (Symbol)

variable {source path : String} (t : Target source path) {words : List Nat} {out : String}

theorem Target.render_checked (hit : t.render words = some out) :
    Record.check t.tape words = true := by
  unfold render at hit
  split at hit <;> first | assumption | contradiction

#print axioms Target.render_checked

namespace Readback

-- A fresh lexical lookup. Bound names use the nearest binder, while
-- free names use the source list directly, independent of writer slots.
def lookup (s : Source) (ctx : List Shape) (name : String) : Option (Raw × Shape) :=
  match ((List.range ctx.length).reverse.map binder).idxOf? name with
  | some i => return (.var i,← ctx[i]?)
  | none => do
    let g ← s.symbols.lookup name
    return (g.head,← shape g.ty g.binders)

private def asTerm (want : Option Shape) (e : Raw) (actual : Shape) :=
  if compatible want actual then some (e,actual) else none

-- Accept exactly the printed sequence of explicit and hidden operands.
-- Nothing is synthesized at a missing application or a missing lambda.
def Surface.interpret (s : Source) :
    List Shape → Option Shape → Surface → Option (Raw × Shape)
  | ctx,want,.name n => do
    let (t,ty) ← lookup s ctx n
    asTerm want t ty
  | ctx,want,.app hidden f x => do
    let (fn,.pi marked dom cod) ← interpret s ctx none f | failure
    guard (marked = hidden)
    let (arg,_) ← interpret s ctx (some dom) x
    asTerm want (.app fn arg) cod
  | ctx,some (.pi hidden dom cod),.lam n body => do
    guard (n = binder ctx.length)
    let (inner,_) ← interpret s (dom::ctx) (some cod) body
    return (.lam inner,.pi hidden dom cod)
  | _,_,.lam .. => none

def readProof (s : Source) (out : String) : Option Raw := do
  let name :: "=" :: rest := LFSyntax.tokens out | failure
  guard (name = s.name ∧ rest.getLast? = some ";")
  let syntaxTree ← Surface.parse rest.dropLast
  let goal ← shape s.goal s.binders
  return (← syntaxTree.interpret s [] (some goal)).1

variable {s : Source} {src : String} {rows : Array Global} {ctx : List Shape}
    {want : Option Shape} {term : Raw} {name : String} {form : Shape}

private theorem lookup_entry {xs : List (String × Symbol)} {sym : Symbol}
    (nd : (xs.map Prod.fst).Nodup) (hit : (name,sym) ∈ xs) : xs.lookup name = some sym := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hit
  rw [List.lookup_append,List.lookup_eq_none_iff.mpr]
  · simp
  intro p hp
  rw [List.map_append] at nd
  have prior := (List.nodup_append.mp nd).2.2
  exact bne_iff_ne.mpr (Ne.symm (prior _ (List.mem_map_of_mem hp) _ (by simp)))

private theorem source_name (parsed : parse src = some s) (n : Nat)
    (hit : name ∈ s.symbols.map Prod.fst) :
    LFSyntax.identifier name = true ∧ name ∉ (List.range n).reverse.map binder := by
  rw [symbols_names] at hit
  rcases List.mem_append.mp hit with builtin|user
  · refine ⟨?_,binder_disjoint_builtin name builtin n⟩
    simp at builtin
    rcases builtin with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp user
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,_,_,_,_,_,_,_,row,_⟩ := (parse_iff.mp parsed).declaration slot
  have id := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp row.legal).1).1
  exact ⟨id,binder_disjoint row.legal n⟩

private theorem mapped {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} {y : β}
    (ok : xs.mapM f = some ys) (hit : y ∈ ys) : ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => cases ok; contradiction
  | cons a xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨b,read,rest,tail,rfl⟩ := ok
    rcases List.mem_cons.mp hit with rfl|later
    · exact ⟨_,List.mem_cons_self,read⟩
    obtain ⟨u,hu,found⟩ := ih tail later
    exact ⟨_,List.mem_cons_of_mem _ hu,found⟩

private theorem registered {i : Nat} {g : Global} (ready : globals s = some rows)
    (found : rows[i]? = some g) :
    ∃ sym, (g.name,sym) ∈ s.symbols ∧ sym.head = g.head ∧
      shape sym.ty sym.binders = some g.form := by
  obtain ⟨xs,ok,rest⟩ := Option.bind_eq_some_iff.mp ready
  cases rest
  rw [List.getElem?_toArray] at found
  obtain ⟨⟨n,sym⟩,mem,read⟩ := mapped ok (List.mem_of_getElem? found)
  obtain ⟨_,form,eq⟩ := Option.bind_eq_some_iff.mp read
  cases eq
  exact ⟨_,mem,rfl,form⟩

private theorem reference_ok (parsed : parse src = some s) (ready : globals s = some rows)
    (hit : reference rows ctx term = some (name,form)) :
    LFSyntax.identifier name = true ∧ lookup s ctx name = some (term,form) := by
  cases term with
  | var i =>
    obtain ⟨_,slot,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    refine ⟨binder_valid _,?_⟩
    rw [lookup,binder_slot (List.getElem?_eq_some_iff.mp slot).choose]
    simp [slot]
  | nat =>
    cases hit
    refine ⟨by decide,?_⟩
    rw [lookup,List.idxOf?_eq_none_iff.mpr (binder_disjoint_builtin "nat" (by simp) _)]
    rfl
  | atom i =>
    simp [reference,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨g,slot,eq,rfl,rfl⟩ := hit
    obtain ⟨sym,mem,head,split⟩ := registered ready slot
    obtain ⟨valid,fresh⟩ := source_name parsed ctx.length
      (List.mem_map_of_mem (f:=Prod.fst) mem)
    refine ⟨valid,?_⟩
    rw [lookup,List.idxOf?_eq_none_iff.mpr fresh,lookup_entry (symbols_unique parsed) mem]
    simp [head,eq,split]
  | _ => contradiction

def Surface.nodes : Surface → Nat
  | .name _ => 1
  | .lam _ b => b.nodes + 1
  | .app _ f x => f.nodes + x.nodes + 1

def Surface.depth : Surface → Nat
  | .name _ => 1
  | .lam _ b => b.depth + 1
  | .app _ f x => max f.depth x.depth + 1

private structure Correct (s : Source) (ctx : List Shape) (want : Option Shape)
    (term : Raw) (p : Part) (depth fuel : Nat) : Prop where
  valid : p.expr.valid
  head : want = none → p.expr.lambda = false
  restored : p.expr.interpret s ctx want = some (term,p.form)
  size : p.expr.nodes + p.left = fuel
  limit : p.expr.depth ≤ depth

private theorem finish_ok {e : Surface} {left : Nat} {p : Part}
    (hit : finish want e form left = some p) :
    compatible want form = true ∧ p = ⟨e,form,left⟩ := by
  unfold finish at hit
  split at hit
  · cases hit
    exact ⟨by assumption,rfl⟩
  contradiction

private theorem verify_spell {d n : Nat} {p : Part}
    (parsed : parse src = some s) (ready : globals s = some rows)
    (hit : spell rows d n ctx want term = some p) : Correct s ctx want term p d n := by
  induction d,n,ctx,want,term using spell.induct generalizing p with
  | case1 => simp [spell] at hit
  | case2 d ctx want term ne => cases d <;> contradiction
  | case3 depth n ctx body hidden dom cod ih =>
    rw [spell] at hit
    obtain ⟨inner,sub,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    have ok := ih sub
    refine ⟨⟨binder_valid _,ok.valid⟩,by simp,?_,?_,?_⟩
    · simp [Surface.interpret,guard,ok.restored]
    · simp only [Surface.nodes]
      have := ok.size
      omega
    · exact Nat.succ_le_succ ok.limit
  | case4 _ _ _ _ _ reject => rw [spell.eq_4 _ _ _ _ _ _ reject] at hit; contradiction
  | case5 depth n ctx want f x ihf ihx =>
    rw [spell] at hit
    obtain ⟨a,fn,hit⟩ := Option.bind_eq_some_iff.mp hit
    split at hit <;> try contradiction
    rename_i hidden dom cod prod
    obtain ⟨b,arg,last⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨fit,rfl⟩ := finish_ok last
    have left := ihf fn
    have right := ihx a dom arg
    refine ⟨⟨left.head rfl,left.valid,right.valid⟩,fun _ => rfl,?_,?_,?_⟩
    · simp [Surface.interpret,left.restored,prod,guard,right.restored,asTerm,fit]
    · simp only [Surface.nodes]
      have := left.size
      have := right.size
      omega
    · exact Nat.succ_le_succ (Nat.max_le.mpr ⟨left.limit,right.limit⟩)
  | case6 d n ctx want t nolam noapp =>
    rw [spell.eq_6 _ _ _ _ _ _ nolam noapp] at hit
    obtain ⟨⟨name,shape⟩,found,last⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨fit,rfl⟩ := finish_ok last
    obtain ⟨valid,lookup⟩ := reference_ok parsed ready found
    refine ⟨valid,fun _ => rfl,?_,?_,Nat.succ_pos _⟩
    · simp [Surface.interpret,lookup,asTerm,fit]
    · simp [Surface.nodes,Nat.add_comm]

private def Safe (tokens : List String) := ∀ t ∈ tokens, Lexeme t

private theorem add {x : String} {xs : List String} (head : Lexeme x) (tail : Safe xs) :
    Safe (x::xs) := List.forall_mem_cons.mpr ⟨head,tail⟩

private theorem lexemes {e : Surface} (valid : e.valid) {tail : List String} (safe : Safe tail) :
    Safe (e.emit tail) := by
  induction e generalizing tail with
  | name => exact add (.inl valid) safe
  | lam n b ih =>
    rw [Surface.emit]
    apply add (.inl valid.1)
    split
    · exact ih valid.2 safe
    · exact add (.inr (by simp)) (ih valid.2 safe)
  | app hidden f x left right =>
    rw [Surface.emit]
    apply left valid.2.1
    split
    · exact add (.inr (by simp)) (right valid.2.2 (add (.inr (by simp)) safe))
    split
    · exact right valid.2.2 safe
    · exact add (.inr (by simp)) (right valid.2.2 (add (.inr (by simp)) safe))

private theorem bytes (a : String) :
    (a ++ "\n").utf8ByteSize = a.utf8ByteSize + 1 := by
  change String.utf8ByteSize.go (a.data ++ ['\n']) = String.utf8ByteSize.go a.data + 1
  induction a.data with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,String.utf8ByteSize.go,ih,String.utf8ByteSize.go]
    omega

def Sized (s : Source) (out : String) : Prop :=
  ∃ e : Surface, e.valid ∧ e.nodes ≤ 32768 ∧ e.depth ≤ 256 ∧
    LFSyntax.tokens out = s.name :: "=" :: (e.tokens ++ [";"])

theorem read_render (parsed : parse src = some s) (hit : render s term = some out) :
    readProof s out = some term ∧ out.utf8ByteSize ≤ 262144 ∧ Sized s out := by
  obtain ⟨_,_,_,_,_,_,_,row,_⟩ := (parse_iff.mp parsed).goal
  simp only [render,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨rows,ready,goal,typed,p,ok,_,room,rfl⟩ := hit
  have correct := verify_spell parsed ready ok
  have exactTokens := layout (ts:=p.expr.tokens) row.legal (lexemes correct.valid (by simp [Safe]))
  refine ⟨?_,?_,p.expr,correct.valid,by have := correct.size; omega,correct.limit,exactTokens⟩
  · simp [readProof,guard,exactTokens,Surface.parse_tokens correct.valid,typed,correct.restored]
  · rw [bytes]
    exact Nat.le_trans (Nat.add_le_add_right (text_bytes _) 1) (by simpa [guard] using room)

#print axioms read_render
end Readback

theorem Target.renderedCaller (hit : t.render words = some out) :
    ∃ e, t.read words = some e ∧ Solution t e ∧
      Readback.readProof t.s out = some e ∧ out.utf8ByteSize ≤ 262144 ∧ Readback.Sized t.s out := by
  have checked := t.render_checked hit
  obtain ⟨e,read,solution⟩ := t.extract checked
  rw [render,if_pos checked,display,read,Option.bind_some] at hit
  exact ⟨e,read,solution,Readback.read_render t.parsed hit⟩

-- All private selector and scratch cells are determined by the printed
-- caller for this public tape, even when two operands have the same type.
theorem Target.same_words {other : List Nat} (left : t.render words = some out)
    (right : t.render other = some out) : words = other := by
  obtain ⟨a,ra,_,pa,_⟩ := t.renderedCaller left
  obtain ⟨b,rb,_,pb,_⟩ := t.renderedCaller right
  cases Option.some.inj (pa.symm.trans pb)
  exact t.unique_words (t.render_checked left) ra (t.render_checked right) rb

-- A submitted graph must pass the source-authenticated reader, and
-- must open to the same caller as the text, to project to these words.
theorem Target.rendered_graph {dag : String} (hit : t.render words = some out) :
    t.inputs dag = some words ↔
      verify t.code dag = true ∧ ∃ g, LFRelative.read t.s dag = some g ∧
        Readback.readProof t.s out = some g.term := by
  obtain ⟨_,read,_,printed,_⟩ := t.renderedCaller hit
  rw [inputs_iff,and_iff_right (t.render_checked hit),printed,read]

#print axioms Target.renderedCaller
#print axioms Target.same_words
#print axioms Target.rendered_graph
end No.LFRelative

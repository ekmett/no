import LFSequenceEta
import LFSequenceSchemaSound

/- Eta expansion introduces only the requested initial fields of a
   nondependent residual product. Every grade comes from that product.
   The old term keeps its syntax, judgment and usage flow. -/
namespace No.LFSequencePlan.Eta
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Telescope Scoped telescope)
open LFRelative (Derives Entry)
open Usage (Flow Env run)
open Kernel (Grade)

variable {σ : Signature} {t ty : Raw} {u : Flow} {r s : Env}
  {ds : Array Entry} {stop n : Nat}

-- Extending at the far end of a de Bruijn context leaves both the
-- lexical index and the rank among nearer linear slots unchanged.
theorem weaken (shape : supported t) (proof : Derives σ t ty u) (more : Telescope) :
    Derives {σ with locals := σ.locals ++ more} t ty u := by
  induction proof with
  | global hit => exact .global hit
  | @localVar i q a σ hit =>
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    have typed := Derives.localVar (σ:={σ with locals := σ.locals ++ more}) (i:=i)
      (q:=q) (a:=a) (by simpa [List.getElem?_append_left lt] using hit)
    have le : i < (σ.locals.map Prod.fst).length := by simpa using lt
    simp only [List.map_append,Quantitative.lookup,List.getElem?_append_left le,
      List.take_append_of_le_length (Nat.le_of_lt le)] at typed
    exact typed
  | numeral => exact .numeral
  | decision ok => exact .decision ok
  | app _ _ f x =>
    rw [supported,Bool.and_eq_true] at shape
    exact .app (f shape.1) (x shape.2)
  | lam _ body => exact .lam (body shape)
  | convert _ join ih => exact .convert (ih shape) join
  | _ => simp [supported] at shape

-- A successful run cannot inspect or spend an appended resource.
theorem frame (ok : run u r = some s) (more : Env) :
    run u (r ++ more) = some (s ++ more) := by
  induction u generalizing r s with
  | skip | erased => simp [run] at ok; subst s; rfl
  | blocked => contradiction
  | read i =>
    simp [run] at ok
    obtain ⟨hit,rfl⟩ := ok
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    simp [run,List.getElem?_append_left lt,hit,List.set_append_left _ _ lt]
  | many b => simp [run] at ok; simp [run,ok.1,ok.2]
  | seq x y ih jh =>
    obtain ⟨z,left,right⟩ := Option.bind_eq_some_iff.mp ok
    simp [run,ih left,jh right]
  | alt x y ih jh =>
    obtain ⟨z,left,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨w,right,same⟩ := Option.bind_eq_some_iff.mp next
    simp at same
    obtain ⟨rfl,rfl⟩ := same
    simp [run,ih left,jh right]
  | bind x ih =>
    have open_ := ih (Usage.open_binder ok)
    rw [List.cons_append,List.cons_append] at open_
    simp [run,open_]

#print axioms weaken
#print axioms frame

private def slot (q : Grade) (v : Bool) : Env :=
  if q = .one then [v] else []

private def rank (bs : Telescope) := (bs.map Prod.fst).countP Quantitative.linear

private theorem push_rank (bs : Telescope) (q : Grade) (a : Raw) :
    rank (bs ++ [(q,a)]) = rank bs + (slot q true).length := by
  cases q <;> simp [rank,List.countP_append,slot,Quantitative.linear]

-- When the next field has grade one, exactly the slot after the
-- nearer linear variables is consumed. Other grades add no slots.
private theorem consume {bs : Telescope} {q : Grade} {a : Raw} {live : Env}
    (index : live.length = rank bs) :
    run (Quantitative.arg q (Quantitative.lookup
      ((bs ++ (q,a)::σ.locals).map Prod.fst) bs.length)) (live ++ slot q true ++ s) =
        some (live ++ slot q false ++ s) := by
  have len : (bs.map Prod.fst).length = bs.length := by simp
  rw [List.map_append,List.map_cons,Quantitative.lookup,List.getElem?_append_right (Nat.le_of_eq len)]
  simp only [len,Nat.sub_self,List.getElem?_cons_zero]
  cases q with
  | zero | many => simp [slot,Quantitative.arg,run]
  | one =>
    have take : ((bs.map Prod.fst) ++ Grade.one :: σ.locals.map Prod.fst).take bs.length =
        bs.map Prod.fst := List.take_left' len
    rw [take,Quantitative.arg,run,← show live.length = (bs.map Prod.fst).countP _ from index]
    simp [slot,
      List.set_append_right _ _ (Nat.le_refl live.length)]

-- A term awaiting n binders has its indices in the final context.
-- It must leave their slots unchanged, regardless of their state.
private def Ready (σ : Signature) (n : Nat) (t ty : Raw) (r s : Env) :=
  ∀ bs : Telescope, bs.length = n → ∀ live : Env, live.length = rank bs →
    ∃ u, Derives {σ with locals := bs ++ σ.locals} t ty u ∧
      run u (live ++ r) = some (live ++ s)

private theorem step {q : Grade} {a b : Raw}
    (dom : Scoped 0 a) (cod : Scoped 0 b)
    (ready : Ready σ (n+1) t (.pi q a b) r s) :
    Ready {σ with locals := (q,a)::σ.locals} n (.app t (.var n)) b
      (slot q true ++ r) (slot q false ++ s) := by
  intro bs length live index
  subst n
  obtain ⟨u,typed,paid⟩ := ready (bs ++ [(q,a)]) (by simp) (live ++ slot q true)
    (by rw [List.length_append,index,push_rank])
  let above := {σ with locals := bs ++ (q,a)::σ.locals}
  have x := Derives.localVar (σ:=above) (q:=q) (a:=a) (i:=bs.length) (by
    simp [above])
  rw [Eliminators.lift_fixed dom.no_bound] at x
  simp only [List.append_assoc,List.singleton_append] at typed
  have applied := Derives.app typed x
  rw [cod.instantiate_fixed] at applied
  refine ⟨_,applied,?_⟩
  rw [←List.append_assoc,←List.append_assoc live (slot q false),run,paid,Option.bind_some]
  exact consume index

private theorem introduce (formed : Schema.objectWith ds stop true ty)
    (arity : n ≤ (telescope ty).1.length) (ready : Ready σ n t ty r s) :
    ∃ v, Derives σ (expand n t) ty v ∧ run v r = some s := by
  induction n generalizing σ ty t r s with
  | zero => exact ready [] rfl [] rfl
  | succ n ih =>
    cases ty with
    | pi q a b =>
      rw [Schema.objectWith,Bool.and_eq_true] at formed
      have smaller : n ≤ (telescope b).1.length := by
        simpa [telescope] using arity
      obtain ⟨v,proof,paid⟩ := ih formed.2 smaller
        (step (Schema.object_closed formed.1) (Schema.object_closed formed.2) ready)
      refine ⟨_,.lam proof,?_⟩
      cases q <;> simp [slot,Quantitative.scope,run] at paid ⊢ <;> simp [paid]
    | _ => simp [telescope] at arity

theorem typed (empty : σ.locals = []) (shape : supported t)
    (formed : Schema.objectWith ds stop true ty)
    (arity : n ≤ (telescope ty).1.length)
    (proof : Derives σ t ty u) (used : run u [] = some []) :
    ∃ v, Derives σ (expand n t) ty v ∧ run v [] = some [] := by
  apply introduce formed arity
  intro bs _ live _
  have under := weaken shape proof bs
  rw [empty,List.nil_append] at under
  rw [empty,List.append_nil]
  exact ⟨_,under,by simpa using frame used live⟩

#print axioms typed
end No.LFSequencePlan.Eta

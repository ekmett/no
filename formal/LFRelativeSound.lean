import CallerSpine
import LFRelative
import LFRelativeBuiltins

/- Decompose every application. Variables retain their lexical slots
   and the original LF grade on their use. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators
open Usage (Flow)
open EventText.Subject.Replay (Has instantiate_prepend)

set_option autoImplicit true in
inductive Derives : Signature → Raw → Raw → Flow → Prop where
  | global : σ.globals i = some a → Derives σ (.atom i) a .skip
  | localVar : σ.locals[i]? = some (q,a) →
      Derives σ (.var i) (lift (i+1) 0 a) (Quantitative.lookup (σ.locals.map Prod.fst) i)
  | nat : Derives σ .nat .universe .skip
  | numeral : Derives σ (.num n) .nat .skip
  | less : Derives σ .lt comparisonType .skip
  | different : Derives σ .ne comparisonType .skip
  | decision : EventText.Subject.Replay.Decided a → Derives σ .decide a .skip
  | add : Derives σ .add (.pi .one .nat (.pi .one .nat .nat)) .skip
  | mul : Derives σ .mul (.pi .one .nat (.pi .one .nat .nat)) .skip
  | pair : Derives σ l a u → Derives σ r b v → σ.Small a → σ.Small b →
      Derives σ (.pair l r) (.both a b) (.alt u v)
  | project : Derives σ p (.both a b) u →
      Derives σ (.proj side p) (if side then a else b) u
  | app : Derives σ f (.pi q a b) u → Derives σ x a v →
      Derives σ (.app f x) (instantiate [x] 0 b) (.seq u (Quantitative.arg q v))
  -- A literal product is checked by formation only in this erased
  -- type slot. It has no independent synthesis rule.
  | productArg : Derives σ f (.pi .zero .universe b) u →
      σ.formed (.pi q a c) = some .object →
      Derives σ (.app f (.pi q a c)) (instantiate [.pi q a c] 0 b) (.seq u (.erased .skip))
  | lam : Derives {σ with locals := (q,a)::σ.locals} t b u →
      Derives σ (.lam t) (.pi q a b) (Quantitative.scope q u)
  | convert : Derives σ t a u → EventText.Join σ.env a b → Derives σ t b u

variable {σ : Signature} {a t : Raw} {u : Flow}

theorem Derives.has (typed : Derives σ t a u) : Has σ t a u := by
  induction typed with
  | decision ok => exact .decision ok
  | pair _ _ _ _ left right => exact .pair left right
  | project _ pair => exact .project pair
  | app _ _ f x => exact .app f x
  | productArg _ formed f => exact .productArg f formed
  | lam _ b => exact .lam b
  | convert _ eq h => exact .convert h eq
  | _ =>
    apply Has.spine
    simp [Signature.check,Signature.infer,Signature.fit,Signature.agrees,Spine.ty,
      ← serial_parallel [],serial, *]

-- Conversion cannot turn formation into an ordinary term judgment.
theorem Derives.no_product {q : Kernel.Grade} {l r : Raw} :
    ¬ Derives σ (.pi q l r) a u := by
  intro h
  generalize eq : Raw.pi q l r = t at h
  induction h with
  | convert _ _ ih => exact ih eq
  | _ => contradiction

theorem Derives.product_iff {q : Kernel.Grade} {l r f : Raw} :
    (∃ t, Derives σ (.app f (.pi q l r)) t u) ↔
    σ.formed (.pi q l r) = some .object ∧
      ∃ b v, Derives σ f (.pi .zero .universe b) v ∧ u = .seq v (.erased .skip) := by
  constructor
  · rintro ⟨t,h⟩
    generalize eq : Raw.app f (.pi q l r) = e at h
    induction h with
    | app _ arg _ _ => cases eq; exact False.elim (no_product arg)
    | productArg fn formed _ => cases eq; exact ⟨formed,_,_,fn,rfl⟩
    | convert _ _ ih => exact ih eq
    | _ => contradiction
  · rintro ⟨formed,b,v,fn,rfl⟩
    exact ⟨_,.productArg fn formed⟩

#print axioms Derives.no_product
#print axioms Derives.product_iff

variable {expand : Bool}

private def Inferred (expand : Bool) (e : Raw) :=
  ∀ (s : Signature) (p : Spine), s.infer e expand = some p → Derives s e p.ty p.flow

private def Checked (expand : Bool) (e : Raw) :=
  ∀ (s : Signature) (b v), s.check b e expand = some v → Derives s e b v

private theorem neutral {e : Raw} (ok : Inferred expand e) (plain : ∀ b, e ≠ .lam b) :
    Checked expand e := by
  intro s b v yes
  rw [Signature.check.eq_2 _ _ _ _ plain] at yes
  obtain ⟨p,read,accept⟩ := Option.bind_eq_some_iff.mp yes
  unfold Signature.fit at accept
  split at accept
  · rename_i same
    cases accept
    exact .convert (ok _ _ read) (Signature.common same)
  · contradiction

private theorem app {f x : Raw} (fn : Inferred expand f) (arg : Checked expand x) :
    Inferred expand (.app f x) := by
  intro s p hit
  rw [Signature.infer] at hit
  obtain ⟨head,found,more⟩ := Option.bind_eq_some_iff.mp hit
  -- Viewing a product is a conversion on the function alone. Its
  -- usage and the actual argument to be substituted are unchanged.
  have known : Derives s f (s.view expand head).ty (s.view expand head).flow := by
    rw [Signature.view_flow]
    exact .convert (fn _ _ found) ⟨_,s.view_forward expand head,.refl⟩
  generalize s.view expand head = viewed at known more
  obtain ⟨ty,xs,v⟩ := viewed
  unfold Signature.push at more
  dsimp only at more
  split at more <;> try contradiction
  next q a b =>
    obtain ⟨w,checked,last⟩ := Option.bind_eq_some_iff.mp more
    cases last
    simp only [Spine.ty,instantiate] at known
    change Derives s (.app f x) (instantiate (x::xs) 0 b) (.seq v (Quantitative.arg q w))
    rw [← instantiate_prepend]
    rcases Signature.argument_cases checked with ordinary | ⟨_,_,_,_,_,rest,domain,rfl,formed,rfl⟩
    · exact .app known (arg _ _ _ ordinary)
    · cases rest
      rw [domain] at known
      exact .productArg known formed

private theorem base {e : Raw} (plain : ∀ b, e ≠ .lam b) (ok : Inferred expand e) :
    Inferred expand e ∧ Checked expand e :=
  ⟨ok,neutral ok plain⟩

private theorem decompose (e : Raw) : Inferred expand e ∧ Checked expand e := by
  induction e with
  | lam t ht =>
    refine ⟨by intro s p hit; simp [Signature.infer] at hit,?_⟩
    intro s b v hit
    obtain ⟨q,dom,cod,w,same,body,rfl⟩ := Signature.lambda hit
    exact .convert (.lam (ht.2 _ _ _ body)) ⟨_,.refl,same ▸ aliases_forward _ _ _⟩
  | app f x hf hx =>
    have yes := app hf.1 hx.2
    exact ⟨yes,neutral yes (by simp)⟩
  | atom i =>
    apply base (by simp)
    intro s p hit
    simp [Signature.infer,Option.bind_eq_some_iff] at hit
    obtain ⟨_,read,rfl⟩ := hit
    simp only [Spine.ty,← serial_parallel [],serial]
    exact .global read
  | var i =>
    apply base (by simp)
    intro s p hit
    simp [Signature.infer,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,read,rfl⟩ := hit
    simp only [Spine.ty,← serial_parallel [],serial]
    exact .localVar read
  | _ =>
    apply base (by simp)
    intro s p hit
    simp [Signature.infer] at hit
    all_goals cases hit; simp only [Spine.ty,← serial_parallel [],serial]; constructor

theorem derive (ok : σ.check a t expand = some u) : Derives σ t a u :=
  (decompose (expand:=expand) t).2 _ _ _ ok

theorem inferred {p : Spine} (ok : σ.infer t expand = some p) : Derives σ t p.ty p.flow :=
  (decompose (expand:=expand) t).1 _ _ ok

#print axioms inferred
#print axioms derive
#print axioms Derives.has

open EventText.Subject (Graph)

-- Formation is checked even when a declaration has no occurrence
-- in the submitted graph. No user symbol is its own premise.
structure ValidSource (s : Source) : Prop where
  initial : ∀ i, Builtins (s.prefixAt i)
  declarations : ∀ {i d}, s.decls[i]? = some d →
    InScope i d.ty ∧ ∃ sort, (s.prefixAt i).formed d.ty = some sort
  scope : InScope s.decls.length s.goal
  target : s.signature.formed s.goal = some .object

structure Certificate (src dag : String) (s : Source) (g : Graph) (u : Flow) : Prop where
  parsed : Parsed src s
  valid : ValidSource s
  decoded : read s dag = some g
  graph : Authenticated s dag g
  scope : InScope s.decls.length g.term
  checked : s.signature.check s.goal g.term true = some u
  derivation : Derives s.signature g.term s.goal u
  usage : Usage.run u [] = some []

variable {s : Source} {g : Graph} {src dag : String} {u : Flow}

theorem Certificate.typed (c : Certificate src dag s g u) :
    EventText.Subject.Replay.Has s.signature g.term g.goal u := by
  rw [c.graph.goal]
  exact c.derivation.has

theorem Certificate.registered (c : Certificate src dag s g u) :
    ∀ d ∈ g.declarations, (d.name,d.symbol) ∈ s.graphSymbols ∧
      Derives s.signature d.symbol.head d.symbol.ty .skip := by
  intro d present
  have member := c.graph.registered d present
  refine ⟨member,?_⟩
  rcases List.mem_append.mp member with op|user
  · simp [arithmeticSymbols] at op
    rcases op with ⟨_,eq⟩|⟨_,eq⟩
    · rw [eq]; exact .add
    · rw [eq]; exact .mul
  exact derive (s.symbol_at user)

theorem all_formed {rows ds start fuel remaining}
    (hit : formation rows ds start fuel = some remaining) :
    ∀ {j d}, ds[j]? = some d → InScope (start+j) d.ty ∧
      ∃ sort, (arrayPrefix rows (start+j)).formed d.ty = some sort := by
  induction ds generalizing start fuel with
  | nil => simp
  | cons x xs ih =>
    rw [formation] at hit
    obtain ⟨_,scope,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨k,f⟩,ok,rest⟩ := Option.bind_eq_some_iff.mp hit
    rintro (_|j) d mem
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at mem
      subst d
      exact ⟨inScope_iff.mp (by simpa [guard] using scope),k,formed_eq ok⟩
    · rw [List.getElem?_cons_succ] at mem
      simpa only [show start+1+j=start+j.succ by omega] using ih rest mem

private theorem formation_le {rows ds start fuel remaining}
    (hit : formation rows ds start fuel = some remaining) : remaining ≤ fuel := by
  induction ds generalizing start fuel with
  | nil => cases hit; exact Nat.le_refl _
  | cons x xs ih =>
    rw [formation] at hit
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨_,_⟩,ok,rest⟩ := Option.bind_eq_some_iff.mp hit
    exact Nat.le_trans (ih rest) (Nat.le_of_lt (formed_less ok))

private theorem publicValid {left} (ok : sourceMeter s = .ok left) :
    left < allowance ∧ ValidSource s := by
  unfold sourceMeter at ok
  simp only [List.size_toArray] at ok
  split at ok <;> try contradiction
  rename_i fuel prefixOk
  split at ok <;> try contradiction
  rename_i scope
  split at ok <;> try contradiction
  rename_i c fuel' target
  split at ok <;> try contradiction
  rename_i sort
  subst c
  change Except.ok fuel' = (Except.ok left : Except Failure Nat) at ok
  cases ok
  refine ⟨Nat.lt_of_lt_of_le (formed_less target) (formation_le prefixOk),
    builtins s,?_,inScope_iff.mp scope,?_⟩
  · intro i d hit
    simpa only [Nat.zero_add,Source.array_eq] using all_formed prefixOk hit
  · simpa only [Source.signature,Source.array_eq] using formed_eq target

theorem validSource {left} (ok : sourceMeter s = .ok left) : ValidSource s :=
  (publicValid ok).2

theorem accepted {left} (ok : assess src dag = .ok left) :
    left < allowance ∧ ∃ s g u, Certificate src dag s g u := by
  unfold assess at ok
  split at ok <;> try contradiction
  rename_i s parsed
  cases ready : sourceMeter s with
  | error => rw [ready] at ok; contradiction
  | ok budget =>
    obtain ⟨less,valid⟩ := publicValid ready
    simp only [ready,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i pair checkedGraph
    obtain ⟨out,rem⟩ := pair
    cases ok
    have ok := checkedGraph
    unfold checkGraph checkGraphWith at ok
    simp only [List.size_toArray] at ok
    split at ok <;> try contradiction
    rename_i g decoded
    split at ok <;> try contradiction
    rename_i termScope
    split at ok <;> try contradiction
    rename_i u rest checked
    split at ok <;> try contradiction
    rename_i usage
    have pass : s.signature.check s.goal g.term true = some u := by
      simpa only [Source.signature,List.size_toArray,Source.array_eq] using check_eq checked
    cases ok
    exact ⟨Nat.lt_trans (check_less checked) less,s,out,u,parse_iff.mp parsed,valid,
      decoded,authenticated decoded,inScope_iff.mp termScope,pass,derive pass,usage⟩

theorem sound_left {left} (ok : assess src dag = .ok left) :
    ∃ s g u, Certificate src dag s g u := (accepted ok).2

theorem sound (ok : verify src dag = true) : ∃ s g u, Certificate src dag s g u := by
  unfold verify at ok
  cases eq : assess src dag with
  | ok left => exact sound_left eq
  | error => rw [eq] at ok; contradiction

theorem Certificate.closed (proof : Certificate src dag s g u)
    (i : Nat) (d : Entry) (lookup : s.decls[i]? = some d) : Scoped 0 d.ty := by
  intro j mem
  obtain ⟨_,absurd,_⟩ := (proof.valid.declarations lookup).1 _ mem
  contradiction

theorem file_sound {path raw : String} {remaining : Nat}
    (ok : file path raw dag = .ok remaining) :
    ∃ code s g u, Literate.source path raw = .ok code ∧
      raw.utf8ByteSize = code.utf8ByteSize ∧ Certificate code dag s g u := by
  unfold file at ok
  cases input : Literate.source path raw with
  | error => rw [input] at ok; contradiction
  | ok code =>
    rw [input] at ok
    change (assess code dag).mapError Failure.message = .ok remaining at ok
    cases checked : assess code dag with
    | error => rw [checked] at ok; contradiction
    | ok left =>
      obtain ⟨s,g,u,cert⟩ := sound_left checked
      exact ⟨code,s,g,u,rfl,(Literate.source_size input).symm,cert⟩

#print axioms all_formed
#print axioms validSource
#print axioms accepted
#print axioms sound
#print axioms file_sound
#print axioms Certificate.typed
#print axioms Certificate.registered
#print axioms Certificate.closed
end No.LFRelative

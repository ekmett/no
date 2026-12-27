import LFRelativeChain
import LFRelativeRootsSound
import LFRelativeSound

/- A single derivation runs through the file in lexical order. The
   declaration and body tables are extended together only after the
   corresponding formation and typing obligations have been met. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Usage (Flow)
open Explicit (Raw)
open EventText.Subject.Replay (Has)

structure Checked (rows : Array Entry) (past : History)
    (goal : Raw) (r : Root) (u : Flow) : Prop where
  target : InScope past.size goal
  formed : (scope rows past).formed goal = some .object
  localRefs : InScope past.size r.term
  derived : Derives (scope rows past) r.term goal u

structure BoundTerm (rows : Array Entry) (past : History)
    (d : Entry) (r : Root) (u : Flow) : Prop extends Checked rows past d.ty r u where
  position : r.ordinal = past.size

-- The whole terminal suffix keeps a single completed context.
inductive Replies (rows : Array Entry) (past : History) :
    Nat → List Query → List Root → List Flow → Prop where
  | done {i} : Replies rows past i [] [] []
  | check {i} {q : Query} {r : Root} {u qs rs us} :
      r.ordinal = past.size+i → Realizes (scope rows past) q (q.selected r.actual) →
      Checked rows past (q.selected r.actual) r u →
      Replies rows past (i+1) qs rs us →
      Replies rows past i (q::qs) (r::rs) (u::us)

inductive Readings (rows : Array Entry) (qs : List Query) :
    History → List Entry → List Root → List Flow → Prop where
  | done {past rs us} : Replies rows past 0 qs rs us → Readings rows qs past [] rs us
  | decl {past : History} {d : Entry} {ds roots us sortClass} :
      InScope past.size d.ty → (scope rows past).formed d.ty = some sortClass →
      Readings rows qs (past.push none) ds roots us →
      Readings rows qs past (d::ds) roots us
  | bind {past : History} {d ds r roots u us} : BoundTerm rows past d r u →
      Readings rows qs (past.push (some r.term)) ds roots us →
      Readings rows qs past (d::ds) (r::roots) (u::us)

variable {s : Schedule} {roots : List Root} {past : History} {us rev : List Flow}
    {rows : Array Entry} {ds : List Entry} {qs : List Query} {fuel left i : Nat}

private theorem inspected {goal : Raw} {r : Root} {u : Flow}
    (hit : inspect rows past goal r fuel = .ok (u,left)) :
    left < fuel ∧ Checked rows past goal r u := by
  simp only [inspect,bind,Except.bind,pure,Except.pure,throw] at hit
  split at hit <;> try contradiction
  rename_i inc
  split at hit <;> try contradiction
  rename_i ty n got
  obtain ⟨formation,lower⟩ := formedAt_ok got
  split at hit <;> try contradiction
  rename_i sort
  split at hit <;> try contradiction
  rename_i inside
  split at hit <;> try contradiction
  rename_i flow remaining check
  obtain ⟨typed,decrease⟩ := converted_ok check
  cases hit
  exact ⟨by omega,inScope_iff.mp inc,by simpa [sort] using formation,inScope_iff.mp inside,typed⟩

private theorem answered (hit : replies rows past i qs roots rev fuel = .ok (us,left)) :
    left ≤ fuel ∧ ∃ rest, us = rev.reverse ++ rest ∧ Replies rows past i qs roots rest := by
  induction qs generalizing roots i fuel rev with
  | nil =>
    cases roots <;> cases hit
    exact ⟨Nat.le_refl _,[],by simp,.done⟩
  | cons q qs ih =>
    cases roots with
    | nil => contradiction
    | cons r rs =>
      simp only [replies,bind,Except.bind,pure,Except.pure] at hit
      split at hit <;> try contradiction
      rename_i pos
      split at hit <;> try contradiction
      rename_i cost valid _
      obtain ⟨reserved,matched⟩ := valid
      split at hit <;> try contradiction
      rename_i result step
      obtain ⟨u,n⟩ := result
      obtain ⟨le,bound⟩ := inspected step
      obtain ⟨after,rest,same,tail⟩ := ih hit
      exact ⟨Nat.le_trans after (Nat.le_trans (Nat.le_of_lt le) reserved),u::rest,
        by simpa using same,.check pos matched bound tail⟩

private theorem checked (hit : loop rows qs ds roots past rev fuel = .ok (us,left)) :
    left ≤ fuel ∧ ∃ rest, us = rev.reverse ++ rest ∧ Readings rows qs past ds roots rest := by
  induction ds generalizing roots past fuel rev with
  | nil =>
    obtain ⟨le,rest,same,tail⟩ := answered hit
    exact ⟨le,rest,same,.done tail⟩
  | cons d ds ih =>
    have opaqueDecl (inc : inScope past.size d.ty)
        {k n} (got : formedAt (scope rows past) d.ty fuel = some (k,n))
        (done : loop rows qs ds roots (past.push none) rev n = .ok (us,left)) :
        left ≤ fuel ∧ ∃ rest, us = rev.reverse ++ rest ∧
          Readings rows qs past (d::ds) roots rest := by
      obtain ⟨formation,lower⟩ := formedAt_ok got
      obtain ⟨le,rest,same,tail⟩ := ih done
      exact ⟨Nat.le_trans le (Nat.le_of_lt lower),_,same,.decl (inScope_iff.mp inc) formation tail⟩
    cases roots with
    | nil =>
      simp only [loop,bind,Except.bind,pure,Except.pure,throw] at hit
      split at hit <;> try contradiction
      split at hit <;> try contradiction
      exact opaqueDecl (by assumption) (by assumption) hit
    | cons r rs =>
      simp only [loop,bind,Except.bind,pure,Except.pure,throw] at hit
      split at hit
      · rename_i pos
        split at hit <;> try contradiction
        rename_i result step
        obtain ⟨u,n⟩ := result
        obtain ⟨le,bound⟩ := inspected step
        split at hit <;> try contradiction
        rename_i more
        cases hit
        obtain ⟨after,rest,same,tail⟩ := ih more
        exact ⟨Nat.le_trans after (Nat.le_of_lt le),u::rest,
          by simpa using same,.bind ⟨bound,pos⟩ tail⟩
      · split at hit <;> try contradiction
        split at hit <;> try contradiction
        exact opaqueDecl (by assumption) (by assumption) hit

theorem derive_ok (ok : derive s roots = .ok (us,left)) :
    left ≤ allowance ∧ Readings s.decls.toArray s.queries #[] s.decls roots us := by
  obtain ⟨le,tail,rfl,h⟩ := checked ok
  exact ⟨le,h⟩

-- The complete history, including gaps at opaque declarations.
def Installed (past : History) (before : List Root) :=
  ∀ i t, past[i]?.join = some t ↔
    ∃ r ∈ before, r.ordinal = i ∧ r.term = t

variable {before : List Root}

theorem Installed.opaqueEntry (h : Installed past before) :
    Installed (past.push none) before := by
  intro i t
  rw [Array.getElem?_push,←h]
  split
  · subst i; simp
  · rfl

theorem Installed.definition {r : Root} (h : Installed past before) (key : r.ordinal = past.size) :
    Installed (past.push (some r.term)) (before ++ [r]) := by
  intro i t
  have prior := h i t
  rw [Array.getElem?_push]
  by_cases eq : i = past.size
  · subst i; simp at prior ⊢; grind
  · simp [eq,prior]; grind

theorem Replies.after (h : Replies rows past i qs roots us) {r : Root} (mem : r ∈ roots) :
    past.size ≤ r.ordinal := by
  induction h with
  | done => contradiction
  | check position _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · omega
    exact ih later

theorem Readings.previous (h : Readings rows qs past ds roots us)
    (rest : rows.toList.drop past.size = ds) (history : Installed past before)
    {r : Root} (mem : r ∈ roots) (slot : r.ordinal < rows.size) :
    ∃ earlier later st d u, before ++ roots = earlier ++ r::later ∧
      rows[r.ordinal]? = some d ∧ Installed st earlier ∧ u ∈ us ∧ BoundTerm rows st d r u := by
  induction h generalizing before with
  | done tail =>
    have len := congrArg List.length rest
    simp at len
    have := tail.after mem
    omega
  | decl _ _ _ ih =>
    exact ih (by rw [Array.size_push,←List.drop_drop,rest]; rfl) history.opaqueEntry mem
  | @bind past d ds x xs u us bound _ ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst r
      refine ⟨before,xs,past,d,u,rfl,?_,history,List.mem_cons_self,bound⟩
      have first := congrArg (fun ys => ys[0]?) rest
      simpa [bound.position,List.getElem?_drop] using first
    obtain ⟨pre,after,st,d',v,eq,slot,installed,present,valid⟩ :=
      ih (by rw [Array.size_push,←List.drop_drop,rest]; rfl)
        (history.definition bound.position) later
    exact ⟨pre,after,st,d',v,by simpa using eq,slot,installed,List.mem_cons_of_mem _ present,valid⟩

#print axioms derive_ok
#print axioms Readings.previous

theorem Readings.complete (h : Readings rows qs past ds roots us)
    (count : past.size + ds.length = rows.size) (history : Installed past before) :
    ∃ st bs rs vs ws, st.size = rows.size ∧ Installed st bs ∧
      before ++ roots = bs ++ rs ∧ us = vs ++ ws ∧ before.length + vs.length = bs.length ∧
      Replies rows st 0 qs rs ws := by
  induction h generalizing before with
  | done tail => exact ⟨_,_,_,[],_,count,history,rfl,rfl,rfl,tail⟩
  | decl _ _ _ ih =>
    exact ih (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using count)
      history.opaqueEntry
  | @bind past d ds r roots u us bound _ ih =>
    obtain ⟨st,bs,rs,vs,ws,endAt,installed,terms,flows,len,tail⟩ :=
      ih (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using count)
        (history.definition bound.position)
    refine ⟨st,bs,rs,u::vs,ws,endAt,installed,by simpa using terms,
      by rw [flows]; rfl,?_,tail⟩
    simp at len ⊢
    omega

theorem Replies.length (h : Replies rows past i qs roots us) : roots.length = qs.length := by
  induction h <;> simp_all

theorem Replies.entry (h : Replies rows past i qs roots us)
    {j : Nat} {q : Query} (pos : qs[j]? = some q) :
    ∃ r u, roots[j]? = some r ∧ us[j]? = some u ∧ r.ordinal = past.size+i+j ∧
      Realizes (scope rows past) q (q.selected r.actual) ∧
      Checked rows past (q.selected r.actual) r u := by
  induction h generalizing j with
  | done => contradiction
  | check slot matched verified _ ih =>
    cases j with
    | zero => cases pos; exact ⟨_,_,rfl,rfl,slot,matched,verified⟩
    | succ j =>
      obtain ⟨r,u,term,flow,indexed,ok⟩ := ih (j:=j) pos
      exact ⟨_,_,term,flow,by omega,ok⟩

variable {src dag : String}

structure Certificate (src dag : String) (s : Schedule)
    (roots : List Root) (us : List Flow) : Prop where
  parsed : Parsed src s
  graph : read s dag = some roots
  origin : Authenticated s dag roots
  checked : Readings s.decls.toArray s.queries #[] s.decls roots us
  uses : ∀ u ∈ us, Usage.run u [] = some []

-- An interpretation for a particular original binding under exactly
-- the preceding transparent definitions. Every earlier body is the
-- term at a submitted root, never an arbitrary inhabitant of its type.
theorem Certificate.binding (cert : Certificate src dag s roots us) {r : Root} (mem : r ∈ roots)
    (slot : r.ordinal < s.decls.length) :
    ∃ before later past, ∃ σ : Eliminators.Signature, ∃ d u, σ = scope s.decls.toArray past ∧
      past.size = r.ordinal ∧ roots = before ++ r::later ∧
      s.decls[r.ordinal]? = some d ∧
      (∀ i, σ.globals (i+3) = if i < r.ordinal then s.decls[i]?.map Entry.ty else none) ∧
      (∀ i t, σ.env.body (i+3) = some t ↔ ∃ x ∈ before, x.ordinal = i ∧ x.term = t) ∧
      σ.formed d.ty = some .object ∧ Has σ r.term d.ty u ∧ Usage.run u [] = some [] := by
  obtain ⟨earlier,later,past,d,u,order,slot,installed,present,proof⟩ :=
    cert.checked.previous (before:=[]) (by simp) (by simp [Installed]) mem (by simpa using slot)
  refine ⟨earlier,later,past,scope s.decls.toArray past,d,u,rfl,proof.position.symm,order,by simpa using slot,?_,
    fun i t => installed i t,proof.formed,proof.derived.has,cert.uses _ present⟩
  intro i
  rw [proof.position,(scope_at ..).1, List.getElem?_toArray]

-- All queries use the same completed environment. Earlier answers
-- in this suffix contribute no declarations and no delta steps.
theorem Certificate.query (cert : Certificate src dag s roots us)
    {j : Nat} {q : Query} (pos : s.queries[j]? = some q) :
    ∃ r u, ∃ σ : Eliminators.Signature,
      roots[s.targets.length+j]? = some r ∧ us[s.targets.length+j]? = some u ∧
      r.ordinal = s.decls.length+j ∧
      (∀ i, σ.globals (i+3) = s.decls[i]?.map Entry.ty) ∧
      (∀ i t, σ.env.body (i+3) = some t ↔
        ∃ x ∈ roots.take s.targets.length, x.ordinal = i ∧ x.term = t) ∧
      Realizes σ q r.actual ∧ σ.formed r.actual = some .object ∧
      Has σ r.term r.actual u ∧ Usage.run u [] = some [] := by
  obtain ⟨st,bs,rs,vs,ws,size,installed,terms,flows,width,tail⟩ :=
    cert.checked.complete (before:=[]) (by simp) (by simp [Installed])
  simp only [List.nil_append,List.length_nil,Nat.zero_add,List.size_toArray] at terms width size
  have count := congrArg List.length cert.origin.slots
  simp [terms,Schedule.slots,tail.length] at count
  obtain ⟨r,u,term,flow,ord,matched,ok⟩ := tail.entry pos
  have atTerm : roots[s.targets.length+j]? = some r := by
    rw [terms,← count,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,term]
  have atFlow : us[s.targets.length+j]? = some u := by
    rw [flows,← count,← width,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,flow]
  have selected : q.selected r.actual = r.actual := by
    obtain ⟨r',pos',_,_,_,_,_,_,_,_,_,_,_,same,_⟩ := cert.origin.answer pos
    cases Option.some.inj (atTerm.symm.trans pos')
    unfold Query.selected
    split
    · exact (same (by assumption)).symm
    · rfl
  rw [selected] at matched ok
  refine ⟨r,u,scope s.decls.toArray st,atTerm,atFlow,by simpa [size] using ord,?_,?_,matched,
    ok.formed,ok.derived.has,cert.uses _ (List.mem_of_getElem? atFlow)⟩
  · intro i
    rw [(scope_at ..).1,size,List.getElem?_toArray]
    split
    · rfl
    · rw [List.getElem?_eq_none (by omega)]; rfl
  · rw [terms,←count,List.take_left]
    exact fun i t => installed i t

#print axioms Certificate.query

-- Formation checks every written application, even inside a partial
-- operand. At each edge the function's actual product supplies both
-- the operand's grade and the type at which it was checked.
def TypedOperands (σ : Eliminators.Signature) : Raw → Prop
  | .app f x =>
    (∃ q a b u v, Derives σ f (.pi q a b) u ∧ Derives σ x a v) ∧
    TypedOperands σ f ∧ TypedOperands σ x
  | _ => True

private theorem inferredOperands {σ : Eliminators.Signature} {t : Raw} {p : Eliminators.Spine}
    (hit : σ.infer t = some p) : TypedOperands σ t := by
  induction t generalizing p with
  | app f x hf hx =>
    rw [Eliminators.Signature.infer] at hit
    obtain ⟨⟨rest,args,u⟩,fn,step⟩ := Option.bind_eq_some_iff.mp hit
    simp only [Eliminators.Signature.view_strict,Eliminators.Signature.push,
      Eliminators.Signature.argument_strict] at step
    split at step <;> try contradiction
    obtain ⟨v,checked,_⟩ := Option.bind_eq_some_iff.mp step
    have head := inferred fn
    simp only [Eliminators.Spine.ty,Eliminators.instantiate] at head
    refine ⟨⟨_,_,_,_,_,head,LFRelative.derive checked⟩,hf fn,?_⟩
    by_cases lam : ∃ b, x = .lam b
    · obtain ⟨b,rfl⟩ := lam
      trivial
    rw [Eliminators.Signature.check.eq_2 _ _ _ _ (by simpa using lam)] at checked
    exact hx (Option.bind_eq_some_iff.mp checked).choose_spec.1
  | _ => trivial

theorem typedOperands {σ : Eliminators.Signature} {t : Raw}
    (ok : σ.formed t = some .object) : TypedOperands σ t := by
  cases t with
  | app f x =>
    simp [Eliminators.Signature.formed,Eliminators.Signature.shape,
      Option.bind_eq_some_iff] at ok
    obtain ⟨_,⟨⟨_,typed⟩,_⟩,_⟩ := ok
    rw [Eliminators.Signature.check.eq_2 _ _ _ _ (by simp)] at typed
    exact inferredOperands (Option.bind_eq_some_iff.mp typed).choose_spec.1
  | _ => trivial

#print axioms typedOperands

theorem Certificate.query_operands (cert : Certificate src dag s roots us)
    {j : Nat} {q : Query} (pos : s.queries[j]? = some q) :
    ∃ r σ, roots[s.targets.length+j]? = some r ∧ Realizes σ q r.actual ∧
      TypedOperands σ r.actual := by
  obtain ⟨r,_,σ,term,_,_,_,_,matched,formed,_⟩ := cert.query pos
  exact ⟨r,σ,term,matched,typedOperands formed⟩

#print axioms Certificate.query_operands

theorem accepted (ok : assess src dag = .ok left) :
    left ≤ allowance ∧ ∃ s roots us, Certificate src dag s roots us := by
  simp only [assess,bind,Except.bind,pure,Except.pure,throw] at ok
  split at ok <;> try contradiction
  rename_i s parsed
  split at ok <;> try contradiction
  rename_i rs found
  split at ok <;> try contradiction
  rename_i result hit
  obtain ⟨flows,endAt⟩ := result
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i paidAll
  cases ok
  obtain ⟨le,checked⟩ := derive_ok hit
  exact ⟨le,s,rs,flows,parseAny_iff.mp parsed,found,authenticated found,checked,by
    simpa [paid,List.all_eq_true] using paidAll⟩

#print axioms Certificate.binding
#print axioms accepted

-- The additional single-judgment case uses the same exact source,
-- graph and source signature, including all unused declarations.
structure Additive (src dag : String) (s : Source)
    (g : EventText.Subject.Graph) (u : Flow) : Prop where
  parsed : LFRelative.Parsed src s
  valid : ValidSource s
  decoded : LFRelative.read s dag = some g
  graph : LFRelative.Authenticated s dag g
  scope : InScope s.decls.length g.term
  mismatch : s.signature.check s.goal g.term true = none
  additive : usesAdditive g.term
  derivation : Derives s.signature g.term s.goal u
  usage : Usage.run u [] = some []

theorem Additive.typed {s : Source} {g : EventText.Subject.Graph} {u : Flow}
    (ok : Additive src dag s g u) : Has s.signature g.term g.goal u := by
  rw [ok.graph.goal]
  exact ok.derivation.has

theorem singleTerm_ok {a t : Raw} {u : Flow}
    (ok : singleTerm rows a t fuel = some (u,left)) :
    let σ := arrayPrefix rows rows.size
    left < fuel ∧ Derives σ t a u ∧
      (σ.check a t true = some u ∨ (σ.check a t true = none ∧ usesAdditive t)) := by
  obtain ⟨⟨⟨out,m⟩,attempt⟩,_,done⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,typed,less⟩ := attemptAt_ok attempt
  cases out with
  | some flow => cases done; exact ⟨less,LFRelative.derive typed,.inl typed⟩
  | none =>
    obtain ⟨⟨n,cost⟩,_,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨_,visible,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨_,lt,proof⟩,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨Nat.lt_trans lt (Nat.lt_trans cost less),proof,.inr ⟨typed,by simpa [guard] using visible⟩⟩

def Evidence (src dag : String) :=
  (∃ s g u, LFRelative.Certificate src dag s g u ∨ Additive src dag s g u) ∨
    (LFRelative.parse src = none ∧ ∃ s rs us, Certificate src dag s rs us)

theorem source_sound (ok : checkSource src dag = .ok left) : Evidence src dag := by
  cases parsed : LFRelative.parse src with
  | none =>
    rw [checkSource,parsed] at ok
    exact .inr ⟨parsed,(accepted ok).2⟩
  | some s =>
    rw [checkSource,parsed] at ok
    simp only [bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i n ready
    split at ok <;> try contradiction
    rename_i result graph
    unfold checkGraphWith at graph
    simp only [List.size_toArray] at graph
    split at graph <;> try contradiction
    rename_i g decoded
    split at graph <;> try contradiction
    rename_i localRefs
    split at graph <;> try contradiction
    rename_i u rest checked
    split at graph <;> try contradiction
    rename_i usage
    have pass := singleTerm_ok checked
    simp only [List.size_toArray,Source.array_eq] at pass
    refine .inl ⟨s,g,u,?_⟩
    rcases pass with ⟨_,typed,strict|⟨miss,add⟩⟩
    · exact .inl ⟨LFRelative.parse_iff.mp parsed,validSource ready,decoded,
        LFRelative.authenticated decoded,inScope_iff.mp localRefs,strict,typed,usage⟩
    · exact .inr ⟨LFRelative.parse_iff.mp parsed,validSource ready,decoded,
        LFRelative.authenticated decoded,inScope_iff.mp localRefs,miss,add,typed,usage⟩

#print axioms Additive.typed
#print axioms singleTerm_ok

theorem file_sound {path raw : String} (ok : file path raw dag = .ok left) :
    ∃ code, Literate.source path raw = .ok code ∧ raw.utf8ByteSize = code.utf8ByteSize ∧
      Evidence code dag := by
  unfold file at ok
  cases h : Literate.source path raw with
  | error => rw [h] at ok; contradiction
  | ok code =>
    rw [h] at ok
    change (checkSource code dag).mapError Failure.message = .ok left at ok
    cases done : checkSource code dag with
    | error => rw [done] at ok; contradiction
    | ok n =>
      have valid : Evidence code dag := source_sound (src:=code) (dag:=dag) (left:=n) done
      refine ⟨code,rfl,?_,valid⟩
      exact (Literate.source_size h).symm

#print axioms source_sound
#print axioms file_sound
end No.LFRelative.Sequence

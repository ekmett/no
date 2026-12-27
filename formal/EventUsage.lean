import EventClosed
import EventReadback
import EventOrder
import IndexNormal

/- Each replayed term has one graph reading that checks at its
   normalized type and uses exactly the declared linear footprint.
   The proof works over the actual transitions without re-annotating
   the public graph. -/
namespace No.IndexEvents
open Index EventText Footprint
open Kernel (Grade)
open CheckEvents (Row UsesList budget)

private def roles (cs : Scope) := cs.map Binding.role
private def grades (s : Statement) (cs : Scope) :=
  cs.map (fun b => (b.role,b.grade)) ++ Index.signature s.globals

private def rawContext (s : Statement) (cs : Scope) :=
  cs.filterMap Binding.ty ++ s.declarations

def context (s : Statement) (cs : Scope) := (rawContext s cs).map normal

private structure Public (s : Statement) : Prop where
  var : ∀ {k i}, s.graph.code k = some (.var i) → s.graph.index k = some (.var i)
  lit : ∀ {k n}, s.graph.index k = some (.lit n) → n < 2^256
  num : ∀ {k n}, s.graph.index k = some (.lit n) → s.graph.code k = none
  fixed : ∀ ν τ κ, s.declarations.map (renAll ν τ κ) = s.declarations

private def Sorted (cs : Scope) :=
  ∀ b ∈ cs, b.ty.isSome = (b.role == .proof)

-- Row addresses increase monotonically. Every binder extends a scope
-- whose live slots name earlier binders.
private def Fresh (cs : Scope) (n : Nat) :=
  (slots cs).Nodup ∧ (∀ k ∈ slots cs, k ≤ n) ∧ Sorted cs

private def Recorded (s : Statement) (cs : Scope) (k : Nat) (a : Ty) (xs : UsesList)
    (p : Proof → Prop) (phase : Grade := .one) :=
  ∃ e, Reads s.graph (roles cs) k e ∧ check (context s cs) (normal a) e = true ∧
    Uses (Quantitative.arg phase (e.flow (grades s cs))) (budget (slots cs) xs) ∧ p e

-- A neutral checked under erasure has the same graph and typing
-- obligations. Its entire flow occupies the erased argument position.
private def Erased (s : Statement) (v : Schedule s.graph) (cs : Scope) (k : Nat) (a : Ty) :=
  Recorded s cs k a [] (fun e => erasedNeutral e = true ∧
    Agrees v true (roles cs) (widths cs) (rawContext s cs) k a e
      (fun b => normal a == normal b)) .zero

private def Term (s : Statement) (v : Schedule s.graph) (n : Nat) (cs : Scope)
    (k : Nat) (a : Ty) (xs : UsesList) (accept : Ty → Bool) :=
  Recorded s cs k a xs fun e => Agrees v (v.infer n) (roles cs) (widths cs) (rawContext s cs) k a e accept

private def Handler (s : Statement) (v : Schedule s.graph) (cs : Scope) (k : Nat) (a : Ty) (xs : UsesList) :=
  Recorded s cs k a xs (Checks v (roles cs) (widths cs) (rawContext s cs) k a)

-- Checking may demand the exact raw annotation. Synthesis may allow
-- conversion. Both imply the same normalized type.
private def Matches (a : Ty) (accept : Ty → Bool) :=
  ∀ b, accept b = true → normal a = normal b

private def Valid (s : Statement) (v : Schedule s.graph) (n : Nat) : Entry → Prop
  | .bind cs => Fresh cs n
  | .ty (.arr _ a _) => a ≠ .base .nat
  | .erased cs k a => Erased s v cs k a
  | .term cs o => Term s v n cs o.code o.ty o.uses o.accepts ∧ Matches o.ty o.accepts
  | .handler cs o => Handler s v cs o.code o.ty o.uses
  | .arms cs _ l r => Handler s v cs l.code l.ty l.uses ∧ Handler s v cs r.code r.ty l.uses
  | .usage xs => xs.Nodup
  | .arg cs k q x xs => argument s.graph (roles cs) k = some x ∧
      Uses (Quantitative.arg q (x.flow (grades s cs))) (budget (slots cs) xs)
  | _ => True

private def Good (s : Statement) (v : Schedule s.graph) (db : Table) :=
  ∀ {i e}, get db i = some e → Valid s v i e

variable {s : Statement} {v : Schedule s.graph} {cs : Scope} {db : Table} {i j k n : Nat} {o : Result}
  {e : Entry} {r : Row} {b : Binding} {xs ys zs : UsesList} {q : Grade}

private theorem Good.term (good : Good s v db) (read : termAt db cs i = some o) :
    Term s v i cs o.code o.ty o.uses o.accepts ∧ Matches o.ty o.accepts := by
  simp [termAt,guard,Option.bind_eq_some_iff] at read
  obtain ⟨d,hit,h⟩ := read
  cases d <;> try contradiction
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨rfl,rfl⟩ := h
  exact good hit

private theorem Good.erased {a} (good : Good s v db)
    (read : erasedAt db cs i = some (k,a)) : Erased s v cs k a := by
  simp [erasedAt,guard,Option.bind_eq_some_iff] at read
  obtain ⟨d,hit,h⟩ := read
  cases d <;> try contradiction
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact good hit

private theorem saved_erased {a} (ok : saveErased db r cs a = some e)
    (fact : Erased s v cs r.code a) : Valid s v (db.size+1) e := by
  simp [saveErased,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  exact fact

private theorem erased_use {flow : Usage.Flow} {ks : List Nat} :
    Uses (Quantitative.arg .zero flow) (budget ks []) := by
  rw [CheckEvents.empty]
  exact .erased

private theorem Good.env (good : Good s v db) (read : envAt db i = some cs) :
    Fresh cs db.size := by
  cases i with
  | zero => simp [envAt] at read; subst cs; simp [Fresh,slots,Sorted]
  | succ i =>
    simp [envAt,Option.bind_eq_some_iff] at read
    obtain ⟨d,hit,h⟩ := read
    cases d <;> try contradiction
    cases h
    obtain ⟨nd,bound,sorted⟩ := good hit
    have lt := (Array.getElem?_eq_some_iff.mp hit).choose
    exact ⟨nd,fun k m => Nat.le_trans (bound k m) lt,sorted⟩

@[simp] private theorem slots_cons (b : Binding) (cs : Scope) :
    slots (b::cs) = if b.grade = .one then b.id :: slots cs else slots cs := by
  by_cases h : b.grade = .one <;> simp [slots,h]

@[simp] private theorem slots_extend (i q u t cs w) :
    slots (extend i q u t cs w) = if q = .one then i :: slots cs else slots cs := by
  cases u <;> by_cases h : q = .one <;> simp [extend,slots,h,List.filter_map,Function.comp_def]

@[simp] private theorem grades_extend (s i q u t cs w) :
    grades s (extend i q u t cs w) = (u,q) :: grades s cs := by
  cases u <;> simp [grades,extend,Function.comp_def]

@[simp] private theorem roles_extend (i q u t cs w) :
    roles (extend i q u t cs w) = u :: roles cs := by
  cases u <;> simp [roles,extend,Function.comp_def]

@[simp] private theorem widths_extend (i q u t cs w) :
    widths (extend i q u t cs w) = (match u with | .motive => w :: widths cs | _ => widths cs) := by
  cases u <;> simp [widths,extend,List.filterMap_map,Function.comp_def]

private theorem Fresh.extend (fresh : Fresh cs n) (q u t) {w : Nat}
    (obj : Option.isSome t = (u == Kind.proof)) :
    Fresh (extend (n+1) q u t cs w) (n+1) := by
  obtain ⟨nd,bd,sorted⟩ := fresh
  refine ⟨?_,?_,?_⟩
  · simp only [slots_extend]; split <;> simp [nd] <;> grind
  · simp only [slots_extend]; split <;> grind
  · cases u <;> simp [Sorted,IndexEvents.extend,obj] <;> exact sorted

-- The index counts the binders of the requested kind. The resulting
-- linear slot counts *all* linear binders crossed, regardless of kind.
private theorem lookup (s : Statement) (hit : cs[i]? = some b) (offset : Nat) :
    use b.role (grades s cs) (((roles cs).take i).count b.role) offset =
      (match b.grade with
       | .one => .read (offset + (slots (cs.take i)).length)
       | .many => .skip
       | .zero => .blocked) := by
  induction cs generalizing i offset with
  | nil => simp at hit
  | cons x cs ih =>
    cases i with
    | zero => simp at hit; subst x; simp [use,grades,roles,slots]; cases b.grade <;> rfl
    | succ i =>
      have next := ih (i:=i) (by simpa using hit)
      by_cases kind : x.role = b.role <;> by_cases lin : x.grade = .one <;>
        simp [use,grades,roles,kind,lin,Ne.symm] at next ⊢ <;> rw [next] <;>
        simp [← Nat.add_assoc,Nat.add_right_comm]

private theorem position (hit : cs[i]? = some b) (lin : b.grade = .one) :
    (slots cs)[(slots (cs.take i)).length]? = some b.id := by
  induction cs generalizing i with
  | nil => simp at hit
  | cons x cs ih =>
    cases i with
    | zero => simp at hit; subst x; simp [lin, show slots [] = [] from rfl]
    | succ i =>
      have tail := ih (i:=i) (by simpa using hit)
      by_cases h : x.grade = .one <;> simp [h,tail]

private theorem single (fresh : Fresh cs n) (hit : cs[i]? = some b) (lin : b.grade = .one) :
    budget (slots cs) [b.id] = Footprint.singleton (slots (cs.take i)).length := by
  have pos := position hit lin
  funext j
  unfold Footprint.singleton
  split
  · subst j; simp [budget,pos]
  · rename_i diff
    unfold budget
    cases h : (slots cs)[j]? with
    | none => rfl
    | some k =>
      have ne : k ≠ b.id := by
        rintro rfl
        exact diff (List.getElem?_inj (List.getElem?_eq_some_iff.mp h).choose fresh.1 (h.trans pos.symm))
      simp [ne]

private theorem local_use (s : Statement) (fresh : Fresh cs n) (hit : cs[i]? = some b)
    (live : b.grade ≠ .zero) :
    Uses (use b.role (grades s cs) (((roles cs).take i).count b.role) 0)
      (budget (slots cs) (if b.grade = .one then [b.id] else [])) := by
  rw [lookup s hit]
  cases h : b.grade with
  | zero => contradiction
  | one => simp [single fresh hit h]; exact .read
  | many => simp; exact .skip

private theorem global_use (s : Statement) (cs : Scope) (hit : i < s.globals.length) (offset : Nat) :
    use .proof (grades s cs) ((roles cs).count .proof + i) offset = .skip := by
  induction cs generalizing offset with
  | nil =>
    simp [grades,roles]
    generalize s.globals = gs at *
    induction gs generalizing i with
    | nil => simp at hit
    | cons a gs ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih (by simpa using hit)
  | cons b cs ih =>
    by_cases h : b.role = .proof <;>
      simp [grades,roles,use,h,Ne.symm,Nat.succ_add] at ih ⊢ <;> apply ih

private theorem joined {x y : Usage.Flow}
    (l : Uses x (budget (slots cs) xs)) (r : Uses y (budget (slots cs) ys))
    (join : CheckEvents.union xs ys = some zs) :
    Uses (.seq x y) (budget (slots cs) zs) := by
  obtain ⟨sep,eq⟩ := CheckEvents.union_sound (slots cs) join
  rw [eq]
  exact .seq l r sep

private theorem argument_use {f : Usage.Flow} {ks : List Nat}
    (child : Uses f (budget ks xs)) (ok : q ≠ .one → xs = []) :
    Uses (Quantitative.arg q f) (budget ks xs) := by
  by_cases h : q = .one
  · subst q; exact child
  · obtain rfl := ok h
    rw [CheckEvents.empty] at child ⊢
    cases q
    · exact .erased
    · exact child
    · exact .many child

private theorem scoped_use {f : Usage.Flow} {u t w}
    (fresh : Fresh (extend i q u t cs w) n)
    (child : Uses f (budget (slots (extend i q u t cs w)) ys))
    (out : discharge q i ys = some xs) :
    Uses (Quantitative.scope q f) (budget (slots cs) xs) := by
  by_cases h : q = .one
  · subst q
    cases ys with
    | nil => simp [discharge] at out
    | cons id tail =>
      simp [discharge,guard,Option.bind_eq_some_iff] at out
      obtain ⟨rfl,rfl⟩ := out
      simp [Fresh] at fresh
      simp at child
      have used := Uses.bind child (by simp [budget])
      have eq : lower (budget (id :: slots cs) (id::tail)) = budget (slots cs) tail := by
        funext j
        simp only [lower,budget,List.getElem?_cons_succ]
        cases hx : (slots cs)[j]? with
        | none => rfl
        | some k =>
          have ne : k ≠ id := fun same => fresh.1.1 (same ▸ List.mem_of_getElem? hx)
          simp [ne]
      rw [eq] at used
      exact used
  · simp [discharge,h] at out
    subst ys
    cases q <;> simp_all [Quantitative.scope]

private theorem Good.domain {a t} (good : Good s v db)
    (read : typeAt db i = some (.arr q a t)) : a ≠ .base .nat := by
  simp [typeAt,Option.bind_eq_some_iff] at read
  obtain ⟨d,hit,h⟩ := read
  cases d <;> try contradiction
  cases h
  exact good hit

private theorem index_count (sorted : Sorted cs) :
    (roles cs).count .proof = (cs.filterMap Binding.ty).length := by
  induction cs with
  | nil => rfl
  | cons x cs ih =>
    simp [Sorted] at sorted
    have tail := ih sorted.2
    have top := sorted.1
    cases ht : x.ty <;> cases h : x.role <;>
      simp [roles,ht,h] at tail top ⊢ <;> exact tail

private theorem object_type {a} (sorted : Sorted cs) (hit : cs[i]? = some b)
    (ty : b.ty = some a) :
    (rawContext s cs)[((roles cs).take i).count .proof]? = some a := by
  induction cs generalizing i with
  | nil => simp at hit
  | cons x cs ih =>
    have top := sorted x (by simp)
    cases i with
    | zero =>
      simp at hit; subst x
      simp [rawContext,ty]
    | succ i =>
      have tail := ih (fun b h => sorted b (by simp [h])) (i:=i) (by simpa using hit)
      cases ht : x.ty <;> cases h : x.role <;>
        simp [rawContext,roles,ht,h] at tail top ⊢ <;> exact tail

private theorem context_shift (graph : Public s) (ν τ κ cs) :
    rawContext s (cs.map fun b : Binding => { b with ty := b.ty.map (renAll ν τ κ) }) =
      (rawContext s cs).map (renAll ν τ κ) := by
  simp [rawContext,List.filterMap_map,List.map_filterMap,Function.comp_def,graph.fixed]

private theorem extend_context (graph : Public s) (ν τ κ cs) :
    context s (cs.map fun b : Binding => { b with ty := b.ty.map (renAll ν τ κ) }) =
      (context s cs).map (renAll ν τ κ) := by
  simp [context,context_shift graph,Function.comp_def,normal_renAll]

private theorem normal_nat (a : Ty) : normal a = .base .nat ↔ a = .base .nat := by
  cases a <;> simp [normal]
  simp [arrow]; split <;> simp

private theorem normal_arrow (q a b) :
    normal (arrow q a b) = arrow q (normal a) (normal b) := by
  by_cases h : a = .base .nat
  · subst a; simp [arrow,normal,weaken,normal_ren]
  · rw [arrow,if_neg h,normal]

mutual
  private theorem normal_rebind (a) : normal (rebind a) = normal a := by
    cases a with
    | family p xs => exact congrArg (Ty.family p) (normal_argsRebind xs)
    | arr q a b => simp only [rebind,normal_arrow,normal_rebind a,normal_rebind b,normal]
    | both a b => simp only [rebind,normal,normal_rebind a,normal_rebind b]
    | pi _ a | allTy a | allMotive _ a | neg a => simp only [rebind,normal,normal_rebind a]
    | _ => rfl
  termination_by structural a
  private theorem normal_argsRebind (xs) : (argsRebind xs).normal = xs.normal := by
    cases xs with
    | nil => rfl
    | nat _ xs => simp only [argsRebind,Args.normal,normal_argsRebind xs]
    | ty a xs => simp only [argsRebind,Args.normal,normal_rebind a,normal_argsRebind xs]
  termination_by structural xs
end

private theorem accepts_normal (r a) : Matches a (accepts r a) := by
  intro b ok
  cases r <;> simp [accepts] at ok <;> simp [ok]

private theorem saved_as {a demand} (ok : save db r cs a xs demand = some e)
    (fact : Term s v (db.size+1) cs r.code a xs demand) (eqTy : Matches a demand) :
    Valid s v (db.size+1) e := by
  simp [save,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,rfl⟩ := ok
  exact ⟨fact,eqTy⟩

private theorem saved {a rule} (ok : save db r cs a xs (accepts rule a) = some e)
    (fact : Term s v (db.size+1) cs r.code a xs (accepts rule a)) : Valid s v (db.size+1) e :=
  saved_as ok fact (accepts_normal rule a)

private theorem abstract_valid (graph : Public s) (good : Good s v db)
    (ok : abstractRow s db r cs = some e) (flag : v.framed → v.infer (db.size+1) = false) :
    Valid s v (db.size+1) e := by
  simp [abstractRow,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨a,decl,out⟩ := ok
  split at out <;> simp [Option.bind_eq_some_iff] at out
  all_goals
    obtain ⟨_,env,rfl,body,hit,⟨src,demand⟩,xs,drop,emit⟩ := out
    obtain ⟨⟨p,read,typed,used,ident⟩,eqTy⟩ := good.term hit
    rw [eqTy _ demand] at typed
    have done := scoped_use (good.env env) used drop
    have agrees : Checks v _ _ _ _ _ _ := ident.checks demand
    simp only [roles_extend,grades_extend,widths_extend] at read done agrees
    rename_i rule
    rw [rule] at emit
    apply saved emit
  · rename_i q d b
    refine ⟨.lam q p,.lam src read,?_,done,Agrees.abstraction src (.lam agrees) flag⟩
    simp [normal,arrow,normal_nat,good.domain decl,check]
    exact typed
  · rename_i q b
    refine ⟨.intro q p,.intro src read,?_,done,Agrees.abstraction src (.intro ?_) flag⟩
    · simp [normal,check]
      unfold weaken ren
      rw [← extend_context graph Nat.succ id id]
      exact typed
    · unfold weaken ren
      rw [← context_shift graph Nat.succ id id]
      exact agrees
  · refine ⟨_,.introTy src read,?_,done,Agrees.abstraction src (.ty ?_) flag⟩
    · simp [normal,check]
      unfold weakenTy ren
      rw [← extend_context graph id Nat.succ id]
      exact typed
    · unfold weakenTy ren
      rw [← context_shift graph id Nat.succ id]
      exact agrees
  · refine ⟨_,.introMotive src read,?_,done,Agrees.abstraction src (.motive ?_) flag⟩
    · simp [normal,check]
      unfold weakenMotive
      rw [← extend_context graph id id Nat.succ]
      exact typed
    · unfold weakenMotive
      rw [← context_shift graph id id Nat.succ]
      exact agrees

private theorem Good.usage (good : Good s v db) (hit : useAt db i = some xs) :
    xs.Nodup := by
  simp [useAt] at hit
  split at hit
  · cases hit; exact .nil
  obtain ⟨entry,read,h⟩ := Option.bind_eq_some_iff.mp hit
  cases entry <;> try contradiction
  cases h
  exact good read

private theorem budget_perm (ks : List Nat) (perm : xs.Perm ys) :
    budget ks xs = budget ks ys := by
  funext j
  unfold budget
  split <;> simp [perm.mem_iff]

-- Use the readback's sort ranks for the term and the original lexical
-- binding addresses for the footprint. The accumulator is only a suffix.
private theorem reads_valid (s : Statement) (fresh : Fresh cs n) {raw x : Ix}
    (arg : readIx (roles cs) raw = some x) (hits : indexReads cs raw ys = some zs) :
    ∃ xs, zs = xs ++ ys ∧
      (xs.Nodup → Uses (x.flow (grades s cs)) (budget (slots cs) xs)) := by
  induction raw generalizing x ys zs with
  | lit k =>
    simp [readIx] at arg
    simp [indexReads] at hits
    subst x zs
    exact ⟨[],rfl,fun _ => by rw [CheckEvents.empty]; exact .skip⟩
  | var i =>
    simp [indexReads,guard,Option.bind_eq_some_iff] at hits
    obtain ⟨b,hit,live,rfl⟩ := hits
    simp [readIx,guard,roles,hit,Option.bind_eq_some_iff] at arg
    obtain ⟨role,rfl⟩ := arg
    have used := local_use s fresh hit live
    rw [role] at used
    refine ⟨if b.grade = .one then [b.id] else [],?_,fun _ => used⟩
    split <;> rfl
  | add l r ihl ihr | mul l r ihl ihr =>
    simp [readIx,Option.bind_eq_some_iff] at arg
    obtain ⟨a,left,b,right,rfl⟩ := arg
    rw [indexReads] at hits
    obtain ⟨mid,back,front⟩ := Option.bind_eq_some_iff.mp hits
    obtain ⟨xs,rfl,ux⟩ := ihl left front
    obtain ⟨us,rfl,uu⟩ := ihr right back
    refine ⟨xs ++ us,by simp,fun nd => ?_⟩
    obtain ⟨nx,nu,_⟩ := List.nodup_append.mp nd
    rw [← budget_perm _ (List.merge_perm_append (· ≥ ·))]
    exact joined (ux nx) (uu nu) (by simp [CheckEvents.union,nd])

private theorem arg_valid (good : Good s v db) (fresh : Fresh cs db.size)
    (ok : argRow s.graph db r cs = some e) : Valid s v (db.size+1) e := by
  simp [argRow,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨q,_,x,_,arg,ys,read,raw,node,⟨_,uses⟩,rfl⟩ := ok
  refine ⟨arg,?_⟩
  simp [argument,node,guard,Option.bind_eq_some_iff] at arg
  obtain ⟨typed,_⟩ := arg
  unfold argUses at uses
  split at uses
  · subst q
    cases uses
    rw [CheckEvents.empty]
    exact .erased
  simp [guard,Option.bind_eq_some_iff] at uses
  obtain ⟨xs,hit,allow,_,rfl⟩ := uses
  obtain ⟨ys,eq,use⟩ := reads_valid s fresh typed hit
  simp only [List.append_nil] at eq
  subst ys
  have perm := List.mergeSort_perm xs (· ≥ ·)
  rw [budget_perm _ perm]
  exact argument_use (use (perm.nodup_iff.mp (good.usage read))) allow

private theorem family_valid (ok : familyRow s.graph db r = some e) :
    Valid s v (db.size+1) e := by
  simp [familyRow,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,out⟩ := ok
  split at out
  · split at out <;> try contradiction
    split at out <;> obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp out <;>
      split at result <;> cases result <;> trivial
  · obtain ⟨d,_,more⟩ := Option.bind_eq_some_iff.mp out
    split at more <;> try contradiction
    obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp more
    split at out <;> try contradiction
    split at out <;> obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp out <;>
      split at result <;> cases result <;> trivial

private theorem step_valid (graph : Public s) (good : Good s v db)
    (ok : step s db r = some e)
    (frame : v.framed → Ready v.infer (db.size+1) r ∧
      (r.rule = .pair → ∀ cs o, e = .term cs o → Index.inBounds o.ty = true)) :
    Valid s v (db.size+1) e := by
  have flags := fun live => (frame live).1
  unfold step at ok
  obtain ⟨cs,env,next⟩ := Option.bind_eq_some_iff.mp ok
  clear ok
  have fresh := good.env env
  cases rule : r.rule <;> simp [rule,guard,Option.bind_eq_some_iff] at next <;>
    simp only [Ready,rule] at flags
  case narg => exact arg_valid good fresh next
  case fiber => exact family_valid next
  case intro | mintro | nintro | lam => exact abstract_valid graph good next flags
  case tvar | nvar => subst e; trivial
  case arrow =>
    obtain ⟨_,_,_,_,⟨_,domain⟩,_,_,rfl⟩ := next
    exact domain
  case goal | all | mref | mall | sum | both | npi | nadd | nmul | merge =>
    repeat' obtain ⟨_,next⟩ := next
    trivial
  case atom =>
    obtain ⟨_,_,out⟩ := next
    split at out <;> try contradiction
    rename_i i _
    cases out
    cases i <;> trivial
  case use =>
    obtain ⟨_,_,out⟩ := next
    split at out <;> try contradiction
    simp [Option.bind_eq_some_iff] at out
    obtain ⟨xs,read,⟨_,lt⟩,rfl⟩ := out
    exact List.nodup_cons.mpr ⟨fun hit => Nat.lt_irrefl _ (lt _ hit),good.usage read⟩
  case nlit | bind | nbind | tbind | mbind =>
    obtain ⟨_,_,out⟩ := next
    split at out <;> try contradiction
    simp [Option.bind_eq_some_iff] at out
    repeat' obtain ⟨_,out⟩ := out
    first | exact fresh.extend _ _ _ rfl | trivial
  case erasedVar =>
    obtain ⟨_,node,out⟩ := next
    split at out <;> try contradiction
    rename_i i
    simp [Option.bind_eq_some_iff] at out
    obtain ⟨b,hit,⟨_,role⟩,_,type,ok⟩ := out
    have pos := object_type (s:=s) fresh.2.2 hit type
    have proof : (roles cs)[i]? = some .proof := by simp [roles,hit,role]
    exact saved_erased ok ⟨_,.var node proof,by simp [check,context,pos],erased_use,rfl,
      Agrees.var node proof pos⟩
  case erasedGlobal =>
    obtain ⟨_,node,out⟩ := next
    split at out <;> try contradiction
    obtain ⟨_,hit,save⟩ := Option.bind_eq_some_iff.mp out
    refine saved_erased save ⟨_,.global node,?_,erased_use,rfl,Agrees.global node ?_⟩
    · simp [check,context,rawContext,index_count fresh.2.2,List.getElem?_append_right,hit]
    · simp [rawContext,index_count fresh.2.2,List.getElem?_append_right,hit]
  case erasedApp =>
    obtain ⟨i,ty,fn,out⟩ := next
    cases ty <;> try contradiction
    rename_i q a b
    simp [Option.bind_eq_some_iff] at out
    obtain ⟨j,t,arg,⟨src,eq,domain⟩,save⟩ := out
    obtain ⟨f,sf,tf,_,nf,af⟩ := good.erased fn
    obtain ⟨x,sx,tx,_,nx,ax⟩ := good.erased arg
    rw [eq] at tx
    exact saved_erased save ⟨.app q (normal a) f x,.app src sf sx,
      Bool.and_eq_true_iff.mpr ⟨tf,tx⟩,erased_use,by simp [erasedNeutral,domain,nf,nx],
      Agrees.application src af (.app (ax.checks (by simp [eq]))) (fun _ => rfl)⟩
  case erasedProj side =>
    obtain ⟨i,ty,fn,out⟩ := next
    cases ty <;> try contradiction
    rename_i a b
    simp [Option.bind_eq_some_iff] at out
    obtain ⟨src,save⟩ := out
    obtain ⟨p,read,typed,_,neutral,ap⟩ := good.erased fn
    cases side
    · exact saved_erased save ⟨.snd (normal a) p,.snd src read,typed,erased_use,neutral,
        Agrees.proj src ap (fun _ => rfl)⟩
    · exact saved_erased save ⟨.fst (normal b) p,.fst src read,typed,erased_use,neutral,
        Agrees.proj src ap (fun _ => rfl)⟩
  case zeroApp =>
    obtain ⟨_,fn,out⟩ := next
    obtain ⟨⟨f,sf,tf,uf,af⟩,_⟩ := good.term fn
    split at out <;> try contradiction
    rename_i a b h
    simp [Option.bind_eq_some_iff] at out
    obtain ⟨j,t,arg,⟨src,eq⟩,save⟩ := out
    obtain ⟨x,sx,tx,_,_,ax⟩ := good.erased arg
    rw [h] at tf af
    rw [eq] at tx
    exact saved save ⟨.app .zero (normal a) f x,.app src sf sx,
      Bool.and_eq_true_iff.mpr ⟨tf,tx⟩,.seq uf .erased (fun _ => .inr rfl),
      Agrees.application src af (.app (ax.checks (by simp [eq]))) flags⟩
  case var =>
    obtain ⟨_,node,out⟩ := next
    split at out <;> try contradiction
    rename_i i
    simp [Option.bind_eq_some_iff] at out
    obtain ⟨b,hit,⟨_,live⟩,save⟩ := out
    have used := local_use s fresh hit live
    cases role : b.role <;> simp [role,Option.bind_eq_some_iff] at save used
    · have arg : argument s.graph (roles cs) r.code =
          some (.var (((roles cs).take i).count .index)) := by
        simp [argument,graph.var node,readIx,roles,hit,role,guard,arithmetic]
      exact saved save ⟨_,.natural arg,rfl,used,
        Agrees.natural (.inr ⟨i,node,by simp [roles,hit,role]⟩) arg trivial⟩
    · obtain ⟨_,type,ok⟩ := save
      have pos := object_type (s:=s) fresh.2.2 hit type
      have proof : (roles cs)[i]? = some .proof := by simp [roles,hit,role]
      exact saved ok ⟨_,.var node proof,by simp [check,context,pos],used,Agrees.var node proof pos⟩
  case global =>
    obtain ⟨_,node,out⟩ := next
    split at out <;> try contradiction
    obtain ⟨_,hit,save⟩ := Option.bind_eq_some_iff.mp out
    refine saved save ⟨_,.global node,?_,?_,Agrees.global node ?_⟩
    · simp [check,context,rawContext,index_count fresh.2.2,List.getElem?_append_right,hit]
    · rw [Proof.flow,global_use s cs (by simpa [Statement.globals] using
        (List.getElem?_eq_some_iff.mp hit).choose),CheckEvents.empty]
      exact .skip
    · simp [rawContext,index_count fresh.2.2,List.getElem?_append_right,hit]
  case num =>
    obtain ⟨_,node,out⟩ := next
    split at out <;> try contradiction
    rename_i n
    have arg : argument s.graph (roles cs) r.code = some (.lit n) := by
      simp [argument,node,readIx,arithmetic,guard,graph.lit node]
    refine saved out ⟨_,.natural arg,rfl,?_,Agrees.natural (.inl (graph.num node)) arg trivial⟩
    rw [CheckEvents.empty]; exact .skip
  case app =>
    obtain ⟨_,fn,_,arg,src,out⟩ := next
    obtain ⟨⟨f,sf,tf,uf,af⟩,_⟩ := good.term fn
    obtain ⟨⟨x,sx,tx,ux,ax⟩,eqTy⟩ := good.term arg
    split at out <;> simp [Option.bind_eq_some_iff] at out
    · rename_i q a b eq
      obtain ⟨⟨_,demand,allowed⟩,_,join,save⟩ := out
      rw [eq] at tf af
      rw [eqTy _ demand] at tx
      exact saved save ⟨.app q (normal a) f x,.app src sf sx,
        Bool.and_eq_true_iff.mpr ⟨tf,tx⟩,joined uf (argument_use ux allowed) join,
        Agrees.application src af (.app (ax.checks demand)) flags⟩
    · rename_i q b eq
      rw [eq] at af
      obtain ⟨⟨nz,absent⟩,_,indep,⟨_,demand,allowed⟩,_,join,save⟩ := out
      rw [eq,(strengthen_iff _ _).mp indep,normal,weaken,normal_ren] at tf
      rw [eqTy _ demand] at tx
      exact saved save ⟨.app q (.base .nat) f x,.app src sf sx,
        Bool.and_eq_true_iff.mpr ⟨tf,tx⟩,joined uf (argument_use ux allowed) join,
        Agrees.application src af (.valueApp (ax.checks demand) nz absent indep) flags⟩
  case napp =>
    obtain ⟨_,fn,out⟩ := next
    obtain ⟨⟨f,sf,tf,uf,af⟩,_⟩ := good.term fn
    split at out <;> try contradiction
    rename_i q b eq
    rw [eq] at tf af
    obtain ⟨_,hit,more⟩ := Option.bind_eq_some_iff.mp out
    split at more <;> try contradiction
    simp [Option.bind_eq_some_iff] at more
    obtain ⟨⟨rfl,rfl,src⟩,_,instantiated,_,join,save⟩ := more
    obtain ⟨arg,used⟩ := good hit
    refine saved save ⟨.atNat q (normal b) f _,.atNat src sf arg,?_,joined uf used join,
      Agrees.application src af (.atNat arg instantiated) flags⟩
    simp [specializeNat,guard,Option.bind_eq_some_iff] at instantiated
    obtain ⟨_,_,rfl⟩ := instantiated
    exact Bool.and_eq_true_iff.mpr ⟨by simp [normal_inst],tf⟩
  case inst | minst =>
    obtain ⟨_,fn,out⟩ := next
    obtain ⟨⟨f,sf,tf,uf,af⟩,_⟩ := good.term fn
    split at out <;> try contradiction
    rename_i b eq
    rw [eq] at tf af
    obtain ⟨_,node,more⟩ := Option.bind_eq_some_iff.mp out
    split at more <;> try contradiction
    simp [Option.bind_eq_some_iff] at more
    obtain ⟨a,_,⟨rfl,arg⟩,widthOk,_,instantiated,save⟩ := more
    first
    | refine saved save ⟨.atTy (normal b) a f,.atTy node sf arg,?_,uf,
        Agrees.application node af (.atTy arg widthOk instantiated) flags⟩
      simp [specializeTy,guard,Option.bind_eq_some_iff] at instantiated
      obtain ⟨_,_,rfl⟩ := instantiated
      exact Bool.and_eq_true_iff.mpr ⟨by simp [normal_rebind,normal_instTy],tf⟩
    | refine saved save ⟨.atMotive _ (normal b) a f,.atMotive node sf arg,?_,uf,
        Agrees.application node af (.atMotive arg widthOk instantiated) flags⟩
      simp [specializeMotive,guard,Option.bind_eq_some_iff] at instantiated
      obtain ⟨⟨arity,_⟩,_,rfl⟩ := instantiated
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,tf⟩
      · simp [normal_rebind,normal_instMotive]
      · simpa [arity_normal] using arity
  case pair =>
    obtain ⟨_,left,_,right,⟨src,same⟩,save⟩ := next
    obtain ⟨⟨_,sx,tx,ux,ax⟩,mx⟩ := good.term left
    obtain ⟨⟨_,sy,ty,uy,ay⟩,my⟩ := good.term right
    rw [← same] at uy
    refine saved_as save ⟨_,.pair src sx sy,Bool.and_eq_true_iff.mpr ⟨tx,ty⟩,.alt ux uy,
      Agrees.pair src ax ay flags ?_⟩ ?_
    · intro live
      have size := (frame live).2 rule
      simp [IndexEvents.save,guard,Option.bind_eq_some_iff] at save
      obtain ⟨_,_,_,_,_,rfl⟩ := save
      exact size _ _ rfl
    intro a demand
    cases a <;> try contradiction
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp demand
    simp [normal,mx _ l,my _ r]
  case proj first =>
    obtain ⟨_,hit,out⟩ := next
    obtain ⟨⟨p,read,typed,used,ap⟩,_⟩ := good.term hit
    split at out <;> try contradiction
    rename_i a b eq
    rw [eq] at typed ap
    simp [Option.bind_eq_some_iff] at out
    obtain ⟨src,save⟩ := out
    cases first
    · exact saved save ⟨.snd (normal a) p,.snd src read,typed,used,Agrees.proj src ap flags⟩
    · exact saved save ⟨.fst (normal b) p,.fst src read,typed,used,Agrees.proj src ap flags⟩
  case inj first =>
    obtain ⟨_,hit,_,_,out⟩ := next
    obtain ⟨⟨p,read,typed,used,ap⟩,eqTy⟩ := good.term hit
    split at out <;> try contradiction
    rename_i l u _
    simp [Option.bind_eq_some_iff] at out
    obtain ⟨⟨src,demand⟩,save⟩ := out
    rw [eqTy _ demand] at typed
    cases first
    · exact saved save ⟨_,.inr src read,typed,used,Agrees.inj (a:=l) (b:=u) src (ap.checks demand) flags⟩
    · exact saved save ⟨_,.inl src read,typed,used,Agrees.inj (a:=l) (b:=u) src (ap.checks demand) flags⟩
  case handler =>
    obtain ⟨_,hit,_,_,_,_,⟨same,demand,_⟩,rfl⟩ := next
    obtain ⟨⟨p,read,typed,used,ap⟩,eqTy⟩ := good.term hit
    rw [eqTy _ demand] at typed
    rw [same] at read ap
    exact ⟨p,read,typed,used,ap.checks demand⟩
  case arms =>
    obtain ⟨_,left,out⟩ := next
    split at out <;> try contradiction
    obtain ⟨_,right,more⟩ := Option.bind_eq_some_iff.mp out
    split at more <;> try contradiction
    simp [Option.bind_eq_some_iff] at more
    obtain ⟨_,_,⟨rfl,rfl,same,_⟩,rfl⟩ := more
    exact ⟨good left,same.symm ▸ good right⟩
  case cases =>
    obtain ⟨_,hit,out⟩ := next
    obtain ⟨⟨p,read,typed,used,ap⟩,_⟩ := good.term hit
    split at out <;> try contradiction
    rename_i a b eq
    rw [eq] at typed ap
    obtain ⟨_,arms,more⟩ := Option.bind_eq_some_iff.mp out
    split at more <;> try contradiction
    simp [Option.bind_eq_some_iff] at more
    obtain ⟨_,_,⟨rfl,rfl,src⟩,⟨left,right⟩,_,join,save⟩ := more
    obtain ⟨⟨l,sl,tl,ul,al⟩,⟨u,su,tu,uu,au⟩⟩ := good arms
    rw [left] at al
    rw [right] at au
    rw [left,normal_arrow] at tl
    rw [right,normal_arrow] at tu
    exact saved save ⟨.cases (normal a) (normal b) p l u,.cases src read sl su,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨typed,tl⟩,tu⟩,
      joined used (.alt ul uu) join,Agrees.cases src ap al au flags⟩

private theorem Good.push (good : Good s v db) (ok : Valid s v (db.size+1) e) :
    Good s v (db.push e) := by
  intro addr entry hit
  cases addr with
  | zero => contradiction
  | succ addr =>
    rw [get,Array.getElem?_push] at hit
    split at hit
    · rename_i atEnd
      subst addr
      cases hit
      exact ok
    · exact good (i:=addr+1) hit

private def Framed (s : Statement) (v : Schedule s.graph) (before : Table × List Nat) (rows : List Row) :=
  ∀ {pre r tail db inputs e}, rows = pre ++ r::tail →
    pre.foldlM (advance s) before = some (db,inputs) →
    step s db r = some e → v.framed →
      Ready v.infer (db.size+1) r ∧
        (r.rule = .pair → ∀ cs o, e = .term cs o → Index.inBounds o.ty = true)

private theorem replay {rows : List Row} {before after : Table × List Nat}
    (graph : Public s) (good : Good s v before.1)
    (ok : rows.foldlM (advance s) before = some after)
    (frame : Framed s v before rows) : Good s v after.1 := by
  induction rows generalizing before with
  | nil => cases ok; exact good
  | cons r rs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨state,stepOK,tail⟩ := Option.bind_eq_some_iff.mp ok
    have first := stepOK
    obtain ⟨e,hit,eq⟩ := Option.bind_eq_some_iff.mp stepOK
    cases eq
    apply ih (good.push (step_valid graph good hit (frame (pre:=[]) rfl rfl hit))) tail
    intro pre r' later db inputs e h done
    apply frame (pre:=r::pre) (tail:=later) (by simp [h])
    rw [List.foldlM_cons,first]
    exact done

private theorem decoded {h dag} (stmt : statement h dag = some s) : readGraph h dag = some s.graph := by
  simp [statement,model,Option.bind_eq_some_iff] at stmt
  obtain ⟨_,read,_,_,_,rfl⟩ := stmt
  exact read

private theorem prior_public {h dag} (stmt : statement h dag = some s) : Public s :=
  let read := decoded stmt
  ⟨index_var read,index_lit read,literal_code read,raw_fixed stmt⟩

private theorem checked_prefix {rs inputs}
    (graph : Public s)
    (done : List.foldlM (advance s) (#[],[]) rs = some (db,inputs))
    (ordered : Framed s v (#[],[]) rs) : Good s v db := by
  have start : Good s v #[] := by
    intro i e hit
    cases i <;> simp [get] at hit
  exact fun {_ _} hit => replay graph start done ordered hit

private theorem term_fact {rs inputs}
    (graph : Public s)
    (done : List.foldlM (advance s) (#[],[]) rs = some (db,inputs))
    (hit : termAt db cs i = some o) (ordered : Framed s v (#[],[]) rs) :
    Term s v i cs o.code o.ty o.uses o.accepts ∧ Matches o.ty o.accepts := by
  have good : Good s v db := checked_prefix graph done ordered
  exact good.term hit

-- Erasure leaves the graph, scope and typing obligations intact.
-- The zero footprint belongs to the erased operand as a whole.
theorem erased_typed {h dag rs inputs a}
    (stmt : statement h dag = some s)
    (done : List.foldlM (advance s) (#[],[]) rs = some (db,inputs))
    (hit : erasedAt db cs i = some (k,a)) :
    ∃ e, Reads s.graph (cs.map Binding.role) k e ∧
      check (context s cs) (normal a) e = true ∧ erasedNeutral e = true ∧
      Uses (Quantitative.arg .zero (e.flow (cs.map (fun b => (b.role,b.grade)) ++
        Index.signature s.globals))) Footprint.zero := by
  obtain ⟨d,bounds,small⟩ := graph_depth (decoded stmt)
  let v : Schedule s.graph := ⟨none,d,bounds,small⟩
  have unframed : Framed s v (#[],[]) rs := by
    intro _ _ _ _ _ _ _ _ _ enabled
    contradiction
  have good : Good s v db := checked_prefix (prior_public stmt) done unframed
  obtain ⟨p,source,typed,used,neutral,_⟩ := good.erased hit
  rw [CheckEvents.empty] at used
  exact ⟨p,source,typed,neutral,used⟩

-- The prefix need only replay from the empty table. Its last row need
-- not be the root, and its term can have open linear resources.
theorem term_typed {h dag rs inputs}
    (stmt : statement h dag = some s)
    (done : List.foldlM (advance s) (#[],[]) rs = some (db,inputs))
    (hit : termAt db cs i = some o) :
    ∃ e, Reads s.graph (cs.map Binding.role) o.code e ∧
      check (context s cs) (normal o.ty) e = true ∧
      Uses (e.flow (cs.map (fun b => (b.role,b.grade)) ++ Index.signature s.globals))
        (budget (slots cs) o.uses) ∧
      ∀ a, o.accepts a = true → normal o.ty = normal a := by
  obtain ⟨d,bounds,small⟩ := graph_depth (decoded stmt)
  let v : Schedule s.graph := ⟨none,d,bounds,small⟩
  have unframed : Framed s v (#[],[]) rs := by
    intro _ _ _ _ _ _ _ _ _ enabled
    contradiction
  obtain ⟨⟨p,source,typed,used,_⟩,same⟩ := term_fact (prior_public stmt) done hit unframed
  exact ⟨p,source,typed,used,same⟩

theorem term_usage {h dag rs inputs}
    (stmt : statement h dag = some s)
    (done : List.foldlM (advance s) (#[],[]) rs = some (db,inputs))
    (hit : termAt db cs i = some o) :
    ∃ e, Reads s.graph (cs.map Binding.role) o.code e ∧
      Uses (e.flow (cs.map (fun b => (b.role,b.grade)) ++ Index.signature s.globals))
        (budget (slots cs) o.uses) := by
  obtain ⟨e,source,_,used,_⟩ := term_typed stmt done hit
  exact ⟨e,source,used⟩

-- Inference flags are needed at the function of an application,
-- and at the subjects of projections and cases. Every checked input
-- instead inherits its exact demand. The graph depth gives enough
-- fuel even when a shared node occurs under several different scopes.
theorem canonical_model {h g s rows inputs}
    (view : RankedGraph g) (stmt : model h g = some s) (accepted : witness s rows = some inputs) :
    ∃ p, program s = some p ∧ check s.globals s.goal p.term = true ∧
      Uses (p.term.flow (Index.signature s.globals)) Footprint.zero := by
  have eq : g = s.graph := by
    obtain ⟨⟨_,_⟩,_,same⟩ := Option.bind_eq_some_iff.mp stmt
    cases same
    rfl
  subst g
  have graph : Public s := ⟨view.index_var,view.index_lit,view.literal_code,model_fixed stmt⟩
  simp [witness,consume,guard,Option.bind_eq_some_iff] at accepted
  obtain ⟨rs,framed,db,xs,done,o,hit,⟨root,demand,empty⟩,_⟩ := accepted
  obtain ⟨d,bounds,small⟩ := view.graph_depth
  obtain ⟨infer,flags⟩ := ready framed s
  let v : Schedule s.graph := ⟨some infer,d,bounds,small⟩
  have order : Framed s v (#[],[]) rs := fun h pre out _ => flags h pre out
  obtain ⟨⟨p,_,typed,used,agrees⟩,eqTy⟩ := term_fact graph done hit order
  rw [root] at agrees
  rw [eqTy _ demand] at typed
  rw [empty,CheckEvents.empty] at used
  obtain ⟨t,found,_,eq⟩ := agrees (want:=some s.target) rfl (v.bounds _).2 demand
  obtain ⟨result,built,same⟩ := program_of_model_annotation stmt found
  rw [← eq,← same] at typed used
  exact ⟨result,built,typed,used⟩

theorem canonical_reading {h dag s rows inputs}
    (stmt : statement h dag = some s) (accepted : witness s rows = some inputs) :
    ∃ p, program s = some p ∧ check s.globals s.goal p.term = true ∧
      Uses (p.term.flow (Index.signature s.globals)) Footprint.zero := by
  obtain ⟨g,read,built⟩ := Option.bind_eq_some_iff.mp stmt
  exact canonical_model (read_ranked read) built accepted

#print axioms canonical_model

theorem witness_agrees {h dag s rows inputs}
    (stmt : statement h dag = some s) (accepted : witness s rows = some inputs) :
    ∃ e, Reads s.graph [] s.graph.root e ∧ check s.globals s.goal e = true ∧
      Uses (e.flow (Index.signature s.globals)) Footprint.zero ∧
      ∀ p, program s = some p → p.term = e := by
  obtain ⟨p,built,typed,used⟩ := canonical_reading stmt accepted
  refine ⟨p.term,p.source,typed,used,?_⟩
  intro result annotated
  rw [Option.some.inj (annotated.symm.trans built)]

theorem witness_typed {h dag s rows inputs}
    (stmt : statement h dag = some s) (accepted : witness s rows = some inputs) :
    ∃ e, Reads s.graph [] s.graph.root e ∧ check s.globals s.goal e = true ∧
      Uses (e.flow (Index.signature s.globals)) Footprint.zero ∧
      Usage.run (e.flow (Index.signature s.globals)) [] = some [] := by
  obtain ⟨p,source,typed,used,_⟩ := witness_agrees stmt accepted
  exact ⟨p,source,typed,used,congrFun (used.run_eq .skip) []⟩

theorem replay_verified {h dag s rows inputs p}
    (stmt : statement h dag = some s) (accepted : witness s rows = some inputs)
    (built : program s = some p) : verify s.globals s.goal p.term = true := by
  obtain ⟨_,_,typed,used,eq⟩ := witness_agrees stmt accepted
  rw [← eq p built] at typed used
  have run : Usage.run p.flow [] = some [] := congrFun (used.run_eq .skip) []
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨p.fits,typed⟩,decide_eq_true run⟩

theorem witness_usage {h dag s rows inputs}
    (stmt : statement h dag = some s) (accepted : witness s rows = some inputs) :
    ∃ e, Reads s.graph [] s.graph.root e ∧
      Uses (e.flow (Index.signature s.globals)) Footprint.zero ∧
      Usage.run (e.flow (Index.signature s.globals)) [] = some [] := by
  obtain ⟨e,source,_,used,run⟩ := witness_typed stmt accepted
  exact ⟨e,source,used,run⟩

theorem witness_holds {h dag s rows inputs}
    (stmt : statement h dag = some s) (accepted : witness s rows = some inputs)
    (v R ρ δ μ) (env : Index.Valid v R ρ s.globals δ μ) : holds v R ρ s.goal δ μ := by
  obtain ⟨_,_,typed,_⟩ := witness_typed stmt accepted
  exact soundIn typed v R ρ δ μ env

theorem sound {rows dag source} (ok : validate rows dag source = true) :
    ∃ h s p, header source = some h ∧ statement h dag = some s ∧
      program s = some p ∧ (witness s rows).isSome ∧
      Reads s.graph [] s.graph.root p.term ∧ verify s.globals s.goal p.term = true := by
  rw [validate_witness] at ok
  obtain ⟨inputs,ok⟩ := Option.isSome_iff_exists.mp ok
  simp [Option.bind_eq_some_iff] at ok
  obtain ⟨h,src,s,stmt,record⟩ := ok
  obtain ⟨p,built,_⟩ := canonical_reading stmt record
  exact ⟨h,s,p,src,stmt,built,by simp [record],p.source,replay_verified stmt record built⟩

-- Keeping the independent verification pass would give the same answer
-- on every input, including graphs or traces that fail to decode.
theorem validate_eq (rows dag source : String) :
    validate rows dag source =
      ((do
        let s ← statement (← header source) dag
        let p ← program s
        let _ ← witness s rows
        pure (verify s.globals s.goal p.term)) == some true) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro ok
    obtain ⟨h,s,p,src,stmt,built,w,_,valid⟩ := sound ok
    obtain ⟨_,record⟩ := Option.isSome_iff_exists.mp w
    simp [src,stmt,built,record,valid]
  · intro ok
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨h,src,s,stmt,p,built,⟨_,record⟩,_⟩ := ok
    simp [validate_witness,src,stmt,record]

#print axioms sound
#print axioms validate_eq
#print axioms canonical_reading
#print axioms witness_agrees
#print axioms replay_verified
#print axioms erased_typed
#print axioms term_typed
#print axioms term_usage
#print axioms witness_typed
#print axioms witness_usage
#print axioms witness_holds
end No.IndexEvents

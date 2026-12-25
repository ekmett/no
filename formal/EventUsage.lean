import IndexEvents

/- Replay supplies a graph reading with exactly the declared linear
   footprint at each term. The argument uses the actual transitions,
   independently of graph annotation and typing. -/
namespace No.IndexEvents
open Index EventText Footprint
open Kernel (Grade)
open CheckEvents (Row UsesList budget)

private def roles (cs : Scope) := cs.map Binding.role
private def grades (s : Statement) (cs : Scope) :=
  cs.map (fun b => (b.role,b.grade)) ++ Index.signature s.globals

private structure Public (g : Graph) : Prop where
  var : ∀ {k i}, g.code k = some (.var i) → g.index k = some (.var i)
  lit : ∀ {k n}, g.index k = some (.lit n) → n < 2^256

-- Row addresses increase monotonically. Every binder extends a scope
-- whose live slots name earlier binders.
private def Fresh (cs : Scope) (n : Nat) :=
  (slots cs).Nodup ∧ ∀ k ∈ slots cs, k ≤ n

private def Recorded (s : Statement) (cs : Scope) (k : Nat) (xs : UsesList) :=
  ∃ e, Reads s.graph (roles cs) k e ∧ Uses (e.flow (grades s cs)) (budget (slots cs) xs)

private def Valid (s : Statement) (n : Nat) : Entry → Prop
  | .bind cs => Fresh cs n
  | .term cs o | .handler cs o => Recorded s cs o.code o.uses
  | .arms cs _ l r => Recorded s cs l.code l.uses ∧ Recorded s cs r.code l.uses
  | .arg cs k q x xs => argument s.graph (roles cs) k = some x ∧
      Uses (Quantitative.arg q (x.flow (grades s cs))) (budget (slots cs) xs)
  | _ => True

private def Good (s : Statement) (db : Table) :=
  ∀ {i e}, get db i = some e → Valid s i e

variable {s : Statement} {cs : Scope} {db : Table} {i j k n : Nat} {o : Result}
  {e : Entry} {r : Row} {b : Binding} {xs ys zs : UsesList} {q : Grade}

private theorem Good.term (good : Good s db) (read : termAt db cs i = some o) :
    Recorded s cs o.code o.uses := by
  simp [termAt,guard,Option.bind_eq_some_iff] at read
  obtain ⟨d,hit,h⟩ := read
  cases d <;> try contradiction
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨rfl,rfl⟩ := h
  exact good hit

private theorem Good.env (good : Good s db) (read : envAt db i = some cs) :
    Fresh cs db.size := by
  cases i with
  | zero => simp [envAt] at read; subst cs; simp [Fresh,slots]
  | succ i =>
    simp [envAt,Option.bind_eq_some_iff] at read
    obtain ⟨d,hit,h⟩ := read
    cases d <;> try contradiction
    cases h
    obtain ⟨nd,bound⟩ := good hit
    have lt := (Array.getElem?_eq_some_iff.mp hit).choose
    exact ⟨nd,fun k m => Nat.le_trans (bound k m) lt⟩

@[simp] private theorem slots_cons (b : Binding) (cs : Scope) :
    slots (b::cs) = if b.grade = .one then b.id :: slots cs else slots cs := by
  by_cases h : b.grade = .one <;> simp [slots,h]

@[simp] private theorem slots_extend (i q u t cs) :
    slots (extend i q u t cs) = if q = .one then i :: slots cs else slots cs := by
  cases u <;> by_cases h : q = .one <;> simp [extend,slots,h,List.filter_map,Function.comp_def]

@[simp] private theorem grades_extend (s i q u t cs) :
    grades s (extend i q u t cs) = (u,q) :: grades s cs := by
  cases u <;> simp [grades,extend,Function.comp_def]

@[simp] private theorem roles_extend (i q u t cs) :
    roles (extend i q u t cs) = u :: roles cs := by
  cases u <;> simp [roles,extend,Function.comp_def]

private theorem Fresh.extend (fresh : Fresh cs n) (q u t) :
    Fresh (extend (n+1) q u t cs) (n+1) := by
  obtain ⟨nd,bd⟩ := fresh
  simp [Fresh]
  split <;> simp [nd] <;> grind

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

private theorem scoped_use {f : Usage.Flow} {u t}
    (fresh : Fresh (extend i q u t cs) n)
    (child : Uses f (budget (slots (extend i q u t cs)) ys))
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

private theorem saved {a demand} (ok : save db r cs a xs demand = some e)
    (fact : Recorded s cs r.code xs) : Valid s (db.size+1) e := by
  simp [save,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,rfl⟩ := ok
  exact fact

private theorem abstract_valid (good : Good s db) (ok : abstractRow s db r cs = some e) :
    Valid s (db.size+1) e := by
  simp [abstractRow,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨a,_,out⟩ := ok
  split at out <;> simp [Option.bind_eq_some_iff] at out
  all_goals
    obtain ⟨_,env,rfl,body,hit,⟨src,_⟩,xs,drop,emit⟩ := out
    obtain ⟨p,read,used⟩ := good.term hit
    have done := scoped_use (good.env env) used drop
    simp only [roles_extend,grades_extend] at read done
    apply saved emit
  · exact ⟨_,.lam src read,done⟩
  · exact ⟨_,.intro src read,done⟩
  · exact ⟨_,.introTy src read,done⟩
  · exact ⟨_,.introMotive src read,done⟩

private theorem arg_valid (fresh : Fresh cs db.size)
    (ok : argRow s.graph db r cs = some e) : Valid s (db.size+1) e := by
  simp [argRow,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨q,_,x,_,arg,ys,_,raw,node,out⟩ := ok
  cases raw with
  | lit v =>
    simp [Option.bind_eq_some_iff] at out
    obtain ⟨⟨_,rfl⟩,rfl⟩ := out
    refine ⟨arg,?_⟩
    simp [argument,node,readIx,guard,Option.bind_eq_some_iff] at arg
    obtain ⟨_,rfl⟩ := arg
    exact argument_use (by rw [CheckEvents.empty]; exact .skip) (fun _ => rfl)
  | add _ _ | mul _ _ =>
    simp [Option.bind_eq_some_iff] at out
    obtain ⟨⟨rfl,_,rfl⟩,rfl⟩ := out
    refine ⟨arg,?_⟩
    rw [CheckEvents.empty]
    exact .erased
  | var i =>
    simp [Option.bind_eq_some_iff] at out
    obtain ⟨b,hit,⟨role,_⟩,more⟩ := out
    have eq := arg
    simp [argument,node,readIx,guard,hit,role,arithmetic] at eq
    subst x
    split at more <;> simp [Option.bind_eq_some_iff] at more
    all_goals
      obtain ⟨rfl,rfl⟩ := more
      refine ⟨arg,?_⟩
    · rw [CheckEvents.empty]; exact .erased
    · have many : b.grade = .many := by assumption
      have used := local_use s fresh hit (by simp [many])
      rw [role,if_neg (show b.grade ≠ .one by simp [many])] at used
      exact argument_use used (fun _ => rfl)
    · have lin : b.grade = .one := by assumption
      have used := local_use s fresh hit (by simp [lin])
      rw [role,if_pos lin] at used
      exact used

private theorem family_valid (ok : familyRow s.graph db r = some e) :
    Valid s (db.size+1) e := by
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

private theorem step_valid (graph : Public s.graph) (good : Good s db)
    (ok : step s db r = some e) : Valid s (db.size+1) e := by
  unfold step at ok
  obtain ⟨cs,env,next⟩ := Option.bind_eq_some_iff.mp ok
  clear ok
  have fresh := good.env env
  cases rule : r.rule <;> simp [rule,guard,Option.bind_eq_some_iff] at next
  case narg => exact arg_valid fresh next
  case fiber => exact family_valid next
  case intro | mintro | nintro | lam => exact abstract_valid good next
  case tvar | nvar => subst e; trivial
  case goal | all | mref | mall | arrow | sum | both | npi | nadd | nmul | merge =>
    repeat' obtain ⟨_,next⟩ := next
    trivial
  case atom | nlit | use | bind | nbind | tbind | mbind =>
    obtain ⟨_,_,out⟩ := next
    split at out <;> try contradiction
    simp [Option.bind_eq_some_iff] at out
    repeat' obtain ⟨_,out⟩ := out
    first | exact fresh.extend _ _ _ | trivial
  case var =>
    obtain ⟨_,node,out⟩ := next
    split at out <;> try contradiction
    rename_i i
    simp [Option.bind_eq_some_iff] at out
    obtain ⟨b,hit,⟨_,live⟩,save⟩ := out
    have used := local_use s fresh hit live
    cases role : b.role <;> simp [role,Option.bind_eq_some_iff] at save used
    · refine saved save ⟨.natural (.var (((roles cs).take i).count Kind.index)),.natural ?_,used⟩
      simp [argument,graph.var node,readIx,roles,hit,role,guard,arithmetic]
    · obtain ⟨_,_,ok⟩ := save
      exact saved ok ⟨_,.var node (by simp [roles,hit,role]),used⟩
  case global =>
    obtain ⟨_,node,out⟩ := next
    split at out <;> try contradiction
    obtain ⟨_,hit,save⟩ := Option.bind_eq_some_iff.mp out
    refine saved save ⟨_,.global node,?_⟩
    rw [Proof.flow,global_use s cs (by simpa [Statement.globals] using
      (List.getElem?_eq_some_iff.mp hit).choose),CheckEvents.empty]
    exact .skip
  case num =>
    obtain ⟨_,node,out⟩ := next
    split at out <;> try contradiction
    rename_i n
    refine saved out ⟨.natural (.lit n),.natural ?_,?_⟩
    · simp [argument,node,readIx,arithmetic,guard,graph.lit node]
    · rw [CheckEvents.empty]; exact .skip
  case app =>
    obtain ⟨_,fn,_,arg,src,out⟩ := next
    obtain ⟨f,sf,uf⟩ := good.term fn
    obtain ⟨x,sx,ux⟩ := good.term arg
    split at out <;> simp [Option.bind_eq_some_iff] at out
    · rename_i q a b _
      obtain ⟨⟨_,allowed⟩,_,join,save⟩ := out
      exact saved save ⟨.app q (normal a) f x,.app src sf sx,joined uf (argument_use ux allowed) join⟩
    · rename_i q b _
      obtain ⟨_,_,_,⟨_,allowed⟩,_,join,save⟩ := out
      exact saved save ⟨.app q (.base .nat) f x,.app src sf sx,joined uf (argument_use ux allowed) join⟩
  case napp =>
    obtain ⟨_,fn,out⟩ := next
    obtain ⟨f,sf,uf⟩ := good.term fn
    split at out <;> try contradiction
    rename_i q b _
    obtain ⟨_,hit,more⟩ := Option.bind_eq_some_iff.mp out
    split at more <;> try contradiction
    simp [Option.bind_eq_some_iff] at more
    obtain ⟨⟨rfl,rfl,src⟩,_,_,_,join,save⟩ := more
    obtain ⟨arg,used⟩ := good hit
    exact saved save ⟨.atNat q (normal b) f _,.atNat src sf arg,joined uf used join⟩
  case inst | minst =>
    obtain ⟨_,fn,out⟩ := next
    obtain ⟨f,sf,uf⟩ := good.term fn
    split at out <;> try contradiction
    rename_i b _
    obtain ⟨_,node,more⟩ := Option.bind_eq_some_iff.mp out
    split at more <;> try contradiction
    simp [Option.bind_eq_some_iff] at more
    obtain ⟨a,_,⟨rfl,arg⟩,_,_,save⟩ := more
    first
    | exact saved save ⟨.atTy (normal b) a f,.atTy node sf arg,uf⟩
    | exact saved save ⟨.atMotive (normal b) a f,.atMotive node sf arg,uf⟩
  case pair =>
    obtain ⟨_,left,_,right,⟨src,same⟩,save⟩ := next
    obtain ⟨_,sx,ux⟩ := good.term left
    obtain ⟨_,sy,uy⟩ := good.term right
    rw [← same] at uy
    exact saved save ⟨_,.pair src sx sy,.alt ux uy⟩
  case proj first =>
    obtain ⟨_,hit,out⟩ := next
    obtain ⟨p,read,used⟩ := good.term hit
    split at out <;> try contradiction
    rename_i a b _
    simp [Option.bind_eq_some_iff] at out
    obtain ⟨src,save⟩ := out
    cases first
    · exact saved save ⟨.snd (normal a) p,.snd src read,used⟩
    · exact saved save ⟨.fst (normal b) p,.fst src read,used⟩
  case inj first =>
    obtain ⟨_,hit,_,_,out⟩ := next
    obtain ⟨p,read,used⟩ := good.term hit
    split at out <;> try contradiction
    simp [Option.bind_eq_some_iff] at out
    obtain ⟨⟨src,_⟩,save⟩ := out
    cases first
    · exact saved save ⟨_,.inr src read,used⟩
    · exact saved save ⟨_,.inl src read,used⟩
  case handler =>
    obtain ⟨_,hit,_,_,_,_,⟨same,_⟩,rfl⟩ := next
    simp only [Valid]
    rw [← same]
    exact good.term hit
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
    obtain ⟨p,read,used⟩ := good.term hit
    split at out <;> try contradiction
    rename_i a b _
    obtain ⟨_,arms,more⟩ := Option.bind_eq_some_iff.mp out
    split at more <;> try contradiction
    simp [Option.bind_eq_some_iff] at more
    obtain ⟨_,_,⟨rfl,rfl,src⟩,_,_,join,save⟩ := more
    obtain ⟨⟨l,sl,ul⟩,⟨u,su,uu⟩⟩ := good arms
    exact saved save ⟨.cases (normal a) (normal b) p l u,.cases src read sl su,
      joined used (.alt ul uu) join⟩

private theorem Good.push (good : Good s db) (ok : Valid s (db.size+1) e) :
    Good s (db.push e) := by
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

private theorem replay {rows : List Row} {before after : Table × List Nat}
    (graph : Public s.graph) (good : Good s before.1)
    (ok : rows.foldlM (advance s) before = some after) : Good s after.1 := by
  induction rows generalizing before with
  | nil => cases ok; exact good
  | cons r rs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨state,stepOK,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨e,hit,eq⟩ := Option.bind_eq_some_iff.mp stepOK
    cases eq
    exact ih (good.push (step_valid graph good hit)) tail

-- Every completed term in a successfully replayed prefix has its own
-- graph reading and uses exactly the slots selected by its footprint.
-- Even the empty prefix starts with no premises about the table.
theorem term_usage {h dag rs inputs}
    (stmt : statement h dag = some s)
    (done : List.foldlM (advance s) (#[],[]) rs = some (db,inputs))
    (hit : termAt db cs i = some o) :
    ∃ e, Reads s.graph (cs.map Binding.role) o.code e ∧
      Uses (e.flow (cs.map (fun b => (b.role,b.grade)) ++ Index.signature s.globals))
        (budget (slots cs) o.uses) := by
  have decoded : readGraph h dag = some s.graph := by
    simp [statement,model,Option.bind_eq_some_iff] at stmt
    obtain ⟨_,read,_,_,_,rfl⟩ := stmt
    exact read
  have graph : Public s.graph := ⟨index_var decoded,index_lit decoded⟩
  have start : Good s #[] := by
    intro i e hit
    cases i <;> simp [get] at hit
  have good : Good s db := replay graph start done
  exact good.term hit

-- This reading comes from the rows. Equality with the independently
-- annotated program and the separate typing judgment are not assumed.
theorem witness_usage {h dag s rows inputs}
    (stmt : statement h dag = some s) (accepted : witness s rows = some inputs) :
    ∃ e, Reads s.graph [] s.graph.root e ∧
      Uses (e.flow (Index.signature s.globals)) Footprint.zero ∧
      Usage.run (e.flow (Index.signature s.globals)) [] = some [] := by
  simp [witness,guard,Option.bind_eq_some_iff] at accepted
  obtain ⟨rs,_,db,xs,done,o,hit,⟨root,_,empty⟩,_⟩ := accepted
  obtain ⟨p,source,used⟩ := term_usage stmt done hit
  rw [root] at source
  rw [empty,CheckEvents.empty] at used
  exact ⟨p,source,used,congrFun (used.run_eq .skip) []⟩

#print axioms term_usage
#print axioms witness_usage
end No.IndexEvents

import IndexEvents

/- Framing and replay traverse the same rows. The framing pass records
   shape summaries for types and indices, and a synthesis flag for terms.
   At each address reconstructed by replay the flag licenses inference
   without an expected type, and the shape bounds the actual raw type. -/
namespace No.IndexEvents
open Index EventText
open CheckEvents (Row Rule)

def Ready (can : Nat → Bool) (i : Nat) (r : Row) :=
  match r.rule with
  | .lam | .nintro | .intro | .mintro | .inj _ => can i = false
  | .pair => can i = (can r.left && can r.right)
  | .cases => can r.left = true ∧ can i = false
  | .app | .erasedApp | .zeroApp | .napp | .inst | .minst | .proj _ | .erasedProj _ => can r.left = true
  | _ => True

-- Partial families carry arguments in reverse order. Keep the dimensions
-- of the consumed prefix until the family row emits a complete type.
private def Measures (d : Nat × Nat) : Entry → Prop
  | .ty a => dimensions a = d
  | .ix x => x.dimensions = d
  | .partialTy _ _ rev => Dimensions.revArgs rev = d
  | _ => True

private structure Aligned (xs : Array RowInfo) (db : Table) : Prop where
  size : xs.size = db.size+1
  base : ∀ {m}, xs[0]? = some m → (m.size,m.height) = (0,0)
  entries : ∀ {i e}, get db i = some e → ∃ m, xs[i]? = some m ∧
    (m.size ≤ 32768 ∧ m.height ≤ 256) ∧
    Measures (m.size,m.height) e

variable {s : Statement} {db : Table} {xs : Array RowInfo} {i : Nat}
  {a : Ty} {x : Ix} {e : Entry} {r : Row} {m : RowInfo}

private theorem Aligned.ty (ok : Aligned xs db)
    (ref : typeAt db i = some a) (hit : xs[i]? = some m) :
    dimensions a = (m.size,m.height) := by
  simp [typeAt,Option.bind_eq_some_iff] at ref
  obtain ⟨entry,p,eq⟩ := ref
  cases entry <;> try contradiction
  cases eq
  obtain ⟨info,read,_,typed⟩ := ok.entries p
  rw [hit] at read
  cases read
  exact typed

private theorem Aligned.index (ok : Aligned xs db)
    (ref : ixAt db i = some x) (hit : xs[i]? = some m) :
    x.dimensions = (m.size,m.height) := by
  simp [ixAt,Option.bind_eq_some_iff] at ref
  obtain ⟨entry,p,eq⟩ := ref
  cases entry <;> try contradiction
  cases eq
  obtain ⟨info,read,_,typed⟩ := ok.entries p
  rw [hit] at read
  cases read
  exact typed

-- Address zero has no prefix or index. The nullary call has one
-- node, while each nonempty step appends a natural to a prior spine.
private theorem Aligned.mref (ok : Aligned xs db) {l u args}
    (prior : xs[r.ty]? = some l) (arg : xs[r.right]? = some u)
    (accepted : mrefArgs db r = some args) :
    Dimensions.mref args = Dimensions.join (l.size,l.height) (u.size,u.height) := by
  by_cases first : r.ty = 0
  · rw [ok.base (first ▸ prior)]
    by_cases empty : r.right = 0
    · have nil : args = [] := by simpa [mrefArgs,first,empty] using accepted.symm
      rw [nil,ok.base (empty ▸ arg)]
      rfl
    · simp [mrefArgs,first,empty,Option.bind_eq_some_iff] at accepted
      obtain ⟨x,read,rfl⟩ := accepted
      rw [← List.nil_append [x],Dimensions.mref_snoc,ok.index read arg]
      rfl
  simp [mrefArgs,first] at accepted
  obtain ⟨a,ref,rest⟩ := Option.bind_eq_some_iff.mp accepted
  cases a with
  | motive i ys =>
    have head := ok.ty ref prior
    rw [Dimensions.motive] at head
    simp [guard,Option.bind_eq_some_iff] at rest
    obtain ⟨⟨_,nonempty⟩,x,read,rfl⟩ := rest
    rw [Dimensions.mref_snoc,if_neg (by simpa using nonempty),head,ok.index read arg]
  | _ => contradiction

private theorem Aligned.family (ok : Aligned xs db) {g l u}
    (left : xs[r.left]? = some l) (right : xs[r.right]? = some u)
    (h : familyRow g db r = some e) :
    Measures (l.size+u.size+1,max l.height u.height+1) e := by
  unfold familyRow at h
  obtain ⟨⟨p,ps⟩,gp,h⟩ := Option.bind_eq_some_iff.mp h
  have finish (rev : List (Ix ⊕ Ty)) (arg : Ix ⊕ Ty) (rest : List Parameter)
      (measured : Dimensions.revArgs rev = (l.size,l.height))
      (dim : Sum.elim Ix.dimensions dimensions arg = (u.size,u.height))
      (row : (if !rest.isEmpty then some (Entry.partialTy r.code rest (arg::rev)) else
        some (Entry.ty (.family p ((arg::rev).foldl (fun t x => match x with
          | .inl i => Args.nat i t
          | .inr a => Args.ty a t) .nil)))) = some e) :
      Measures (l.size+u.size+1,max l.height u.height+1) e := by
    have eq : Dimensions.revArgs (arg::rev) = (l.size+u.size+1,max l.height u.height+1) := by
      cases arg with
      | inl i =>
        change Ix.dimensions i = _ at dim
        rw [Dimensions.revArgs,measured,dim]; rfl
      | inr a =>
        change dimensions a = _ at dim
        rw [Dimensions.revArgs,measured,dim]; rfl
    split at row <;> cases row
    · exact eq
    · exact (Dimensions.family ..).trans eq
  simp only [bind, Option.bind_some,pure] at h
  split at h
  · rename_i zero
    have measured : Dimensions.revArgs [] = (l.size,l.height) := by
      rw [ok.base (zero ▸ left)]; rfl
    cases ps with
    | nil => contradiction
    | cons q rest =>
      cases q <;> simp only [Functor.map,Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      · obtain ⟨_,⟨i,read,rfl⟩,row⟩ := h
        exact finish [] (.inl i) rest measured (ok.index read right) row
      · obtain ⟨_,⟨a,read,rfl⟩,row⟩ := h
        exact finish [] (.inr a) rest measured (ok.ty read right) row
  · obtain ⟨entry,hit,h⟩ := Option.bind_eq_some_iff.mp h
    cases entry <;> try contradiction
    case partialTy code rest rev =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨m,read,_,measured⟩ := ok.entries hit
      rw [left] at read
      cases read
      cases rest with
      | nil => contradiction
      | cons q rest =>
        cases q <;> simp only [Functor.map,Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        · obtain ⟨_,⟨i,ref,rfl⟩,row⟩ := h
          exact finish rev (.inl i) rest measured (ok.index ref right) row
        · obtain ⟨_,⟨a,ref,rfl⟩,row⟩ := h
          exact finish rev (.inr a) rest measured (ok.ty ref right) row


private theorem measured_save {cs ys p dim} (ok : save db r cs a ys p = some e) :
    Measures dim e := by
  simp [save,guard, Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,rfl⟩ := ok
  trivial

private theorem measured_erased {cs dim} (ok : saveErased db r cs a = some e) :
    Measures dim e := by
  simp [saveErased,guard, Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  trivial

private theorem measured_arg {g cs dim} (ok : argRow g db r cs = some e) :
    Measures dim e := by
  simp [argRow,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  trivial

private theorem measured_abstract {cs dim} (ok : abstractRow s db r cs = some e) :
    Measures dim e := by
  simp [abstractRow,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok <;> try contradiction
  all_goals
    simp only [Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := ok
    exact measured_save h

private theorem Aligned.measured (ok : Aligned xs db)
    (info : inspect xs r = some m) (accept : step s db r = some e) :
    Measures (m.size,m.height) e := by
  unfold step at accept
  obtain ⟨cs,env,okStep⟩ := Option.bind_eq_some_iff.mp accept
  clear accept
  cases tag : r.rule <;> rw [tag] at okStep
  all_goals simp only [bind, pure, Option.bind_some, Option.bind_eq_some_iff,Option.some.injEq] at okStep
  case atom =>
    obtain ⟨v,_,h⟩ := okStep
    cases v <;> try contradiction
    cases h
    simp [inspect,tag] at info
    cases info
    cases ‹Nat› <;> rfl
  case tvar | nvar =>
    simp [inspect,tag] at info; cases info; cases okStep; rfl
  case nlit =>
    obtain ⟨v,_,h⟩ := okStep
    cases v <;> try contradiction
    cases h
    simp [inspect,tag] at info
    cases info
    rfl
  case nadd =>
    simp [inspect,tag,Option.bind_eq_some_iff] at info
    obtain ⟨l,left,u,right,rfl⟩ := info
    obtain ⟨a,h,b,k,_,_,rfl⟩ := okStep
    change (Ix.add a b).dimensions = (l.size+u.size+1,max l.height u.height+1)
    rw [Dimensions.add,ok.index h left,ok.index k right]; rfl
  case nmul =>
    simp [inspect,tag,Option.bind_eq_some_iff] at info
    obtain ⟨l,left,u,right,rfl⟩ := info
    obtain ⟨a,h,b,k,_,_,rfl⟩ := okStep
    change (Ix.mul a b).dimensions = (l.size+u.size+1,max l.height u.height+1)
    rw [Dimensions.mul,ok.index h left,ok.index k right]; rfl
  case mref =>
    simp [inspect,tag,Option.bind_eq_some_iff] at info
    obtain ⟨l,prior,u,arg,rfl⟩ := info
    obtain ⟨_,h,rfl⟩ := okStep
    exact ok.mref prior arg h
  case npi =>
    simp [inspect,tag,guard,Option.bind_eq_some_iff] at info
    obtain ⟨l,left,_,rfl⟩ := info
    obtain ⟨_,_,_,h,rfl⟩ := okStep
    simp [Measures,Dimensions.pi,ok.ty h left,Dimensions.next]
  case all | mall =>
    simp [inspect,tag,guard,Option.bind_eq_some_iff] at info
    obtain ⟨l,left,_,rfl⟩ := info
    obtain ⟨_,h,rfl⟩ := okStep
    simp [Measures,Dimensions.allTy,Dimensions.allMotive,ok.ty h left,Dimensions.next]
  case arrow =>
    simp [inspect,tag,Option.bind_eq_some_iff] at info
    obtain ⟨l,left,u,right,rfl⟩ := info
    obtain ⟨q,_,a,h,_,_,b,k,rfl⟩ := okStep
    change dimensions (.arr q a b) = (l.size+u.size+1,max l.height u.height+1)
    rw [Dimensions.arrow,ok.ty h left,ok.ty k right]; rfl
  case both =>
    simp [inspect,tag,Option.bind_eq_some_iff] at info
    obtain ⟨l,left,u,right,rfl⟩ := info
    obtain ⟨a,h,b,k,rfl⟩ := okStep
    change dimensions (.both a b) = (l.size+u.size+1,max l.height u.height+1)
    rw [Dimensions.both,ok.ty h left,ok.ty k right]; rfl
  case sum =>
    simp [inspect,tag,Option.bind_eq_some_iff] at info
    obtain ⟨l,left,u,right,rfl⟩ := info
    obtain ⟨a,h,b,k,rfl⟩ := okStep
    change dimensions (either a b) = (l.size+u.size+4,max l.height u.height+3)
    rw [Dimensions.sum,ok.ty h left,ok.ty k right]
    simp [Dimensions.next,Dimensions.join]; omega
  case fiber =>
    simp [inspect,tag,Option.bind_eq_some_iff] at info
    obtain ⟨l,left,u,right,rfl⟩ := info
    exact ok.family left right okStep
  all_goals try exact measured_abstract okStep
  all_goals try exact measured_arg okStep
  all_goals
    repeat' first
      | exact measured_save okStep
      | exact measured_erased okStep
      | (obtain ⟨_,_,okStep⟩ := okStep)
      | (split at okStep)
      | (simp only [Option.bind_eq_some_iff,Option.some.injEq] at okStep)
      | contradiction
      | (cases okStep; trivial)
  all_goals trivial
-- The shape table has an extra entry at address zero. A new address
-- changes neither prior measurements nor the synthesis flags.
private theorem persists {α} {arr : Array α} {x : α} (v : α)
    (hit : arr[i]? = some x) : (arr.push v)[i]? = some x := by
  have lt := (Array.getElem?_eq_some_iff.mp hit).choose
  rwa [Array.getElem?_push, if_neg (Nat.ne_of_lt lt)]

private theorem Aligned.push (ok : Aligned xs db)
    (info : inspect xs r = some m) (limit : m.size ≤ 32768 ∧ m.height ≤ 256)
    (accept : step s db r = some e) :
    Aligned (xs.push m) (db.push e) := by
  refine ⟨by simp [ok.size],?_,?_⟩
  · intro t hit
    have nz : 0 ≠ xs.size := by simp [ok.size]
    rw [Array.getElem?_push,if_neg nz] at hit
    exact ok.base hit
  intro i d hit
  cases i with
  | zero => contradiction
  | succ j =>
    rw [get,Array.getElem?_push] at hit
    split at hit
    · rename_i eq
      cases hit
      rw [eq,← ok.size]
      exact ⟨m,Array.getElem?_push_size,limit,ok.measured info accept⟩
    · obtain ⟨n,read,valid⟩ := ok.entries (i:=j+1) hit
      exact ⟨n,persists _ read,valid⟩

private theorem aligned {rs : List Row} {start finish : Table × List Nat} {ys}
    (ok : Aligned xs start.1)
    (metaDone : rs.foldlM recordStep xs = some ys)
    (trace : rs.foldlM (advance s) start = some finish) :
    Aligned ys finish.1 := by
  induction rs generalizing xs start with
  | nil => cases trace; cases metaDone; exact ok
  | cons r rs ih =>
    rw [List.foldlM_cons] at trace metaDone
    obtain ⟨_,checked,tail⟩ := Option.bind_eq_some_iff.mp metaDone
    simp [recordStep,checkedInfo,Option.bind_eq_some_iff,guard] at checked
    obtain ⟨_,⟨info,limit⟩,rfl⟩ := checked
    obtain ⟨_,seen,done⟩ := Option.bind_eq_some_iff.mp trace
    obtain ⟨_,accepted,eq⟩ := Option.bind_eq_some_iff.mp seen
    cases eq
    exact ih (ok.push info limit accepted) tail done

private theorem extendsInfo {rs : List Row} {ys}
    (done : rs.foldlM recordStep xs = some ys) (hit : xs[i]? = some m) :
    ys[i]? = some m := by
  induction rs generalizing xs with
  | nil => cases done; exact hit
  | cons r rs ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨_,checked,tail⟩ := Option.bind_eq_some_iff.mp done
    simp [recordStep,Option.bind_eq_some_iff] at checked
    obtain ⟨_,_,rfl⟩ := checked
    exact ih tail (persists _ hit)

private def can (xs : Array RowInfo) (i : Nat) : Bool :=
  (xs[i]?.map RowInfo.infer).getD false

private theorem flags {ys tail} (info : inspect xs r = some m)
    (done : List.foldlM recordStep (xs.push m) tail = some ys) :
    Ready (can ys) xs.size r := by
  have here : can ys xs.size = m.infer := by
    simp [can,extendsInfo done Array.getElem?_push_size]
  have before {j} {t : RowInfo} (hit : xs[j]? = some t) : can ys j = t.infer := by
    simp [can,extendsInfo done (persists _ hit)]
  unfold Ready
  cases h : r.rule <;> try trivial
  all_goals simp [inspect,h,guard,Option.bind_eq_some_iff] at info
  case pair =>
    obtain ⟨_,left,_,right,rfl⟩ := info
    rw [here,before left,before right]
  all_goals first
    | cases info; exact here
    | obtain ⟨_,hit,yes,rfl⟩ := info
      rw [before hit]
      first | exact yes | exact ⟨yes,here⟩

private theorem Aligned.pair (ok : Aligned xs db) {cs o}
    (tag : r.rule = .pair) (pass : step s db r = some (.term cs o)) :
    inBounds o.ty = true := by
  simp [step,tag,save,guard,Option.bind_eq_some_iff] at pass
  obtain ⟨_,_,_,_,_,_,_,a,ty,_,_,⟨rfl,_⟩,_,rfl⟩ := pass
  simp [typeAt, Option.bind_eq_some_iff] at ty
  obtain ⟨entry,hit,eq⟩ := ty
  cases entry <;> try contradiction
  cases eq
  obtain ⟨m,_,bound,shape⟩ := ok.entries hit
  rw [inBounds_iff]
  simp only [Measures] at shape
  rw [shape]
  exact bound

-- The final flag array works for every successfully replayed prefix.
-- Even if a later row fails, a completed pair has a bounded annotation.
theorem ready {text rows} (read : EventText.events text = some rows) (s : Statement) :
    ∃ can : Nat → Bool, ∀ {rs r tail db inputs e}, rows = rs ++ r::tail →
      rs.foldlM (advance s) (#[],[]) = some (db,inputs) →
      step s db r = some e →
      Ready can (db.size+1) r ∧ (r.rule = .pair → ∀ cs o, e = .term cs o → Index.inBounds o.ty = true) := by
  obtain ⟨ys,all⟩ := events_recorded read
  refine ⟨can ys,?_⟩
  intro rs r tail db inputs e splitRows replay hit
  rw [splitRows,List.foldlM_append] at all
  obtain ⟨xs,seen,remaining⟩ := Option.bind_eq_some_iff.mp all
  have start : Aligned #[{}] #[] := by
    refine ⟨rfl,?_,?_⟩
    · intro t found
      simp at found; cases found; rfl
    · intro i entry found
      cases i <;> simp [get] at found
  have ok : Aligned xs db := aligned (start:=(#[],[])) start seen replay
  rw [List.foldlM_cons] at remaining
  obtain ⟨_,head,last⟩ := Option.bind_eq_some_iff.mp remaining
  simp [recordStep,checkedInfo,guard,Option.bind_eq_some_iff] at head
  obtain ⟨m,⟨info,_⟩,rfl⟩ := head
  refine ⟨ok.size ▸ flags info last,?_⟩
  rintro tag cs o rfl
  exact ok.pair tag hit

#print axioms ready
end No.IndexEvents

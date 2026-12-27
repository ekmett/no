import LFRelativeSequence
import LFRelativeSound
import RawPreflight

/- Reconstruct each source operand from the displayed definition rows.
   The proof tracks an interpretation of the allocated node addresses.
   No temporary, graph judgment or evaluation result is assumed. -/
namespace No.LFRelative.Sequence.Anf
set_option autoImplicit false
open Explicit (Raw)
open EventText.CoreReduct (dimensions)

-- Following a temporary always decreases the address. The name lookup
-- is in the original context, including the natural domain check.
set_option autoImplicit true in
inductive Expands (c : Context) (rows : List Binding) : Bool → Ref → Raw → Prop where
  | literal : n < 2^256 → Expands c rows numeric ⟨i,toString n⟩ (.num n)
  | named : c.decls[i]? = some d → c.names[d.name]? = some (i,[]) →
      (numeric = true → d.ty = .nat) →
      Expands c rows numeric ⟨j,"(" ++ d.name ++ ")"⟩ (.atom (i+3))
  | call : Binding.mk i op x y ∈ rows → x.index < i → y.index < i →
      Expands c rows true x a → Expands c rows true y b →
      Expands c rows numeric (temp i) (.app (.app op.head a) b)

variable {c : Context} {rows more : List Binding} {numeric : Bool} {x y : Ref} {a b : Raw}

theorem Expands.typed_at {σ : Eliminators.Signature} (ok : Expands c rows true x a)
    (entry : ∀ i d, c.decls[i]? = some d → σ.globals (i+3) = some d.ty) :
    ∃ u, Derives σ a .nat u ∧ Usage.run u [] = some [] := by
  generalize h : true = flag at ok
  induction ok with
  | literal => exact ⟨_,.numeral,rfl⟩
  | @named i d _ _ hit _ nat =>
    exact ⟨_,.global ((entry i d hit).trans (congrArg some (nat h.symm))),rfl⟩
  | @call _ op _ _ _ _ _ _ _ _ _ _ l r =>
    obtain ⟨u,typed,paid⟩ := l rfl
    obtain ⟨v,other,closed⟩ := r rfl
    have head : Derives σ op.head
        (.pi .one .nat (.pi .one .nat .nat)) .skip := by
      cases op
      · exact .add
      · exact .mul
    exact ⟨_,.app (.app head typed) other,by simp [Usage.run,Quantitative.arg,paid,closed]⟩

theorem Expands.typed (ok : Expands c rows true x a) :
    ∃ u, Derives (arrayPrefix c.decls c.decls.size) a .nat u ∧ Usage.run u [] = some [] := by
  apply ok.typed_at
  intro i d hit
  have small := (Array.getElem?_eq_some_iff.mp hit).choose
  simp only [arrayPrefix,if_pos small,hit,Option.map_some]

theorem Expands.keep (ok : Expands c rows numeric x a) (sub : rows ⊆ more) :
    Expands c more numeric x a := by
  induction ok with
  | literal n => exact .literal n
  | named d f t => exact .named d f t
  | call hit l r _ _ x y => exact .call (sub hit) l r x y

-- New output positions reserve the following two addresses for the
-- expression and definition. Every row has two recoverable operands.
structure Ordered (c : Context) (s : Builder) : Prop where
  disjoint : s.rows.toList.Pairwise (fun d e => d.out+2 < e.out)
  issued : ∀ d ∈ s.rows.toList, d.out+2 < s.next ∧
    d.lhs.index < d.out ∧ d.rhs.index < d.out ∧
    ∃ a b, Expands c s.rows.toList true d.lhs a ∧ Expands c s.rows.toList true d.rhs b

private abbrev Store := Nat → Ref × Raw

private structure Valid (c : Context) (s : Builder) (w : Store) : Prop where
  ordered : Ordered c s
  lit : ∀ n i, s.literals[n]? = some i → i < s.next ∧ w i = (⟨i,toString n⟩,.num n)
  term : ∀ op l r i, s.terms[(op,l,r)]? = some i → i < s.next ∧ l < i ∧ r < i ∧
    Binding.mk i op (w l).1 (w r).1 ∈ s.rows.toList ∧
    w i = (temp i,.app (.app op.head (w l).2) (w r).2)

variable {s u v : Builder} {w z : Store}

private def extend (w : Store) (i : Nat) (x : Ref) (a : Raw) : Store :=
  fun j => if j = i then (x,a) else w j

private theorem old {i j : Nat} (lt : j < i) : extend w i x a j = w j :=
  if_neg (Nat.ne_of_lt lt)

private theorem grow (ok : Valid c s w) (i : Nat) (big : s.next ≤ i) (x : Ref) (a : Raw) :
    Valid c {s with next := i} (extend w s.next x a) := by
  constructor
  · refine ⟨ok.ordered.disjoint,fun d mem => ?_⟩
    obtain ⟨lt,hit⟩ := ok.ordered.issued d mem
    exact ⟨Nat.lt_of_lt_of_le lt big,hit⟩
  · intro n j hit
    obtain ⟨lt,eq⟩ := ok.lit n j hit
    exact ⟨Nat.lt_of_lt_of_le lt big,(old lt).trans eq⟩
  · intro op l r j hit
    obtain ⟨lt,p,q,mem,eq⟩ := ok.term op l r j hit
    rw [old lt,old (Nat.lt_trans p lt),old (Nat.lt_trans q lt)]
    exact ⟨Nat.lt_of_lt_of_le lt big,p,q,mem,eq⟩

private theorem number (ok : Valid c s w) (n : Nat) :
    Valid c {s with next := s.next+1,literals := s.literals.insert n s.next}
      (extend w s.next ⟨s.next,toString n⟩ (.num n)) := by
  have inc := grow ok _ (Nat.le_succ _) ⟨s.next,toString n⟩ (.num n)
  refine ⟨⟨inc.ordered.disjoint,inc.ordered.issued⟩,?_,inc.term⟩
  intro k i got
  simp only [Std.HashMap.getElem?_insert] at got
  split at got
  next h =>
    cases got
    cases eq_of_beq h
    simp [extend]
  exact inc.lit k i got

private theorem append (ok : Valid c s w) (op : Op)
    (l : x.index < s.next) (r : y.index < s.next)
    (lx : w x.index = (x,a)) (ry : w y.index = (y,b))
    (left : Expands c s.rows.toList true x a) (right : Expands c s.rows.toList true y b) :
    Valid c (emit s op x y) (extend w s.next (temp s.next) (.app (.app op.head a) b)) := by
  have inc := grow ok (s.next+3) (by omega) (temp s.next) (.app (.app op.head a) b)
  have sub : s.rows.toList ⊆ (emit s op x y).rows.toList := by simp [emit]
  refine ⟨⟨?_,?_⟩,inc.lit,?_⟩
  · simp only [emit,Array.toList_push,List.pairwise_append]
    refine ⟨ok.ordered.disjoint,by simp,?_⟩
    intro d mem e hit
    cases List.mem_singleton.mp hit
    exact (ok.ordered.issued d mem).1
  · intro d mem
    simp only [emit,Array.toList_push,List.mem_append,List.mem_singleton] at mem
    rcases mem with prev|rfl
    · obtain ⟨lt,l,r,a,b,p,q⟩ := ok.ordered.issued d prev
      exact ⟨Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _),l,r,a,b,p.keep sub,q.keep sub⟩
    · exact ⟨by simp [emit],l,r,a,b,left.keep sub,right.keep sub⟩
  · intro f j k i hit
    simp only [emit,Std.HashMap.getElem?_insert] at hit
    split at hit
    next h =>
      cases hit
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (eq_of_beq h) |>.imp_right Prod.mk.inj
      rw [old l,old r,lx,ry]
      exact ⟨by simp [emit],l,r,by simp [emit],by simp [extend]⟩
    obtain ⟨lt,p,q,mem,eq⟩ := inc.term f j k i hit
    exact ⟨lt,p,q,sub mem,eq⟩

private structure Grows (s u : Builder) (w z : Store) : Prop where
  next : s.next ≤ u.next
  rows : s.rows.toList ⊆ u.rows.toList
  old : ∀ i, i < s.next → z i = w i

private theorem Grows.trans {z' : Store} (p : Grows s u w z) (q : Grows u v z z') :
    Grows s v w z' :=
  ⟨Nat.le_trans p.next q.next,p.rows.trans q.rows,fun i h =>
    (q.old i (Nat.lt_of_lt_of_le h p.next)).trans (p.old i h)⟩

private theorem Grows.refl (s w) : Grows s s w w :=
  ⟨Nat.le_refl _,List.Subset.refl _,fun _ _ => rfl⟩

private theorem operation_ok {f op} (hit : operation f = some op) : f = op.head := by
  cases f <;> cases hit <;> rfl

private theorem size (op : Op) (a b : Raw) :
    (dimensions (.app (.app op.head a) b)).1 = (dimensions a).1 + (dimensions b).1 + 3 := by
  cases op <;>
    simp [Op.head,dimensions,EventText.CoreReduct.extent,Index.Dimensions.join] <;> omega

private theorem lower_ok (ok : Valid c s w) (hit : lower c numeric a s = some (x,u)) :
    ∃ z, Valid c u z ∧ Grows s u w z ∧ u.next ≤ s.next + (dimensions a).1 ∧
      x.index < u.next ∧ z x.index = (x,a) ∧ Expands c u.rows.toList numeric x a := by
  induction numeric,a,s using lower.induct generalizing w x u with
  | case1 numeric i s =>
    simp [lower,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨d,read,⟨name,nat⟩,rfl,rfl⟩ := hit
    exact ⟨_,grow ok _ (Nat.le_succ _) ⟨s.next,"(" ++ d.name ++ ")"⟩ (.atom (i+3)),⟨Nat.le_succ _,List.Subset.refl _,fun _ h => old h⟩,
      Nat.le_refl _,Nat.lt_succ_self _,by simp [extend],.named read name nat⟩
  | case2 numeric n s =>
    rw [lower] at hit
    by_cases small : n < 2^256
    · simp only [guard,small,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some] at hit
      split at hit
      next i seen =>
        cases hit
        obtain ⟨lt,eq⟩ := ok.lit _ _ seen
        exact ⟨_,ok,.refl ..,Nat.le_add_right _ _,lt,eq,.literal small⟩
      next =>
        cases hit
        exact ⟨_,number ok n,⟨Nat.le_succ _,List.Subset.refl _,fun _ h => old h⟩,
          Nat.le_refl _,Nat.lt_succ_self _,by simp [extend],.literal small⟩
    · simp [guard,small] at hit; contradiction
  | case3 numeric f a b s left right =>
    rw [lower] at hit
    obtain ⟨op,read,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨p,t⟩,first,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨q,v⟩,second,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨w',tOK,st,la,lt,px,ex⟩ := left ok first
    obtain ⟨w'',vOK,tv,lb,rt,qy,ey⟩ := right t tOK second
    have p' := (tv.old _ lt).trans px
    have inside := Nat.lt_of_lt_of_le lt tv.next
    have used := st.trans tv
    have bound : v.next ≤ s.next + (dimensions a).1 + (dimensions b).1 := by omega
    rw [operation_ok read,size]
    dsimp only at hit
    split at hit
    next i found =>
      cases hit
      obtain ⟨valid,l,r,row,eq⟩ := vOK.term _ _ _ _ found
      rw [p',qy] at row eq
      exact ⟨_,vOK,used,by omega,valid,eq,.call row l r (ex.keep tv.rows) ey⟩
    next =>
      cases hit
      have sub : v.rows.toList ⊆ (emit v op p q).rows.toList := by simp [emit]
      exact ⟨_,append vOK op inside rt p' qy (ex.keep tv.rows) ey,
        used.trans ⟨Nat.le_add_right _ _,sub,fun _ h => old h⟩,
        by simp [emit]; omega,by simp [emit,temp],by simp [extend,temp],
        .call (by simp [emit]) inside rt ((ex.keep tv.rows).keep sub) (ey.keep sub)⟩
  | case4 t num s noName noNum noCall =>
    rw [lower.eq_4 _ _ _ _ noName noNum noCall] at hit
    contradiction

-- Carry the address invariant through an individual lowering step,
-- without exposing or constructing the proof's interpretation table.
def Tracked (c : Context) (s : Builder) := ∃ w, Valid c s w

theorem tracked_empty (c : Context) : Tracked c {} :=
  ⟨fun i => (temp i,.num 0),⟨by simp,by simp⟩,by simp,by simp⟩

theorem Tracked.step (start : Tracked c s) (hit : lower c numeric a s = some (x,u)) :
    Tracked c u ∧ s.rows.toList ⊆ u.rows.toList ∧ Expands c u.rows.toList numeric x a := by
  obtain ⟨w,ok⟩ := start
  obtain ⟨z,done,grow,_,_,_,value⟩ := lower_ok ok hit
  exact ⟨⟨z,done⟩,grow.rows,value⟩

#print axioms Tracked.step

def cost (args : List Raw) := (args.map fun t => (dimensions t).1).sum

def Recovers (c : Context) (s : Builder) : List Ref → List Raw → Prop
  | [],[] => True
  | r::rs,t::ts =>
    r.index < s.next ∧ Expands c s.rows.toList false r t ∧ Recovers c s rs ts
  | _,_ => False

theorem Recovers.lookup {args : List Raw} {refs : List Ref} {i : Nat}
    (ok : Recovers c s refs args) (hit : args[i]? = some a) :
    ∃ r, refs[i]? = some r ∧ r.index < s.next ∧ Expands c s.rows.toList false r a ∧
      (computedArgument a → Expands c s.rows.toList true r a) := by
  induction args generalizing i refs with
  | nil => contradiction
  | cons arg rest ih =>
    cases refs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨lt,exp,tail⟩ := ok
      cases i with
      | succ j => exact ih (i:=j) tail hit
      | zero =>
        cases hit
        refine ⟨x,rfl,lt,exp,?_⟩
        cases exp with
        | literal | named => intro impossible; contradiction
        | call row l r p q => exact fun _ => .call row l r p q

theorem cost_le (t : Raw) : cost (Eliminators.spine t).2 ≤ (dimensions t).1 := by
  induction t with
  | app f x ih _ =>
    simp only [cost,Eliminators.spine,List.map_append,List.map_cons,List.map_nil,
      List.sum_append_nat,List.sum_cons,List.sum_nil] at *
    change _ ≤ (dimensions f).1 + (dimensions x).1 + 1
    omega
  | _ => exact Nat.zero_le _

private theorem fields_ok {args : List Raw} {refs : List Ref}
    (ok : Valid c s w) (hit : fields c args s = some (refs,u)) :
    ∃ z, Valid c u z ∧ Grows s u w z ∧ u.next ≤ s.next + cost args ∧ Recovers c u refs args := by
  induction args generalizing s w refs with
  | nil => cases hit; exact ⟨_,ok,.refl ..,Nat.le_refl _,trivial⟩
  | cons t ts ih =>
    rw [fields] at hit
    obtain ⟨⟨p,v⟩,first,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨rs,b⟩,rest,done⟩ := Option.bind_eq_some_iff.mp hit
    cases done
    obtain ⟨z,valid,grow,le,lt,_,exp⟩ := lower_ok ok first
    obtain ⟨w',final,out,bound,more⟩ := ih valid rest
    refine ⟨_,final,grow.trans out,?_,Nat.lt_of_lt_of_le lt out.next,exp.keep out.rows,more⟩
    simp only [cost,List.map_cons,List.sum_cons] at bound ⊢
    omega

theorem render_ok {name text : String} {args : List Raw}
    (hit : render c name args = some text) :
    ∃ refs s, fields c args {} = some (refs,s) ∧
      text = display name refs s.rows.toList ∧ 0 < s.rows.size ∧ s.rows.size < 16384 ∧
      s.next ≤ cost args ∧ Ordered c s ∧ Recovers c s refs args := by
  rw [render] at hit
  obtain ⟨⟨refs,s⟩,got,done⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,init⟩ := tracked_empty c
  obtain ⟨_,ok,_,le,read⟩ := fields_ok init got
  simp [guard] at done
  split at done <;> try contradiction
  rename_i bounds
  cases done
  exact ⟨refs,s,got,rfl,bounds.1,bounds.2,by simpa using le,ok.ordered,read⟩


private theorem Expands.prior {limit : Nat} (ok : Expands c rows numeric x a)
    (small : x.index < limit) (sub : ∀ d ∈ rows, d.out < limit → d ∈ more) :
    Expands c more numeric x a := by
  induction ok with
  | literal n => exact .literal n
  | named d f t => exact .named d f t
  | call hit l r _ _ x y =>
    exact .call (sub _ hit small) l r
      (x (Nat.lt_trans l small)) (y (Nat.lt_trans r small))

-- At the row itself both operands are already available. Later
-- definitions cannot affect that computation or claim its address.
theorem Ordered.lookup {d : Binding} (ok : Ordered c s) (hit : d ∈ s.rows.toList) :
    (∀ e ∈ s.rows.toList, e.out = d.out → e = d) ∧
    ∃ earlier later a b u, s.rows.toList = earlier ++ d::later ∧
      Expands c earlier true d.lhs a ∧ Expands c earlier true d.rhs b ∧
      Derives (arrayPrefix c.decls c.decls.size) (.app (.app d.op.head a) b) .nat u ∧
      Usage.run u [] = some [] := by
  obtain ⟨earlier,later,eq⟩ := List.append_of_mem hit
  have order := ok.disjoint
  rw [eq,List.pairwise_append,List.pairwise_cons] at order
  have prior : ∀ e ∈ s.rows.toList, e.out < d.out → e ∈ earlier := by
    intro e mem small
    rw [eq,List.mem_append,List.mem_cons] at mem
    rcases mem with h|rfl|h
    · exact h
    · omega
    · have := order.2.1.1 _ h; omega
  constructor
  · intro e mem same
    rw [eq,List.mem_append,List.mem_cons] at mem
    rcases mem with h|h|h
    · have := order.2.2 _ h d List.mem_cons_self; omega
    · exact h
    · have := order.2.1.1 _ h; omega
  obtain ⟨_,l,r,a,b,x,y⟩ := ok.issued d hit
  have found := Expands.call (numeric:=true) hit l r x y
  obtain ⟨u,typed,paid⟩ := found.typed
  exact ⟨earlier,later,a,b,u,eq,x.prior l prior,y.prior r prior,typed,paid⟩

private theorem simple {x : Raw}
    (ok : (Eliminators.spine x).1 ≠ .add ∧ (Eliminators.spine x).1 ≠ .mul) :
    computedArgument x = false := by
  unfold computedArgument
  split <;> simp [Eliminators.spine] at ok ⊢

private theorem allocated {names : List String} {s u : Numbering} {t goal : Raw}
    (hit : allocate names t s = some (goal,u)) :
    ((Eliminators.spine goal).1 ≠ .add ∧ (Eliminators.spine goal).1 ≠ .mul) ∧
      (Eliminators.spine goal).2.any computedArgument = false := by
  induction t,s using allocate.induct generalizing u goal with
  | case1 i st =>
    rw [allocate] at hit
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp hit
    cases done
    exact ⟨⟨by simp [Eliminators.spine],by simp [Eliminators.spine]⟩,rfl⟩
  | case2 | case3 => cases hit; simp [Eliminators.spine]
  | case4 f x st left right =>
    rw [allocate] at hit
    obtain ⟨⟨g,m⟩,first,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨y,v⟩,second,done⟩ := Option.bind_eq_some_iff.mp hit
    cases done
    obtain ⟨heads,prior⟩ := left first
    have last := simple (right m second).1
    simp [Eliminators.spine,heads,prior,last]
  | case5 t st h1 h2 h3 h4 =>
    rw [allocate.eq_5 _ _ _ h1 h2 h3 h4] at hit
    contradiction

private theorem direct {x : Raw} (ok : Syntax.comparisonInput c.decls c.decls.size x) :
    computedArgument x = false := by
  rcases Syntax.comparisonInput_iff.mp ok with ⟨n,rfl,_⟩|⟨n,rfl,_⟩ <;> rfl

def Reconstructed (c : Context) (q : Query) :=
  let args := (Eliminators.spine q.goal).2
  ∃ i d ps refs s,
    (Eliminators.spine q.goal).1 = .atom (i+3) ∧ c.decls[i]? = some d ∧
    c.names[d.name]? = some (i,ps) ∧ args.length = ps.length ∧ true ∉ ps ∧
    fields c args {} = some (refs,s) ∧
    q.pattern = "query " ++ display d.name refs s.rows.toList ∧
    0 < s.rows.size ∧ s.rows.size < 16384 ∧
    s.next ≤ cost args ∧ Ordered c s ∧ Recovers c s refs args

theorem registered {arity : Nat} {t : Raw} {row : String}
    (hit : registration c arity t = some row)
    (active : (Eliminators.spine t).2.any computedArgument) :
    Reconstructed c ⟨t,"query " ++ row,arity⟩ := by
  rcases registration_cases hit with written|⟨_,op,x,y,choice,rfl,l,r⟩
  · simp [pattern,active] at written
    unfold computedPattern at written
    split at written <;> try contradiction
    rename_i i head
    simp [guard,Option.bind_eq_some_iff] at written
    obtain ⟨d,decl,j,ps,found,⟨rfl,len,visible⟩,got⟩ := written
    obtain ⟨refs,s,run,rfl,bounds⟩ := render_ok got
    exact ⟨_,d,ps,refs,s,head,decl,found,len,visible,run,rfl,bounds⟩
  · rcases choice with rfl|rfl <;> simp [Eliminators.spine,direct l,direct r] at active


-- An arithmetic query comes from a ground source row. Slot
-- allocation cannot turn an open expression into such an operand.
theorem _root_.No.LFRelative.Sequence.Requested.computed {xs : List (List String)}
    {left j : Nat} {qs : List Query} {q : Query}
    (h : Requested c xs left qs) (atQuery : qs[j]? = some q) (active : q.arithmetic) :
    q.arity = 0 ∧ Reconstructed c q ∧
      ∃ fs t, xs[j]? = some fs ∧ variables fs = some [] ∧
        Syntax.query c.names [] 257 (fs ++ [";"]) = some (t,[";"]) ∧
        t.raw = q.goal ∧ t.nodes ≤ left := by
  induction h generalizing j with
  | done => contradiction
  | @ask fs rest n names t goal slots pat more _ localNames written small positions _ raw _ ih =>
    cases j with
    | succ k =>
      obtain ⟨ground,checked,fields,term,mem,vars,read,eq,len⟩ := ih (j:=k) atQuery
      exact ⟨ground,checked,fields,term,mem,vars,read,eq,by omega⟩
    | zero =>
      cases atQuery
      have confirmed := registered raw active
      unfold instantiateSlots at positions
      split at positions
      next empty =>
        have none := List.isEmpty_iff.mp empty
        subst names
        cases positions
        exact ⟨rfl,confirmed,fs,t,rfl,localNames,written,rfl,small⟩
      next =>
        have off := (allocated positions).2
        change (Eliminators.spine goal).2.any computedArgument = true at active
        rw [off] at active
        contradiction

-- Sharing is by operation and operand IDs. Two uses of a name
-- allocate distinct IDs even when they select the same declaration.
#guard Id.run do
  let c := ({} : Context).add "n" {raw := .nat}
  let call := fun (op a b : Raw) => Raw.app (.app op a) b
  let term := call .add (.num 2) (.num 2)
  let prod := call .mul (.atom 3) term
  return render c "p" [term,term] == some "%1 := (+ 2 2)\nquery (p %1 %1)" &&
    render c "p" [prod,prod] == some
      "%2 := (+ 2 2)\nquery %5 := (* (n) %2)\nquery %9 := (* (n) %2)\nquery (p %5 %9)" &&
    (render c "p" [call .mul (.var 0) term]).isNone &&
    (render c "p" [call .mul (.num (2^256)) term]).isNone &&
    (render (({} : Context).add "n" {raw := .universe}) "p" [prod]).isNone

#print axioms Expands.typed_at
#print axioms Expands.typed
#print axioms Recovers.lookup
#print axioms cost_le
#print axioms Ordered.lookup
#print axioms render_ok
#print axioms registered
#print axioms Requested.computed
end No.LFRelative.Sequence.Anf

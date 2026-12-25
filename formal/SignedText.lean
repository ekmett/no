import SignedSource
import SignedPlan
import CompareText

/- Compile the signed relation by interning pure nodes. Recover every
   source argument in order, including repeated coordinates and pins. -/
namespace No.SignedText
open Record

-- Graph identity uses canonical query coordinates, not the values supplied
-- by a producer. Hash-cons only pure expressions and public literals.
private inductive Wire where
  | arg (i : Nat)
  | lit (value : Int)
  | bin (op : Op) (x y : Nat)
  deriving DecidableEq, Hashable

private structure Builder where
  nodes : Array Wire := #[]
  gates : Array Gate := #[]
  memo : Std.HashMap Wire Nat := {}

private def Builder.add (s : Builder) (w : Wire) : Builder :=
  let j := s.nodes.size
  let gates := match w with
    | .bin .add x y => s.gates.push (.add x y j)
    | .bin .mul x y => s.gates.push (.mul x y j)
    | .bin .sub x y => s.gates.push (SignedPlan.sub x y j)
    | _ => s.gates
  ⟨s.nodes.push w,gates,s.memo.insert w j⟩

private def put (w : Wire) : StateM Builder Nat := do
  let s ← get
  if let some j := s.memo[w]? then return j
  set (s.add w)
  return s.nodes.size

private def lower (refs : Array Nat) : Expr → StateM Builder Nat
  | .arg i => pure (refs[i]?.getD 0)
  | .lit z => put (.lit z)
  | .bin op x y => do put (.bin op (← lower refs x) (← lower refs y))

private def key (a : Arg) : Wire :=
  match a.value with
  | some z => .lit z
  | none => .arg a.origin

private def addArg (refs : Array Nat) (a : Arg) : StateM Builder (Array Nat) := do
  let i ← put (key a)
  if a.natural then
    let bias ← put (.lit 0)
    modify fun s => { s with gates := s.gates.push (.le bias i) }
  return refs.push i

private def test (t : Atom) (x y : Nat) :=
  if t.less then
    if t.negated then Gate.le y x else Gate.lt x y
  else if t.negated then Gate.eq x y else Gate.ne x y

private def addAtom (refs : Array Nat) (s : Builder) (t : Atom) : Builder :=
  let (x,u) := (lower refs t.left).run s
  let (y,v) := (lower refs t.right).run u
  { v with gates := v.gates.push (test t x y) }

private def allocate (q : Query) : Array Nat × Builder :=
  let (refs,s) := (q.args.foldlM addArg #[]).run {}
  (refs, q.atoms.foldl (addAtom refs) s)

-- The semantics of a partial graph is the set of valuations satisfying
-- its public literals and emitted signed equations. Every insertion can
-- narrow this set but must preserve all prior addresses.
private def Satisfies (s : Builder) (v : Nat → Int) :=
  (∀ i z, s.nodes[i]? = some (.lit z) → v i = z) ∧
    ∀ g ∈ s.gates, SignedPlan.holds v g

private def Means (v : Nat → Int) (i : Nat) : Wire → Prop
  | .arg _ => True
  | .lit z => v i = z
  | .bin op x y => v i = op.eval (v x) (v y)

-- Every calculation uses only earlier addresses. A source variable
-- selects its own canonical argument in the original telescope.
private def Available (q : Query) (i : Nat) : Wire → Prop
  | .arg j => ∃ a, q.args[j]? = some a ∧ key a = .arg j
  | .lit _ => True
  | .bin _ x y => x < i ∧ y < i

private structure Correct (q : Query) (s : Builder) : Prop where
  index : ∀ {w : Wire} {i : Nat}, s.memo[w]? = some i ↔ s.nodes[i]? = some w
  order : ∀ {i : Nat} {w : Wire}, s.nodes[i]? = some w → Available q i w
  eval : ∀ {w : Wire} {i : Nat}, s.memo[w]? = some i → ∀ {v}, Satisfies s v → Means v i w

private theorem Correct.below {q s} (good : Correct q s) {w : Wire} {i : Nat}
    (hit : s.memo[w]? = some i) : i < s.nodes.size :=
  (Array.getElem?_eq_some_iff.mp (good.index.mp hit)).choose

private structure Extension (q : Query) (s t : Builder) : Prop where
  lookup : ∀ {w : Wire} {i : Nat}, s.memo[w]? = some i → t.memo[w]? = some i
  back : ∀ {v}, Satisfies t v → Satisfies s v
  grows : s.nodes.size ≤ t.nodes.size
  good : Correct q t

private theorem Correct.same {q s} (good : Correct q s) : Extension q s s :=
  ⟨fun h => h,fun h => h,Nat.le_refl _,good⟩

private theorem Extension.trans {q s t u} (a : Extension q s t) (b : Extension q t u) :
    Extension q s u := ⟨fun h => b.lookup (a.lookup h),fun h => a.back (b.back h),
      Nat.le_trans a.grows b.grows,b.good⟩

private theorem emit_gate {q s} (good : Correct q s) (g : Gate) :
    Extension q s { s with gates := s.gates.push g } :=
  let old : ∀ {v}, Satisfies { s with gates := s.gates.push g } v → Satisfies s v :=
    fun h => ⟨h.1,fun x hx => h.2 x (Array.mem_push_of_mem _ hx)⟩
  ⟨fun h => h,fun h => old h,Nat.le_refl _,good.index,good.order,
    fun {_ _} h {_} hv => good.eval h (old hv)⟩

private theorem intern {q s} (good : Correct q s) (w : Wire)
    (ready : Available q s.nodes.size w) :
    let (i,t) := (put w).run s
    Extension q s t ∧ t.memo[w]? = some i := by
  simp only [put, StateT.run_bind, StateT.run_get, pure_bind,bind_pure_comp]
  cases hit : s.memo[w]? with
  | some i => exact ⟨good.same,hit⟩
  | none =>
    let t := s.add w
    have old {v} (h : Satisfies t v) : Satisfies s v := by
      refine ⟨fun i z h' => h.1 i z ?_,fun g hg => h.2 g ?_⟩
      · have hi := (Array.getElem?_eq_some_iff.mp h').choose
        simp [t,Builder.add,Array.getElem?_push,Nat.ne_of_lt hi,h']
      · cases w with
        | bin op x y => cases op <;> exact Array.mem_push_of_mem _ hg
        | _ => exact hg
    have fresh {v} (h : Satisfies t v) : Means v s.nodes.size w := by
      cases w with
      | arg => trivial
      | lit z => exact h.1 _ z (by simp [t,Builder.add])
      | bin op x y =>
        cases op
        · exact (h.2 (.add x y s.nodes.size) (by simp [t,Builder.add])).symm
        · exact (h.2 (.mul x y s.nodes.size) (by simp [t,Builder.add])).symm
        · exact ((SignedPlan.sub_iff ..).mp (h.2 _ (by simp [t,Builder.add]))).symm
    change Extension q s t ∧ t.memo[w]? = some s.nodes.size
    refine ⟨⟨?_,fun h => old h,by simp [t,Builder.add],?_,?_,?_⟩,by simp [t,Builder.add]⟩
    · intro k i prior
      have ne : w ≠ k := by rintro rfl; simp [hit] at prior
      simp [t,Builder.add,Std.HashMap.getElem?_insert,ne,prior]
    · intro k i
      simp only [t,Builder.add,Std.HashMap.getElem?_insert,Array.getElem?_push,beq_iff_eq]
      by_cases same : w = k
      · subst k
        by_cases e : i = s.nodes.size
        · subst i; simp
        · simp [← good.index,hit,e,Ne.symm e]
      · by_cases eq : i = s.nodes.size
        · subst i
          simp [same,good.index]
        · simp [same,eq,good.index]
    · intro i k read
      change (s.nodes.push w)[i]? = _ at read
      rw [Array.getElem?_push] at read
      split at read
      · next e => subst i; cases read; exact ready
      · exact good.order read
    · intro k i stored v h
      simp [t,Builder.add,Std.HashMap.getElem?_insert] at stored
      split at stored
      · next eq => subst k; cases stored; exact fresh h
      · exact good.eval stored (old h)

private def Inside (refs : Array Nat) (s : Builder) := ∀ i ∈ refs, i < s.nodes.size

private theorem Extension.retain {q s t refs} (a : Extension q s t) (valid : Inside refs s) :
    Inside refs t := fun _ h => Nat.lt_of_lt_of_le (valid _ h) a.grows

private theorem lower_sound {q s} (good : Correct q s) {refs : Array Nat}
    (valid : Inside refs s) (e : Expr) (ok : e.Scoped refs.size) :
    let (i,t) := (lower refs e).run s
    Extension q s t ∧ i < t.nodes.size ∧ ∀ v, Satisfies t v → v i = e.eval (refs.map v) := by
  induction e generalizing s with
  | arg i =>
    have lim : i < refs.size := ok
    refine ⟨good.same,valid _ ?_,?_⟩
    · simp [lim]
    · intro v _
      simp [Expr.eval,lim]
  | lit z =>
    have h := intern good (.lit z) trivial
    exact ⟨h.1,h.1.good.below h.2,fun _ hs => h.1.good.eval h.2 hs⟩
  | bin op x y hx hy =>
    have a := hx good valid ok.1
    have b := hy a.1.good (a.1.retain valid) ok.2
    have c := intern b.1.good (.bin op ((lower refs x).run s).1
        ((lower refs y).run ((lower refs x).run s).2).1)
      ⟨Nat.lt_of_lt_of_le a.2.1 b.1.grows,b.2.1⟩
    refine ⟨(a.1.trans b.1).trans c.1,c.1.good.below c.2,?_⟩
    intro v hs
    rw [Expr.eval,← a.2.2 _ (b.1.back (c.1.back hs)),← b.2.2 _ (c.1.back hs)]
    exact c.1.good.eval c.2 hs

private theorem constrain {q s} (good : Correct q s) {refs : Array Nat} {t : Atom}
    (valid : Inside refs s)
    (ok : t.left.Scoped refs.size ∧ t.right.Scoped refs.size) :
    Extension q s (addAtom refs s t) ∧
      ∀ v, Satisfies (addAtom refs s t) v → t.holds (refs.map v) := by
  have a := lower_sound good valid t.left ok.1
  have b := lower_sound a.1.good (a.1.retain valid) t.right ok.2
  let x := ((lower refs t.left).run s).1
  let y := ((lower refs t.right).run ((lower refs t.left).run s).2).1
  have c := emit_gate b.1.good (test t x y)
  refine ⟨(a.1.trans b.1).trans c,?_⟩
  intro v hs
  have g := hs.2 (test t x y) (Array.mem_push.mpr (.inr rfl))
  rw [Atom.holds,← a.2.2 _ (b.1.back (c.back hs)),← b.2.2 _ (c.back hs)]
  cases ht : t.less <;> cases hn : t.negated <;>
    simp [test,ht,hn,SignedPlan.holds,x,y,StateT.run] at g ⊢ <;> omega

private theorem arrayPush {α} {P : Array α → Prop} (xs : Array α)
    (empty : P #[]) (step : ∀ a x, P a → P (a.push x)) : P xs := by
  suffices ∀ l : List α, P l.reverse.toArray by simpa using this xs.toList.reverse
  intro l
  induction l with
  | nil => exact empty
  | cons x l ih =>
    have e : (x :: l).reverse.toArray = l.reverse.toArray.push x := by
      apply Array.toList_inj.mp
      simp
    rw [e]
    exact step _ _ ih

private theorem atoms_ok {q s} (good : Correct q s) {refs : Array Nat}
    (valid : Inside refs s) (ts : Array Atom)
    (scope : ∀ t ∈ ts, t.left.Scoped refs.size ∧ t.right.Scoped refs.size) :
    let u := ts.foldl (addAtom refs) s
    Extension q s u ∧ ∀ v, Satisfies u v → ∀ t ∈ ts, t.holds (refs.map v) := by
  induction ts using arrayPush with
  | empty =>
    rw [Array.foldl_empty]
    exact ⟨good.same,by simp⟩
  | step ts a ih =>
    rw [Array.foldl_push]
    simp only [Array.mem_push] at scope
    have h := ih (fun t ht => scope t (Or.inl ht))
    have g := constrain h.1.good (h.1.retain valid) (scope a (Or.inr rfl))
    refine ⟨h.1.trans g.1,?_⟩
    intro v hs t ht
    rcases Array.mem_push.mp ht with prior | rfl
    · exact h.2 v (g.1.back hs) t prior
    · exact g.2 v hs

private def Selected (s : Builder) (a : Arg) (i : Nat) :=
  s.memo[key a]? = some i ∧ ∀ v, Satisfies s v → a.natural = true → 0 ≤ v i

private theorem addArg_ok {q s} (good : Correct q s) (a : Arg) (refs : Array Nat)
    (ready : Available q s.nodes.size (key a)) :
    let (rs,t) := (addArg refs a).run s
    Extension q s t ∧ ∃ i, rs = refs.push i ∧ Selected t a i := by
  have h := intern good (key a) ready
  let i := ((put (key a)).run s).1
  let t := ((put (key a)).run s).2
  cases hn : a.natural
  · simp only [addArg,hn, Bool.false_eq_true, ↓reduceIte]
    exact ⟨h.1,i,rfl,h.2,fun _ _ h' => nomatch (hn.symm.trans h')⟩
  · simp only [addArg,hn, ↓reduceIte]
    have z := intern h.1.good (.lit 0) trivial
    let j := ((put (.lit 0)).run t).1
    let k := emit_gate z.1.good (.le j i)
    refine ⟨(h.1.trans z.1).trans k,i,rfl,k.lookup (z.1.lookup h.2),?_⟩
    intro v hs _
    have le : v j ≤ v i := hs.2 (.le j i) (Array.mem_push.mpr (.inr rfl))
    have eq : v j = 0 := z.1.good.eval z.2 (k.back hs)
    exact eq ▸ le

private def Indexed (q : Query) (args : Array Arg) (r : Array Nat × Builder) : Prop :=
  Correct q r.2 ∧ r.1.size = args.size ∧
    ∀ (i : Nat) a, args[i]? = some a → ∃ j, r.1[i]? = some j ∧ Selected r.2 a j

private theorem args_ok {q : Query} (scope : q.Scoped) (args : Array Arg)
    (inQuery : ∀ a ∈ args, a ∈ q.args) :
    Indexed q args ((args.foldlM addArg #[]).run {}) := by
  induction args using arrayPush with
  | empty =>
    rw [Array.foldlM_empty]
    change Indexed q #[] (#[],{})
    unfold Indexed
    exact ⟨⟨by simp,by simp,by simp⟩,rfl,by simp⟩
  | step args a ih =>
    rw [Array.foldlM_push,StateT.run_bind]
    generalize (args.foldlM addArg #[]).run {} = p at *
    obtain ⟨refs,s⟩ := p
    obtain ⟨good,len,all⟩ := ih (fun x h => inQuery x (Array.mem_push_of_mem a h))
    have h := addArg_ok good a refs (by
      obtain ⟨b,hit,idEq,valEq⟩ := scope.origin a (inQuery _ (by simp))
      cases val : a.value with
      | some => simp [key,val,Available]
      | none => simp [key,val,Available]; exact ⟨b,hit,by simp [idEq,valEq,val]⟩)
    change Indexed q (args.push a) ((addArg refs a).run s)
    generalize (addArg refs a).run s = nextState at *
    obtain ⟨rs,t⟩ := nextState
    obtain ⟨more,j,rfl,selected⟩ := h
    unfold Indexed
    dsimp only at len all ⊢
    refine ⟨more.good,by simp [len],?_⟩
    intro i x hit
    rw [Array.getElem?_push] at hit
    split at hit
    · next eq => cases hit; exact ⟨j,by rw [Array.getElem?_push,if_pos (eq.trans len.symm)],selected⟩
    next ne =>
      obtain ⟨k,ke,stored,nonneg⟩ := all i x hit
      exact ⟨k,by simp [Array.getElem?_push,len,ne,ke],more.lookup stored,
        fun v yes => nonneg v (more.back yes)⟩

-- Repeated arguments and literal pins select the same memoized wire as
-- their origin. The signed comparison at every natural occurrence
-- enforces its own lower bound, including repeated and pinned arguments.
private theorem allocation_sound {q : Query} (scope : q.Scoped) :
    let (refs,s) := allocate q
    Correct q s ∧ Inside refs s ∧
      (∀ i j : Nat, s.nodes[i]? = some (.arg j) → refs[j]? = some i) ∧
      ∀ v, Satisfies s v → Statement q (refs.map v) := by
  unfold allocate
  have h := args_ok scope q.args (fun _ h => h)
  generalize (q.args.foldlM addArg #[]).run {} = state at *
  obtain ⟨refs,s⟩ := state
  obtain ⟨good,len,all⟩ := h
  have valid : Inside refs s := by
    intro j h
    obtain ⟨i,eq⟩ := Array.mem_iff_getElem?.mp h
    have hi := (Array.getElem?_eq_some_iff.mp eq).choose
    have lt : i < q.args.size := by rwa [← len]
    obtain ⟨k,hk,stored,_⟩ := all i _ (Array.getElem?_eq_getElem lt)
    exact Option.some.inj (hk.symm.trans eq) ▸ good.below stored
  have emit := atoms_ok good valid q.atoms (by rw [len]; exact scope.terms)
  refine ⟨emit.1.good,emit.1.retain valid,?_,?_⟩
  · intro i a hit
    obtain ⟨b,pos,var⟩ := emit.1.good.order hit
    obtain ⟨k,origin,stored,_⟩ := all _ _ pos
    rw [var] at stored
    exact Option.some.inj ((emit.1.lookup stored).symm.trans (emit.1.good.index.mpr hit)) ▸ origin
  intro v ok
  refine ⟨by simp [len],?_,emit.2 v ok⟩
  intro pair mem
  obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp mem
  obtain ⟨arg,value⟩ := Array.getElem?_zip_eq_some.mp hit
  obtain ⟨j,ref,keyAt,nat⟩ := all _ _ arg
  have sat := emit.1.back ok
  rw [Array.getElem?_map,ref,Option.map_some] at value
  have read := Option.some.inj value
  rw [← read]
  refine ⟨nat v sat,?_,?_⟩
  · obtain ⟨b,found,idEq,litEq⟩ := scope.origin _ (Array.mem_iff_getElem?.mpr ⟨_,arg⟩)
    obtain ⟨k,origin,stored,_⟩ := all _ _ found
    rw [show key b = key pair.1 by simp [key,idEq,litEq],keyAt] at stored
    cases stored
    rw [Array.getElem?_map,origin,Option.map_some]
  · cases d : pair.1.value with
    | none => exact .inl rfl
    | some z =>
      have lit := good.eval keyAt sat
      have eq : v j = z := by simpa [key,d,Means] using lit
      exact .inr (congrArg some eq.symm)

private def encode (k : Nat) (x : Int) : Option Nat := do
  guard (-(Signed.bias k : Int) ≤ x ∧ x < (Signed.bias k : Int))
  return Signed.encode k x

private def slot (k : Nat) : Wire → Option (Option Nat)
  | .lit x => some <$> encode k x
  | _ => some none

-- These proof fields are erased. They tie the concrete wires and gates
-- to this query without replaying allocation in either direction.
structure Problem where
  query : Query
  plan : SignedPlan.Plan
  wellFormed : plan.WellFormed
  private nodes : Array Wire
  private refs : Array Nat
  private scope : query.Scoped
  private generated : ∃ s, allocate query = (refs,s) ∧ nodes = s.nodes ∧
    s.nodes.toList.mapM (slot plan.k) = some plan.slots ∧ s.gates.toList = plan.gates

def problem (width source : String) : Option Problem := do
  let bits ← TextRecord.number width
  guard (8 ≤ bits ∧ bits ≤ 256 ∧ bits % 8 = 0)
  match hs : parse source with
  | none => failure
  | some q =>
    let built := allocate q
    let refs := built.1
    let s := built.2
    match hb : s.nodes.toList.mapM (slot (bits-1)) with
    | none => failure
    | some slots =>
      let p : SignedPlan.Plan := ⟨bits,slots,s.gates.toList⟩
      if h : p.WellFormed then
        guard (Compare.supported (SignedPlan.compile p))
        return ⟨q,p,h,s.nodes,refs,parse_scoped hs,⟨s,rfl,rfl,hb,rfl⟩⟩
      else failure

def Problem.ring (d : Problem) := Compare.compile (SignedPlan.compile d.plan)

-- Plan construction does not take a witness. Pin the width as well as
-- the query, and ensure the wire file is understood by the record reader.
theorem problem_ok {width source d} (ok : problem width source = some d) :
    parse source = some d.query ∧ TextRecord.number width = some d.plan.width ∧
    TextRecord.decodePlan (Compare.render d.ring) = some d.ring := by
  simp [problem,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨bits,size,_,h⟩ := ok
  split at h <;> try contradiction
  rename_i q parsed
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp [Option.bind_eq_some_iff,Compare.supported] at h
  obtain ⟨⟨_,_,decoded⟩,rfl⟩ := h
  exact ⟨parsed,size,decoded⟩

private theorem literal {nodes : List Wire} {k slots}
    (ok : nodes.mapM (slot k) = some slots)
    {i : Nat} {z} (hit : nodes[i]? = some (.lit z)) :
    slots[i]? = some (some (Signed.encode k z)) ∧ Signed.Fits k z := by
  induction nodes generalizing slots i with
  | nil => simp at hit
  | cons n ns ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨a,ha,rest,hr,rfl⟩ := ok
    cases i with
    | zero =>
      simp at hit
      subst n
      simp [slot,encode,Option.bind_eq_some_iff,guard] at ha
      exact ⟨by simp [← ha.2],ha.1⟩
    | succ i => exact ih hr hit

private def inputs (d : Problem) (answer : Array Int) : Option (List Nat) := do
  let mut values : Array Int := #[]
  let mut words := #[]
  for node in d.nodes do
    let x ← match node with
      | .arg i => answer[i]?
      | .lit x => some x
      | .bin op i j => do pure (op.eval (← values[i]?) (← values[j]?))
    values := values.push x
    if let .lit _ := node then continue
    words := words.push (← encode d.plan.k x)
  return words.toList

def recover (d : Problem) (full : List Nat) : Option (Array Int) := do
  let cells ← fill d.plan.slots (full.take (d.plan.slots.count none))
  let a := cells.toArray
  d.refs.mapM fun i => do pure (Signed.decode d.plan.k (← a[i]?))

private def Reads (answer : Array Int) (v : Nat → Int) (i : Nat) : Wire → Prop
  | .arg j => answer[j]? = some (v i)
  | .lit x => v i = x
  | .bin op x y => x < i ∧ y < i ∧ v i = op.eval (v x) (v y)

-- The checked prefix is the random-access environment for the next
-- operation. Literals extend that environment but emit no payload.
private theorem emit_all {k answer v}
    {step : Wire → MProd (Array Int) (Array Nat) →
      Option (ForInStep (MProd (Array Int) (Array Nat)))}
    (emit : ∀ w (vs : Array Int) out (role : Option Nat) u,
      slot k w = some role →
      (∀ i, i < vs.size → vs[i]? = some (v i)) →
      Reads answer v vs.size w →
      encode k (v vs.size) = some u →
      step w ⟨vs,out⟩ = some (.yield ⟨vs.push (v vs.size),
        if role.isSome then out else out.push u⟩))
    {nodes : List Wire} {slots words xs}
    (bind : Binds slots words xs)
    (roles : nodes.mapM (slot k) = some slots)
    (vs : Array Int) (out : Array Nat)
    (known : ∀ i, i < vs.size → vs[i]? = some (v i))
    (read : ∀ {i w}, nodes[i]? = some w → Reads answer v (vs.size+i) w)
    (fit : ∀ {i u}, xs[i]? = some u → encode k (v (vs.size+i)) = some u) :
    (do let s ← forIn nodes ⟨vs,out⟩ step
        return s.snd.toList) = some (out.toList ++ words) := by
  induction nodes generalizing vs out slots words xs with
  | nil =>
    simp at roles
    subst slots
    cases bind
    simp
  | cons w nodes ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at roles
    obtain ⟨role,head,rest,tail,rfl⟩ := roles
    have next (i : Nat) (lt : i < (vs.push (v vs.size)).size) :
        (vs.push (v vs.size))[i]? = some (v i) := by
      rw [Array.getElem?_push]
      split
      · rename_i eq
        rw [eq]
      · apply known
        simp at lt
        omega
    have advance (i : Nat) : (vs.push (v vs.size)).size+i = vs.size+(i+1) := by
      simp [Nat.add_assoc,Nat.add_comm 1]
    have here := read (i := 0) (w := w) rfl
    have later {i : Nat} {w' : Wire} (h : nodes[i]? = some w') :
        Reads answer v ((vs.push (v vs.size)).size+i) w' := by
      rw [advance]
      exact read (i := i+1) h
    cases bind <;>
      rw [List.forIn_cons,emit w vs out _ _ head known here (fit (i := 0) rfl)]
    all_goals
      rename_i remain
      have walk := fun more => ih remain tail _ more next later (by
        intro i u hit
        rw [advance]
        exact fit (i := i+1) hit)
      simp only [Option.bind_eq_bind,Option.pure_def] at walk
      simp [walk]

private theorem inputs_exact {d : Problem} {words xs} {answer : Array Int}
    (bind : Binds d.plan.slots words xs)
    (fit : ∀ u ∈ xs, Signed.Fits d.plan.k (Signed.decode d.plan.k u) ∧
      Signed.encode d.plan.k (Signed.decode d.plan.k u) = u)
    (roles : d.nodes.toList.mapM (slot d.plan.k) = some d.plan.slots)
    (read : ∀ {i : Nat} {w : Wire}, d.nodes[i]? = some w →
      Reads answer (Signed.decode d.plan.k ∘ values xs) i w) :
    inputs d answer = some words := by
  dsimp only [inputs]
  rw [← Array.forIn_toList]
  let v := Signed.decode d.plan.k ∘ values xs
  refine emit_all (answer := answer) (v := v) ?_ bind roles #[] #[] (by simp) ?_ ?_
  · intro w vs out role u fixed known hit encoded
    cases w with
    | arg i =>
      simp [slot] at fixed
      simp [Reads] at hit
      simp [← fixed,hit,encoded]
    | lit z =>
      simp [Reads] at hit
      simp [slot,← hit,encoded] at fixed
      simp [← fixed,hit]
    | bin op i j =>
      simp [slot] at fixed
      obtain ⟨hi,hj,result⟩ := hit
      simp [← fixed,known _ hi,known _ hj,← result,encoded]
  · intro i w hit
    simpa using read (i := i) (w := w) (by simpa using hit)
  · intro i u hit
    obtain ⟨range,roundtrip⟩ := fit u (List.mem_of_getElem? hit)
    unfold Signed.Fits at range
    simp [v,values,hit,encode,guard,range,roundtrip]

private theorem length_of_mapM {f : α → Option β} {as : List α} {bs}
    (ok : as.mapM f = some bs) : as.length = bs.length := by
  induction as generalizing bs with
  | nil => simp at ok; simp [ok]
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,tail,rfl⟩ := ok
    simp [ih tail]

private theorem mapM_total {f : α → Option β} {g : α → β} {as : Array α}
    (same : ∀ a ∈ as, f a = some (g a)) : as.mapM f = some (as.map g) := by
  have go (xs : List α) (h : ∀ x ∈ xs, f x = some (g x)) :
      xs.mapM f = some (xs.map g) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.forall_mem_cons] at h
      simp [List.mapM_cons,h.1,ih h.2]
  have h := go as.toList (by simpa using same)
  rw [← Array.toList_mapM, ← Array.toList_map] at h
  obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp h
  exact (Array.toList_inj.mp eq) ▸ hit

-- Accepted full records can be read back without a separate assumption
-- that recovery succeeded. The original tuple, when replayed through
-- the actual producer, regenerates the complete private input prefix.
private theorem readback {d : Problem} {full}
    (ok : check d.ring full = true) :
    ∃ answer, recover d full = some answer ∧ Statement d.query answer ∧
      inputs d answer = some (full.take (d.plan.slots.count none)) := by
  obtain ⟨s,allocated,nodes,literals,gates⟩ := d.generated
  obtain ⟨xs,bind,fit,pass⟩ := SignedPlan.accepted d.wellFormed ok
  let v := Signed.decode d.plan.k ∘ values xs
  have facts := allocation_sound d.scope
  rw [allocated] at facts
  obtain ⟨good,inside,vars,solve⟩ := facts
  have sat : Satisfies s v := by
    refine ⟨?_,fun g h => pass g (by simpa [← gates] using h)⟩
    intro i z hit
    obtain ⟨fixed,range⟩ := literal literals (i:=i) (z:=z) (by simpa using hit)
    exact (congrArg (Signed.decode d.plan.k) (Scalar.constant bind fixed)).trans
      (Signed.roundtrip range).2
  refine ⟨d.refs.map v,?_,solve v sat,?_⟩
  · unfold recover
    rw [fill_iff.mpr bind]
    simp only [Option.bind_eq_bind,Option.bind_some]
    apply mapM_total
    intro i hi
    have width : s.nodes.size = xs.length := by
      simpa [bind.width] using length_of_mapM literals
    have lt := inside i hi
    rw [width] at lt
    simp [v,values,lt]
  · apply inputs_exact bind fit (by rwa [nodes])
    intro i w hit
    rw [nodes] at hit
    have prior := good.order hit
    have eq := good.eval (good.index.mpr hit) sat
    cases w with
    | arg j =>
      change (d.refs.map v)[j]? = some (v i)
      rw [Array.getElem?_map,vars _ _ hit,Option.map_some]
    | lit => exact eq
    | bin => exact ⟨prior.1,prior.2,eq⟩

theorem recovered {d : Problem} {full answer}
    (ok : check d.ring full = true) (read : recover d full = some answer) :
    Statement d.query answer := by
  obtain ⟨_,found,valid,_⟩ := readback ok
  exact Option.some.inj (found.symm.trans read) ▸ valid

def build (d : Problem) (answer : Array Int) : Option (List Nat) := do
  let initial ← inputs d answer
  let extended ← SignedPlan.expand d.plan initial
  let full ← Compare.expand (SignedPlan.compile d.plan) extended
  guard (recover d full = some answer)
  return full

def planText (width source : String) : Option String := do
  return Compare.render (← problem width source).ring

def valuesText (width source answer : String) : Option String := do
  let d ← problem width source
  let [line] := TextRecord.lines answer | failure
  let "$values" :: args := line.splitOn " " | failure
  let full ← build d (← args.mapM integer).toArray
  return Compare.words full ++ "\n"

def link (width source ring record : String) : Option (Problem × Array Int) := do
  let d ← problem width source
  guard (TextRecord.decodePlan ring = some d.ring)
  let full ← Boundary.record d.ring record
  guard (check d.ring full)
  let a ← recover d full
  return (d,a)

def certificate (q : Query) (a : Array Int) :=
  "%check decide : (" ++ String.intercalate " " (q.name :: a.toList.map toString) ++ ")."

def validate (width source ring record : String) : Option String := do
  let (d,a) ← link width source ring record
  return certificate d.query a

def Accepted (d : Problem) (a : Array Int) (full : List Nat) : Prop :=
  Statement d.query a ∧ recover d full = some a ∧ check d.ring full = true

theorem build_ok {d a full} (ok : build d a = some full) : Accepted d a full := by
  simp [build,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨_,_,middle,_,h,read⟩ := ok
  obtain ⟨_,ready,positive,valid,eq⟩ := Compare.expand_iff.mp h
  have pass := (Compare.compile_iff ready positive _).mpr ⟨valid,rfl⟩
  rw [← eq] at pass
  exact ⟨recovered pass read,read,pass⟩

-- The witness is the whole tuple, including pins and hidden coordinates.
-- Two identical projections need not have the same record.
theorem roundtrip {d : Problem} {full} (ok : check d.ring full = true) :
    ∃ a, recover d full = some a ∧ build d a = some full := by
  obtain ⟨a,read,_,input⟩ := readback ok
  obtain ⟨_,middle,expanded⟩ := (SignedPlan.ring_iff d.wellFormed).mp ok
  exact ⟨a,read,by simp [build,input,middle,expanded,read,guard]⟩

theorem build_iff {d a full} :
    build d a = some full ↔ check d.ring full = true ∧ recover d full = some a := by
  constructor
  · intro h
    have valid := build_ok h
    exact ⟨valid.2.2,valid.2.1⟩
  · rintro ⟨ok,read⟩
    obtain ⟨_,hit,rebuilt⟩ := roundtrip ok
    exact Option.some.inj (hit.symm.trans read) ▸ rebuilt

-- For every tuple the record equations accept, the compact payload
-- must be precisely the packing of the producer's full assignment.
theorem compact_iff {d : Problem} {a data} :
    (∃ full, Boundary.reconstruct d.ring data = some full ∧
      check d.ring full = true ∧ recover d full = some a) ↔
    (do let full ← build d a
        let cells ← prepare d.ring full
        return Boundary.pack d.ring cells) = some data := by
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨full,decoded,ok,read⟩
    obtain ⟨cells,bind,scope,_⟩ := check_iff.mp ok
    have ready := prepare_iff.mpr (And.intro bind scope)
    exact ⟨full,build_iff.mpr ⟨ok,read⟩,cells,ready,
      ((Boundary.unique_payload ready ok data).mp decoded).symm⟩
  · rintro ⟨full,produced,cells,ready,rfl⟩
    have pair := build_iff.mp produced
    exact ⟨full,Boundary.roundtrip ready pair.1,pair⟩

-- At one width and source, a checked tuple, full record and compact
-- payload determine one another. Projecting away coordinates can of
-- course identify different tuples.
theorem unique {d : Problem} {a b left right x y}
    (first : Accepted d a left) (second : Accepted d b right)
    (lx : Boundary.reconstruct d.ring x = some left)
    (ry : Boundary.reconstruct d.ring y = some right) :
    (a = b ↔ left = right) ∧ (left = right ↔ x = y) := by
  have made {answer full} (h : Accepted d answer full) :=
    build_iff.mpr ⟨h.2.2,h.2.1⟩
  have same : a = b ↔ left = right := by
    constructor
    · rintro rfl
      exact Option.some.inj ((made first).symm.trans (made second))
    · rintro rfl
      exact Option.some.inj (first.2.1.symm.trans second.2.1)
  refine ⟨same,?_,?_⟩
  · intro eq
    obtain rfl := same.mpr eq
    have h := compact_iff.mp ⟨left,lx,first.2.2,first.2.1⟩
    have g := compact_iff.mp ⟨right,ry,second.2.2,second.2.1⟩
    exact Option.some.inj (h.symm.trans g)
  · rintro rfl
    exact Option.some.inj (lx.symm.trans ry)

-- The producer computes all wire values, including the nonlinear ones.
-- A missing argument cannot be silently dropped because recovery must
-- return exactly the supplied tuple.
theorem build_eq (d : Problem) (answer : Array Int) :
    build d answer = (do
      let initial ← inputs d answer
      guard (Statement d.query answer)
      let extended ← SignedPlan.expand d.plan initial
      let full ← Compare.expand (SignedPlan.compile d.plan) extended
      guard (recover d full = some answer)
      return full) := by
  by_cases h : Statement d.query answer
  · simp [build,guard,h]
  · have reject : build d answer = none := by
      cases eq : build d answer with
      | none => rfl
      | some x => exact (h (build_ok eq).1).elim
    simp [reject,guard,h]
    cases inputs d answer <;> rfl

theorem signed_valid {d a full} (ok : Accepted d a full) :
    SignedPlan.valid d.plan (full.take (d.plan.slots.count none)) := by
  obtain ⟨_,h,_⟩ := (SignedPlan.ring_iff d.wellFormed).mp ok.2.2
  obtain ⟨xs,binding,fit,gates,_⟩ := (SignedPlan.expand_iff d.wellFormed).mp h
  exact ⟨xs,binding,fit,gates⟩

theorem link_iff {width source ring record d a} :
    link width source ring record = some (d,a) ↔
    problem width source = some d ∧ TextRecord.decodePlan ring = some d.ring ∧
      ∃ full, Boundary.record d.ring record = some full ∧ Accepted d a full := by
  simp [link,Option.bind_eq_some_iff,guard,Accepted]
  constructor
  · rintro ⟨_,src,plan,full,record,pass,read,rfl⟩
    exact ⟨src,plan,full,record,recovered pass read,read,pass⟩
  · grind

-- Even an externally supplied record is in the image of the same
-- source-level producer. The two auxiliary expansions are forced.
theorem link_build_iff {width source ring record d a} :
    link width source ring record = some (d,a) ↔
    problem width source = some d ∧ TextRecord.decodePlan ring = some d.ring ∧
      ∃ full, Boundary.record d.ring record = some full ∧ build d a = some full := by
  rw [link_iff]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => ?_
  exact ⟨fun h => build_iff.mpr ⟨h.2.2,h.2.1⟩,build_ok⟩

theorem link_eq (width source ring record : String) :
    link width source ring record = (do
      let d ← problem width source
      guard (TextRecord.decodePlan ring = some d.ring)
      let full ← Boundary.record d.ring record
      guard (check d.ring full)
      let a ← recover d full
      guard (Statement d.query a)
      return (d,a)) := by
  apply Option.ext
  rintro ⟨d,a⟩
  rw [link_iff]
  simp [Option.bind_eq_some_iff,guard,Accepted]
  grind

theorem text_evidence {width source ring record out}
    (ok : validate width source ring record = some out) :
    ∃ d a full, problem width source = some d ∧
      parse source = some d.query ∧ TextRecord.number width = some d.plan.width ∧
      TextRecord.decodePlan ring = some d.ring ∧ Boundary.record d.ring record = some full ∧
      check d.ring full = true ∧ SignedPlan.valid d.plan (full.take (d.plan.slots.count none)) ∧
      recover d full = some a ∧ build d a = some full ∧ Statement d.query a ∧
      out = certificate d.query a := by
  simp [validate,Option.bind_eq_some_iff] at ok
  obtain ⟨d,a,pass,rfl⟩ := ok
  obtain ⟨src,wire,full,input,h⟩ := link_iff.mp pass
  obtain ⟨parsed,size,_⟩ := problem_ok src
  exact ⟨d,a,full,src,parsed,size,wire,input,h.2.2,signed_valid h,h.2.1,
    build_iff.mpr ⟨h.2.2,h.2.1⟩,h.1,rfl⟩

#print axioms problem_ok
#print axioms recovered
#print axioms roundtrip
#print axioms build_iff
#print axioms compact_iff
#print axioms unique
#print axioms link_build_iff
#print axioms build_eq
#print axioms link_eq
#print axioms build_ok
#print axioms signed_valid
#print axioms link_iff
#print axioms text_evidence

end No.SignedText

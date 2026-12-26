import SignedQuery
import DecimalText
import SignedPlan
import CompareText

/- Compile the signed relation by interning pure nodes. Recover every
   source argument in order, including repeated coordinates and pins. -/
namespace No.SignedText
open Record

-- The range condition is stated entirely on decoded source syntax.
-- k counts the magnitude bits. A wide child cannot be hidden by a
-- cancellation at its parent. A pin or unused argument must also fit.
def Expr.Fits (k : Nat) (a : Array Int) : Expr → Prop
  | .arg i => Signed.Fits k (a[i]?.getD 0)
  | .lit z => Signed.Fits k z
  | .bin op x y => x.Fits k a ∧ y.Fits k a ∧ Signed.Fits k (op.eval (x.eval a) (y.eval a))

def Fits (k : Nat) (q : Query) (a : Array Int) :=
  (∀ x ∈ a, Signed.Fits k x) ∧
    ∀ t ∈ q.atoms, t.left.Fits k a ∧ t.right.Fits k a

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

-- Reuse a commuted arithmetic result without reordering the first
-- occurrence. Subtraction, query rows and casts keep their direction.
private def binary (op : Op) (x y : Nat) : StateM Builder Nat := fun s =>
  match if op = .sub then none else s.memo[Wire.bin op y x]? with
  | some i => (i,s)
  | none => put (.bin op x y) s

private def lower (refs : Array Nat) : Expr → StateM Builder Nat
  | .arg i => pure (refs[i]?.getD 0)
  | .lit z => put (.lit z)
  | .bin op x y => do binary op (← lower refs x) (← lower refs y)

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

def comparisonGate (t : Atom) (x y : Nat) :=
  if t.less then
    if t.negated then Gate.le y x else Gate.lt x y
  else if t.negated then Gate.eq x y else Gate.ne x y

-- A common signed offset cancels from a difference. A reflection
-- reverses its direction. The arithmetic nodes stay in the graph so
-- both intermediate widths are still checked at the original addresses.
private inductive Offset where
  | plus (k : Nat)
  | minus (k : Nat)
  | fromBase (k : Nat)
  deriving DecidableEq

private def Offset.eval (v : Nat → Int) (x : Nat) : Offset → Int
  | .plus k => v k + v x
  | .minus k => v x - v k
  | .fromBase k => v k - v x

private def Offset.order (x y : Nat) : Offset → Nat × Nat
  | .fromBase _ => (y,x)
  | _ => (x,y)

private def views (s : Builder) (i : Nat) : List (Offset × Nat) :=
  match s.nodes[i]? with
  | some (.bin .add x y) => [(.plus x,y),(.plus y,x)]
  | some (.bin .sub x y) => [(.fromBase x,y),(.minus y,x)]
  | _ => []

private def common (s : Builder) (x y : Nat) :=
  (views s x).findSome? fun (k,a) =>
    ((views s y).lookup k).map fun b => k.order a b

private def operands (s : Builder) (x y : Nat) := (common s x y).getD (x,y)

private def comparison (s : Builder) (t : Atom) (x y : Nat) :=
  let (a,b) := operands s x y
  comparisonGate t a b

private def addAtom (refs : Array Nat) (s : Builder) (t : Atom) : Builder :=
  let (x,u) := (lower refs t.left).run s
  let (y,v) := (lower refs t.right).run u
  { v with gates := v.gates.push (comparison v t x y) }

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

private def Reads (answer : Array Int) (v : Nat → Int) (i : Nat) : Wire → Prop
  | .arg j => answer[j]? = some (v i)
  | .lit x => v i = x
  | .bin op x y => x < i ∧ y < i ∧ v i = op.eval (v x) (v y)

-- The checked prefix is the random-access environment for the next
-- operation. Literals extend that environment but emit no payload.
private def Trace (s : Builder) (a : Array Int) (v : Nat → Int) :=
  ∀ {i : Nat} {w : Wire}, s.nodes[i]? = some w → Reads a v i w

private def Bounded (s : Builder) (k : Nat) (v : Nat → Int) :=
  ∀ i, i < s.nodes.size → Signed.Fits k (v i)

private structure Correct (q : Query) (s : Builder) : Prop where
  index : ∀ {w : Wire} {i : Nat}, s.memo[w]? = some i ↔ s.nodes[i]? = some w
  order : ∀ {i : Nat} {w : Wire}, s.nodes[i]? = some w → Available q i w
  eval : ∀ {w : Wire} {i : Nat}, s.memo[w]? = some i → ∀ {v}, Satisfies s v → Means v i w
  realize : ∀ {a v k}, Statement q a → Fits k q a → Trace s a v → Satisfies s v ∧ Bounded s k v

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

private theorem Extension.trace {q s t a v} (ext : Extension q s t)
    (good : Correct q s) (h : Trace t a v) : Trace s a v :=
  fun hit => h (ext.good.index.mp (ext.lookup (good.index.mpr hit)))

private theorem Extension.limit {q s t k v} (ext : Extension q s t)
    (bound : Bounded t k v) : Bounded s k v :=
  fun i hi => bound i (Nat.lt_of_lt_of_le hi ext.grows)

private theorem emit_gate {q s} (good : Correct q s) (g : Gate)
    (valid : ∀ {a v}, Statement q a → Trace s a v → Satisfies s v → SignedPlan.holds v g) :
    Extension q s { s with gates := s.gates.push g } :=
  let old : ∀ {v}, Satisfies { s with gates := s.gates.push g } v → Satisfies s v :=
    fun h => ⟨h.1,fun x hx => h.2 x (Array.mem_push_of_mem _ hx)⟩
  ⟨fun h => h,fun h => old h,Nat.le_refl _,good.index,good.order,
    fun {_ _} h {_} hv => good.eval h (old hv),by
      intro a v k stmt fits run
      obtain ⟨sat,size⟩ := good.realize stmt fits run
      refine ⟨⟨sat.1,?_⟩,size⟩
      intro w h
      rcases Array.mem_push.mp h with hit | rfl
      · exact sat.2 w hit
      · exact valid stmt run sat⟩

private theorem intern {q s} (good : Correct q s) (w : Wire)
    (ready : Available q s.nodes.size w)
    (width : ∀ {a v k}, Statement q a → Fits k q a → Trace s a v → Satisfies s v →
      Reads a v s.nodes.size w → Signed.Fits k (v s.nodes.size)) :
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
    refine ⟨⟨?_,fun h => old h,by simp [t,Builder.add],?_,?_,?_,?_⟩,by simp [t,Builder.add]⟩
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

    · intro a v bits stmt fits run
      have earlier : Trace s a v := by
        intro i x found
        apply run
        have hi := (Array.getElem?_eq_some_iff.mp found).choose
        simp [t,Builder.add,Array.getElem?_push,Nat.ne_of_lt hi,found]
      have now : Reads a v s.nodes.size w := run (by simp [t,Builder.add])
      obtain ⟨sat,limit⟩ := good.realize stmt fits earlier
      refine ⟨⟨fun i z h => run h,?_⟩,?_⟩
      · intro g mem
        cases w with
        | bin op x y =>
          obtain ⟨_,_,eq⟩ := now
          cases op <;> rcases Array.mem_push.mp mem with hit | rfl <;>
            first | exact sat.2 _ hit | exact eq.symm | exact (SignedPlan.sub_iff ..).mpr eq.symm
        | _ => exact sat.2 g mem
      · intro i hi
        simp [t,Builder.add] at hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
        · exact limit i lt
        · exact width stmt fits earlier sat now

private theorem binary_ok {q s} (good : Correct q s) (op : Op) (x y : Nat)
    (ready : x < s.nodes.size ∧ y < s.nodes.size)
    (width : ∀ {a v k}, Statement q a → Fits k q a → Trace s a v → Satisfies s v →
      Reads a v s.nodes.size (.bin op x y) → Signed.Fits k (v s.nodes.size)) :
    let (i,t) := (binary op x y).run s
    Extension q s t ∧ i < t.nodes.size ∧ ∀ v, Satisfies t v → v i = op.eval (v x) (v y) := by
  cases hit : (if op = .sub then none else s.memo[Wire.bin op y x]?) with
  | some i =>
    simp only [binary,StateT.run,hit]
    split at hit
    · contradiction
    · refine ⟨good.same,good.below hit,?_⟩
      intro v sat
      have eq : v i = op.eval (v y) (v x) := good.eval hit sat
      rw [eq]
      cases op with
      | sub => contradiction
      | add => exact Int.add_comm ..
      | mul => exact Int.mul_comm ..
  | none =>
    simp only [binary,StateT.run,hit]
    have h := intern good (.bin op x y) ready width
    exact ⟨h.1,h.1.good.below h.2,fun v sat => h.1.good.eval h.2 sat⟩

private def Agrees (q : Query) (s : Builder) (refs : Array Nat) :=
  ∀ {a v}, Statement q a → Trace s a v → refs.map v = a

private theorem Extension.agrees {q s t refs} (ext : Extension q s t) (good : Correct q s)
    (a : Agrees q s refs) : Agrees q t refs :=
  fun stmt h => a stmt (ext.trace good h)

private def Inside (refs : Array Nat) (s : Builder) := ∀ i ∈ refs, i < s.nodes.size

private theorem Extension.retain {q s t refs} (a : Extension q s t) (valid : Inside refs s) :
    Inside refs t := fun _ h => Nat.lt_of_lt_of_le (valid _ h) a.grows

private theorem lower_sound {q s} (good : Correct q s) {refs : Array Nat}
    (valid : Inside refs s) (same : Agrees q s refs) (e : Expr) (ok : e.Scoped refs.size)
    (width : ∀ {k a}, Fits k q a → e.Fits k a) :
    let (i,t) := (lower refs e).run s
    Extension q s t ∧ i < t.nodes.size ∧ ∀ v, Satisfies t v →
      v i = e.eval (refs.map v) ∧ ∀ k, Bounded t k v → e.Fits k (refs.map v) := by
  induction e generalizing s with
  | arg i =>
    have lim : i < refs.size := ok
    refine ⟨good.same,valid _ ?_,?_⟩
    · simp [lim]
    · intro v _
      simp [Expr.eval,Expr.Fits,lim]
      exact fun bits bounded => bounded _ (valid _ (Array.getElem_mem lim))
  | lit z =>
    have h := intern good (.lit z) trivial (by
      intro a v k _ fits _ _ now
      rw [show v _ = z from now]
      exact width fits)
    refine ⟨h.1,h.1.good.below h.2,?_⟩
    intro v hs
    have eq : v _ = z := h.1.good.eval h.2 hs
    exact ⟨eq,fun k lim => eq ▸ lim _ (h.1.good.below h.2)⟩
  | bin op x y hx hy =>
    have a := hx good valid same ok.1 (fun h => (width h).1)
    have b := hy a.1.good (a.1.retain valid) (a.1.agrees good same) ok.2 (fun h => (width h).2.1)
    have ab := a.1.trans b.1
    have c := binary_ok b.1.good op ((lower refs x).run s).1
        ((lower refs y).run ((lower refs x).run s).2).1
      ⟨Nat.lt_of_lt_of_le a.2.1 b.1.grows,b.2.1⟩ (by
        intro answer v k stmt fits trace sat step
        obtain ⟨_,_,eq⟩ := step
        have ax := (a.2.2 v (b.1.back sat)).1
        have by' := (b.2.2 v sat).1
        rw [eq]
        have value := (width fits).2.2
        rw [← ab.agrees good same stmt trace,← ax,← by'] at value
        exact value)
    refine ⟨ab.trans c.1,c.2.1,?_⟩
    intro v hs
    have ax := a.2.2 v (b.1.back (c.1.back hs))
    have by' := b.2.2 v (c.1.back hs)
    constructor
    · rw [Expr.eval,← ax.1,← by'.1]
      exact c.2.2 v hs
    intro k lim
    refine ⟨ax.2 k (b.1.limit (c.1.limit lim)),by'.2 k (c.1.limit lim),?_⟩
    rw [← ax.1,← by'.1]
    have h := lim _ c.2.1
    exact (show v _ = _ from c.2.2 v hs) ▸ h

private theorem view_value {q s v} (ok : Correct q s) (sat : Satisfies s v)
    {i k x} (hit : (k,x) ∈ views s i) : v i = k.eval v x := by
  cases found : s.nodes[i]? with
  | none => simp [views,found] at hit
  | some w =>
    have eq := ok.eval (ok.index.mpr found) sat
    cases w with
    | bin op a b =>
      cases op <;> simp [views,found] at hit
      all_goals
        rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
          simp [Offset.eval,Means,Op.eval] at eq ⊢ <;> omega
    | _ => simp [views,found] at hit

-- Transport the entire comparison, including negated order and
-- disequality, using just the difference of the signed endpoints.
theorem comparison_transport (t : Atom) (v : Nat → Int) {i j x y}
    (diff : v i - v j = v x - v y) :
    SignedPlan.holds v (comparisonGate t i j) ↔ SignedPlan.holds v (comparisonGate t x y) := by
  cases ht : t.less <;> cases hn : t.negated <;>
    simp [comparisonGate,SignedPlan.holds,ht,hn] <;> omega

private theorem comparison_iff {q s v} (ok : Correct q s) (sat : Satisfies s v)
    (t : Atom) (x y : Nat) :
    SignedPlan.holds v (comparison s t x y) ↔ SignedPlan.holds v (comparisonGate t x y) := by
  have diff : v (operands s x y).1 - v (operands s x y).2 = v x - v y := by
    unfold operands
    cases found : common s x y with
    | none => rfl
    | some pair =>
      unfold common at found
      obtain ⟨_,⟨k,a⟩,_,left,matchAt,_⟩ := List.findSome?_eq_some_iff.mp found
      obtain ⟨b,right,rfl⟩ := Option.map_eq_some_iff.mp matchAt
      obtain ⟨_,_,right,_⟩ := List.lookup_eq_some_iff.mp right
      have lhs := view_value ok sat (i:=x) (k:=k) (x:=a) (by simp [left])
      have rhs := view_value ok sat (i:=y) (k:=k) (x:=b) (by simp [right])
      cases k <;> simp [Offset.eval,Offset.order] at lhs rhs ⊢ <;> omega
  exact comparison_transport t v diff

private theorem constrain {q s} (good : Correct q s) {refs : Array Nat} {t : Atom}
    (valid : Inside refs s) (same : Agrees q s refs) (member : t ∈ q.atoms)
    (ok : t.left.Scoped refs.size ∧ t.right.Scoped refs.size) :
    let u := addAtom refs s t
    Extension q s u ∧ ∀ v, Satisfies u v → t.holds (refs.map v) ∧
      ∀ k, Bounded u k v → t.left.Fits k (refs.map v) ∧ t.right.Fits k (refs.map v) := by
  have a := lower_sound good valid same t.left ok.1 (fun fits => (fits.2 _ member).1)
  have b := lower_sound a.1.good (a.1.retain valid) (a.1.agrees good same)
    t.right ok.2 (fun fits => (fits.2 _ member).2)
  let x := ((lower refs t.left).run s).1
  let u := ((lower refs t.left).run s).2
  let y := ((lower refs t.right).run u).1
  let r := ((lower refs t.right).run u).2
  have iff' (v) (sat : Satisfies r v) :
      SignedPlan.holds v (comparison r t x y) ↔ t.holds (refs.map v) := by
    rw [comparison_iff (s:=r) b.1.good sat t x y]
    rw [Atom.holds,← (a.2.2 _ (b.1.back sat)).1,← (b.2.2 _ sat).1]
    cases ht : t.less <;> cases hn : t.negated <;>
      simp [comparisonGate,ht,hn,SignedPlan.holds,x,y,u,StateT.run] <;> omega
  have ab := a.1.trans b.1
  have c := emit_gate b.1.good (comparison r t x y) (by
    intro answer v stmt trace sat
    apply (iff' v sat).mpr
    rw [ab.agrees good same stmt trace]
    exact stmt.2.2 _ member)
  refine ⟨ab.trans c,?_⟩
  intro v hs
  have g := hs.2 (comparison r t x y) (Array.mem_push.mpr (.inr rfl))
  refine ⟨(iff' v (c.back hs)).mp g,?_⟩
  intro k lim
  exact ⟨(a.2.2 _ (b.1.back (c.back hs))).2 k (b.1.limit (c.limit lim)),
    (b.2.2 _ (c.back hs)).2 k (c.limit lim)⟩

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
    (valid : Inside refs s) (same : Agrees q s refs) (ts : Array Atom)
    (fromQ : ∀ t ∈ ts, t ∈ q.atoms)
    (scope : ∀ t ∈ ts, t.left.Scoped refs.size ∧ t.right.Scoped refs.size) :
    let u := ts.foldl (addAtom refs) s
    Extension q s u ∧ ∀ v, Satisfies u v → ∀ t ∈ ts, t.holds (refs.map v) ∧
      ∀ k, Bounded u k v → t.left.Fits k (refs.map v) ∧ t.right.Fits k (refs.map v) := by
  induction ts using arrayPush with
  | empty =>
    rw [Array.foldl_empty]
    exact ⟨good.same,by simp⟩
  | step ts a ih =>
    simp only [Array.mem_push] at fromQ scope
    rw [Array.foldl_push]
    have h := ih (fun t ht => fromQ t (Or.inl ht)) (fun t ht => scope t (Or.inl ht))
    have g := constrain h.1.good (h.1.retain valid) (h.1.agrees good same)
      (fromQ a (Or.inr rfl)) (scope a (Or.inr rfl))
    refine ⟨h.1.trans g.1,?_⟩
    intro v hs t ht
    rcases Array.mem_push.mp ht with prior | rfl
    · have keep := h.2 v (g.1.back hs) t prior
      exact ⟨keep.1,fun k lim => keep.2 k (g.1.limit lim)⟩
    · exact g.2 v hs

private theorem argument {q : Query} {a : Array Int} {arg : Arg} {i : Nat} {v : Nat → Int} {j}
    (hit : q.args[i]? = some arg) (stmt : Statement q a)
    (read : Reads a v j (key arg)) : a[i]? = some (v j) ∧ (arg.natural = true → 0 ≤ v j) := by
  have hi := (Array.getElem?_eq_some_iff.mp hit).choose
  rw [stmt.1] at hi
  have mem : (arg,a[i]) ∈ q.args.zip a :=
    Array.mem_iff_getElem?.mpr ⟨i,Array.getElem?_zip_eq_some.mpr ⟨hit,Array.getElem?_eq_getElem hi⟩⟩
  obtain ⟨nonneg,origin,pin⟩ := stmt.2.1 _ mem
  dsimp only at nonneg origin pin
  have eq : v j = a[i] := by
    rcases pin with free | fixed
    · simp [key,free,Reads,origin] at read
      exact read.symm
    · simpa [key,fixed,Reads] using read
  rw [eq]
  exact ⟨Array.getElem?_eq_getElem hi,nonneg⟩

private def Selected (s : Builder) (a : Arg) (i : Nat) :=
  s.memo[key a]? = some i ∧ ∀ v, Satisfies s v → a.natural = true → 0 ≤ v i

private theorem addArg_ok {q s} (good : Correct q s) (a : Arg) (refs : Array Nat)
    (member : a ∈ q.args) (ready : Available q s.nodes.size (key a)) :
    let (rs,t) := (addArg refs a).run s
    Extension q s t ∧ ∃ i, rs = refs.push i ∧ Selected t a i := by
  obtain ⟨idx,hit⟩ := Array.mem_iff_getElem?.mp member
  have h := intern good (key a) ready (by
    intro answer v k stmt fit _ _ read
    exact fit.1 _ (Array.mem_iff_getElem?.mpr ⟨idx,(argument hit stmt read).1⟩))
  let i := ((put (key a)).run s).1
  let t := ((put (key a)).run s).2
  cases hn : a.natural
  · simp only [addArg,hn, Bool.false_eq_true, ↓reduceIte]
    exact ⟨h.1,i,rfl,h.2,fun _ _ h' => nomatch (hn.symm.trans h')⟩
  · simp only [addArg,hn, ↓reduceIte]
    have z := intern h.1.good (.lit 0) trivial (by
      intro answer v k _ _ _ _ read
      have pos := Nat.two_pow_pos k
      rw [show v _ = 0 from read]
      unfold Signed.Fits Signed.bias
      omega)
    let j := ((put (.lit 0)).run t).1
    have k := emit_gate z.1.good (.le j i) (by
      intro answer v stmt trace sat
      have read := trace (z.1.good.index.mp (z.1.lookup h.2))
      have eq : v j = 0 := z.1.good.eval z.2 sat
      exact show v j ≤ v i from eq.symm ▸ (argument hit stmt read).2 hn)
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
    exact ⟨⟨by simp,by simp,by simp,by simp [Satisfies,Bounded]⟩,rfl,by simp⟩
  | step args a ih =>
    rw [Array.foldlM_push,StateT.run_bind]
    generalize (args.foldlM addArg #[]).run {} = p at *
    obtain ⟨refs,s⟩ := p
    obtain ⟨good,len,all⟩ := ih (fun x h => inQuery x (Array.mem_push_of_mem a h))
    have h := addArg_ok good a refs (inQuery _ (by simp)) (by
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
      Agrees q s refs ∧ ∀ v, Satisfies s v → Statement q (refs.map v) ∧
        ∀ k, Bounded s k v → Fits k q (refs.map v) := by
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
  have same : Agrees q s refs := by
    intro answer v stmt run
    apply Array.ext_getElem?
    intro i
    by_cases hi : i < q.args.size
    · have hit := Array.getElem?_eq_getElem hi
      obtain ⟨j,ref,stored,_⟩ := all i _ hit
      rw [Array.getElem?_map,ref,Option.map_some]
      exact (argument hit stmt (run (good.index.mp stored))).1.symm
    · simp [len,← stmt.1,hi]
  have emit := atoms_ok good valid same q.atoms (fun _ h => h) (by rw [len]; exact scope.terms)
  refine ⟨emit.1.good,emit.1.retain valid,?_,emit.1.agrees good same,?_⟩
  · intro i a hit
    obtain ⟨b,pos,var⟩ := emit.1.good.order hit
    obtain ⟨k,origin,stored,_⟩ := all _ _ pos
    rw [var] at stored
    exact Option.some.inj ((emit.1.lookup stored).symm.trans (emit.1.good.index.mpr hit)) ▸ origin
  intro v ok
  refine ⟨⟨by simp [len],?_,fun t h => (emit.2 v ok t h).1⟩,?_⟩
  · intro pair mem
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
  · intro k lim
    refine ⟨?_,fun t h => (emit.2 v ok t h).2 k lim⟩
    intro x hit
    obtain ⟨i,mem,rfl⟩ := Array.mem_map.mp hit
    exact lim i (emit.1.retain valid i mem)

private def encode (k : Nat) (x : Int) : Option Nat := do
  guard (-(Signed.bias k : Int) ≤ x ∧ x < (Signed.bias k : Int))
  return Signed.encode k x

private def slot (k : Nat) : Wire → Option (Option Nat)
  | .lit x => some <$> encode k x
  | _ => some none

-- These proof fields are erased. They tie the concrete wires and gates
-- to this query without replaying allocation in either direction.
structure Problem where
  call : Application
  query : Query
  source : query = call.query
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
  match hs : Application.parse source with
  | none => failure
  | some call =>
    let q := call.query
    let built := allocate q
    let refs := built.1
    let s := built.2
    match hb : s.nodes.toList.mapM (slot (bits-1)) with
    | none => failure
    | some slots =>
      let p : SignedPlan.Plan := ⟨bits,slots,s.gates.toList⟩
      if h : p.WellFormed then
        guard (Compare.supported (SignedPlan.compile p))
        return ⟨call,q,rfl,p,h,s.nodes,refs,Application.wellScoped (Application.legal hs).2,
          ⟨s,rfl,rfl,hb,rfl⟩⟩
      else failure

def Problem.ring (d : Problem) := Compare.compile (SignedPlan.compile d.plan)

-- Plan construction does not take a witness. Pin the width as well as
-- the query, and ensure the wire file is understood by the record reader.
theorem problem_ok {width source d} (ok : problem width source = some d) :
    Application.parse source = some d.call ∧ TextRecord.number width = some d.plan.width ∧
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

-- The first display coordinates are followed by the hidden operands.
-- Keep the wire table private and expose only a checked lookup.
def Problem.reference (d : Problem) (i : Nat) := d.refs[i]?

theorem shown_reference {d : Problem} {full ws a} {i j : Nat}
    (prepared : prepare (SignedPlan.compile d.plan) full = some ws)
    (found : recover d full = some a) (visible : i < d.call.arity)
    (ref : d.reference i = some j) :
    (d.call.shown a)[i]? = some (Signed.decode d.plan.k (values ws j)) := by
  obtain ⟨s,allocated,_,literals,_⟩ := d.generated
  have scope := allocation_sound d.scope
  rw [allocated] at scope
  have inside : Inside d.refs s := scope.2.1
  have width : s.nodes.size = d.plan.slots.length := by simpa using length_of_mapM literals
  have binding := Compare.take_binding (slots:=d.plan.slots) (prepare_iff.mp prepared).1
  let v := Signed.decode d.plan.k ∘ values ws
  have same : recover d full = some (d.refs.map v) := by
    unfold recover
    rw [fill_iff.mpr binding]
    simp only [Option.bind_eq_bind,Option.bind_some]
    apply mapM_total
    intro k mem
    have lt := inside k mem
    rw [width] at lt
    have live : k < ws.length := by
      rw [(prepare_iff.mp prepared).1.width]
      simp only [SignedPlan.compile,List.length_append]
      omega
    simp [v,values,lt,live]
  obtain rfl := Option.some.inj (found.symm.trans same)
  have idx : d.refs[i]? = some j := ref
  have lt : i < d.refs.size := (Array.getElem?_eq_some_iff.mp idx).choose
  rw [Application.shown,Array.getElem?_extract,Array.size_map,Nat.sub_zero,
    if_pos (Nat.lt_min.mpr ⟨visible,lt⟩),Nat.zero_add,Array.getElem?_map,idx]
  rfl

#print axioms shown_reference

-- Accepted full records can be read back without a separate assumption
-- that recovery succeeded. The original tuple, when replayed through
-- the actual producer, regenerates the complete private input prefix.
private theorem readback {d : Problem} {full}
    (ok : check d.ring full = true) :
    ∃ answer, recover d full = some answer ∧ Statement d.query answer ∧ Fits d.plan.k d.query answer ∧
      inputs d answer = some (full.take (d.plan.slots.count none)) := by
  obtain ⟨s,allocated,nodes,literals,gates⟩ := d.generated
  obtain ⟨xs,bind,fit,pass⟩ := SignedPlan.accepted d.wellFormed ok
  let v := Signed.decode d.plan.k ∘ values xs
  have facts := allocation_sound d.scope
  rw [allocated] at facts
  obtain ⟨good,inside,vars,_,solve⟩ := facts
  have sat : Satisfies s v := by
    refine ⟨?_,fun g h => pass g (by simpa [← gates] using h)⟩
    intro i z hit
    obtain ⟨fixed,range⟩ := literal literals (i:=i) (z:=z) (by simpa using hit)
    exact (congrArg (Signed.decode d.plan.k) (Scalar.constant bind fixed)).trans
      (Signed.roundtrip range).2
  refine ⟨d.refs.map v,?_,(solve v sat).1,(solve v sat).2 d.plan.k ?_,?_⟩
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
  · intro i hi
    have width : s.nodes.size = xs.length := by simpa [bind.width] using length_of_mapM literals
    rw [width] at hi
    simpa [v,values,hi] using (fit _ (List.getElem_mem hi)).1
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

def answerValues (d : Problem) (answer : String) : Option (List Nat) := do
  let [line] := TextRecord.lines answer | failure
  let "$values" :: args := line.splitOn " " | failure
  build d (← args.mapM integer).toArray

def valuesText (width source answer : String) : Option String := do
  let full ← answerValues (← problem width source) answer
  return Compare.words full ++ "\n"

def link (width source ring record : String) : Option (Problem × Array Int) := do
  let d ← problem width source
  guard (TextRecord.decodePlan ring = some d.ring)
  let full ← Boundary.record d.ring record
  guard (check d.ring full)
  let a ← recover d full
  return (d,a)

def shownText (d : Problem) (a : Array Int) :=
  "%check decide : (" ++ String.intercalate " "
    (d.query.name :: (d.call.shown a).toList.map DecimalText.signed) ++ ")"

def inputSuffix (d : Application) (a : Array Int) :=
  let hidden := d.hidden a
  if hidden.isEmpty then ""
  else "\n%inputs " ++ String.intercalate " " (hidden.toList.map DecimalText.signed)

def certificate (d : Problem) (a : Array Int) := shownText d a ++ inputSuffix d.call a

def validate (width source ring record : String) : Option String := do
  let (d,a) ← link width source ring record
  return certificate d a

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
  obtain ⟨a,read,_,_,input⟩ := readback ok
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

-- Evaluate in original wire order. This function is confined to the
-- proof of existence. Only earlier addresses occur at a binary node.
private noncomputable def computed (s : Builder) (a : Array Int) (i : Nat) : Int :=
  match s.nodes[i]? with
  | some (.lit x) => x
  | some (.arg j) => a[j]?.getD 0
  | some (.bin op x y) => op.eval
      (if _h : x < i then computed s a x else 0)
      (if _h : y < i then computed s a y else 0)
  | none => 0
termination_by i

private theorem trace_exists {s q a} (good : Correct q s) (stmt : Statement q a) :
    ∃ v, Trace s a v := by
  refine ⟨computed s a,?_⟩
  intro i w hit
  have before := good.order hit
  cases w with
  | arg j =>
    obtain ⟨b,pos,_⟩ := before
    have hi := (Array.getElem?_eq_some_iff.mp pos).choose
    rw [stmt.1] at hi
    rw [Reads,computed,hit]
    simp [hi]
  | lit x => rw [Reads,computed,hit]
  | bin op x y =>
    obtain ⟨hx,hy⟩ := before
    refine ⟨hx,hy,?_⟩
    rw [computed,hit]
    simp [hx,hy]

private theorem constant_wire {ns : List Wire} {k slots}
    (placed : ns.mapM (slot k) = some slots)
    {i n : Nat} (hit : slots[i]? = some (some n)) :
    ∃ x, ns[i]? = some (.lit x) ∧ Signed.Fits k x ∧ Signed.encode k x = n := by
  induction ns generalizing slots i with
  | nil => simp at placed; subst slots; simp at hit
  | cons w ns ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at placed
    obtain ⟨a,ha,rest,hr,rfl⟩ := placed
    cases i with
    | zero =>
      have e : a = some n := Option.some.inj hit
      subst a
      cases w <;> simp [slot,encode,Option.bind_eq_some_iff,guard] at ha
      exact ⟨_,rfl,ha⟩
    | succ i => exact ih hr hit

private theorem codes {slots : Slots} {v : Nat → Int} {k : Nat}
    (fit : ∀ i, i < slots.length → Signed.Fits k (v i))
    (fixed : ∀ (i n : Nat), slots[i]? = some (some n) → v i = Signed.decode k n ∧ n < 2^(k+1)) :
    ∃ words xs, Binds slots words xs ∧ (∀ u ∈ xs, u < 2^(k+1)) ∧
      ∀ i, i < slots.length → (Signed.decode k ∘ values xs) i = v i := by
  induction slots generalizing v with
  | nil => exact ⟨[],[],.nil,by simp,by simp⟩
  | cons s ss ih =>
    obtain ⟨words,xs,bound,range,atTail⟩ := ih (v := fun i => v (i+1))
      (fun i hi => fit _ (Nat.succ_lt_succ hi)) (fun i n h => fixed (i+1) n h)
    obtain ⟨u,data,bind,size,atHead⟩ : ∃ u data, Binds (s :: ss) data (u :: xs) ∧
        u < 2^(k+1) ∧ Signed.decode k u = v 0 := by
      cases s with
      | none => exact ⟨_,_,.variableSlot bound,Signed.roundtrip (fit 0 (by simp))⟩
      | some n =>
        obtain ⟨eq,lt⟩ := fixed 0 n rfl
        exact ⟨n,_,.constant bound,lt,eq.symm⟩
    refine ⟨data,_,bind,List.forall_mem_cons.mpr ⟨size,range⟩,?_⟩
    rintro (_|i) hi
    · simpa [values] using atHead
    · simpa [values] using atTail i (Nat.lt_of_succ_lt_succ hi)

-- This implication starts from the unencoded source and a width. No
-- accepted ring record, compiler trace or candidate wires are assumed.
theorem complete {d : Problem} {a : Array Int} (stmt : Statement d.query a)
    (fits : Fits d.plan.k d.query a) : ∃ full, build d a = some full := by
  obtain ⟨s,allocated,_,slots,gates⟩ := d.generated
  have facts := allocation_sound d.scope
  rw [allocated] at facts
  obtain ⟨good,inside,_,agrees,_⟩ := facts
  obtain ⟨v,run⟩ := trace_exists good stmt
  obtain ⟨sat,bounded⟩ := good.realize stmt fits run
  have size : s.nodes.size = d.plan.slots.length := by
    simpa using length_of_mapM slots
  have fixed (i n : Nat) (hit : d.plan.slots[i]? = some (some n)) :
      v i = Signed.decode d.plan.k n ∧ n < 2^(d.plan.k+1) := by
    obtain ⟨x,lit,range,rfl⟩ := constant_wire slots hit
    have eq := sat.1 i x (by simpa using lit)
    obtain ⟨lt,code⟩ := Signed.roundtrip range
    exact ⟨eq.trans code.symm,lt⟩
  obtain ⟨words,xs,bind,range,agree⟩ :=
    codes (fun i h => bounded i (by rwa [size])) fixed
  have width : d.plan.k+1 = d.plan.width := by
    have := d.wellFormed.1
    unfold SignedPlan.Plan.k
    omega
  have valid : SignedPlan.valid d.plan words := by
    refine ⟨xs,bind,by rwa [← width],?_⟩
    intro g mem
    have eq : ∀ i ∈ g.reads, (Signed.decode d.plan.k ∘ values xs) i = v i :=
      fun i h => agree i (d.wellFormed.2 g mem _ h)
    have holds := sat.2 g (by simpa [← gates] using mem)
    cases g <;> simp only [Gate.reads,List.forall_mem_cons,SignedPlan.holds] at eq holds ⊢ <;> grind
  obtain ⟨full,checked,first⟩ := SignedPlan.complete d.wellFormed valid
  refine ⟨full,build_iff.mpr ⟨checked,?_⟩⟩
  unfold recover
  rw [first,fill_iff.mpr bind,← agrees stmt run]
  simp only [Option.bind_eq_bind,Option.bind_some]
  apply mapM_total
  intro i hi
  have lt := inside i hi
  rw [size] at lt
  have index : i < xs.length := by rwa [bind.width]
  simp [← agree i lt,values,index]

theorem succeeds (d : Problem) (a : Array Int) :
    (build d a).isSome = true ↔ Statement d.query a ∧ Fits d.plan.k d.query a := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨full,ok⟩
    obtain ⟨pass,read⟩ := build_iff.mp ok
    obtain ⟨_,hit,stmt,fits,_⟩ := readback pass
    obtain rfl := Option.some.inj (hit.symm.trans read)
    exact ⟨stmt,fits⟩
  · exact fun h => complete h.1 h.2

-- For a decoded application, the criterion can also be given directly
-- in terms of executing its expressions on the supplied preimage.
theorem application_iff {width source d} (ok : problem width source = some d) (a : Array Int) :
    (build d a).isSome = true ↔ d.call.Realizes a ∧ Fits d.plan.k d.query a := by
  rw [succeeds]
  exact and_congr_left fun _ => by
    rw [d.source]
    exact Application.realizes_iff (problem_ok ok).1

#print axioms application_iff
#print axioms complete
#print axioms succeeds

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

-- The display and preimage together determine the checked payload.
-- In particular, different preimages for one display give different
-- payloads, even when the application itself is many-to-one.
theorem payload_iff {d : Problem} {a b left right x y}
    (first : Accepted d a left) (second : Accepted d b right)
    (lx : Boundary.reconstruct d.ring x = some left)
    (ry : Boundary.reconstruct d.ring y = some right) :
    x = y ↔ d.call.shown a = d.call.shown b ∧ d.call.hidden a = d.call.hidden b := by
  obtain ⟨full,compact⟩ := unique first second lx ry
  rw [← compact,← full]
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨shown,inputs⟩
    calc
      a = d.call.shown a ++ d.call.hidden a := (d.call.rejoin a).symm
      _ = d.call.shown b ++ d.call.hidden b := by rw [shown,inputs]
      _ = b := d.call.rejoin b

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
      Application.parse source = some d.call ∧ TextRecord.number width = some d.plan.width ∧
      TextRecord.decodePlan ring = some d.ring ∧ Boundary.record d.ring record = some full ∧
      check d.ring full = true ∧ SignedPlan.valid d.plan (full.take (d.plan.slots.count none)) ∧
      recover d full = some a ∧ build d a = some full ∧ Statement d.query a ∧
      d.call.Realizes a ∧ out = certificate d a := by
  simp [validate,Option.bind_eq_some_iff] at ok
  obtain ⟨d,a,pass,rfl⟩ := ok
  obtain ⟨src,wire,full,input,h⟩ := link_iff.mp pass
  obtain ⟨parsed,size,_⟩ := problem_ok src
  exact ⟨d,a,full,src,parsed,size,wire,input,h.2.2,signed_valid h,h.2.1,
    build_iff.mpr ⟨h.2.2,h.2.1⟩,h.1,(Application.realizes_iff parsed).mp (d.source ▸ h.1),rfl⟩

#print axioms comparison_transport
#print axioms problem_ok
#print axioms recovered
#print axioms roundtrip
#print axioms build_iff
#print axioms compact_iff
#print axioms unique
#print axioms payload_iff
#print axioms link_build_iff
#print axioms build_eq
#print axioms link_eq
#print axioms build_ok
#print axioms signed_valid
#print axioms link_iff
#print axioms text_evidence

end No.SignedText

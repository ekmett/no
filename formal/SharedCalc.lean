import SignedQuery

/- Forward evaluation of computed scalar query arguments. Values pair
   an integer with its natural-domain flag. One source definition can
   have several visible uses, each with its own check and cast. -/
namespace No.SharedCalc
open SignedText QueryRows

abbrev Scalar := Int × Bool
abbrev Memory := Nat → Option Scalar
abbrev Check := Nat → Scalar → Bool

def coerce (wrap : Bool) (value : Option Scalar) : Option Scalar := do
  let (z,n) ← value
  if wrap then
    guard (n = true ∧ 0 ≤ z)
    return (z,false)
  return (z,n)

def read (m : Memory) (r : Ref) := coerce r.wrapped.isSome (m r.input)

def opcode : String → Option (Op × Bool)
  | "+" => some (.add,false)
  | "-" => some (.sub,false)
  | "*" => some (.mul,false)
  | "int_add" => some (.add,true)
  | "int_mul" => some (.mul,true)
  | "sub" => some (.sub,true)
  | _ => none

def calculate (name : String) (l r : Option Scalar) : Option Scalar := do
  let (op,force) ← opcode name
  let (x,m) ← l
  let (y,n) ← r
  return (op.eval x y,!force && m && n)

def write (m : Memory) (i : Nat) (x : Option Scalar) : Memory :=
  fun j => if j = i then x else m j

def step (accept : Check) (m : Memory) (b : Binding) : Option Memory := do
  let x ← calculate b.name (read m b.left) (read m b.right)
  guard (accept b.out x)
  return write m b.out (some x)

-- The builder keeps the latest definition at the front.
def run (bs : List Binding) (accept : Check) (start : Memory) :=
  bs.reverse.foldlM (step accept) start

private def assigned (bs : List Binding) (i : Nat) := bs.any (fun b => b.out == i)

private theorem owns {bs i} :
    assigned bs i = true ↔ ∃ b ∈ bs, b.out = i := by
  simp [assigned]

private def filled (bs : List Binding) (start value : Memory) : Memory :=
  fun i => if assigned bs i then value i else start i

private def accepted (bs : List Binding) (value : Memory) (accept : Check) :=
  bs.all fun b => (value b.out).any (accept b.out)

private def Ready (start value : Memory) (bs : List Binding) :=
  ∀ b ∈ bs,
    (∀ i, i = b.left.input ∨ i = b.right.input →
      i < b.out ∧ (assigned bs i = true ∨ start i = value i)) ∧
    value b.out = calculate b.name (read value b.left) (read value b.right)

-- Partial evaluation is explicit. A missing operand, invalid cast,
-- unknown operation or failed result check stops the traversal.
private theorem execution (bs : List Binding) (accept : Check) (start value : Memory)
    (order : bs.Pairwise (fun a b => b.out < a.out)) (ready : Ready start value bs) :
    run bs accept start =
      if accepted bs value accept then some (filled bs start value) else none := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨prior,ordered⟩ := List.pairwise_cons.mp order
    obtain ⟨⟨args,law⟩,later⟩ := List.forall_mem_cons.mp ready
    have earlier (i : Nat) (lt : i < b.out) :
        assigned (b::bs) i = assigned bs i := by
      simp [assigned,Ne.symm (Nat.ne_of_lt lt)]
    have ok : Ready start value bs := by
      intro row mem
      obtain ⟨readable,computed⟩ := later row mem
      refine ⟨fun i use => ?_,computed⟩
      obtain ⟨lt,available⟩ := readable i use
      rw [earlier i (Nat.lt_trans lt (prior _ mem))] at available
      exact ⟨lt,available⟩
    have seen (r : Ref) (used : r = b.left ∨ r = b.right) :
        read (filled bs start value) r = read value r := by
      have input : r.input = b.left.input ∨ r.input = b.right.input := by
        rcases used with rfl|rfl <;> simp
      obtain ⟨lt,known⟩ := args _ input
      rw [earlier _ lt] at known
      rw [read,read,filled]
      rcases known with yes|same
      · rw [if_pos yes]
      · rw [same,ite_self]
    have result : write (filled bs start value) b.out (value b.out) =
        filled (b::bs) start value := by
      funext i
      by_cases eq : i = b.out
      · simp [eq,write,filled,assigned]
      · simp [write,filled,assigned,eq,Ne.symm eq]
    unfold run at ih ⊢
    rw [List.reverse_cons,List.foldlM_append,ih ordered ok]
    have all : accepted (b::bs) value accept =
        ((value b.out).any (accept b.out) && accepted bs value accept) := rfl
    rw [all]
    cases done : accepted bs value accept with
    | false => simp
    | true =>
      simp only [if_true,Option.bind_eq_bind,Option.bind_some,List.foldlM_cons,
        List.foldlM_nil,bind_pure,step,seen _ (.inl rfl),seen _ (.inr rfl),← law]
      cases last : value b.out with
      | none => simp
      | some v =>
        rw [last] at result
        cases pass : accept b.out v <;> simp [guard,pass,result]

-- Literal keys include their source sort. Reading the dictionary in
-- either iteration order gives the same cells at occupied addresses.
def load (n : Nat) (source : Nat → Scalar) (s : Builder) : Memory := fun i =>
  if i < n then some (source i)
  else (s.literals.toList.find? fun e => e.2 == i).map Prod.fst

private def Available (n : Nat) (s : Builder) (i : Nat) :=
  i < n ∨ (∃ key : Scalar, s.literals[key]? = some i) ∨ assigned s.bindings i = true

private def Row (n : Nat) (s : Builder) (v : Memory) (b : Binding) :=
  n ≤ b.out ∧ b.out < s.next ∧
    (∀ i, i = b.left.input ∨ i = b.right.input → i < b.out ∧ Available n s i) ∧
    v b.out = calculate b.name (read v b.left) (read v b.right)

-- The auxiliary valuation also covers cast slots. Those indices serve
-- as memo keys, but the evaluator reads their underlying operands.
private structure Valid (n : Nat) (source : Nat → Scalar) (s : Builder) (v : Memory) : Prop where
  size : n ≤ s.next
  original : ∀ i < n, v i = some (source i)
  lit : ∀ (key : Scalar) (i : Nat), s.literals[key]? = some i →
    n ≤ i ∧ i < s.next ∧ assigned s.bindings i = false ∧ v i = some key
  term : ∀ (key : String × Nat × Nat) (i : Nat), s.terms[key]? = some i →
    i < s.next ∧ key.2.1 < i ∧ key.2.2 < i ∧ assigned s.bindings i = true ∧
      v i = calculate key.1 (v key.2.1) (v key.2.2)
  order : s.bindings.Pairwise (fun a b => b.out < a.out)
  rows : ∀ b ∈ s.bindings, Row n s v b

variable {n : Nat} {source : Nat → Scalar} {s t : Builder} {v w : Memory}

private theorem Valid.ready (good : Valid n source s v) :
    Ready (load n source s) v s.bindings := by
  intro b member
  obtain ⟨_,_,uses,law⟩ := good.rows _ member
  refine ⟨fun i used => ?_,law⟩
  obtain ⟨lt,known⟩ := uses i used
  refine ⟨lt,?_⟩
  rcases known with input|⟨key,lit⟩|result
  · exact .inr (by rw [load,if_pos input,good.original i input])
  · right
    have mem : (key,i) ∈ s.literals.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr lit
    have found : (s.literals.toList.find? (fun e => e.2 == i)).isSome :=
      List.find?_isSome.mpr ⟨_,mem,by simp⟩
    obtain ⟨⟨k,j⟩,first⟩ := Option.isSome_iff_exists.mp found
    have eq : j = i := by simpa using List.find?_some first
    subst j
    have entry := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some first)
    obtain ⟨outside,_,_,value⟩ := good.lit k i entry
    rw [load,if_neg (Nat.not_lt_of_ge outside),first,value]
    rfl
  · exact .inl result

private theorem Valid.fresh (good : Valid n source s v) :
    assigned s.bindings s.next = false := by
  rw [Bool.eq_false_iff]
  intro bad
  obtain ⟨b,mem,equal⟩ := owns.mp bad
  exact Nat.ne_of_lt (good.rows b mem).2.1 equal

-- Growing the table preserves earlier address meanings and owners.
private structure Keeps (n : Nat) (s t : Builder) (v w : Memory) : Prop where
  size : s.next ≤ t.next
  value : ∀ i < s.next, w i = v i
  index : ∀ i < s.next, assigned t.bindings i = assigned s.bindings i
  active : ∀ i, Available n s i → Available n t i

private theorem Keeps.refl (n s v) : Keeps n s s v v :=
  ⟨Nat.le_refl _,fun _ _ => rfl,fun _ _ => rfl,fun _ h => h⟩

private theorem Keeps.thenDo {t' w'} (a : Keeps n s t v w) (b : Keeps n t t' w w') :
    Keeps n s t' v w' := by
  exact ⟨Nat.le_trans a.size b.size,
    fun i lt => (b.value i (Nat.lt_of_lt_of_le lt a.size)).trans (a.value i lt),
    fun i lt => (b.index i (Nat.lt_of_lt_of_le lt a.size)).trans (a.index i lt),
    fun i ok => b.active i (a.active i ok)⟩

private theorem Keeps.row (old : Keeps n s t v w) {b} (prior : Row n s v b) : Row n t w b := by
  obtain ⟨lo,hi,args,rule⟩ := prior
  refine ⟨lo,Nat.lt_of_lt_of_le hi old.size,?_,?_⟩
  · intro i use
    exact ⟨(args i use).1,old.active _ (args i use).2⟩
  · rw [old.value _ hi,rule,read,read,read,read,
      old.value _ (Nat.lt_trans (args _ (.inl rfl)).1 hi),
      old.value _ (Nat.lt_trans (args _ (.inr rfl)).1 hi)]

private theorem Keeps.term (old : Keeps n s t v w) (good : Valid n source s v)
    {k : String × Nat × Nat} {i : Nat} (hit : s.terms[k]? = some i) :
    i < t.next ∧ k.2.1 < i ∧ k.2.2 < i ∧ assigned t.bindings i = true ∧
      w i = calculate k.1 (w k.2.1) (w k.2.2) := by
  obtain ⟨hi,a,b,own,rule⟩ := good.term _ _ hit
  rw [old.index _ hi,old.value _ hi,old.value _ (Nat.lt_trans a hi),old.value _ (Nat.lt_trans b hi)]
  exact ⟨Nat.lt_of_lt_of_le hi old.size,a,b,own,rule⟩

private theorem advance (good : Valid n source s v) {cell : Option Scalar}
    (le : s.next ≤ t.next)
    (same : ∀ i < s.next, assigned t.bindings i = assigned s.bindings i)
    (lit : ∀ (key : Scalar) (i : Nat), s.literals[key]? = some i → t.literals[key]? = some i) :
    Keeps n s t v (write v s.next cell) := by
  refine ⟨le,fun _ lt => if_neg (Nat.ne_of_lt lt),same,?_⟩
  intro i old
  rcases old with input|⟨key,read⟩|hit
  · exact .inl input
  · exact .inr (.inl ⟨key,lit _ _ read⟩)
  · obtain ⟨b,mem,atI⟩ := owns.mp hit
    have bound := (good.rows b mem).2.1
    exact .inr (.inr ((same i (by omega)).trans hit))

private theorem Keeps.original (old : Keeps n s t v w) (good : Valid n source s v) :
    ∀ i < n, w i = some (source i) :=
  fun i lt => (old.value _ (Nat.lt_of_lt_of_le lt good.size)).trans (good.original i lt)

private theorem Keeps.lit (old : Keeps n s t v w) (good : Valid n source s v)
    {k : Scalar} {i : Nat} (hit : s.literals[k]? = some i) :
    n ≤ i ∧ i < t.next ∧ assigned t.bindings i = false ∧ w i = some k := by
  obtain ⟨lo,hi,prior,own⟩ := good.lit _ _ hit
  rw [old.index _ hi,old.value _ hi]
  exact ⟨lo,Nat.lt_of_lt_of_le hi old.size,prior,own⟩

private theorem literal (good : Valid n source s v) {k : Scalar} (new : s.literals[k]? = none) :
    let out := {s with next := s.next+1,literals := s.literals.insert k s.next}
    let after := write v s.next (some k)
    Keeps n s out v after ∧ Valid n source out after := by
  intro out after
  have old : Keeps n s out v after := by
    apply advance (t:=out) good (Nat.le_succ _) (fun _ _ => rfl)
    intro key i hit
    have different : k ≠ key := by rintro rfl; rw [new] at hit; contradiction
    simp [out,Std.HashMap.getElem?_insert,different,hit]
  refine ⟨old,Nat.le_trans good.size old.size,old.original good,?_,fun _ _ h => old.term good h,
    good.order,fun b h => old.row (good.rows b h)⟩
  intro key i hit
  simp only [out,Std.HashMap.getElem?_insert] at hit
  split at hit
  · next same =>
    obtain rfl := eq_of_beq same
    cases hit
    exact ⟨good.size,Nat.lt_succ_self _,good.fresh,by simp [after,write]⟩
  · exact old.lit good hit

private theorem casting (good : Valid n source s v) (cell : Option Scalar) :
    let out := {s with next := s.next+1}
    let after := write v s.next cell
    Keeps n s out v after ∧ Valid n source out after := by
  intro out after
  have old : Keeps n s out v after :=
    advance good (Nat.le_succ _) (fun _ _ => rfl) (fun _ _ hit => hit)
  exact ⟨old,Nat.le_trans good.size old.size,old.original good,
    fun _ _ h => old.lit good h,fun _ _ h => old.term good h,
    good.order,fun b h => old.row (good.rows b h)⟩

private def Usable (n : Nat) (s : Builder) (v : Memory) (r : Ref) :=
  r.index < s.next ∧ r.input < s.next ∧ Available n s r.input ∧ v r.index = read v r

private theorem Keeps.ref (old : Keeps n s t v w) {r}
    (ok : Usable n s v r) : Usable n t w r := by
  obtain ⟨idx,raw,found,val⟩ := ok
  refine ⟨Nat.lt_of_lt_of_le idx old.size,Nat.lt_of_lt_of_le raw old.size,
    old.active _ found,?_⟩
  rw [old.value _ idx,val,read,read,old.value _ raw]

private theorem binding (good : Valid n source s v) {x y} (op : String)
    (hx : Usable n s v x) (hy : Usable n s v y) :
    let out := emit s op x y
    let after := write v s.next (calculate op (v x.index) (v y.index))
    Keeps n s out v after ∧ Valid n source out after := by
  intro out after
  obtain ⟨lx,ix,px,vx⟩ := hx
  obtain ⟨ly,iy,py,vy⟩ := hy
  have old : Keeps n s out v after := by
    apply advance (t:=out) good (Nat.le_add_right _ _) _ (fun _ _ hit => hit)
    intro i bound
    simp [assigned,out,emit,Ne.symm (Nat.ne_of_lt bound)]
  have lt : s.next < out.next := by simp [out,emit]
  refine ⟨old,Nat.le_trans good.size old.size,old.original good,fun _ _ hit => old.lit good hit,
    ?_,?_,?_⟩
  · intro key i hit
    simp only [out,emit,Std.HashMap.getElem?_insert] at hit
    split at hit
    · next same =>
      obtain rfl := eq_of_beq same
      cases hit
      refine ⟨lt,lx,ly,by simp [assigned,out,emit],?_⟩
      simp only [old.value _ lx,old.value _ ly]
      simp [after,write]
    · exact old.term good hit
  · exact List.pairwise_cons.mpr ⟨fun b mem => (good.rows _ mem).2.1,good.order⟩
  · intro b mem
    rcases List.mem_cons.mp mem with rfl|earlier
    · refine ⟨good.size,lt,?_,?_⟩
      · rintro i (rfl|rfl)
        · exact ⟨ix,old.active _ px⟩
        · exact ⟨iy,old.active _ py⟩
      · change after s.next = calculate op (read after x) (read after y)
        rw [read,read,old.value _ ix,old.value _ iy,← read,← read,← vx,← vy]
        simp [after,write]
    · exact old.row (good.rows _ earlier)


def reference (xs : List Calc) (f : Nat → Bool) (a : Array Int) (check : Check) :=
  xs.zipIdx.all fun (x,i) =>
    !Application.computedField x || (x.run f a).any (check i)

def inputs (f : Nat → Bool) (a : Array Int) (i : Nat) : Scalar :=
  (a[i]?.getD 0,f i)

private def Complete (s : Builder) (v : Memory) :=
  ∀ b ∈ s.bindings, (v b.out).isSome = true

private def Succeeds (f a) (x : Calc) :=
  Application.computedField x = true → (x.run f a).isSome = true

private structure Meaning (n : Nat) (f : Nat → Bool) (a : Array Int)
    (s : Builder) (v : Memory) (x : Calc) (r : Ref) : Prop where
  usable : Usable n s v r
  value : v r.index = x.run f a
  owner : assigned s.bindings r.input = Application.computedField x

private structure Correct (n : Nat) (f : Nat → Bool) (a : Array Int)
    (s : Builder) (v : Memory) (x : Calc) (r : Ref) (t : Builder) (w : Memory) : Prop where
  valid : Valid n (inputs f a) t w
  keeps : Keeps n s t v w
  means : Meaning n f a t w x r
  defined : Complete s v → Succeeds f a x → Complete t w

variable {f : Nat → Bool} {a : Array Int}

private theorem Keeps.means (keep : Keeps n s t v w) {r x}
    (ok : Meaning n f a s v x r) : Meaning n f a t w x r := by
  exact ⟨keep.ref ok.usable,(keep.value _ ok.usable.1).trans ok.value,
    (keep.index _ ok.usable.2.1).trans ok.owner⟩

private theorem Keeps.complete (keep : Keeps n s t v w) (good : Valid n source s v)
    (done : Complete s v) : ∀ b ∈ s.bindings, (w b.out).isSome = true := by
  intro b mem
  rw [keep.value _ (good.rows b mem).2.1]
  exact done b mem

private theorem plain (v : Option Scalar) : coerce false v = v := by
  cases v <;> rfl

private theorem direct (m : Memory) (i : Nat) (text) :
    read m ⟨i,text,none⟩ = m i := plain _

private theorem no_row (good : Valid n source s v) {i} (lt : i < n) :
    assigned s.bindings i = false := by
  rw [Bool.eq_false_iff]
  intro issued
  obtain ⟨b,mem,equal⟩ := owns.mp issued
  have := (good.rows b mem).1
  omega

private theorem arithmetic (op force l r f a) :
    calculate (binary op force) (Calc.run l f a) (Calc.run r f a) =
      (Calc.bin op force l r).run f a := by
  have known : opcode (binary op force) = some (op,force) := by cases op <;> cases force <;> rfl
  rw [calculate,known,Calc.run]
  rfl

private theorem succeeds_children {op force l r}
    (success : Succeeds f a (.bin op force l r)) :
    Succeeds f a l ∧ Succeeds f a r := by
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp (success rfl)
  rw [Calc.run] at hit
  obtain ⟨⟨_,_⟩,left,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,right,_⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨fun _ => Option.isSome_iff_exists.mpr ⟨_,left⟩,
    fun _ => Option.isSome_iff_exists.mpr ⟨_,right⟩⟩


private theorem lowering (x : Calc) (natural : Bool) {ids} (accepted : x.require natural = some ids)
    (inside : ∀ j ∈ x.variables, j < n) (good : Valid n (inputs f a) s v) :
    ∃ w, Correct n f a s v x (lower x s).1 (lower x s).2 w := by
  induction x generalizing s v natural ids with
  | var i =>
    have lo := inside i (List.mem_cons_self ..)
    have hi := Nat.lt_of_lt_of_le lo good.size
    rw [lower]
    exact ⟨v,good,.refl ..,⟨⟨hi,hi,.inl lo,(direct ..).symm⟩,
      good.original _ lo,no_row good lo⟩,fun done _ => done⟩
  | lit z kind =>
    rw [lower]
    split
    · next i hit =>
      obtain ⟨_,hi,owner,meaning⟩ := good.lit _ _ hit
      refine ⟨v,good,.refl ..,⟨⟨hi,hi,.inr (.inl ⟨_,hit⟩),(direct ..).symm⟩,
        meaning,owner⟩,fun done _ => done⟩
    · next miss =>
      obtain ⟨keep,valid⟩ := literal good miss
      have lt := Nat.lt_succ_self s.next
      refine ⟨_,valid,keep,⟨⟨lt,lt,.inr (.inl ⟨(z,kind),?_⟩),(direct ..).symm⟩,
        ?_,good.fresh⟩,fun done _ => keep.complete good done⟩
      · simp [Ref.input]
      · simp [write,Calc.run]
  | widen x ih =>
    cases natural with
    | true => contradiction
    | false =>
      have req : x.require true = some ids := accepted
      have unwrapped : x.inner = x ∧ x.cast = false := by cases x <;> simp_all [Calc.require,Calc.inner,Calc.cast]
      have owner : Application.computedField (.widen x) = Application.computedField x := by
        unfold Application.computedField
        rw [unwrapped.1]
        rfl
      have first := ih true req inside good
      rw [lower]
      cases issued : lower x s with
      | mk r t =>
        rw [issued] at first
        obtain ⟨u,h⟩ := first
        change Correct n f a s v x r t u at h
        have raw : r.input = r.index := by
          have cast := wrapped_at x s
          rw [issued,unwrapped.2] at cast
          have empty : r.wrapped = none := by simpa using cast
          simp [Ref.input,empty]
        obtain ⟨keep,valid⟩ := casting h.valid (coerce true (u r.index))
        have lo := h.means.usable.1
        have place := h.means.usable.2.2.1
        rw [raw] at place
        refine ⟨_,valid,h.keeps.thenDo keep,⟨⟨Nat.lt_succ_self _,Nat.lt_succ_of_lt lo,
          keep.active _ place,?_⟩,?_,?_⟩,?_⟩
        · simp [read,Ref.input,write,Nat.ne_of_lt lo]
        · simp only [write,if_true,h.means.value]
          rfl
        · have assigned := h.means.owner
          rw [raw,← owner] at assigned
          exact assigned
        · intro done ok
          apply keep.complete h.valid
          apply h.defined done
          intro needs
          obtain ⟨_,run⟩ := Option.isSome_iff_exists.mp (ok (owner.trans needs))
          rw [Calc.run] at run
          obtain ⟨_,hit,_⟩ := Option.bind_eq_some_iff.mp run
          exact Option.isSome_iff_exists.mpr ⟨_,hit⟩
  | bin op force l r ih jh =>
    simp [Calc.require,guard,Option.bind_eq_some_iff] at accepted
    obtain ⟨_,_,left,_,right,_⟩ := accepted
    rw [Calc.variables,List.forall_mem_append] at inside
    have first := ih natural left inside.1 good
    rw [lower]
    cases L : lower l s with
    | mk x b =>
      rw [L] at first
      obtain ⟨u,hl⟩ := first
      change Correct n f a s v l x b u at hl
      have second := jh natural right inside.2 hl.valid
      dsimp only
      cases R : lower r b with
      | mk y c =>
        rw [R] at second
        obtain ⟨m,hr⟩ := second
        change Correct n f a b u r y c m at hr
        have keeps := hl.keeps.thenDo hr.keeps
        have lx := hr.keeps.means hl.means
        let name := binary op force
        have result : calculate name (m x.index) (m y.index) = (Calc.bin op force l r).run f a := by
          rw [lx.value,hr.means.value,arithmetic]
        have before (done : Complete s v) (ok : Succeeds f a (.bin op force l r)) : Complete c m :=
          hr.defined (hl.defined done (succeeds_children ok).1) (succeeds_children ok).2
        dsimp only
        split
        · next i hit =>
          obtain ⟨hi,_,_,owner,value⟩ := hr.valid.term _ _ hit
          exact ⟨m,hr.valid,keeps,⟨⟨hi,hi,.inr (.inr owner),(direct ..).symm⟩,
            value.trans result,owner⟩,before⟩
        · obtain ⟨keep,valid⟩ := binding hr.valid name lx.usable hr.means.usable
          have high : c.next < (emit c name x y).next := by simp [emit]
          have own : assigned (emit c name x y).bindings c.next = true := by simp [emit,assigned]
          refine ⟨_,valid,keeps.thenDo keep,⟨⟨high,high,.inr (.inr own),(direct ..).symm⟩,
            ?_,own⟩,?_⟩
          · simpa [write,ref] using result
          · intro done ok row mem
            rcases List.mem_cons.mp mem with rfl|old
            · simpa [write,result] using ok rfl
            · exact keep.complete hr.valid (before done ok) row old

-- Each field retains its own occurrence, even when two fields read
-- one shared result. Later allocation leaves earlier reads unchanged.
private inductive Aligned (n : Nat) (f : Nat → Bool) (a : Array Int)
    (t : Builder) (w : Memory) : List Calc → List Ref → Prop where
  | nil : Aligned n f a t w [] []
  | cons {x r xs rs} : Meaning n f a t w x r → Aligned n f a t w xs rs →
      Aligned n f a t w (x::xs) (r::rs)

private theorem Aligned.atExpr {xs rs x} {i : Nat} (ok : Aligned n f a s v xs rs)
    (atX : xs[i]? = some x) : ∃ r, rs[i]? = some r ∧ Meaning n f a s v x r := by
  induction ok generalizing i with
  | nil => contradiction
  | cons same _ ih =>
    cases i with
    | zero => cases atX; exact ⟨_,rfl,same⟩
    | succ i => exact ih (i:=i) atX

private theorem Aligned.slot {xs rs r} {i : Nat} (ok : Aligned n f a s v xs rs)
    (atR : rs[i]? = some r) : ∃ x, xs[i]? = some x ∧ Meaning n f a s v x r := by
  induction ok generalizing i with
  | nil => contradiction
  | cons same _ ih =>
    cases i with
    | zero => cases atR; exact ⟨_,rfl,same⟩
    | succ i => exact ih (i:=i) atR

private theorem assemble (xs : List Calc) (prior : List Ref)
    (terms : ∀ x ∈ xs, x.supported n) (scope : ∀ x ∈ xs, ∀ i ∈ x.variables, i < n)
    (good : Valid n (inputs f a) s v) :
    let last := xs.foldl field (prior,s)
    ∃ w rs, last.1.reverse = prior.reverse ++ rs ∧
      Valid n (inputs f a) last.2 w ∧ Keeps n s last.2 v w ∧
      Aligned n f a last.2 w xs rs ∧
      (Complete s v → (∀ x ∈ xs, Succeeds f a x) → Complete last.2 w) := by
  induction xs generalizing s v prior with
  | nil => exact ⟨v,[],(List.append_nil _).symm,good,.refl ..,.nil,fun done _ => done⟩
  | cons x xs ih =>
    obtain ⟨⟨⟨natural,ids,require⟩,_⟩,more⟩ := List.forall_mem_cons.mp terms
    obtain ⟨inside,bounds⟩ := List.forall_mem_cons.mp scope
    obtain ⟨u,head⟩ := lowering x natural require inside good
    obtain ⟨w,rs,order,valid,keep,tail,done⟩ :=
      ih ((lower x s).1::prior) more bounds head.valid
    refine ⟨w,(lower x s).1::rs,?_,valid,head.keeps.thenDo keep,
      .cons (keep.means head.means) tail,?_⟩
    · simpa [field] using order
    · intro before all
      obtain ⟨first,later⟩ := List.forall_mem_cons.mp all
      exact done (head.defined before first) later

-- The result table in check_calculations is keyed by each definition.
-- A cast on the visible occurrence first checks the underlying natural.
def demands (rs : List Ref) (check : Check) : Check := fun out val =>
  rs.zipIdx.all fun (r,i) =>
    if r.input = out then (coerce r.wrapped.isSome (some val)).any (check i) else true

private theorem accepts {xs rs} (ok : Aligned n f a s v xs rs)
    (all : (∀ x ∈ xs, Succeeds f a x) → Complete s v) (check : Check) :
    accepted s.bindings v (demands rs check) = reference xs f a check := by
  apply Bool.eq_iff_iff.mpr
  rw [accepted,reference,List.all_eq_true,List.all_eq_true]
  constructor
  · intro every
    rintro ⟨x,i⟩ present
    obtain ⟨r,slot,mean⟩ := ok.atExpr (List.mk_mem_zipIdx_iff_getElem?.mp present)
    by_cases is : Application.computedField x
    · obtain ⟨b,member,out⟩ := owns.mp (mean.owner.trans is)
      have test := every b member
      rw [Option.any_eq_true] at test
      obtain ⟨z,value,pass⟩ := test
      have success := List.all_eq_true.mp pass (r,i) (List.mk_mem_zipIdx_iff_getElem?.mpr slot)
      rw [out] at value success
      simpa [is,← mean.value,mean.usable.2.2.2,read,value] using success
    · simp [is]
  · intro each
    have complete := all (by
      intro x member computed
      obtain ⟨i,atX⟩ := List.mem_iff_getElem?.mp member
      have test := each (x,i) (List.mk_mem_zipIdx_iff_getElem?.mpr atX)
      simp only [computed,Bool.not_true,Bool.false_or,Option.any_eq_true] at test
      obtain ⟨v,found,_⟩ := test
      exact Option.isSome_iff_exists.mpr ⟨_,found⟩)
    intro b member
    obtain ⟨z,value⟩ := Option.isSome_iff_exists.mp (complete b member)
    rw [Option.any_eq_true]
    refine ⟨z,value,List.all_eq_true.mpr ?_⟩
    rintro ⟨r,i⟩ slot
    obtain ⟨x,atX,mean⟩ := ok.slot (List.mk_mem_zipIdx_iff_getElem?.mp slot)
    dsimp only
    split
    · next hit =>
      have test := each (x,i) (List.mk_mem_zipIdx_iff_getElem?.mpr atX)
      have owned : Application.computedField x = true := mean.owner.symm.trans
        (owns.mpr ⟨b,member,hit.symm⟩)
      simpa [owned,← mean.value,mean.usable.2.2.2,read,hit,value] using test
    · rfl

def walk (count : Nat) (xs : Array Calc) (f : Nat → Bool) (a : Array Int) (check : Check) :=
  let (rs,s) := xs.toList.foldl field ([],{next:=count})
  (run s.bindings (demands rs.reverse check) (load count (inputs f a) s)).isSome

theorem walk_eq (xs : Array Calc) (f : Nat → Bool) (a : Array Int) (check : Check)
    (terms : ∀ x ∈ xs, x.supported n) (scope : ∀ x ∈ xs, ∀ i ∈ x.variables, i < n) :
    walk n xs f a check = reference xs.toList f a check := by
  have good : Valid n (inputs f a) {next:=n} (fun i => some (inputs f a i)) := by
    constructor <;> simp
  obtain ⟨v,rs,order,valid,_,aligned,done⟩ :=
    assemble xs.toList [] (by simpa using terms) (by simpa using scope) good
  have eq := accepts aligned (done (by simp [Complete])) check
  unfold walk
  dsimp only
  rw [order,List.reverse_nil,List.nil_append,execution _ _ _ v valid.order valid.ready,eq]
  split <;> simp_all

-- Initial registers contain no future results. Every generated
-- destination is distinct and later than its predecessors, independent
-- of which assignment the reader will eventually evaluate.
theorem generated {xs : Array Calc}
    (terms : ∀ x ∈ xs, x.supported n) (scope : ∀ x ∈ xs, ∀ i ∈ x.variables, i < n) :
    let t := (xs.toList.foldl field ([],{next:=n})).2
    t.bindings.reverse.Pairwise (fun a b => a.out < b.out) ∧
    ∀ b ∈ t.bindings.reverse, n ≤ b.out ∧ ∀ source, load n source t b.out = none := by
  let u := inputs (fun _ => false) #[]
  have good : Valid n u {next:=n} (fun i => some (u i)) := by
    constructor <;> simp
  obtain ⟨v,_,_,valid,_,_,_⟩ :=
    assemble xs.toList [] (by simpa using terms) (by simpa using scope) good
  intro t
  refine ⟨List.pairwise_reverse.mpr valid.order,?_⟩
  intro b member
  have mem := List.mem_reverse.mp member
  have lo := (valid.rows b mem).1
  refine ⟨lo,fun source => ?_⟩
  have absent : (t.literals.toList.find? (fun e => e.2 == b.out)) = none := by
    apply List.find?_eq_none.mpr
    rintro ⟨key,j⟩ hit eq
    obtain rfl : j = b.out := beq_iff_eq.mp eq
    have lit := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hit
    have notOutput := (valid.lit _ _ lit).2.2.1
    have yes : assigned t.bindings b.out = true := owns.mpr ⟨b,mem,rfl⟩
    exact Bool.noConfusion (yes.symm.trans notOutput)
  rw [load,if_neg (Nat.not_lt_of_ge lo),absent]
  rfl

-- The search solver posts equations, which can be considered in any
-- order. Only numeric slots carry values. A private clause may reserve
-- guard nodes between the formals and its first expression.
structure Equations (n : Nat) (s : Builder) (args : Array Int) (v : Nat → Int) : Prop where
  link : ∀ i < n, v i = args[i]?.getD 0
  literal : ∀ (key : Scalar) (i : Nat), s.literals[key]? = some i → v i = key.1
  define : ∀ b ∈ s.bindings, ∃ op signed, opcode b.name = some (op,signed) ∧
    v b.out = op.eval (v b.left.input) (v b.right.input)

private def number (m : Memory) (i : Nat) := ((m i).getD (0,false)).1

private theorem read_number {r : Ref} {x : Scalar} (hit : read v r = some x) :
    number v r.input = x.1 := by
  cases h : v r.input with
  | none => simp [read,h,coerce] at hit
  | some val =>
    obtain ⟨z,n⟩ := val
    cases cast : r.wrapped.isSome <;> simp [read,coerce,h,cast,guard,Option.bind_eq_some_iff] at hit
    all_goals grind [number]

private theorem Valid.solution (ok : Valid n (inputs f a) s v) (done : Complete s v)
    {w : Nat → Int} (same : ∀ i < s.next, w i = number v i) : Equations n s a w := by
  constructor
  · intro i inside
    rw [same i (Nat.lt_of_lt_of_le inside ok.size)]
    simp [number,ok.original i inside,inputs]
  · intro key i literal
    obtain ⟨_,lt,_,val⟩ := ok.lit _ _ literal
    rw [same i lt]
    simp [number,val]
  · intro b mem
    obtain ⟨_,lt,uses,expr⟩ := ok.rows _ mem
    have l := (uses _ (.inl rfl)).1
    have r := (uses _ (.inr rfl)).1
    obtain ⟨x,value⟩ := Option.isSome_iff_exists.mp (done b mem)
    rw [value,calculate] at expr
    obtain ⟨⟨op,force⟩,name,tl⟩ := Option.bind_eq_some_iff.mp expr.symm
    obtain ⟨⟨u,m⟩,left,tl⟩ := Option.bind_eq_some_iff.mp tl
    obtain ⟨⟨z,k⟩,right,out⟩ := Option.bind_eq_some_iff.mp tl
    cases out
    refine ⟨op,force,name,?_⟩
    rw [same _ lt,same _ (Nat.lt_trans l lt),same _ (Nat.lt_trans r lt),
      read_number left,read_number right]
    simp [number,value]

-- Earlier operands determine every emitted output. This argument does
-- not assume that the solver actually visits definitions in that order.
private theorem Valid.agree (ok : Valid n source s v) {left right : Nat → Int}
    (l : Equations n s a left) (r : Equations n s a right)
    (i : Nat) (active : Available n s i) : left i = right i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases active with arg | ⟨key,lit⟩ | issued
    · rw [l.link i arg,r.link i arg]
    · rw [l.literal key i lit,r.literal key i lit]
    · obtain ⟨b,mem,rfl⟩ := owns.mp issued
      have uses := (ok.rows b mem).2.2.1
      obtain ⟨op,force,h,x⟩ := l.define b mem
      obtain ⟨op',force',h',y⟩ := r.define b mem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
      obtain ⟨lo,la⟩ := uses _ (.inl rfl)
      obtain ⟨ro,ra⟩ := uses _ (.inr rfl)
      rw [x,y,ih _ lo la,ih _ ro ra]

-- The range above the allocated prefix is unconstrained. Even an
-- identity or literal body has a result, with no definition to run.
theorem equations {x : Calc} {ids : List Nat} {start : Nat} {z : Int} {kind : Bool}
    (room : n ≤ start) (accepted : x.require false = some ids)
    (scope : ∀ i ∈ x.variables, i < n) (value : x.run f a = some (z,kind)) :
    let (r,t) := lower x {next:=start}
    r.input < t.next ∧
    (∃ v : Nat → Int, ∀ w : Nat → Int, (∀ i < t.next, w i = v i) → Equations n t a w) ∧
    ∀ w : Nat → Int, Equations n t a w → w r.input = z := by
  have initial : Valid n (inputs f a) {next:=start} (fun i => some (inputs f a i)) := by
    constructor <;> simp [room]
  obtain ⟨v,ok⟩ := lowering x false accepted scope initial
  have complete := ok.defined (by simp [Complete]) (fun _ => by simp [value])
  have hit := ok.means.usable
  refine ⟨hit.2.1,⟨number v,fun _ same => ok.valid.solution complete same⟩,?_⟩
  intro w sat
  rw [ok.valid.agree sat (ok.valid.solution complete (fun _ _ => rfl)) _ hit.2.2.1]
  exact read_number (hit.2.2.2.symm.trans (ok.means.value.trans value))

#print axioms equations
#print axioms generated
#print axioms execution
#print axioms lowering
#print axioms walk_eq
end No.SharedCalc

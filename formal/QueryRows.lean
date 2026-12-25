import Calculation

/- Query-row rendering for the computed scalar fragment of src/core/anf.rs.
   References use compact source variable ordinals. Repeated expressions
   reuse the same output, while every explicit cast has its own slot. -/
namespace No.SignedText

namespace QueryRows

structure Ref where
  index : Nat
  text : String
  -- A source of_nat has its own node. Matching consumes its operand.
  wrapped : Option Nat

def Ref.input (r : Ref) := r.wrapped.getD r.index

def ref (i : Nat) : Ref := ⟨i,s!"%{i}",none⟩

structure Binding where
  out : Nat
  name : String
  left : Ref
  right : Ref

def Binding.render (d : Binding) :=
  s!"query %{d.out} := ({d.name} {d.left.text} {d.right.text})"

def goal (name : String) (args : List Ref) :=
  "query (" ++ args.foldl (fun s x => s ++ " " ++ x.text) name ++ ")"

def binary : Op → Bool → String
  | .add, true => "int_add"
  | .mul, true => "int_mul"
  | .sub, true => "sub"
  | .add, false => "+"
  | .mul, false => "*"
  | .sub, false => "-"

-- Allocation order includes the expression and definition slots after
-- each new output. The surface row names only the output.
structure Builder where
  next : Nat
  literals : Std.HashMap (Int × Bool) Nat := {}
  terms : Std.HashMap (String × Nat × Nat) Nat := {}
  bindings : List Binding := []

def emit (s : Builder) (name : String) (x y : Ref) : Builder :=
  {s with next := s.next+3
          terms := s.terms.insert (name,x.index,y.index) s.next
          bindings := ⟨s.next,name,x,y⟩ :: s.bindings}

def lower : Calc → Builder → Ref × Builder
  | .var i, s => (ref i,s)
  | .lit z n, s =>
    let text := if z == 0 && !n then "-0" else toString z
    match s.literals[(z,n)]? with
    | some i => (⟨i,text,none⟩,s)
    | none => (⟨s.next,text,none⟩,
      { s with next := s.next+1, literals := s.literals.insert (z,n) s.next })
  | .widen x, s =>
    let (u,b) := lower x s
    (⟨b.next,s!"(of_nat {u.text})",some u.index⟩,{ b with next := b.next+1 })
  | .bin op force l r, s =>
    let (x,b) := lower l s
    let (y,c) := lower r b
    let name := binary op force
    let key := (name,x.index,y.index)
    match c.terms[key]? with
    | some i => (ref i,c)
    | none => (ref c.next,emit c name x y)

def field (a : List Ref × Builder) (x : Calc) :=
  let (r,b) := lower x a.2
  (r :: a.1,b)

def layout (count : Nat) (args : Array Calc) : List Ref × List Binding × Nat :=
  let (fields,b) := args.toList.foldl field ([],{next := count})
  (fields.reverse,b.bindings.reverse,b.next)

theorem wrapped_at (x : Calc) (s : Builder) :
    (lower x s).1.wrapped.isSome = x.cast := by
  cases x with
  | var => rfl
  | widen => rfl
  | lit => rw [lower]; split <;> rfl
  | bin => rw [lower]; dsimp only; split <;> rfl

private theorem emitted (xs : List Calc) (a : List Ref × Builder) :
    let fields := (xs.foldl field a).1.reverse
    a.1.reverse <+: fields ∧ fields.map (·.wrapped.isSome) =
      a.1.reverse.map (·.wrapped.isSome) ++ xs.map Calc.cast := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨keep,casts⟩ := ih (field a x)
    rw [List.foldl_cons]
    refine ⟨List.IsPrefix.trans ?_ keep,?_⟩
    · simp [field]
    · rw [casts]
      simp [field,wrapped_at]

theorem layout_casts (count) (args : Array Calc) :
    (layout count args).1.map (·.wrapped.isSome) = args.toList.map Calc.cast := by
  simpa [layout] using (emitted args.toList ([],{next := count})).2

private theorem issued (count) (prior : List Calc) (x : Calc) (later : List Calc) :
    let a := prior.foldl field ([],{next := count})
    (layout count (prior ++ x :: later).toArray).1[prior.length]? = some (lower x a.2).1 := by
  let a := prior.foldl field ([],{next := count})
  have len : a.1.length = prior.length := by
    have h := congrArg List.length (emitted prior ([],{next := count})).2
    simpa [a] using h
  obtain ⟨tail,eq⟩ := (emitted later (field a x)).1
  simp only [layout,List.foldl_append,List.foldl_cons]
  change ((later.foldl field (field a x)).1.reverse)[prior.length]? = some (lower x a.2).1
  rw [← eq]
  simp [field,List.append_assoc,len]

-- Read the address allocated for the inner expression in the same
-- prefix. A shared result may be arbitrarily far behind the cast.
theorem wrapped_source (count) (prior : List Calc) (x : Calc) (later : List Calc) :
    let inner := layout count (prior ++ [x]).toArray
    let out := layout count (prior ++ .widen x :: later).toArray
    ∃ r w, inner.1[prior.length]? = some r ∧ out.1[prior.length]? = some w ∧
      w.wrapped = some r.index ∧ w.input = r.index ∧ w.index = inner.2.2 := by
  refine ⟨_,_,issued count prior x [],issued count prior (.widen x) later,rfl,rfl,?_⟩
  simp [layout,List.foldl_append,field,lower]

-- A hit in the table of common subexpressions must identify an
-- emitted definition. Later allocation never retracts a definition.
private def Defined (s : Builder) (i : Nat) := ∃ b ∈ s.bindings, b.out = i

private def Saved (s : Builder) :=
  ∀ (k : String × Nat × Nat) i, s.terms[k]? = some i → Defined s i

private theorem lower_saved {s} (saved : Saved s) (x : Calc) :
    let r := (lower x s).1
    let b := (lower x s).2
    Saved b ∧ s.bindings ⊆ b.bindings ∧
      match x with
      | .bin .. => Defined b r.index
      | _ => True := by
  induction x generalizing s with
  | var => exact ⟨saved,List.Subset.refl _,trivial⟩
  | lit =>
    rw [lower]
    split <;> exact ⟨saved,List.Subset.refl _,trivial⟩
  | widen x ih =>
    have ok := ih saved
    rw [lower]
    cases u : lower x s with
    | mk y b =>
      rw [u] at ok
      exact ⟨ok.1,ok.2.1,trivial⟩
  | bin op force l r hl hr =>
    have left := hl saved
    rw [lower]
    cases u : lower l s with
    | mk y b =>
      rw [u] at left
      have right := hr left.1
      dsimp only
      cases v : lower r b with
      | mk z c =>
        rw [v] at right
        have previous := List.Subset.trans left.2.1 right.2.1
        dsimp only
        split
        · next i hit => exact ⟨right.1,previous,right.1 _ _ hit⟩
        · refine ⟨?_,fun _ old => List.mem_cons_of_mem _ (previous old),_,List.mem_cons_self,rfl⟩
          intro k i got
          simp only [emit,Std.HashMap.getElem?_insert] at got
          split at got
          · cases got
            exact ⟨_,List.mem_cons_self,rfl⟩
          · obtain ⟨d,mem,eq⟩ := right.1 _ _ got
            exact ⟨_,List.mem_cons_of_mem _ mem,eq⟩

private theorem keep {a : List Ref × Builder} (saved : Saved a.2) (xs : List Calc) :
    Saved (xs.foldl field a).2 ∧ a.2.bindings ⊆ (xs.foldl field a).2.bindings := by
  induction xs generalizing a with
  | nil => exact ⟨saved,List.Subset.refl _⟩
  | cons x xs ih =>
    have valid := lower_saved saved x
    have later := ih (a:=field a x) valid.1
    exact ⟨later.1,List.Subset.trans valid.2.1 later.2⟩

theorem wrapped_binding (count) (prior : List Calc) (op force l r) (later : List Calc) :
    let x := Calc.bin op force l r
    let out := layout count (prior ++ .widen x :: later).toArray
    ∃ w, out.1[prior.length]? = some w ∧
      ∃ b ∈ out.2.1, w.wrapped = some b.out := by
  let x := Calc.bin op force l r
  let a := prior.foldl field ([],{next := count})
  have initial : Saved a.2 := (keep (a:=([],{next := count})) (by simp [Saved]) prior).1
  obtain ⟨b,owned,id⟩ := (lower_saved initial x).2.2
  refine ⟨_,issued count prior (.widen x) later,b,?_,congrArg some id.symm⟩
  have all := keep (a:=field a (.widen x)) (lower_saved initial (.widen x)).1 later
  simp only [layout,List.foldl_append,List.foldl_cons,List.mem_reverse]
  exact all.2 owned

#print axioms wrapped_binding
#print axioms wrapped_at

#print axioms layout_casts
#print axioms wrapped_source

end QueryRows
open QueryRows

def queryRows (name : String) (count : Nat) (args : Array Calc) : List String :=
  let (fields,rows,_) := layout count args
  rows.map Binding.render ++ [goal name fields]

namespace QueryRows

def Binding.ordered (d : Binding) (n : Nat) :=
  d.left.index < d.out ∧ d.right.index < d.out ∧ d.out + 2 < n

private structure Valid (s : Builder) : Prop where
  lit : ∀ (k : Int × Bool) i, s.literals[k]? = some i → i < s.next
  term : ∀ (k : String × Nat × Nat) i, s.terms[k]? = some i → i < s.next
  order : ∀ d ∈ s.bindings, d.ordered s.next

private theorem Binding.mono {x : Binding} {m n} (h : x.ordered m) (le : m ≤ n) : x.ordered n :=
  ⟨h.1,h.2.1,Nat.lt_of_lt_of_le h.2.2 le⟩

private theorem lower_ok {s : Builder} (hs : Valid s) {n : Nat} (lo : n ≤ s.next)
    {f : Nat → Bool} (x : Calc) (scope : (x.operand f).erase.Scoped n) :
    s.next ≤ (lower x s).2.next ∧ Valid (lower x s).2 ∧
      (lower x s).1.index < (lower x s).2.next := by
  induction x generalizing s with
  | var i =>
    have lt : i < n := scope
    simpa [lower,ref] using And.intro hs (Nat.lt_of_lt_of_le lt lo)
  | lit z natural =>
    simp only [lower]
    split
    next i hit => exact ⟨Nat.le_refl _,hs,hs.lit _ _ hit⟩
    next =>
      refine ⟨by simp,⟨?_,?_,?_⟩,by simp⟩
      · intro k i got
        simp only [Std.HashMap.getElem?_insert] at got
        split at got
        · cases got; simp
        · exact Nat.lt_succ_of_lt (hs.lit _ _ got)
      · exact fun k i got => Nat.lt_succ_of_lt (hs.term _ _ got)
      · exact fun d hd => Binding.mono (hs.order _ hd) (Nat.le_succ _)
  | widen x ih =>
    have step := ih hs lo scope
    rw [lower]
    cases e : lower x s with
    | mk r b =>
      rw [e] at step
      obtain ⟨le,hb,hr⟩ := step
      refine ⟨Nat.le_succ_of_le le,⟨?_,?_,?_⟩,Nat.lt_succ_self _⟩
      · exact fun k i got => Nat.lt_succ_of_lt (hb.lit _ _ got)
      · exact fun k i got => Nat.lt_succ_of_lt (hb.term _ _ got)
      · exact fun d hd => Binding.mono (hb.order _ hd) (Nat.le_succ _)
  | bin op force l r ihl ihr =>
    simp only [Calc.operand,Operand.erase,Operand.erase_promote,Expr.Scoped] at scope
    have left := ihl hs lo scope.1
    simp only [lower]
    cases e : lower l s with
    | mk x b =>
      rw [e] at left
      obtain ⟨le,hb,hx⟩ := left
      dsimp only
      have right := ihr hb (Nat.le_trans lo le) scope.2
      cases g : lower r b with
      | mk y c =>
        rw [g] at right
        obtain ⟨le',hc,hy⟩ := right
        dsimp only
        have went := Nat.le_trans le le'
        split
        next i hit =>
          refine ⟨went,hc,?_⟩
          simpa [ref] using hc.term _ _ hit
        next =>
          have inc : c.next ≤ c.next+3 := by omega
          refine ⟨Nat.le_trans went inc,⟨?_,?_,?_⟩,by simp [ref,emit]⟩
          · exact fun k i got => Nat.lt_of_lt_of_le (hc.lit _ _ got) inc
          · intro k i got
            simp only [emit,Std.HashMap.getElem?_insert] at got
            split at got
            · cases got; simp [emit]
            · exact Nat.lt_of_lt_of_le (hc.term _ _ got) inc
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | mem
            · exact ⟨Nat.lt_of_lt_of_le hx le',hy,by simp [emit]⟩
            · exact Binding.mono (hc.order d mem) inc

private theorem field_ok {s : Builder} {xs : List Calc} {n : Nat}
    (hs : Valid s) (lo : n ≤ s.next) (acc : List Ref)
    (old : ∀ x ∈ acc, x.index < s.next)
    (scope : ∀ x ∈ xs, (x.operand (fun _ => true)).erase.Scoped n) :
    let r := xs.foldl field (acc,s)
    n ≤ r.2.next ∧ Valid r.2 ∧ r.1.length = xs.length + acc.length ∧
      ∀ x ∈ r.1, x.index < r.2.next := by
  induction xs generalizing s acc with
  | nil => exact ⟨lo,hs,by simp,old⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at scope
    obtain ⟨le,bound,issued⟩ := lower_ok hs lo x scope.1
    have used : ∀ v ∈ (lower x s).1::acc, v.index < (lower x s).2.next := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | mem
      · exact issued
      · exact Nat.lt_of_lt_of_le (old _ mem) le
    simpa [field,Nat.succ_add] using ih bound (Nat.le_trans lo le) _ used scope.2

end QueryRows

-- The final row names one slot per original argument, in source order.
-- Definitions read only earlier slots, never a later output or the
-- expression and definition slots allocated by the very same row.
theorem queryRows_ordered {name : String} {count : Nat} {args : Array Calc}
    (scope : ∀ x ∈ args, (x.operand (fun _ => true)).erase.Scoped count) :
    let (fields,rows,n) := layout count args
    queryRows name count args = rows.map Binding.render ++ [goal name fields] ∧
    fields.length = args.size ∧ count ≤ n ∧
    (∀ x ∈ fields, x.index < n) ∧ (∀ d ∈ rows, d.ordered n) := by
  have initial : Valid {next := count} := by constructor <;> simp
  obtain ⟨lo,ok,len,fields⟩ :=
    field_ok (xs:=args.toList) initial (Nat.le_refl count) [] (by simp) (by simpa)
  refine ⟨rfl,?_,lo,?_,?_⟩
  · simpa [layout] using len
  · simpa [layout] using fields
  · simpa [layout] using ok.order

#print axioms queryRows_ordered

-- A repeated variable exposes the same temporary to both fields.
-- Two occurrences of a cast, however, each allocate a new operand.
#guard
  let plus := Calc.bin .add false (.var 0) (.lit 1 true)
  let cast := Calc.bin .mul true (.widen (.var 0)) (.lit 1 true)
  queryRows "p" 1 #[plus,plus] ==
    ["query %2 := (+ %0 1)", "query (p %2 %2)"] &&
  queryRows "p" 1 #[cast,cast] ==
    ["query %3 := (int_mul (of_nat %0) 1)", "query %7 := (int_mul (of_nat %0) 1)", "query (p %3 %7)"]
namespace QueryRows

private def Reads (s : Builder) (i : Nat) :=
  ∃ b ∈ s.bindings, b.left.input = i ∨ b.right.input = i

-- Keep the operand read by each allocated reference in the proof.
-- An explicit of_nat allocates a fresh node carrying the underlying
-- index. It cannot be confused with a memoized binary or literal.
private structure Origins (n : Nat) (s : Builder) (u : Nat → Nat) : Prop where
  size : n ≤ s.next
  source : ∀ i < n, u i = i
  unused : ∀ i, s.next ≤ i → u i = i
  lit : ∀ (k : Int × Bool) (i : Nat), s.literals[k]? = some i → n ≤ i ∧ i < s.next ∧ u i = i
  term : ∀ (k : String × Nat × Nat) (i : Nat), s.terms[k]? = some i →
    n ≤ i ∧ i < s.next ∧ u i = i ∧ k.2.1 < i ∧ k.2.2 < i ∧
      ∀ j < n, u k.2.1 = j ∨ u k.2.2 = j → Reads s j
  outputs : ∀ b ∈ s.bindings, n ≤ b.out

variable {n : Nat} {s : Builder} {u : Nat → Nat}

private theorem Origins.literal (h : Origins n s u) (k) :
    Origins n {s with next := s.next+1,literals := s.literals.insert k s.next} u := by
  refine ⟨Nat.le_succ_of_le h.size,h.source,fun _ hi => h.unused _ (Nat.le_of_succ_le hi),
    ?_,?_,h.outputs⟩
  · intro key i hit
    simp only [Std.HashMap.getElem?_insert] at hit
    split at hit
    · cases hit; exact ⟨h.size,Nat.lt_succ_self _,h.unused _ (Nat.le_refl _)⟩
    · obtain ⟨lo,hi,own⟩ := h.lit _ _ hit
      exact ⟨lo,Nat.lt_succ_of_lt hi,own⟩
  · intro key i hit
    obtain ⟨lo,hi,rest⟩ := h.term key i hit
    exact ⟨lo,Nat.lt_succ_of_lt hi,rest⟩

private def record (u : Nat → Nat) (k target i : Nat) := if i = k then target else u i

private theorem Origins.cast (h : Origins n s u) (target : Nat) :
    Origins n {s with next := s.next+1} (record u s.next target) := by
  have same {j} (lt : j < s.next) : record u s.next target j = u j :=
    if_neg (Nat.ne_of_lt lt)
  refine ⟨Nat.le_succ_of_le h.size,?_,?_,?_,?_,h.outputs⟩
  · intro i hi
    exact (same (Nat.lt_of_lt_of_le hi h.size)).trans (h.source _ hi)
  · intro i hi
    change s.next + 1 ≤ i at hi
    rw [record,if_neg (by omega),h.unused _ (by omega)]
  · intro key i hit
    obtain ⟨lo,hi,own⟩ := h.lit _ _ hit
    exact ⟨lo,Nat.lt_succ_of_lt hi,(same hi).trans own⟩
  · intro key i hit
    obtain ⟨lo,hi,own,left,right,read⟩ := h.term _ _ hit
    refine ⟨lo,Nat.lt_succ_of_lt hi,(same hi).trans own,left,right,?_⟩
    rw [same (Nat.lt_trans left hi),same (Nat.lt_trans right hi)]
    exact read

private theorem read_emit (s name x y i) :
    Reads (emit s name x y) i ↔ Reads s i ∨ x.input = i ∨ y.input = i := by
  simp [Reads,emit]
  grind

private theorem Origins.binary (h : Origins n s u) {x y : Ref} (name)
    (lx : x.index < s.next) (ly : y.index < s.next)
    (ex : u x.index = x.input) (ey : u y.index = y.input) :
    Origins n (emit s name x y) u := by
  have size := h.size
  have grow : s.next ≤ (emit s name x y).next := by simp [emit]
  refine ⟨Nat.le_trans size grow,h.source,fun _ hi => h.unused _ (Nat.le_trans grow hi),?_,?_,?_⟩
  · intro key i hit
    obtain ⟨lo,hi,own⟩ := h.lit _ _ hit
    exact ⟨lo,Nat.lt_of_lt_of_le hi grow,own⟩
  · intro key i hit
    simp only [emit,Std.HashMap.getElem?_insert] at hit
    split at hit
    · next same =>
      obtain rfl := eq_of_beq same
      cases hit
      refine ⟨size,by simp [emit],h.unused _ (Nat.le_refl _),lx,ly,?_⟩
      intro j _ member
      exact (read_emit ..).mpr (.inr (by simpa only [ex,ey] using member))
    · obtain ⟨lo,hi,own,left,right,read⟩ := h.term _ _ hit
      refine ⟨lo,Nat.lt_of_lt_of_le hi grow,own,left,right,?_⟩
      exact fun j bound member => (read_emit ..).mpr (.inl (read j bound member))
  · intro b mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact size
    · exact h.outputs b old

private structure Issued (n : Nat) (s : Builder) (u : Nat → Nat)
    (x : Calc) (r : Ref) (t : Builder) (v : Nat → Nat) : Prop where
  origins : Origins n t v
  grows : s.next ≤ t.next
  keeps : ∀ i < s.next, v i = u i
  link : (∀ i ∈ x.variables, i < n) → r.index < t.next ∧ v r.index = r.input
  uses : ∀ i < n, i ∈ x.variables ↔ i ∈ x.computedVars ∨ r.input = i
  seen : ∀ i < n, Reads t i ↔ Reads s i ∨ i ∈ x.computedVars

private theorem required {x : Calc} {n wanted ids} (ok : x.require wanted = some ids)
    (scope : ∀ i ∈ x.variables, i < n) : x.supported n := by
  refine ⟨⟨_,_,ok⟩,?_⟩
  unfold Calc.computedVars
  split <;> simp_all

private theorem lowering {x : Calc} (ok : x.supported n) (good : Origins n s u) :
    ∃ v, Issued n s u x (lower x s).1 (lower x s).2 v := by
  induction x generalizing s u with
  | var i =>
    rw [lower]
    refine ⟨u,good,Nat.le_refl _,fun _ _ => rfl,?_,?_,?_⟩
    · intro scope
      have h := scope i (List.mem_cons_self ..)
      exact ⟨Nat.lt_of_lt_of_le h good.size,good.source i h⟩
    · simp [Calc.variables,Calc.computedVars,Calc.inner,ref,Ref.input,eq_comm]
    · simp [Calc.computedVars,Calc.inner]
  | lit z kind =>
    rw [lower]
    split
    · next i hit =>
      obtain ⟨lo,hi,own⟩ := good.lit _ _ hit
      refine ⟨u,good,Nat.le_refl _,fun _ _ => rfl,fun _ => ⟨hi,own⟩,?_,?_⟩
      · intro j small
        simp [Calc.variables,Calc.computedVars,Calc.inner,Ref.input,show i ≠ j by omega]
      · simp [Calc.computedVars,Calc.inner]
    · refine ⟨u,good.literal _,Nat.le_succ _,fun _ _ => rfl,
        fun _ => ⟨Nat.lt_succ_self _,good.unused _ (Nat.le_refl _)⟩,?_,?_⟩
      · intro j small
        have := good.size
        simp [Calc.variables,Calc.computedVars,Calc.inner,Ref.input,show s.next ≠ j by omega]
      · intro j _
        change Reads s j ↔ _
        simp [Calc.computedVars,Calc.inner]
  | widen x ih =>
    obtain ⟨⟨wanted,ids,accept⟩,scope⟩ := ok
    have allowed : x.require true = some ids := by
      cases wanted <;> simp_all [Calc.require]
    have inner : x.inner = x ∧ x.cast = false := by
      cases x <;> simp_all [Calc.require,Calc.inner,Calc.cast]
    have vars : (Calc.widen x).computedVars = x.computedVars := by
      unfold Calc.computedVars
      rw [inner.1]
      rfl
    rw [vars] at scope
    have first := ih ⟨⟨_,_,allowed⟩,scope⟩ good
    have wrapped := wrapped_at x s
    rw [lower]
    cases found : lower x s with
    | mk r t =>
      rw [found] at first wrapped
      obtain ⟨v,proof⟩ := first
      have direct : r.input = r.index := by
        have empty : r.wrapped = none := by simpa [inner.2] using wrapped
        simp [Ref.input,empty]
      refine ⟨_,proof.origins.cast r.index,Nat.le_succ_of_le proof.grows,?_,?_,?_,?_⟩
      · intro j small
        have := proof.grows
        rw [record,if_neg (by omega),proof.keeps _ small]
      · intro _
        exact ⟨Nat.lt_succ_self _,by simp [record,Ref.input]⟩
      · intro j small
        rw [vars,Calc.variables]
        change _ ↔ _ ∨ r.index = j
        rw [← direct]
        exact proof.uses j small
      · intro j small
        rw [vars]
        exact proof.seen j small
  | bin op force x y left right =>
    obtain ⟨⟨wanted,ids,accept⟩,scope⟩ := ok
    change ∀ j ∈ x.variables ++ y.variables, j < n at scope
    obtain ⟨xs,ys⟩ := List.forall_mem_append.mp scope
    simp [Calc.require,guard,Option.bind_eq_some_iff] at accept
    obtain ⟨_,_,lx,_,ry,_⟩ := accept
    have first := left (required lx xs) good
    rw [lower]
    cases L : lower x s with
    | mk a b =>
      rw [L] at first
      obtain ⟨v,l⟩ := first
      have second := right (required ry ys) l.origins
      dsimp only
      cases R : lower y b with
      | mk d c =>
        rw [R] at second
        obtain ⟨w,r⟩ := second
        have step := Nat.le_trans l.grows r.grows
        have kept (i) (less : i < s.next) : w i = u i :=
          (r.keeps i (Nat.lt_of_lt_of_le less l.grows)).trans (l.keeps i less)
        obtain ⟨lo,own⟩ := l.link xs
        have bound := Nat.lt_of_lt_of_le lo r.grows
        have aEq := (r.keeps _ lo).trans own
        obtain ⟨hi,dEq⟩ := r.link ys
        have combined (i) (small : i < n) :
            Reads c i ∨ a.input = i ∨ d.input = i ↔
              Reads s i ∨ i ∈ x.variables ++ y.variables := by
          rw [r.seen i small,l.seen i small,List.mem_append,l.uses i small,r.uses i small]
          grind
        dsimp only
        split
        · next j hit =>
          obtain ⟨start,endAt,back,_,_,found⟩ := r.origins.term _ _ hit
          refine ⟨w,r.origins,step,kept,fun _ => ⟨endAt,back⟩,?_,?_⟩
          · intro i small
            simp [Calc.computedVars,Calc.inner,ref,Ref.input,show j ≠ i by omega]
          · intro i small
            change Reads c i ↔ Reads s i ∨ i ∈ x.variables ++ y.variables
            rw [← combined i small]
            exact ⟨Or.inl,fun hit => hit.elim id (fun h =>
              found i small (by simpa only [aEq,dEq] using h))⟩
        · have latest : n ≤ c.next := r.origins.size
          refine ⟨w,r.origins.binary _ bound hi aEq dEq,
            Nat.le_trans step (Nat.le_add_right _ _),kept,
            fun _ => ⟨by simp [ref,emit],r.origins.unused _ (Nat.le_refl _)⟩,?_,?_⟩
          · intro i small
            simp [Calc.computedVars,Calc.inner,ref,Ref.input,show c.next ≠ i by omega]
          · intro i small
            exact (read_emit c (binary op force) a d i).trans (combined i small)

private theorem support (xs : List Calc) (ok : ∀ x ∈ xs, x.supported n)
    (good : Origins n s u) (prior : List Ref) :
    let final := (xs.foldl field (prior,s)).2
    (∀ b ∈ final.bindings, n ≤ b.out) ∧
      ∀ i < n, Reads final i ↔ Reads s i ∨ i ∈ xs.flatMap Calc.computedVars := by
  induction xs generalizing s u prior with
  | nil => exact ⟨good.outputs,by simp⟩
  | cons x xs ih =>
    obtain ⟨accepted,more⟩ := List.forall_mem_cons.mp ok
    obtain ⟨v,written⟩ := lowering accepted good
    obtain ⟨bound,equal⟩ := ih more written.origins ((lower x s).1::prior)
    rw [List.foldl_cons]
    refine ⟨bound,fun i small => ?_⟩
    rw [field,equal i small,written.seen i small,List.flatMap_cons,List.mem_append,or_assoc]

-- The LF reader walks definitions backwards, deleting each temporary
-- and adding its operands. Only nodes in the original variable prefix
-- are free inputs in this scalar language. Iterate in sorted ID order.
private def consume (used : Std.TreeSet Nat) (b : Binding) :=
  ((used.erase b.out).insert b.left.input).insert b.right.input

def resolve (count : Nat) (rows : List Binding) :=
  (rows.reverse.foldl consume ∅).toList.filter (· < count)

private theorem walk {i : Nat} (bs : List Binding)
    (later : ∀ b ∈ bs, n ≤ b.out) (small : i < n) (used : Std.TreeSet Nat) :
    i ∈ bs.foldl consume used ↔
      i ∈ used ∨ ∃ b ∈ bs, b.left.input = i ∨ b.right.input = i := by
  induction bs generalizing used with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hi,bound⟩ := List.forall_mem_cons.mp later
    rw [List.foldl_cons,ih bound]
    simp [consume,Std.TreeSet.mem_erase,Std.TreeSet.mem_insert,show b.out ≠ i by omega]
    grind

theorem resolve_input (count : Nat) (fields : Array Calc)
    (ok : ∀ x ∈ fields, x.supported count) {i} (small : i < count) :
    let rows := (layout count fields).2.1
    (i ∈ resolve count rows ↔ ∃ b ∈ rows, b.left.input = i ∨ b.right.input = i) ∧
    (i ∈ resolve count rows ↔ i ∈ fields.toList.flatMap Calc.computedVars) := by
  have start : Origins count {next:=count} id := by
    constructor <;> simp
  let last := (fields.toList.foldl field ([],{next:=count})).2
  have all := support fields.toList (by simpa using ok) start []
  have seen : Reads last i ↔ i ∈ fields.toList.flatMap Calc.computedVars := by
    simpa [Reads,last] using all.2 _ small
  have found : i ∈ resolve count (layout count fields).2.1 ↔ Reads last i := by
    simpa [resolve,layout,Reads,last,small] using walk last.bindings all.1 small ∅
  exact ⟨by simpa [layout,last,Reads] using found,found.trans seen⟩

theorem resolve_eq (count : Nat) (fields : Array Calc)
    (ok : ∀ x ∈ fields, x.supported count) :
    resolve count (layout count fields).2.1 =
      (List.range count).filter (fields.toList.flatMap Calc.computedVars).contains := by
  let last := (fields.toList.foldl field ([],{next:=count})).2
  let found := last.bindings.foldl consume ∅
  have mem (i) (small : i < count) :
      i ∈ found ↔ i ∈ fields.toList.flatMap Calc.computedVars := by
    simpa [resolve,layout,last,found,small] using (resolve_input count fields ok small).2
  simp only [resolve,layout,List.reverse_reverse]
  have ordered : found.toList.Pairwise (· < ·) :=
    Std.TreeSet.ordered_toList.imp fun lt => Nat.compare_eq_lt.mp lt
  apply List.Perm.eq_of_sorted (fun _ _ _ _ a b => (Nat.lt_asymm a b).elim)
    (ordered.filter _) (List.pairwise_lt_range.filter _)
  apply List.perm_iff_count.mpr
  intro i
  have left := (ordered.filter (fun j => decide (j < count))).imp Nat.ne_of_lt
  have right := (List.pairwise_lt_range (n:=count)).imp Nat.ne_of_lt
  rw [List.Nodup.count left,List.Nodup.count (right.filter _)]
  by_cases small : i < count
  · simp [small,mem _ small]
  · simp [small]

#print axioms resolve_input
#print axioms resolve_eq
end QueryRows
end No.SignedText

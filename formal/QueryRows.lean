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

private def binary : Op → Bool → String
  | .add, true => "int_add"
  | .mul, true => "int_mul"
  | .sub, true => "sub"
  | .add, false => "+"
  | .mul, false => "*"
  | .sub, false => "-"

-- Allocation order includes the expression and definition slots after
-- each new output. The surface row names only the output.
private structure Builder where
  next : Nat
  literals : Std.HashMap (Int × Bool) Nat := {}
  terms : Std.HashMap (String × Nat × Nat) Nat := {}
  bindings : List Binding := []

private def lower : Calc → Builder → Ref × Builder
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
    | none =>
      (ref c.next,{ c with
        next := c.next+3
        terms := c.terms.insert key c.next
        bindings := ⟨c.next,name,x,y⟩ :: c.bindings })

private def field (a : List Ref × Builder) (x : Calc) :=
  let (r,b) := lower x a.2
  (r :: a.1,b)

def layout (count : Nat) (args : Array Calc) : List Ref × List Binding × Nat :=
  let (fields,b) := args.toList.foldl field ([],{next := count})
  (fields.reverse,b.bindings.reverse,b.next)

private theorem wrapped_at (x : Calc) (s : Builder) :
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
          simp only [Std.HashMap.getElem?_insert] at got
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
          refine ⟨Nat.le_trans went inc,⟨?_,?_,?_⟩,by simp [ref]⟩
          · exact fun k i got => Nat.lt_of_lt_of_le (hc.lit _ _ got) inc
          · intro k i got
            simp only [Std.HashMap.getElem?_insert] at got
            split at got
            · cases got; simp
            · exact Nat.lt_of_lt_of_le (hc.term _ _ got) inc
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | mem
            · exact ⟨Nat.lt_of_lt_of_le hx le',hy,by simp⟩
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
end No.SignedText

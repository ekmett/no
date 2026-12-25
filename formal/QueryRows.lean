import Calculation

/- Query-row rendering for the computed scalar fragment of src/core/anf.rs.
   References use compact source variable ordinals. Repeated expressions
   reuse the same output, while every explicit cast has its own slot. -/
namespace No.SignedText

namespace QueryRows

structure Ref where
  index : Nat
  text : String

def ref (i : Nat) : Ref := ⟨i,s!"%{i}"⟩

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
    | some i => (⟨i,text⟩,s)
    | none => (⟨s.next,text⟩,
      { s with next := s.next+1, literals := s.literals.insert (z,n) s.next })
  | .widen x, s =>
    let (u,b) := lower x s
    (⟨b.next,s!"(of_nat {u.text})"⟩,{ b with next := b.next+1 })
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

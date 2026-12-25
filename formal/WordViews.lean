import IntegerWide
import IntegerCompare
import AffineProjection

/- Images and intersections of live signed domains. The bound and
   exclusion fields contain only explicit facts. The enumeration
   default of an unconstrained input never travels along a view. -/
namespace No.WordPool.Centered
open SharedCalc.Pooled Arithmetic SignedText

abbrev Live (s : Store) (w : Word) (z : Int) := Holds s ⟨w,false⟩ (z,false)

variable {h : Hash} {s : Store} {a b : Word} {x y : Int}

theorem literal (s : Store) (n : UInt64) : Live s (single n) n.toNat :=
  ⟨rfl,field false false (.inline (single n)),rfl,Prod.ext (congrArg Int.ofNat (single_exact n).1) rfl⟩

def operation (h : Hash) (s : Store) (op : Op) :=
  match op with
  | .add => Arithmetic.add h s
  | .sub => Arithmetic.sub h s
  | .mul => Arithmetic.mul h s

theorem applied (ok : History h s) (room : s.values.size < radix)
    (op : Op) (left : Live s a x) (right : Live s b y) :
    ∃ w t, operation h s op a b = some (w,t) ∧
      Live t w (op.eval x y) ∧ Growth h s t 1 := by
  obtain ⟨la,z,ra,va⟩ := left
  obtain ⟨lb,v,rb,vb⟩ := right
  have eq : operation h s op a b = some (issue h s (op.eval x y)) := by
    have first : z.value = x := congrArg Prod.fst va
    have last : v.value = y := congrArg Prod.fst vb
    cases op <;> simp [operation,add_eq ok room la lb ra rb,sub_eq ok room la lb ra rb,
      mul_eq ok room la lb ra rb,Op.eval,first,last]
  have stored := allocated ok room (op.eval x y,false)
  rw [materialize_eq] at stored
  exact ⟨_,_,eq,stored⟩

theorem divided (ok : History h s) (room : s.values.size + 3 ≤ radix)
    (left : Live s a x) (right : Live s b y) (nz : y ≠ 0) :
    ∃ w r t, Arithmetic.divide Binary.wide h s a b = some (w,r,t) ∧
      Live t w (x/y) ∧ Live t r (x%y) ∧ Growth h s t 3 := by
  obtain ⟨la,z,ra,va⟩ := left
  obtain ⟨lb,v,rb,vb⟩ := right
  have step := Binary.divide_eq ok room la lb ra rb
  have first : z.value = x := congrArg Prod.fst va
  have last : v.value = y := congrArg Prod.fst vb
  rw [first,last] at step
  cases result : Arithmetic.divide Binary.wide h s a b with
  | none =>
    rw [result,Division] at step
    omega
  | some out =>
    obtain ⟨q,r,t⟩ := out
    rw [result,Division] at step
    exact ⟨q,r,t,rfl,step.2.2.1,step.2.2.2,step.2.1⟩

theorem less (ok : History h s) (left : Live s a x) (right : Live s b y) :
    lessSigned s a b = some (decide (x < y)) := by
  obtain ⟨sa,p,ra,pv⟩ := left
  obtain ⟨sb,q,rb,qv⟩ := right
  have first : p.value = x := congrArg Prod.fst pv
  have second : q.value = y := congrArg Prod.fst qv
  rw [← first,← second]
  exact lessSigned_eq ok sa sb ra rb

end No.WordPool.Centered

namespace No.WordPool.Views
open SharedCalc.Pooled Centered AffineView SignedText

def Reads (s : Store) : Option Word → Option Int → Prop
  | none,none => True
  | some w,some x => Live s w x
  | _,_ => False

def Aligned (s : Store) (ws : List Word) (xs : List Int) :=
  ∀ i : Nat, Reads s ws[i]? xs[i]?

structure Region where
  low : Option Word
  high : Option Word
  excluded : List Word

structure Represents (s : Store) (r : Region) (d : Domain) : Prop where
  low : Reads s r.low d.low
  high : Reads s r.high d.high
  excluded : Aligned s r.excluded d.excluded

variable {h : Hash} {s t : Store} {r : Region} {d : Domain} {w : Word} {x : Int}

theorem Reads.kept {a b} (ok : Reads s a b) (old : Preserves s.values t.values) :
    Reads t a b := by
  cases a <;> cases b <;> try contradiction
  · trivial
  · exact Holds.kept ok old

theorem Represents.kept (ok : Represents s r d) (old : Preserves s.values t.values) :
    Represents t r d :=
  ⟨ok.low.kept old,ok.high.kept old,fun i => (ok.excluded i).kept old⟩

private theorem Reads.origin {a b} (ok : Reads s a b) (live : History h s) (value : Live s w x) :
    a = some w ↔ b = some x := by
  cases a <;> cases b <;> try contradiction
  · simp
  · rw [Option.some.injEq,Option.some.injEq]
    exact SharedCalc.Pooled.same live ok value

theorem Aligned.member {ws xs} (ok : Aligned s ws xs) (live : History h s)
    (value : Live s w x) : w ∈ ws ↔ x ∈ xs := by
  rw [List.mem_iff_getElem?,List.mem_iff_getElem?]
  exact exists_congr fun i => (ok i).origin live value

def bound (s : Store) (w : Word) (low : Bool) : Option Word → Option Bool
  | none => some true
  | some y => (if low then Arithmetic.lessSigned s w y else Arithmetic.lessSigned s y w).map (!·)

private theorem bound_eq {a b} (ok : Reads s a b) (live : History h s)
    (value : Live s w x) (low : Bool) :
    bound s w low a = some (decide (∀ y ∈ b, if low then y ≤ x else x ≤ y)) := by
  cases a <;> cases b <;> try contradiction
  · simp [bound]
  · cases low <;> simp [bound,Centered.less live value ok,Centered.less live ok value] <;>
      apply Bool.eq_iff_iff.mpr <;> simp

def allows (s : Store) (r : Region) (w : Word) : Option Bool := do
  unless ← bound s w true r.low do return false
  unless ← bound s w false r.high do return false
  return !r.excluded.contains w

scoped instance (d : Domain) (x : Int) : Decidable (d.allows x) := by
  unfold Domain.allows;infer_instance

theorem allows_eq (ok : Represents s r d) (live : History h s) (value : Live s w x) :
    allows s r w = some (decide (d.allows x)) := by
  rw [allows,bound_eq ok.low live value,bound_eq ok.high live value]
  have excluded : r.excluded.contains w = decide (x ∈ d.excluded) :=
    Bool.eq_iff_iff.mpr (by simp [ok.excluded.member live value])
  simp only [bind,Option.bind,pure,Domain.allows,excluded,Bool.decide_and,decide_not,if_false,
    if_true,Bool.false_eq_true]
  cases decide (∀ l ∈ d.low, l ≤ x) <;> cases decide (∀ h ∈ d.high, x ≤ h) <;> rfl

private theorem cons {ws xs} :
    Aligned s (w::ws) (x::xs) ↔ Live s w x ∧ Aligned s ws xs := by
  constructor
  · intro ok
    exact ⟨ok 0,fun i => ok (i+1)⟩
  · rintro ⟨a,b⟩ (_|i)
    · exact a
    · exact b i

private theorem empty : Aligned s [] [] := fun i => by simp [Reads]

theorem Aligned.kept {ws xs} (ok : Aligned s ws xs) (old : Preserves s.values t.values) :
    Aligned t ws xs := fun i => (ok i).kept old

theorem Aligned.length {ws xs} (ok : Aligned s ws xs) : ws.length = xs.length := by
  have eq (i : Nat) : ws[i]? = none ↔ xs[i]? = none := by
    have p := ok i
    cases a : ws[i]? <;> cases b : xs[i]? <;> rw [a,b] at p <;> first | contradiction | simp
  have one := eq ws.length
  have two := eq xs.length
  simp at one two
  omega

theorem Aligned.append {ws xs vs ys} (a : Aligned s ws xs) (b : Aligned s vs ys) :
    Aligned s (ws ++ vs) (xs ++ ys) := by
  induction ws generalizing xs with
  | nil =>
    have eq := a.length
    cases xs <;> first | exact b | contradiction
  | cons w ws ih =>
    cases xs with
    | nil => exact absurd a.length (by simp)
    | cons x xs =>
      obtain ⟨p,q⟩ := cons.mp a
      exact cons.mpr ⟨p,ih q⟩

variable {f : View} {v : Word}

def eval (h : Hash) (s : Store) (reflected : Bool) (offset point : Word) :=
  operation h s (if reflected then .sub else .add) offset point

theorem eval_ok (live : History h s) (room : s.values.size < radix)
    (offset : Live s v f.offset) (point : Live s w x) :
    ∃ y t, eval h s f.reflected v w = some (y,t) ∧
      Live t y (f.eval x) ∧ Growth h s t 1 := by
  obtain ⟨y,t,called,held,more⟩ := applied live room
    (if f.reflected then .sub else .add) offset point
  exact ⟨y,t,called,by
    cases flag : f.reflected <;> simpa [flag,Op.eval,View.eval,Int.add_comm] using held,more⟩

def inverse (h : Hash) (s : Store) (reflected : Bool) (offset : Word) :=
  if reflected then some (offset,s) else operation h s .sub (single 0) offset

theorem inverse_ok (live : History h s) (room : s.values.size < radix)
    (offset : Live s v f.offset) :
    ∃ w t, inverse h s f.reflected v = some (w,t) ∧
      Live t w f.inverse.offset ∧ Growth h s t 1 := by
  cases flag : f.reflected with
  | true => exact ⟨v,s,rfl,by simpa [View.inverse,flag] using offset,Growth.refl live _⟩
  | false =>
    obtain ⟨y,t,call,held,more⟩ := applied live room .sub (literal s 0) offset
    exact ⟨y,t,call,by simpa [View.inverse,flag,Op.eval] using held,more⟩

theorem inverse_inverse (f : View) : f.inverse.inverse = f := by
  cases f with
  | mk b n => cases b <;> simp [View.inverse]

def compose (h : Hash) (s : Store) (left right : Bool) (a b : Word) := do
  let (offset,t) ← eval h s left a b
  return (left != right,offset,t)

theorem compose_ok (live : History h s) (room : s.values.size < radix)
    {g : View} (one : Live s v f.offset) (two : Live s w g.offset) :
    ∃ y t, compose h s f.reflected g.reflected v w = some ((f.comp g).reflected,y,t) ∧
      Live t y (f.comp g).offset ∧ Growth h s t 1 := by
  obtain ⟨y,t,call,held,more⟩ := eval_ok live room one two
  exact ⟨y,t,by simp [compose,call,View.comp],held,more⟩

-- Intersect with one endpoint. Ties preserve the existing word.
def tighten (s : Store) (low : Bool) : Option Word → Option Word → Option (Option Word)
  | a,none => some a
  | none,b => some b
  | some a,some b => do
    let replace ← if low then Arithmetic.lessSigned s a b else Arithmetic.lessSigned s b a
    return some (if replace then b else a)

theorem tighten_ok (live : History h s) {a b x y} (left : Reads s a x) (right : Reads s b y)
    (low : Bool) :
    ∃ out, tighten s low a b = some out ∧
      Reads s out (Option.merge (if low then max else min) x y) := by
  cases b <;> cases y <;> try contradiction
  · cases a <;> cases x <;> first | contradiction | exact ⟨_,rfl,left⟩
  cases a <;> cases x <;> try contradiction
  · exact ⟨_,rfl,right⟩
  next b y a x =>
    cases low
    · by_cases hit : y < x
      · exact ⟨some b,by simp [tighten,Centered.less live right left,hit],by
          simpa [Option.merge,Int.min_eq_right (Int.le_of_lt hit)] using right⟩
      · exact ⟨some a,by simp [tighten,Centered.less live right left,hit],by
          simpa [Option.merge,Int.min_eq_left (Int.le_of_not_gt hit)] using left⟩
    · by_cases hit : x < y
      · exact ⟨some b,by simp [tighten,Centered.less live left right,hit],by
          simpa [Option.merge,Int.max_eq_right (Int.le_of_lt hit)] using right⟩
      · exact ⟨some a,by simp [tighten,Centered.less live left right,hit],by
          simpa [Option.merge,Int.max_eq_left (Int.le_of_not_gt hit)] using left⟩

private def endpoint (h : Hash) (s : Store) (reflected : Bool) (offset : Word)
    (low : Bool) (target : Option Word) : Option Word → Option (Option Word × Store)
  | none => some (target,s)
  | some x => do
    let (y,t) ← eval h s reflected offset x
    return (← tighten t low target (some y),t)

private theorem endpoint_ok (live : History h s) (room : s.values.size < radix)
    (offset : Live s v f.offset) {a b x y} (left : Reads s a x) (right : Reads s b y)
    (low : Bool) :
    ∃ out t, endpoint h s f.reflected v low a b = some (out,t) ∧
      Reads t out (Option.merge (if low then max else min) x (y.map f.eval)) ∧ Growth h s t 1 := by
  cases b <;> cases y <;> try contradiction
  · exact ⟨a,s,rfl,by cases x <;> exact left,Growth.refl live _⟩
  obtain ⟨word,t,called,held,more⟩ := eval_ok live room offset right
  have got : Reads t (some word) (some _) := held
  obtain ⟨out,hit,result⟩ := tighten_ok more.live (left.kept more.same) got low
  exact ⟨out,t,by simp [endpoint,called,hit],result,more⟩

private def exclusions (h : Hash) (reflected : Bool) (offset : Word) :
    Store → List Word → Option (List Word × Store)
  | s,[] => some ([],s)
  | s,w::ws => do
    let (y,t) ← eval h s reflected offset w
    let (ys,u) ← exclusions h reflected offset t ws
    return (y::ys,u)

private theorem exclusions_ok (live : History h s) {ws : List Word} {xs : List Int} (room : s.values.size + xs.length ≤ radix)
    (offset : Live s v f.offset) (values : Aligned s ws xs) :
    ∃ ys t, exclusions h f.reflected v s ws = some (ys,t) ∧
      Aligned t ys (xs.map f.eval) ∧ Growth h s t xs.length := by
  induction ws generalizing s xs with
  | nil =>
    have eq := values.length
    cases xs <;> first | contradiction | exact ⟨_,_,rfl,empty,Growth.refl live _⟩
  | cons w ws ih =>
    cases xs with
    | nil => exact absurd values.length (by simp)
    | cons x xs =>
      obtain ⟨point,rest⟩ := cons.mp values
      rw [List.length_cons] at room
      obtain ⟨y,t,called,held,more⟩ := eval_ok live (by omega) offset point
      have space := more.limit
      obtain ⟨ys,u,run,out,last⟩ := ih more.live (by omega) (offset.kept more.same)
        (rest.kept more.same)
      exact ⟨y::ys,u,by simp [exclusions,called,run],cons.mpr ⟨held.kept last.same,out⟩,
        by rw [List.length_cons,Nat.add_comm];exact more.compose last⟩

-- The lower endpoint is always read first. Reflection permutes
-- the sources of the bounds, never the order of the excluded points.
def image (h : Hash) (s : Store) (reflected : Bool) (offset : Word)
    (target source : Region) : Option (Region × Store) := do
  let (low,t) ← endpoint h s reflected offset true target.low
    (if reflected then source.high else source.low)
  let (high,u) ← endpoint h t reflected offset false target.high
    (if reflected then source.low else source.high)
  let (holes,last) ← exclusions h reflected offset u source.excluded
  return (⟨low,high,target.excluded ++ holes⟩,last)

variable {q : Region} {e : Domain}

theorem image_ok (live : History h s) (room : s.values.size + 2 + e.excluded.length ≤ radix)
    (offset : Live s v f.offset) (target : Represents s r d) (source : Represents s q e) :
    ∃ out t, image h s f.reflected v r q = some (out,t) ∧
      Represents t out (d.intersect (e.image f)) ∧ Growth h s t (2+e.excluded.length) := by
  have lo : Reads s (if f.reflected then q.high else q.low)
      (if f.reflected then e.high else e.low) := by split <;> first | exact source.high | exact source.low
  have hi : Reads s (if f.reflected then q.low else q.high)
      (if f.reflected then e.low else e.high) := by split <;> first | exact source.low | exact source.high
  obtain ⟨low,t,a,x,one⟩ := endpoint_ok live (by omega) offset target.low lo true
  have count := one.limit
  obtain ⟨high,u,b,y,two⟩ := endpoint_ok one.live (by omega) (offset.kept one.same)
    (target.high.kept one.same) (hi.kept one.same) false
  have both := one.compose two
  have size := both.limit
  obtain ⟨holes,last,c,new,more⟩ := exclusions_ok both.live (by omega) (offset.kept both.same)
    (source.excluded.kept both.same)
  have grew := both.compose more
  refine ⟨⟨low,high,r.excluded ++ holes⟩,last,by simp [image,a,b,c],?_,grew⟩
  simp only [Domain.image,Domain.pull,inverse_inverse,show f.inverse.reflected = f.reflected from rfl]
  exact ⟨x.kept (two.compose more).same,y.kept more.same,(target.excluded.kept grew.same).append new⟩

-- The direction used by root_domains pulls a source restriction back
-- through the current final coordinate of that specific original slot.
def pull (h : Hash) (s : Store) (reflected : Bool) (offset : Word) (target source : Region) := do
  let (inv,t) ← inverse h s reflected offset
  image h t reflected inv target source

theorem pull_ok (live : History h s) (room : s.values.size + 3 + e.excluded.length ≤ radix)
    (offset : Live s v f.offset) (target : Represents s r d) (source : Represents s q e) :
    ∃ out t, pull h s f.reflected v r q = some (out,t) ∧
      Represents t out (d.intersect (e.pull f)) ∧ Growth h s t (3+e.excluded.length) := by
  obtain ⟨inv,t,init,held,more⟩ := inverse_ok live (by omega) offset
  have cap := more.limit
  obtain ⟨out,u,call,result,last⟩ := image_ok more.live (by omega) held (target.kept more.same)
    (source.kept more.same)
  have eq : f.inverse.reflected = f.reflected := rfl
  rw [eq] at call
  rw [Domain.image,inverse_inverse] at result
  exact ⟨out,u,by simp [pull,init,call],result,
    by rw [← show 1+(2+e.excluded.length) = 3+e.excluded.length by omega]; exact more.compose last⟩

#print axioms Represents.kept
#print axioms Aligned.member
#print axioms allows_eq
#print axioms eval_ok
#print axioms inverse_ok
#print axioms compose_ok
#print axioms tighten_ok
#print axioms image_ok
#print axioms pull_ok
end No.WordPool.Views

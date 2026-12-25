import WordEdges
import ComparisonWindow

/- The changing comparison asks about either of two integer points or
   a closed interval. Keep the same word pool through every narrowing. -/
namespace No.WordPool.Review
open Centered SharedCalc.Pooled AffineView Separator ComparisonWindow

structure Question where
  points : Bool
  low : Word
  high : Word

def Hits (s : Store) (q : Question) (x : Int) :=
  ∃ l u, Live s q.low l ∧ Live s q.high u ∧
    (if q.points then x = l ∨ x = u else l ≤ x ∧ x ≤ u)

variable {h : Hash} {s t : Store} {q : Question} {x : Int}

theorem Hits.kept (hit : Hits s q x) (old : Preserves s.values t.values) :
    Hits t q x := by
  obtain ⟨l,u,a,b,within⟩ := hit
  exact ⟨l,u,a.kept old,b.kept old,within⟩

-- Match Filter::review. A tightening requests filtering. For a
-- possible relaxation the side and strictness choose one endpoint to
-- move by one, while equality and disequality retain both points.
private def interval (h : Hash) (s : Store) (left strict rise : Bool) (lo hi : Word) :
    Option (Option Question × Store) := do
  if rise == left then return (none,s)
  if strict == left then
    let (z,t) ← operation h s .add lo (single 1)
    return (some ⟨false,z,hi⟩,t)
  let (z,t) ← operation h s .sub hi (single 1)
  return (some ⟨false,lo,z⟩,t)

def ask (h : Hash) (s : Store) (test : Test) (left : Bool) (a b : Word) :
    Option (Option Question × Store) := do
  let rise ← Arithmetic.lessSigned s a b
  let (lo,hi) := if rise then (a,b) else (b,a)
  match test with
  | .eq | .ne => return (some ⟨true,lo,hi⟩,s)
  | .lt => interval h s left true rise lo hi
  | .le => interval h s left false rise lo hi

private def Covers (s : Store) (q : Option Question) (w : ComparisonWindow.Window) :=
  ∀ p ∈ q, ∀ y, w.contains y → Hits s p y

private theorem interval_ok (live : History h s) (room : s.values.size < radix)
    {a b : Int} {lo hi} (low : Live s lo (min a b)) (high : Live s hi (max a b))
    (left strict rise : Bool) :
    ∃ q t, interval h s left strict rise lo hi = some (q,t) ∧ Growth h s t 1 ∧
      Covers t q ((if strict then Test.lt else Test.le).window left a b) := by
  by_cases filter : rise = left
  · exact ⟨none,s,by simp [interval,filter],Growth.refl live _,by simp [Covers]⟩
  by_cases moveLow : strict = left
  · obtain ⟨z,t,call,held,grow⟩ := applied live room .add low (literal s 1)
    refine ⟨some ⟨false,z,hi⟩,t,by simp [interval,filter,moveLow,call],grow,?_⟩
    rintro p hit y within
    obtain rfl := Option.some.inj hit
    refine ⟨min a b+1,max a b,held,high.kept grow.same,?_⟩
    subst strict
    cases left <;> simp [Test.window,ComparisonWindow.Window.contains,Domain.allows] at within ⊢ <;> exact within
  · obtain ⟨z,t,call,held,grow⟩ := applied live room .sub high (literal s 1)
    refine ⟨some ⟨false,lo,z⟩,t,by simp [interval,filter,moveLow,call],grow,?_⟩
    rintro p hit y within
    obtain rfl := Option.some.inj hit
    refine ⟨min a b,max a b-1,low.kept grow.same,held,?_⟩
    cases left <;> cases strict <;> simp [Test.window,ComparisonWindow.Window.contains,Domain.allows] at moveLow within ⊢ <;>
      exact within

theorem ask_ok (live : History h s) (room : s.values.size < radix) (test : Test) (left : Bool)
    {a b : Int} {u v} (old : Live s u a) (fresh : Live s v b) :
    ∃ q t, ask h s test left u v = some (q,t) ∧ Growth h s t 1 ∧
      ∀ p ∈ q, ∀ y, (test.window left a b).contains y → Hits t p y := by
  let rise := decide (a < b)
  let lo := if rise then u else v
  let hi := if rise then v else u
  have lower : Live s lo (min a b) := by
    by_cases lt : a < b
    · simpa [lo,rise,lt,Int.min_eq_left (Int.le_of_lt lt)] using old
    · simpa [lo,rise,lt,Int.min_eq_right (Int.le_of_not_gt lt)] using fresh
  have upper : Live s hi (max a b) := by
    by_cases lt : a < b
    · simpa [hi,rise,lt,Int.max_eq_right (Int.le_of_lt lt)] using fresh
    · simpa [hi,rise,lt,Int.max_eq_left (Int.le_of_not_gt lt)] using old
  rw [ask,Centered.less live old fresh]
  have pair : (if decide (a < b) then (u,v) else (v,u)) = (lo,hi) := by
    by_cases lt : a < b <;> simp [lo,hi,rise,lt]
  simp only [bind,Option.bind,pair,pure]
  cases test with
  | lt => exact interval_ok live room lower upper left true rise
  | le => exact interval_ok live room lower upper left false rise
  | eq | ne =>
    refine ⟨some ⟨true,lo,hi⟩,s,rfl,Growth.refl live _,?_⟩
    rintro p hit y within
    obtain rfl := Option.some.inj hit
    refine ⟨_,_,lower,upper,?_⟩
    simp [Test.window,ComparisonWindow.Window.contains] at within ⊢
    omega

-- Preserve the order of the endpoint pair through reflection.
def image (h : Hash) (s : Store) (reflected : Bool) (offset : Word) (q : Question) := do
  let (lo,t) ← Views.eval h s reflected offset (if reflected then q.high else q.low)
  let (hi,v) ← Views.eval h t reflected offset (if reflected then q.low else q.high)
  return (Question.mk q.points lo hi,v)

theorem image_ok (live : History h s) (room : s.values.size + 2 ≤ radix)
    {f : View} {w} (offset : Live s w f.offset) (hit : Hits s q x) :
    ∃ out t, image h s f.reflected w q = some (out,t) ∧ Growth h s t 2 ∧ Hits t out (f.eval x) := by
  obtain ⟨l,u,a,b,within⟩ := hit
  have low : Live s (if f.reflected then q.high else q.low)
      (if f.reflected then u else l) := by split <;> assumption
  have high : Live s (if f.reflected then q.low else q.high)
      (if f.reflected then l else u) := by split <;> assumption
  obtain ⟨y,t,first,lower,grow⟩ := Views.eval_ok live (by omega) offset low
  have size := grow.limit
  obtain ⟨z,r,second,upper,more⟩ :=
    Views.eval_ok grow.live (by omega) (offset.kept grow.same) (high.kept grow.same)
  refine ⟨⟨q.points,y,z⟩,r,by simp [image,first,second],grow.compose more,
    _,_,lower.kept more.same,upper,?_⟩
  cases sign : f.reflected <;> cases mode : q.points <;>
    simp [View.eval,sign,mode] at within ⊢ <;> omega

-- Equation::transport only reads constants and the frozen cut. Both
-- occurrences of an aliased position therefore get the same status.
def frozen (fixed : Nat → Option Word) (i : Nat) : Edges.Slot :=
  match fixed i with
  | none => .free
  | some w => .fixed w

def ports (e : Producer) := (Incidence.Factor.define e true).ports

private theorem selected_ports {heap values e link}
    (hit : Edges.selected heap values e = some link) :
    link.x ∈ ports e ∧ link.y ∈ ports e := by
  obtain ⟨c,choice,selected⟩ := Option.bind_eq_some_iff.mp hit
  have members : c.x ∈ ports e ∧ c.y ∈ ports e := by
    rw [Edges.pick] at choice
    split at choice <;> try contradiction
    all_goals cases choice; simp [ports,Incidence.Factor.ports]
  cases op : c.op <;> simp only [Edges.Choice.link,op] at selected
  · cases selected;exact members
  · cases selected;exact members
  · split at selected <;> try contradiction
    cases selected;exact members

abbrev Move := Nat × Question

def transport (h : Hash) (s : Store) (fixed : Nat → Option Word) (e : Producer)
    (i : Nat) (q : Question) : Option (Option Move × Store) := do
  let (out,t) ← Edges.edge h s (frozen fixed) e
  let some link := out | return (none,t)
  if i = link.x then
    let (inv,u) ← Views.inverse h t link.reflected link.offset
    let (next,last) ← image h u link.reflected inv q
    return (some (link.y,next),last)
  if i = link.y then
    let (next,last) ← image h t link.reflected link.offset q
    return (some (link.x,next),last)
  return (none,t)

private theorem free {fixed i} (slot : frozen fixed i = .free) : fixed i = none := by
  cases value : fixed i <;> simp [frozen,value] at slot ⊢

theorem transport_ok {fixed : Nat → Option Word} {e : Producer} {i : Nat} {v : No.Values}
    (live : History h s) (room : s.values.size + 3 ≤ radix) (cache : Numeral.Cached s)
    (known : ∀ j w, fixed j = some w → Live s w (v j))
    (valid : i ∈ ports e → Edges.holds e (fun j => v j)) (hit : Hits s q (v i)) :
    ∃ out t, transport h s fixed e i q = some (out,t) ∧ Growth h s t 3 ∧
      ∀ m ∈ out, i ∈ ports e ∧ m.1 ∈ ports e ∧ fixed m.1 = none ∧ Hits t m.2 (v m.1) := by
  have source : Edges.LoadedHeap s (frozen fixed) (fun j => v j) := by
    intro j w got
    cases read : fixed j <;> simp [frozen,read] at got
    subst w
    exact known _ _ read
  obtain ⟨out,call,ok⟩ := Edges.edge_ok live (by omega) cache source e
  rw [transport,call]
  cases out with
  | none => exact ⟨none,s,rfl,Growth.refl live _,by simp⟩
  | some row =>
    cases selected : Edges.selected (frozen fixed) (fun j => v j) e with
    | none => rw [selected] at ok; contradiction
    | some link =>
      rw [selected] at ok
      obtain ⟨encoded,shift⟩ := ok
      obtain ⟨x,y⟩ := selected_ports selected
      obtain ⟨first,last,equiv⟩ := Edges.selected_iff selected
        (show Edges.Extends (frozen fixed) (fun j => v j) (fun j => v j) from fun _ _ _ => rfl)
      rw [encoded]
      by_cases lhs : i = link.x
      · subst i
        obtain ⟨inv,t,back,held,grow⟩ := Views.inverse_ok live (by omega) shift
        have limit := grow.limit
        obtain ⟨next,u,step,more,carried⟩ :=
          image_ok grow.live (by omega) held (hit.kept grow.same)
        have forward : (v link.x : Int) = link.view.eval (v link.y) := equiv.mp (valid x)
        rw [forward,View.cancel] at carried
        have flip : link.view.inverse.reflected = link.view.reflected := rfl
        rw [flip] at step
        exact ⟨some (link.y,next),u,by simp [Links.encode,back,step],grow.compose more,
          by simpa using And.intro x (And.intro y (And.intro (free last) carried))⟩
      · by_cases rhs : i = link.y
        · subst i
          obtain ⟨next,t,step,more,carried⟩ := image_ok live (by omega) shift hit
          have forward : (v link.x : Int) = link.view.eval (v link.y) := equiv.mp (valid y)
          rw [← forward] at carried
          refine ⟨some (link.x,next),t,by simp [Links.encode,lhs,step],
            ⟨more.live,more.same,more.monotone,Nat.le_trans more.limit (by omega),more.rewind⟩,?_⟩
          simpa using And.intro y (And.intro x (And.intro (free first) carried))
        · exact ⟨none,s,by simp [Links.encode,lhs,rhs],Growth.refl live _,by simp⟩

#print axioms Hits.kept
#print axioms ask_ok
#print axioms image_ok
#print axioms transport_ok
end No.WordPool.Review

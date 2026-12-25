import QuadraticWindow
import RankedRuns

/- Certify a comparison for every integer in a closed interval. After
   collecting the guard at one representative, checking its endpoints
   alone would miss roots and forbidden values in the interior. -/
namespace No.SpanCheck
open QuadraticBounds RankedRuns FusedSweep AffineView

def eval (p : Line Int) (x : Int) := p.bias + term p.y p.x x

-- Strict comparison asks for the negative half-line. Disequality
-- uses the preimage of zero, with the opposite membership test.
private def target (bias : Int) (less : Bool) : Domain :=
  if less then ⟨none,some (-bias-1),[]⟩ else ⟨some (-bias),some (-bias),[]⟩

private def linear (b : Int) (out : Domain) : Window :=
  ⟨out.low.map (fun l => -((-l)/b)),out.high.map (· / b),.none⟩

private theorem linear_iff {b : Int} (pos : 0 < b) (out : Domain) (x : Int) :
    (linear b out).allows x ↔
      (∀ l ∈ out.low, l ≤ b*x) ∧ (∀ h ∈ out.high, b*x ≤ h) := by
  have lower (l : Int) : -((-l)/b) ≤ x ↔ l ≤ b*x := by
    have eq := Int.le_ediv_iff_mul_le (a:=-x) (b:=-l) pos
    rw [Int.neg_mul,Int.mul_comm x] at eq
    omega
  have upper (h : Int) : x ≤ h/b ↔ b*x ≤ h := by
    rw [Int.le_ediv_iff_mul_le pos,Int.mul_comm]
  cases lo : out.low <;> cases hi : out.high <;>
    simp [linear,Window.allows,Window.hull,Domain.allows,lo,hi,lower,upper]

private def preimage (p : Line Int) (less : Bool) : Window :=
  let out := target p.bias less
  if p.y ≠ 0 then restrict p.y p.x out
  else if 0 < p.x then linear p.x out
  else if p.x < 0 then (linear (-p.x) out).pull ⟨true,0⟩
  else if (if less then p.bias < 0 else p.bias = 0) then ⟨none,none,.none⟩
  else ⟨some 1,some 0,.none⟩

private theorem preimage_iff (p : Line Int) (less : Bool) (x : Int) :
    (preimage p less).allows x ↔ (if less then eval p x < 0 else eval p x = 0) := by
  simp only [preimage,eval]
  split
  · rw [restrict_iff (by assumption)]
    cases less <;> simp [target] <;> omega
  · rename_i hy
    have zero : p.y = 0 := by omega
    simp only [zero,term,Int.zero_mul,Int.zero_add]
    split
    · rw [linear_iff (by assumption)]
      cases less <;> simp [target] <;> omega
    · split
      · rw [Window.transport,linear_iff (by omega)]
        cases less <;> simp [target,View.eval,Int.neg_mul_neg] <;> omega
      · have constant : p.x = 0 := by omega
        simp only [constant,Int.zero_mul,Int.add_zero]
        cases less <;> simp <;> split <;> simp [Window.allows,Window.hull,Domain.allows] <;> omega

private def clip (s : Span) (w : Window) : Span :=
  ⟨max s.low (w.low.getD s.low),min s.high (w.high.getD s.high)⟩

private theorem clip_iff (s : Span) (w : Window) (x : Int) :
    s.has x ∧ w.allows x ↔ (clip s w).has x ∧ w.gap.allows x := by
  cases lo : w.low <;> cases hi : w.high <;>
    simp [clip,Span.has,Window.allows,Window.hull,Domain.allows,lo,hi] <;> grind

-- The gap is open. When its two endpoints are adjacent there is no
-- excluded integer, even if the input spans both rays.
private def uniform (s : Span) (w : Window) (inside : Bool) : Bool :=
  let c := clip s w
  let g := w.gap
  if inside then
    decide (s.high < s.low ∨ (c.low ≤ s.low ∧ s.high ≤ c.high ∧
      (s.high ≤ g.left ∨ g.right ≤ s.low ∨ g.right ≤ g.left + 1)))
  else decide (c.high < c.low ∨ (g.left < c.low ∧ c.high < g.right))

private theorem uniform_iff (s : Span) (w : Window) (inside : Bool) :
    uniform s w inside = true ↔ ∀ x, s.has x → (w.allows x ↔ inside = true) := by
  have eq := clip_iff s w
  simp only [Span.has,Gap.allows] at eq
  cases inside <;> simp [uniform,Span.has]
  · constructor
    · intro h x left right hit
      have := (eq x).mp ⟨⟨left,right⟩,hit⟩
      omega
    · intro h
      have excludes (x : Int) : ¬ (((clip s w).low ≤ x ∧ x ≤ (clip s w).high) ∧
          (x ≤ w.gap.left ∨ w.gap.right ≤ x)) := by
        intro hit
        obtain ⟨⟨left,right⟩,value⟩ := (eq x).mpr hit
        exact h x left right value
      have low := excludes (clip s w).low
      have high := excludes (clip s w).high
      omega
  · constructor
    · intro h x left right
      exact ((eq x).mpr (by omega)).2
    · intro h
      have covers (x : Int) (left : s.low ≤ x) (right : x ≤ s.high) :=
        (eq x).mp ⟨⟨left,right⟩,h x left right⟩
      have low := covers s.low
      have high := covers s.high
      have gap := covers (w.gap.left+1)
      omega

def check (s : Span) (p : Line Int) (less negated : Bool) : Bool :=
  uniform s (preimage p less) (less != negated)

theorem check_iff (s : Span) (p : Line Int) (less negated : Bool) :
    check s p less negated = true ↔ ∀ x, s.has x →
      ((if less then eval p x < 0 else eval p x ≠ 0) ↔ negated = false) := by
  rw [check,uniform_iff]
  cases less <;> cases negated <;> simp [preimage_iff]

theorem check_ok {s p less negated} (ok : check s p less negated = true) {x} (mem : s.has x) :
    (if less then eval p x < 0 else eval p x ≠ 0) ↔ negated = false :=
  (check_iff s p less negated).mp ok x mem

#print axioms check_iff
#print axioms check_ok
end No.SpanCheck

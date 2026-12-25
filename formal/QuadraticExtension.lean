import QuadraticWindow

/- Exact preimages for a polynomial of degree at most two. The hull
   of an equality can contain integers between its roots. Removing
   the whole interval would discard valid witnesses. -/
namespace No.QuadraticBounds
open AffineView

theorem restrict_bounds (a b x : Int) (lo hi : Option Int) :
    (restrict a b ⟨lo,hi,[]⟩).allows x ↔
      (∀ l ∈ lo, l ≤ term a b x) ∧ (∀ h ∈ hi, term a b x ≤ h) := by
  by_cases nz : a ≠ 0
  · exact restrict_iff nz b _ x
  obtain rfl : a = 0 := by omega
  simp only [restrict,Int.lt_irrefl,if_false,Window.allows,Window.hull,Domain.allows,
    Gap.none_allows,List.not_mem_nil,not_false_eq_true,and_true,term,Int.zero_mul,Int.zero_add]
  exact ScalarBounds.inverse_scale b x lo hi

def interval (a b c : Int) (low high : Option Int) :=
  restrict a b ⟨low.map (· - c),high.map (· - c),[]⟩

theorem interval_iff (a b c x : Int) (low high : Option Int) :
    (interval a b c low high).allows x ↔
      (∀ l ∈ low, l ≤ term a b x + c) ∧ (∀ h ∈ high, term a b x + c ≤ h) := by
  rw [interval,restrict_bounds]
  cases low <;> cases high <;> simp <;> omega

private def level (a b k : Int) := restrict a b ⟨some k,some k,[]⟩

-- Dropping the inner gap retains precisely the cap for a convex
-- polynomial, the floor for a concave one and both bounds for a line.
private theorem side {a b k y : Int} (hit : (level a b k).hull.allows y) :
    (0 ≤ a → term a b y ≤ k) ∧ (a ≤ 0 → k ≤ term a b y) := by
  have inside (lo hi : Option Int)
      (eq : (level a b k).hull = (restrict a b ⟨lo,hi,[]⟩).hull)
      (gap : (restrict a b ⟨lo,hi,[]⟩).gap = .none) :=
    (restrict_bounds a b y lo hi).mp ⟨eq ▸ hit,by rw [gap]; simp⟩
  by_cases pos : 0 < a
  · have h := inside none (some k)
      (by simp only [level,restrict,if_pos pos]; rfl)
      (by simp only [restrict,if_pos pos]; rfl)
    exact ⟨fun _ => h.2 k rfl, fun _ => by omega⟩
  by_cases neg : a < 0
  · have h := inside (some k) none
      (by simp only [level,restrict,if_neg pos,if_pos neg]; rfl)
      (by simp only [restrict,if_neg pos,if_pos neg]; rfl)
    exact ⟨fun _ => by omega,fun _ => h.1 k rfl⟩
  have h := inside (some k) (some k) rfl
    (by simp only [restrict,if_neg pos,if_neg neg])
  exact ⟨fun _ => h.2 k rfl,fun _ => h.1 k rfl⟩

private theorem neighbors {w : Window} {x : Int} (inside : w.allows x)
    (lo : w.low ≠ some x) (hi : w.high ≠ some x) :
    w.hull.allows (x-1) ∧ w.hull.allows (x+1) := by
  obtain ⟨h,_⟩ := inside
  cases l : w.low <;> cases u : w.high <;>
    simp [Window.hull,Domain.allows,l,u] at h lo hi ⊢ <;> omega

-- At an interior integer both neighbors lie in the hull. Their sum
-- differs from twice the middle value by 2a, contradicting the outer
-- bound unless a = 0. A nonconstant line cannot tie its neighbor.
private theorem endpoint {a b k x : Int} (active : a ≠ 0 ∨ b ≠ 0)
    (eq : term a b x = k) :
    (level a b k).low = some x ∨ (level a b k).high = some x := by
  have hit : (level a b k).allows x := by
    rw [level,restrict_bounds,eq]
    simp
  by_cases lo : (level a b k).low = some x
  · exact .inl lo
  by_cases hi : (level a b k).high = some x
  · exact .inr hi
  obtain ⟨l,h⟩ := neighbors hit lo hi
  obtain ⟨lu,ll⟩ := side l
  obtain ⟨hu,hl⟩ := side h
  have curve : term a b (x-1) + term a b (x+1) = 2*term a b x + 2*a := by
    unfold term
    grind
  have zero : a = 0 := by omega
  subst a
  simp [term,Int.mul_add] at eq hu hl
  omega

-- A rounded endpoint need not attain the target. Test the original
-- polynomial before deleting either point, even at a repeated root.
def roots (a b c k : Int) :=
  let w := level a b (k-c)
  (w.low.toList ++ w.high.toList).filter fun x => term a b x + c == k

theorem roots_length (a b c k : Int) : (roots a b c k).length ≤ 2 := by
  apply Nat.le_trans (List.length_filter_le ..)
  cases (level a b (k-c)).low <;> cases (level a b (k-c)).high <;> simp

theorem roots_iff {a b : Int} (active : a ≠ 0 ∨ b ≠ 0) (c k x : Int) :
    x ∈ roots a b c k ↔ term a b x + c = k := by
  simp only [roots,List.mem_filter,List.mem_append,Option.mem_toList,beq_iff_eq]
  exact ⟨And.right,fun h => ⟨endpoint active (by omega),h⟩⟩

def forbid (a b c k : Int) (prior : Domain) : Domain :=
  if a = 0 ∧ b = 0 then
    if c = k then ⟨some 1,some 0,[]⟩ else prior
  else {prior with excluded := roots a b c k ++ prior.excluded}

theorem forbid_iff (a b c k x : Int) (prior : Domain) :
    (forbid a b c k prior).allows x ↔ prior.allows x ∧ term a b x + c ≠ k := by
  unfold forbid
  split
  · next h =>
    obtain ⟨rfl,rfl⟩ := h
    split
    · next eq => simp [term,eq,Domain.allows]; omega
    · next ne => simp [term,ne]
  · next h =>
    have active : a ≠ 0 ∨ b ≠ 0 := by omega
    simp only [Domain.allows,List.mem_append,roots_iff active]
    grind

private theorem remove_all (a b c x : Int) (ks : List Int) (d : Domain) :
    (ks.foldl (fun prior k => forbid a b c k prior) d).allows x ↔
      d.allows x ∧ term a b x + c ∉ ks := by
  induction ks generalizing d with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons,ih,forbid_iff,List.mem_cons]
    grind

-- All output exclusions together with the interval and its open gap.
def preimage (a b c : Int) (out : Domain) : Domain × Gap :=
  let w := interval a b c out.low out.high
  (out.excluded.foldl (fun prior k => forbid a b c k prior) w.hull, w.gap)

theorem preimage_iff (a b c x : Int) (out : Domain) :
    let (d,g) := preimage a b c out
    d.allows x ∧ g.allows x ↔ out.allows (term a b x + c) := by
  simp only [preimage,remove_all]
  have eq := interval_iff a b c x out.low out.high
  rw [Window.allows] at eq
  rw [and_right_comm,eq]
  exact and_assoc

-- The equality hull for x² = 5 contains ±2, but neither is a root.
#guard (roots 1 0 0 5).isEmpty
#guard (roots 1 (-4) 4 0).contains 2
#guard (roots 0 (-3) 4 0).isEmpty
#guard (interval 0 (-3) 4 none (some 0)).low == some 2
#guard (interval 0 3 4 none (some 0)).high == some (-2)
#guard let w := interval 0 0 4 (some 5) none
       w.low.getD 0 > w.high.getD 0
#guard let n : Int := 2^270
       roots (-1) 0 (n*n+1) 1 == [-n,n]

#print axioms restrict_bounds
#print axioms interval_iff
#print axioms roots_length
#print axioms roots_iff
#print axioms forbid_iff
#print axioms preimage_iff
end No.QuadraticBounds

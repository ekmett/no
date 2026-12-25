import AffineView

/- Omit the open interval between two signed endpoints. The endpoints
   themselves remain admissible. Overlapping or adjacent rays leave
   the coordinate unchanged. -/
namespace No.AffineView

structure Gap where
  left : Int
  right : Int

namespace Gap

def none : Gap := ⟨0,1⟩

def allows (g : Gap) (x : Int) := x ≤ g.left ∨ g.right ≤ x

def width (g : Gap) := (g.right - g.left - 1).toNat

-- Round an excluded upper bound down to the last surviving coordinate.
def encode (g : Gap) (x : Int) :=
  if x ≤ g.left then x else max g.left (x - g.width)

def decode (g : Gap) (r : Int) :=
  if r ≤ g.left then r else r + g.width

@[simp] theorem none_allows (x : Int) : none.allows x := by
  simp only [none,allows]
  omega

theorem decode_allowed (g : Gap) (r : Int) : g.allows (g.decode r) := by
  unfold decode width allows
  split <;> omega

@[simp] theorem encode_decode (g : Gap) (r : Int) : g.encode (g.decode r) = r := by
  unfold encode decode
  split
  · rfl
  · split <;> omega

theorem decode_encode {g : Gap} {x : Int} (ok : g.allows x) : g.decode (g.encode x) = x := by
  unfold allows at ok
  unfold decode encode width
  split
  · rfl
  · split <;> omega

theorem decode_strict (g : Gap) {r s : Int} (lt : r < s) : g.decode r < g.decode s := by
  unfold decode
  split <;> split <;> omega

@[simp] theorem decode_eq_iff (g : Gap) {r s : Int} : g.decode r = g.decode s ↔ r = s :=
  ⟨fun eq => by simpa using congrArg g.encode eq, congrArg g.decode⟩

theorem encode_inj {g : Gap} {x y : Int} (a : g.allows x) (b : g.allows y) :
    g.encode x = g.encode y ↔ x = y :=
  ⟨fun eq => by simpa [decode_encode a,decode_encode b] using congrArg g.decode eq,
    congrArg g.encode⟩

-- Even when the original coordinate is reflected, its value determines
-- a unique compressed coordinate. Values in the omitted interval have none.
theorem restore_iff (g : Gap) (f : View) (r x : Int) :
    f.eval (g.decode r) = x ↔
      g.allows (f.inverse.eval x) ∧ g.encode (f.inverse.eval x) = r := by
  constructor
  · rintro rfl
    rw [View.cancel,encode_decode]
    exact ⟨g.decode_allowed r,rfl⟩
  · rintro ⟨inside,rfl⟩
    rw [decode_encode inside,View.undo]

theorem decode_le (g : Gap) (r x : Int) : g.decode r ≤ x ↔ r ≤ g.encode x := by
  unfold decode encode
  split <;> split <;> omega

theorem encode_mono (g : Gap) {x y : Int} (le : x ≤ y) : g.encode x ≤ g.encode y :=
  (g.decode_le _ _).mp (Int.le_trans ((g.decode_le _ _).mpr (Int.le_refl _)) le)

-- Count the points strictly before a lower bound. In particular, a
-- window wholly inside the gap projects to an empty interval.
def project (g : Gap) (d : Domain) : Domain :=
  ⟨d.low.map (fun l => g.encode (l-1) + 1), d.high.map g.encode, []⟩

private theorem project_bounds (g : Gap) (d : Domain) (r : Int) :
    (g.project d).allows r ↔
      (∀ l ∈ d.low, l ≤ g.decode r) ∧ (∀ h ∈ d.high, g.decode r ≤ h) := by
  have lower (l : Int) : g.encode (l-1) + 1 ≤ r ↔ l ≤ g.decode r := by
    have := g.decode_le r (l-1)
    omega
  cases d with
  | mk lo hi _ =>
    cases lo <;> cases hi <;> simp [Domain.allows,project,lower,g.decode_le]

theorem project_ok (g : Gap) {d : Domain} {x : Int} (inside : g.allows x)
    (ok : d.allows x) : (g.project d).allows (g.encode x) := by
  rw [project_bounds,decode_encode inside]
  exact ⟨ok.1,ok.2.1⟩

theorem project_iff (g : Gap) {d : Domain} (empty : d.excluded = []) (r : Int) :
    (g.project d).allows r ↔ d.allows (g.decode r) := by
  rw [project_bounds]
  simp [Domain.allows,empty]

#print axioms encode_decode
#print axioms decode_encode
#print axioms decode_strict
#print axioms restore_iff
#print axioms project_ok
#print axioms project_iff
end Gap

-- Each gap lives in the coordinate compressed by its predecessors.
-- Decode in the opposite order to recover the original representative.
abbrev Gaps := List Gap

namespace Gaps

def encode (gs : Gaps) (x : Int) := gs.foldl (fun r g => g.encode r) x
def decode (gs : Gaps) (r : Int) := gs.foldr (fun g x => g.decode x) r
def project (gs : Gaps) (d : Domain) := gs.foldl (fun e g => g.project e) d
def allows (gs : Gaps) (x : Int) := gs.decode (gs.encode x) = x

@[simp] theorem encode_decode (gs : Gaps) (r : Int) : gs.encode (gs.decode r) = r := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change encode gs (g.encode (g.decode (decode gs r))) = r
    rw [Gap.encode_decode,ih]

theorem decode_encode {gs : Gaps} {x : Int} (ok : gs.allows x) : gs.decode (gs.encode x) = x :=
  ok

theorem decode_strict (gs : Gaps) {r s : Int} (lt : r < s) : gs.decode r < gs.decode s := by
  induction gs with
  | nil => exact lt
  | cons g _ ih => exact g.decode_strict ih

theorem decode_le (gs : Gaps) (r x : Int) : gs.decode r ≤ x ↔ r ≤ gs.encode x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => exact (g.decode_le (decode gs r) x).trans (ih _)

-- This gap is supplied in the original coordinate. Rounding its first
-- admissible right point upward also handles overlaps with earlier gaps.
def insert (gs : Gaps) (g : Gap) : Gaps :=
  gs ++ [⟨gs.encode g.left, gs.encode (g.right-1) + 1⟩]

theorem insert_iff {gs : Gaps} {g : Gap} {x : Int} :
    (insert gs g).allows x ↔ gs.allows x ∧ g.allows x := by
  let h : Gap := ⟨gs.encode g.left, gs.encode (g.right-1) + 1⟩
  have projected : h.allows (gs.encode x) ↔ g.allows (gs.decode (gs.encode x)) := by
    have left := gs.decode_le (gs.encode x) g.left
    have right := gs.decode_le (gs.encode x) (g.right-1)
    simp only [Gap.allows,h]
    omega
  simp only [allows,insert,encode,decode,List.foldl_append,List.foldr_append,
    List.foldl_cons,List.foldl_nil,List.foldr_cons,List.foldr_nil]
  change gs.decode (h.decode (h.encode (gs.encode x))) = x ↔
    gs.decode (gs.encode x) = x ∧ g.allows x
  constructor
  · intro eq
    have fixed : h.decode (h.encode (gs.encode x)) = gs.encode x := by
      simpa using congrArg gs.encode eq
    rw [fixed] at eq
    have inside := h.decode_allowed (h.encode (gs.encode x))
    rw [fixed,projected,eq] at inside
    exact ⟨eq,inside⟩
  · rintro ⟨prior,inside⟩
    rw [Gap.decode_encode (projected.mpr (by rwa [prior])),prior]

theorem insert_ok {gs : Gaps} {g : Gap} {x : Int}
    (prior : gs.allows x) (inside : g.allows x) : (insert gs g).allows x :=
  insert_iff.mpr ⟨prior,inside⟩

theorem project_ok (gs : Gaps) {d : Domain} {x : Int} (inside : gs.allows x)
    (ok : d.allows x) : (gs.project d).allows (gs.encode x) := by
  induction gs generalizing d x with
  | nil => exact ok
  | cons g gs ih =>
    change g.decode (decode gs (encode gs (g.encode x))) = x at inside
    have tail : allows gs (g.encode x) := by
      simpa [allows] using congrArg g.encode inside
    have head := g.decode_allowed (decode gs (encode gs (g.encode x)))
    rw [inside] at head
    exact ih tail (g.project_ok head ok)

theorem project_iff (gs : Gaps) {d : Domain} (empty : d.excluded = []) (r : Int) :
    (gs.project d).allows r ↔ d.allows (gs.decode r) := by
  induction gs generalizing d with
  | nil => rfl
  | cons g gs ih => exact (ih (d:=g.project d) rfl).trans (g.project_iff empty _)

theorem restore_iff (gs : Gaps) (f : View) (r x : Int) :
    f.eval (gs.decode r) = x ↔
      gs.allows (f.inverse.eval x) ∧ gs.encode (f.inverse.eval x) = r := by
  constructor
  · rintro rfl
    simp [allows]
  · rintro ⟨inside,rfl⟩
    rw [decode_encode inside,View.undo]

#print axioms encode_decode
#print axioms insert_iff
#print axioms project_ok
#print axioms project_iff
#print axioms restore_iff
end Gaps
end No.AffineView

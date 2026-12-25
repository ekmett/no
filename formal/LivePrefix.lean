import Std

/- A prefix-free frontier is a union of binary cylinders. To retain a
   proper prefix of an address, the two ordered neighbours suffice.
   The geometric statement is independent of a floating estimate. -/
namespace No.LivePrefix

open List

abbrev Address := List UInt8

theorem convex {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    {u a b c : List α} (left : u <+: a) (right : u <+: c)
    (lo : a ≤ b) (hi : b ≤ c) : u <+: b := by
  induction u generalizing a b c with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | nil => simp at left
    | cons l ls =>
      cases c with
      | nil => simp at right
      | cons r rs =>
        cases b with
        | nil => simp at lo
        | cons m ms =>
          obtain ⟨rfl,h1⟩ := cons_prefix_cons.mp left
          obtain ⟨rfl,h2⟩ := cons_prefix_cons.mp right
          have h := left_le_left_of_cons_le_cons lo
          have h' := left_le_left_of_cons_le_cons hi
          obtain rfl := Std.le_antisymm h h'
          exact cons_prefix_cons.mpr ⟨rfl, ih h1 h2
            (le_of_cons_le_cons lo) (le_of_cons_le_cons hi)⟩

def Live (keys : Address → Prop) (u : Address) : Prop :=
  ∃ l, keys l ∧ (l <+: u ∨ u <+: l)

-- The map returns the last key at or before the path and the first
-- key strictly after it. Only the following coverage facts are needed.
structure Neighbours (keys : Address → Prop) (path : Address) where
  left : Option Address
  right : Option Address
  known : ∀ l, left = some l ∨ right = some l → keys l
  lower : ∀ l, keys l → l ≤ path → ∃ p, left = some p ∧ l ≤ p ∧ p ≤ path
  upper : ∀ l, keys l → path < l → ∃ p, right = some p ∧ path < p ∧ p ≤ l

variable {keys : Address → Prop} {path u : Address}

def Neighbours.seen (n : Neighbours keys path) (p : Address) : Prop :=
  n.left = some p ∨ n.right = some p

theorem live_iff (free : ∀ a b, keys a → keys b → a <+: b → a = b)
    (n : Neighbours keys path) (ancestor : u <+: path) :
    Live keys u ↔ Live n.seen u := by
  constructor
  · rintro ⟨leaf, present, short | long⟩
    · have common := short.trans ancestor
      obtain ⟨p, left, hlo, hhi⟩ := n.lower leaf present common.le
      have known := n.known p (.inl left)
      have eq := free leaf p present known (convex prefix_rfl common hlo hhi)
      exact ⟨leaf, .inl (eq ▸ left), .inl short⟩
    · by_cases h : path < leaf
      · obtain ⟨p, right, hlo, hhi⟩ := n.upper leaf present h
        exact ⟨p, .inr right, .inr (convex ancestor long (Std.le_of_lt hlo) hhi)⟩
      · obtain ⟨p, left, hlo, hhi⟩ := n.lower leaf present h
        exact ⟨p, .inl left, .inr (convex long ancestor hlo hhi)⟩
  · rintro ⟨leaf, near, h⟩
    exact ⟨leaf, n.known leaf near, h⟩

def retain (keys : Address → Prop) (path : Address) (k : Nat) : Prop :=
  k = 0 ∨ k < path.length ∧ Live keys (path.take k)

theorem retain_iff (free : ∀ a b, keys a → keys b → a <+: b → a = b)
    (n : Neighbours keys path) (k : Nat) :
    retain keys path k ↔ retain n.seen path k := by
  unfold retain
  rw [live_iff free n (take_prefix k path)]

def common : Address → Address → Nat
  | x::xs, y::ys => if x = y then common xs ys + 1 else 0
  | _, _ => 0

private theorem common_iff {leaf : Address} {i} (bound : i ≤ path.length) :
    i ≤ common leaf path ↔ path.take i <+: leaf := by
  induction i generalizing path leaf with
  | zero => simp
  | succ i ih =>
    cases path with
    | nil => simp at bound
    | cons x xs =>
      have h : i ≤ xs.length := by simpa using bound
      cases leaf with
      | nil => simp [common]
      | cons y ys =>
        by_cases same : x = y
        · subst y
          simp [common,ih h]
        · simp [common,same,Ne.symm same]

-- A whole live ancestor admits every deeper prefix. Otherwise the
-- common prefix reaches as far as the live key and path agree.
def reach (path leaf : Address) : Nat :=
  if leaf <+: path then path.length - 1
  else min (common leaf path) (path.length - 1)

private theorem reach_iff {leaf : Address} {i} (short : i < path.length) :
    i ≤ reach path leaf ↔ leaf <+: path.take i ∨ path.take i <+: leaf := by
  unfold reach
  have cap : i ≤ path.length - 1 := by omega
  split
  · next inside =>
    exact iff_of_true cap (prefix_or_prefix_of_prefix inside (take_prefix i path))
  · next outside =>
    have disjoint : ¬ leaf <+: path.take i := fun h => outside (h.trans (take_prefix i path))
    simp [Nat.le_min,cap,common_iff (Nat.le_of_lt short),disjoint]

private def level (path : Address) (o : Option Address) :=
  (o.map (reach path)).getD 0

def choose (n : Neighbours keys path) : Nat :=
  max (level path n.left) (level path n.right)

private theorem side_iff {o : Option Address} {i : Nat} (pos : 0 < i) :
    i ≤ level path o ↔ i < path.length ∧ Live (fun k => o = some k) (path.take i) := by
  cases o with
  | none => simp [level, Live, Nat.ne_of_gt pos]
  | some leaf =>
    simp only [level, Option.map_some, Option.getD_some, Live, Option.some.injEq]
    constructor
    · intro hit
      have bound : i ≤ path.length - 1 := by
        unfold reach at hit
        split at hit
        · exact hit
        · exact (Nat.le_min.mp hit).2
      have short : i < path.length := by omega
      exact ⟨short, leaf, rfl, (reach_iff short).mp hit⟩
    · rintro ⟨short,_,rfl,h⟩
      exact (reach_iff short).mpr h

theorem choose_iff (free : ∀ a b, keys a → keys b → a <+: b → a = b)
    (n : Neighbours keys path) (k : Nat) :
    k ≤ choose n ↔ retain keys path k := by
  rw [retain_iff free n]
  by_cases empty : k = 0
  · simp [empty,retain]
  have pos : 0 < k := by omega
  rw [choose,Std.le_max,side_iff pos,side_iff pos]
  constructor
  · rintro (⟨short,l,hl,h⟩ | ⟨short,l,hl,h⟩)
    · exact .inr ⟨short,l,.inl hl,h⟩
    · exact .inr ⟨short,l,.inr hl,h⟩
  · rintro (zero | ⟨short,l,hl,h⟩)
    · contradiction
    rcases hl with hl | hl
    · exact .inl ⟨short,l,hl,h⟩
    · exact .inr ⟨short,l,hl,h⟩

def Best (length : Nat) (positive : Nat → Prop) (k : Nat) : Prop :=
  let accepts := fun i => i = 0 ∨ i < length ∧ positive i
  accepts k ∧ ∀ i, accepts i → i ≤ k

-- For a measured decision it is enough to know that a positive
-- score witnesses live support and the top candidate survived.
-- No positivity assumption is needed at any smaller depth.
theorem positive_decision (free : ∀ a b, keys a → keys b → a <+: b → a = b)
    (n : Neighbours keys path) (positive : Nat → Prop)
    (sound : ∀ i, i < path.length → positive i → Live keys (path.take i))
    (visible : choose n = 0 ∨ positive (choose n)) :
    Best path.length positive (choose n) := by
  refine ⟨?_, ?_⟩
  · rcases (choose_iff free n _).mp (Nat.le_refl _) with zero | ⟨short,_⟩
    · exact .inl zero
    · exact visible.imp_right (fun h => ⟨short,h⟩)
  · intro i ok
    exact (choose_iff free n i).mpr (ok.imp_right (fun ⟨short,h⟩ => ⟨short,sound i short h⟩))

-- A bucket is positive when some leaf contributes directly at
-- this depth. The last proper bucket also counts the halved sum of
-- the full-path contributions, with any rounding already applied.
private theorem supporting_bucket {len : Nat} {bucket score : Nat → Prop}
    (source : ∀ i, i < len → score i → bucket i ∨ i+1 < len ∧ score (i+1))
    {i : Nat} (valid : i < len) (positive : score i) :
    ∃ j, i ≤ j ∧ j < len ∧ bucket j := by
  rcases source i valid positive with here | ⟨room,next⟩
  · exact ⟨i, Nat.le_refl _, valid, here⟩
  · obtain ⟨j,le,h,b⟩ := supporting_bucket source room next
    exact ⟨j, Nat.le_trans (Nat.le_succ _) le, h, b⟩
termination_by len - i

-- Even if every contribution of a tiny cylinder vanishes, the
-- highest positive bucket and the highest positive profile entry
-- make the same choice. No converse to the halving step is needed.
theorem fallback_iff {len k : Nat} {bucket score : Nat → Prop}
    (direct : ∀ i, i < len → bucket i → score i)
    (source : ∀ i, i < len → score i → bucket i ∨ i+1 < len ∧ score (i+1)) :
    Best len bucket k ↔ Best len score k := by
  constructor
  · rintro ⟨ok,best⟩
    refine ⟨ok.imp_right (fun ⟨h,b⟩ => ⟨h, direct k h b⟩), ?_⟩
    rintro i (zero | ⟨valid,pos⟩)
    · exact best _ (.inl zero)
    obtain ⟨j,le,h,b⟩ := supporting_bucket source valid pos
    exact Nat.le_trans le (best j (.inr ⟨h,b⟩))
  · rintro ⟨ok,best⟩
    refine ⟨?_, fun i h => best i (h.imp_right (fun ⟨v,b⟩ => ⟨v, direct i v b⟩))⟩
    rcases ok with zero | ⟨valid,pos⟩
    · exact .inl zero
    rcases source _ valid pos with here | later
    · exact .inr ⟨valid,here⟩
    · have := best (k+1) (.inr later)
      omega

end No.LivePrefix
#print axioms No.LivePrefix.convex
#print axioms No.LivePrefix.choose_iff
#print axioms No.LivePrefix.positive_decision
#print axioms No.LivePrefix.fallback_iff

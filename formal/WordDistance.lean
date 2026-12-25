import WordViews

/- The fast branch subtracts host indices. Signed inputs and wider
   magnitudes go through the live integer pool. In both branches
   only the resulting distance must fit in a host index. -/
namespace No.WordPool.Distances
open SharedCalc.Pooled Centered Views

variable {h : Hash} {s : Store} {bits limit : Nat}
  {a b : Word} {x y : Int}

theorem small (s : Store) (n : Nat) (fit : n < radix) :
    Live s (single n.toUInt64) n := by
  have same : n.toUInt64.toNat = n := Nat.mod_eq_of_lt fit
  simpa [same] using literal s n.toUInt64

theorem index_ok (live : History h s) {x : Word} {z : Int} (used : Live s x z)
    (fits : bits ≤ 64) (n : Nat) :
    indexValue bits x = some n ↔ z = n ∧ n < 2^bits := by
  have host : 2^bits ≤ radix := Nat.pow_le_pow_right (by decide) fits
  constructor
  · intro call
    obtain ⟨val,bound⟩ := (index_iff used.1 fits n).mp call
    have plain : escaped x = false := by
      rw [Bool.eq_false_iff,Ne,reserved used.1,val]
      unfold radix at host
      omega
    obtain ⟨cell,read,eq⟩ := used.2
    have same := Arithmetic.plain_value read plain
    rw [val] at same
    exact ⟨(congrArg Prod.fst eq).symm.trans same,bound⟩
  · rintro ⟨rfl,bound⟩
    have healthy := small s n (by omega)
    have same : x = single n.toUInt64 := (SharedCalc.Pooled.same live used healthy).mpr rfl
    rw [same,index_iff healthy.1 fits,(single_exact _).1]
    exact ⟨Nat.mod_eq_of_lt (by omega : n < radix),bound⟩

def measure (h : Hash) (s : Store) (bits : Nat) (a b : Word) :
    Option (Option Nat × Store) := do
  match indexValue bits a, indexValue bits b with
  | some l, some r => return (if l ≤ r then some (r-l) else none,s)
  | _,_ =>
    let (d,t) ← operation h s .sub b a
    return (indexValue bits d,t)

theorem measured (live : History h s) (room : s.values.size < radix)
    (left : Live s a x) (right : Live s b y) (fits : bits ≤ 64) :
    ∃ d t, measure h s bits a b = some (d,t) ∧ Growth h s t 1 ∧
      ∀ i, d = some i ↔ y = x+i ∧ i < 2^bits := by
  have direct (l r) (first : indexValue bits a = some l) (second : indexValue bits b = some r) :
      ∀ i, (if l ≤ r then some (r-l) else none) = some i ↔ y = x+i ∧ i < 2^bits := by
    have lower := (index_ok live left fits _).mp first
    have upto := (index_ok live right fits _).mp second
    intro i
    split <;> simp <;> omega
  obtain ⟨w,t,call,held,more⟩ := applied live room .sub right left
  have wide : ∀ i, indexValue bits w = some i ↔ y = x + i ∧ i < 2^bits := by
    intro i
    rw [index_ok more.live held fits i]
    simp [SignedText.Op.eval];omega
  rw [measure]
  split
  · exact ⟨_,s,rfl,Growth.refl live _,direct _ _ (by assumption) (by assumption)⟩
  · exact ⟨_,t,by simp [call],more,wide⟩

-- Preserve all visits, including failed distances and duplicate words.
def collect (h : Hash) (bits limit : Nat) (base : Word) :
    Store → List Word → Option (List Nat × Store)
  | s,[] => some ([],s)
  | s,w::ws => do
    let (hit,t) ← measure h s bits base w
    let (rest,u) ← collect h bits limit base t ws
    return ((hit.filter (· ≤ limit)).toList ++ rest,u)

theorem collected (live : History h s) {ws : List Word} {xs : List Int}
    (room : s.values.size + xs.length ≤ radix)
    (base : Live s a x) (words : Aligned s ws xs) (fits : bits ≤ 64)
    (size : limit < 2^bits) :
    ∃ out u, collect h bits limit a s ws = some (out,u) ∧ Growth h s u xs.length ∧
      ∀ i, i ∈ out ↔ i ≤ limit ∧ x+i ∈ xs := by
  induction ws generalizing s xs with
  | nil =>
    cases xs
    · exact ⟨[],s,rfl,Growth.refl live _,by simp⟩
    · have := words.length;contradiction
  | cons w ws ih =>
    cases xs with
    | nil => have := words.length;contradiction
    | cons y ys =>
      have head : Live s w y := words 0
      have tail : Aligned s ws ys := fun i => words (i+1)
      rw [List.length_cons] at room
      obtain ⟨d,t,called,first,test⟩ := measured live (by omega) base head fits
      have lim := first.limit
      obtain ⟨rest,u,step,next,member⟩ := ih first.live (by omega) (base.kept first.same)
        (tail.kept first.same)
      refine ⟨(d.filter (· ≤ limit)).toList ++ rest,u,by simp [collect,called,step],
        by rw [List.length_cons,Nat.add_comm];exact first.compose next,?_⟩
      intro i
      simp only [List.mem_append,member,List.mem_cons,Option.mem_toList,Option.filter_eq_some_iff,
        decide_eq_true_eq,test]
      grind

#print axioms index_ok
#print axioms measured
#print axioms collected
end No.WordPool.Distances

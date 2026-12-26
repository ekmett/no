import GateWidths

/- Each fact holds on every accepted assignment. Zero bits means zero.
   Positivity is separate from width, including on inconsistent plans. -/
namespace No.WidthFlow

structure Fact where
  bits : Nat
  pos : Bool
  deriving DecidableEq, Repr

def Fact.Holds (a : Fact) (x : Nat) := x < 2^a.bits ∧ (a.pos = true → 0 < x)

def Fact.rank (a : Fact) := a.bits + if a.pos then 0 else 1

def Fact.meet (a b : Fact) : Fact := ⟨min a.bits b.bits,a.pos || b.pos⟩

-- Snapshot all operands before choosing a single strict change.
-- For repeated operands use the exact double and square implications.
def proposals (a : Nat → Fact) : Gate → List (Nat × Fact)
  | .eq x y => [(x,a y),(y,a x)]
  | .le x y => [(x,⟨(a y).bits,false⟩),(y,⟨(a y).bits,(a x).pos⟩)]
  | .lt x y => [(x,⟨if (a y).bits ≤ 1 then 0 else (a y).bits,false⟩),
      (y,⟨(a y).bits,true⟩)]
  | .ne x y => [(x,⟨(a x).bits,(a y).bits == 0⟩),(y,⟨(a y).bits,(a x).bits == 0⟩)]
  | .add x y z =>
    let cap := if x = y then (a z).bits - 1 else (a z).bits
    [(x,⟨cap,(a z).pos && (x == y || (a y).bits == 0)⟩),
     (y,⟨cap,(a z).pos && (x == y || (a x).bits == 0)⟩),
     (z,⟨FirstFailure.add (a x).bits (a y).bits,(a x).pos || (a y).pos⟩)]
  | .mul x y z =>
    let cap := fun i j => if x = y then ((a z).bits + 1)/2
      else if (a z).pos || (a j).pos then (a z).bits else (a i).bits
    [(x,⟨cap x y,(a z).pos⟩),(y,⟨cap y x,(a z).pos⟩),
     (z,⟨FirstFailure.mul (a x).bits (a y).bits,(a x).pos && (a y).pos⟩)]

def read (cells : Array Fact) (i : Nat) := cells[i]?.getD ⟨0,false⟩

def change (slots : FirstFailure.Cells) (cells : Array Fact) (entry : Nat × Fact) :
    Option (Nat × Fact) := do
  let (i,proposal) := entry
  guard (slots[i]? = some none)
  let old ← cells[i]?
  let t := old.meet proposal
  guard (t.rank < old.rank)
  return (i,t)

def candidate (slots : FirstFailure.Cells) (cells : Array Fact) (g : Gate) :=
  (proposals (read cells) g).findSome? (change slots cells)

variable {slots : FirstFailure.Cells} {cells : Array Fact} {g : Gate} {i : Nat} {t : Fact}

theorem changed (hit : candidate slots cells g = some (i,t)) :
    slots[i]? = some none ∧ ∃ f p, cells[i]? = some f ∧ (i,p) ∈ proposals (read cells) g ∧
      t = f.meet p ∧ t.rank < f.rank := by
  obtain ⟨⟨j,p⟩,mem,step⟩ := List.exists_of_findSome?_eq_some hit
  simp [change,guard,Option.bind_eq_some_iff] at step
  obtain ⟨free,old,got,narrow,rfl,rfl⟩ := step
  exact ⟨free,old,p,got,mem,rfl,narrow⟩

theorem progress (hit : candidate slots cells g = some (i,t)) :
    ∃ f, cells[i]? = some f ∧ t.rank < f.rank := by
  obtain ⟨_,f,_,got,_,_,lt⟩ := changed hit
  exact ⟨f,got,lt⟩

end No.WidthFlow

/- Each proposal assumes the current gate is true on this assignment.
   Operand indices can coincide, including with the destination. -/
namespace No.WidthFlow
open FirstFailure

private theorem half {x k : Nat} (small : x + x < 2^k) : x < 2^(k-1) := by
  cases k with
  | zero => simp at small; omega
  | succ k => change x < 2^k; rw [Nat.pow_succ] at small; omega

private theorem square {x k : Nat} (small : x * x < 2^k) : x < 2^((k+1)/2) := by
  have room : k ≤ (k+1)/2 + (k+1)/2 := by omega
  have le := Nat.pow_le_pow_right (show 0 < 2 by decide) room
  rw [Nat.pow_add] at le
  exact Nat.lt_of_not_ge fun h => Nat.not_le_of_lt small
    (Nat.le_trans le (Nat.mul_self_le_mul_self h))

private theorem strict {x y k : Nat} (lt : x < y) (small : y < 2^k) :
    x < 2^(if k ≤ 1 then 0 else k) := by
  split
  · rename_i tiny
    have := widen small tiny
    omega
  · exact Nat.lt_trans lt small

private theorem zeroBits {x k : Nat} (small : x < 2^k) (zero : k = 0) : x = 0 := by
  simpa [zero] using small

variable {a : Nat → Fact} {v : Values} (facts : ∀ i, (a i).Holds (v i)) {x y z : Nat}
include facts

private theorem addInput (ok : v x + v y = v z) :
    Fact.Holds ⟨if x = y then (a z).bits - 1 else (a z).bits,
      (a z).pos && (x == y || (a y).bits == 0)⟩ (v x) := by
  obtain ⟨small,pos⟩ := facts z
  rw [← ok] at small
  constructor
  · dsimp only
    split
    · subst y; exact half small
    · exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) small
  · simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
    rintro ⟨positive,same|zero⟩
    · subst y; have := pos positive; omega
    · have := zeroBits (facts y).1 zero
      have := pos positive
      omega

private theorem mulInput (ok : v x * v y = v z) :
    Fact.Holds ⟨if x = y then ((a z).bits + 1)/2
      else if (a z).pos || (a y).pos then (a z).bits else (a x).bits,
      (a z).pos⟩ (v x) := by
  obtain ⟨small,pos⟩ := facts z
  rw [← ok] at small pos
  constructor
  · dsimp only
    split
    · subst y; exact square small
    split
    · rename_i positive
      have right : 0 < v y :=
        (Bool.or_eq_true_iff.mp positive).elim
          (fun zPos => Nat.pos_of_mul_pos_left (pos zPos)) (facts y).2
      exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ right) small
    · exact (facts x).1
  · exact fun yes => Nat.pos_of_mul_pos_right (pos yes)

private theorem nonzero (ok : v x ≠ v y) :
    Fact.Holds ⟨(a x).bits,(a y).bits == 0⟩ (v x) := by
  refine ⟨(facts x).1,fun zero => ?_⟩
  rw [zeroBits (facts y).1 (eq_of_beq zero)] at ok
  exact Nat.pos_of_ne_zero ok

theorem proposals_ok {g : Gate} (ok : g.holds v) {i f}
    (hit : (i,f) ∈ proposals a g) : f.Holds (v i) := by
  cases g <;> simp only [Gate.holds] at ok <;>
    simp only [proposals,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  case eq x y =>
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [ok]; exact facts _
    · rw [← ok]; exact facts _
  case le x y =>
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨Nat.lt_of_le_of_lt ok (facts y).1,by simp⟩
    · exact ⟨(facts i).1,fun h => Nat.lt_of_lt_of_le ((facts x).2 h) ok⟩
  case lt x y =>
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨strict ok (facts y).1,by simp⟩
    · exact ⟨(facts i).1,fun _ => Nat.lt_of_le_of_lt (Nat.zero_le _) ok⟩
  case ne x y =>
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact nonzero facts ok
    · exact nonzero facts (Ne.symm ok)
  case add x y z =>
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact addInput facts ok
    · rw [Nat.add_comm] at ok
      simpa only [eq_comm,Bool.beq_comm] using addInput facts ok
    · rw [← ok]
      refine ⟨sum (facts x).1 (facts y).1,?_⟩
      intro h
      rcases Bool.or_eq_true_iff.mp h with left|right
      · exact Nat.lt_of_lt_of_le ((facts x).2 left) (Nat.le_add_right ..)
      · exact Nat.lt_of_lt_of_le ((facts y).2 right) (Nat.le_add_left ..)
  case mul x y z =>
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mulInput facts ok
    · rw [Nat.mul_comm] at ok
      simpa only [eq_comm] using mulInput facts ok
    · rw [← ok]
      refine ⟨product (facts x).1 (facts y).1,?_⟩
      intro h
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
      exact Nat.mul_pos ((facts x).2 left) ((facts y).2 right)

#print axioms proposals_ok
end No.WidthFlow

/- Refinement strengthens upper bounds and preserves established
   nonzero facts. A saturated refinement is invariant under every
   legal worklist step, regardless of which gate is visited first. -/
namespace No.WidthFlow

def Fact.Refines (a b : Fact) := a.bits ≤ b.bits ∧ (b.pos = true → a.pos = true)

variable {a b c : Fact}

theorem Fact.Refines.refl (f : Fact) : f.Refines f := ⟨Nat.le_refl _,id⟩

theorem Fact.Refines.trans (u : a.Refines b) (v : b.Refines c) : a.Refines c :=
  ⟨Nat.le_trans u.1 v.1,fun h => u.2 (v.2 h)⟩

theorem Fact.Refines.meet (u : a.Refines b) (v : a.Refines c) : a.Refines (b.meet c) :=
  ⟨Nat.le_min.mpr ⟨u.1,v.1⟩,fun h => (Bool.or_eq_true_iff.mp h).elim u.2 v.2⟩

theorem Fact.strengthen (a b : Fact) : (a.meet b).Refines a :=
  ⟨Nat.min_le_left ..,fun h => by simp [Fact.meet,h]⟩

theorem Fact.stable (h : ¬ (a.meet b).rank < a.rank) : a.Refines b := by
  obtain ⟨u,p⟩ := a
  obtain ⟨v,q⟩ := b
  cases p <;> cases q <;> simp [Fact.rank,Fact.meet,Refines] at h ⊢ <;> omega

private theorem add_le {a b c d : Nat} (x : a ≤ c) (y : b ≤ d) :
    FirstFailure.add a b ≤ FirstFailure.add c d := by
  unfold FirstFailure.add
  split <;> split <;> omega

private theorem mul_le {a b c d : Nat} (x : a ≤ c) (y : b ≤ d) :
    FirstFailure.mul a b ≤ FirstFailure.mul c d := by
  unfold FirstFailure.mul
  split <;> repeat' first | omega | split

variable {slots : FirstFailure.Cells} {g : Gate} {cells : Array Fact}

def Obeys (slots : FirstFailure.Cells) (a : Nat → Fact) (g : Gate) :=
  ∀ t ∈ proposals a g, slots[t.1]? = some none → (a t.1).Refines t.2

theorem preserved {u v : Nat → Fact} (le : ∀ i, (u i).Refines (v i))
    (stable : Obeys slots u g) :
    ∀ t ∈ proposals v g, slots[t.1]? = some none → (u t.1).Refines t.2 := by
  cases g <;> simp only [Obeys,proposals,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true,Fact.Refines,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq] at stable le ⊢
  case eq => grind
  case ne => grind
  case le => grind
  case lt => grind
  case add x y z =>
    have f := add_le (le x).1 (le y).1
    grind
  case mul x y z =>
    have f := mul_le (le x).1 (le y).1
    grind

theorem obeys_iff (size : cells.size = slots.size) :
    Obeys slots (read cells) g ↔ candidate slots cells g = none := by
  rw [candidate,List.findSome?_eq_none_iff]
  constructor
  · intro stable t mem
    rcases t with ⟨i,f⟩
    by_cases free : slots[i]? = some none
    · have ok := stable (i,f) mem free
      have hi := (Array.getElem?_eq_some_iff.mp free).choose
      have inside : i < cells.size := size.symm ▸ hi
      let old := cells[i]
      have at_i : cells[i]? = some old := Array.getElem?_eq_getElem inside
      have r : old.Refines f := by simpa only [read,at_i,Option.getD_some] using ok
      have eq : old.meet f = old := by
        obtain ⟨x,px⟩ := old
        obtain ⟨y,py⟩ := f
        simp only [Fact.meet,Fact.mk.injEq]
        exact ⟨Nat.min_eq_left r.1,by cases px <;> cases py <;> simp_all [Fact.Refines]⟩
      simp only [change,at_i,Option.bind_eq_bind,Option.bind_some,eq]
      simp [guard]
    · simp [change,free,guard]
  · intro idle t mem free
    obtain ⟨i,f⟩ := t
    change slots[i]? = some none at free
    have inside := (Array.getElem?_eq_some_iff.mp free).choose
    have lt : i < cells.size := size.symm ▸ inside
    have h := idle (i,f) mem
    simp [change,guard,free,lt] at h
    apply Fact.stable
    simpa [read,lt] using h

theorem target {u : Nat → Fact} {i t} (hit : (i,t) ∈ proposals u g) : i ∈ g.reads := by
  cases g <;> simp [proposals,Gate.reads] at * <;> grind

theorem away {i : Nat} {t : Fact} (other : i ∉ g.reads)
    (stable : Obeys slots (read cells) g) :
    Obeys slots (read (cells.setIfInBounds i t)) g := by
  have same (j) (hit : j ∈ g.reads) :
      read (cells.setIfInBounds i t) j = read cells j := by
    rw [read,Array.getElem?_setIfInBounds_ne (show i ≠ j from fun e => other (e ▸ hit))]
    rfl
  have eq : proposals (read (cells.setIfInBounds i t)) g = proposals (read cells) g := by
    cases g <;> simp [Gate.reads,proposals] at * <;> grind
  rintro ⟨j,f⟩ hit free
  rw [eq] at hit
  rw [same j (target hit)]
  exact stable _ hit free

#print axioms preserved
#print axioms obeys_iff
end No.WidthFlow

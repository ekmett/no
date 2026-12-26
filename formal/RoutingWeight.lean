import Routing

/- A packed footprint retains both its binary weight and population.
   Disjoint addition cannot carry into a new high bit. -/
namespace No.Routing
set_option autoImplicit false
open UseCount Footprint

def FitsWord (n : Nat) := n < 2^256

structure Packed (u : Usage.Counts) (o : Output) : Prop where
  shape : bits o.w = u
  count : population o.w = o.c
  small : FitsWord o.w

variable {x y : Nat} {l r : Output} {u v : Usage.Counts}

private theorem add_lt (n : Nat) (a : x < 2^n) (b : y < 2^n)
    (sep : disjoint (bits x) (bits y)) : x+y < 2^n := by
  induction n generalizing x y with
  | zero => simp at *; omega
  | succ n ih =>
    rw [Nat.pow_succ] at *
    have low := sep 0
    simp only [bits] at low
    have high := ih (x:=x/2) (y:=y/2) (by omega) (by omega) (fun i => sep (i+1))
    omega

private theorem pop_le (n : Nat) : population n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst n; simp
    have := ih (n/2) (by omega)
    rw [pop_step]; omega

theorem Packed.cells (p : Packed u l) : FitsWord l.w ∧ FitsWord l.c :=
  ⟨p.small,by rw [← p.count]; exact Nat.lt_of_le_of_lt (pop_le _) p.small⟩

theorem Packed.same (a : Packed u l) (b : Packed u r) : l.w = r.w ∧ l.c = r.c := by
  have eq := bits_injective (a.shape.trans b.shape.symm)
  exact ⟨eq,a.count.symm.trans (eq ▸ b.count)⟩

theorem Packed.zero (p : Packed Footprint.zero l) : l.w = 0 ∧ l.c = 0 :=
  p.same (r:=⟨[],0,0⟩) ⟨bits_zero,pop_zero,by unfold FitsWord; decide⟩

theorem Packed.add (a : Packed u l) (b : Packed v r) (apart : disjoint u v) :
    Packed (merge u v) (l.sequence r) := by
  rw [← a.shape,← b.shape] at apart ⊢
  obtain ⟨_,same,full⟩ := addition l.w r.w
  exact ⟨full apart,(same.mpr apart).trans (by rw [a.count,b.count]; rfl),
    add_lt _ a.small b.small apart⟩

def Output.close (o : Output) : Output :=
  let w := o.w/2
  let c := o.c-1
  ⟨w::c::(w+w)::o.cells,w,c⟩

theorem Packed.close (a : Packed u l) (used : u 0 = 1) :
    Packed (lower u) l.close ∧ l.close.w + l.close.w + 1 = l.w ∧ l.close.c + 1 = l.c ∧
      FitsWord (l.close.w+l.close.w) := by
  rw [← a.shape,bits] at used
  have restore : l.w/2 + l.w/2 + 1 = l.w := by omega
  have eq := pop_bind (l.w/2)
  rw [restore,a.count] at eq
  have size := a.small
  unfold FitsWord at size ⊢
  simp only [Output.close,restore]
  refine ⟨⟨by rw [← a.shape]; rfl,?_,?_⟩,trivial,by omega,by omega⟩
  · change population (l.w/2) = l.c-1; omega
  change l.w/2 < 2^256; omega

#print axioms Packed.add
#print axioms Packed.close
end No.Routing

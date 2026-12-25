import Std

/- A context extension is a sequence of whole dependent blocks. A
   successful match may depend on the entire prefix at its start. We
   abstract over LF typechecking of a block instance, including its
   quantities. Positions count fields, not blocks. -/
namespace No.Worlds

structure Block where
  length : Nat
  positive : 0 < length
  fits : Nat → Bool

abbrev World := List Block

inductive Extends (w : World) (base : Nat) : Nat → Prop where
  | empty : Extends w base base
  | add (b : Block) : b ∈ w → Extends w base i → b.fits i = true →
      Extends w base (i + b.length)

-- A successful segmentation supplies a matching block around any
-- chosen field, even when block widths differ or boundaries overlap.
theorem Extends.covers {w base stop i} (ok : Extends w base stop)
    (lo : base ≤ i) (hi : i < stop) :
    ∃ start b, Extends w base start ∧ b ∈ w ∧ b.fits start = true ∧
      start ≤ i ∧ i < start + b.length := by
  induction ok with
  | empty => omega
  | @add j b mem before fit ih =>
    by_cases h : i < j
    · exact ih h
    · exact ⟨j,b,before,mem,fit,by omega,hi⟩

-- The live table initially contains only the starting position.
-- A row can extend a prefix by any matching block. Distinct paths
-- arriving at the same position see the same checked telescope.
def advance (w : World) (atPos : Nat) (seen : List Nat) : List Nat :=
  if atPos ∈ seen then
    seen ++ ((w.filter (fun b => b.fits atPos)).map (fun b => atPos + b.length))
  else seen

def table (w : World) (base : Nat) : Nat → List Nat
  | 0 => [base]
  | n+1 => advance w (base+n) (table w base n)

theorem keep {w base n j} (h : j ∈ table w base n) : j ∈ table w base (n+1) := by
  rw [table,advance]
  split
  · exact List.mem_append_left _ h
  · exact h

theorem monotone {w base n m j} (h : j ∈ table w base n) (le : n ≤ m) :
    j ∈ table w base m := by
  induction le with
  | refl => exact h
  | step _ ih => exact keep ih

theorem sound {w base n j} (h : j ∈ table w base n) : Extends w base j := by
  induction n generalizing j with
  | zero =>
    simp [table] at h
    subst j
    exact .empty
  | succ n ih =>
    rw [table,advance] at h
    split at h
    · rename_i hit
      rcases List.mem_append.mp h with old | new
      · exact ih old
      obtain ⟨b,ok,rfl⟩ := List.mem_map.mp new
      obtain ⟨mem,fit⟩ := List.mem_filter.mp ok
      exact .add b mem (ih hit) fit
    · exact ih h

theorem complete {w base j} (h : Extends w base j) :
    base ≤ j ∧ j ∈ table w base (j-base) := by
  induction h with
  | empty => simp [table]
  | @add i b mem _ fit ih =>
    obtain ⟨le,hit⟩ := ih
    have pos := b.positive
    refine ⟨by omega,monotone (n:=i-base+1) ?_ (by omega)⟩
    rw [table,advance,Nat.add_sub_of_le le,if_pos hit]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨mem,fit⟩,rfl⟩)

def accepts (w : World) (base n : Nat) : Bool :=
  (table w base n).contains (base+n)

theorem accepts_iff {w base n} : accepts w base n = true ↔ Extends w base (base+n) := by
  rw [accepts,List.contains_iff_mem]
  exact ⟨sound,fun h => by simpa using (complete h).2⟩

-- Shift one whole segmentation behind a newly admitted prefix. Each
-- block may be reinterpreted at its new position, preserving its width.
theorem Extends.shift {w w' base stop offset} (ok : Extends w base stop)
    (initial : Extends w' base (base + offset))
    (lift : ∀ b ∈ w, ∃ c ∈ w', c.length = b.length ∧
      ∀ i, b.fits i = true → c.fits (i + offset) = true) :
    Extends w' base (stop + offset) := by
  induction ok with
  | empty => exact initial
  | add b mem _ fit ih =>
    obtain ⟨c,h,width,next⟩ := lift b mem
    rw [Nat.add_right_comm,← width]
    exact .add c h ih (next _ fit)

-- A call can carry its existing context into an admitting world,
-- and then extend that prefix by locally matched blocks.
theorem transport {caller callee start mid stopPos}
    (incl : ∀ b ∈ caller, b ∈ callee)
    (prefixOk : Extends caller start mid) (extension : Extends callee mid stopPos) :
    Extends callee start stopPos := by
  have prior : Extends callee start mid := by
    clear extension
    induction prefixOk with
    | empty => exact .empty
    | add b mem _ fit ih => exact .add b (incl b mem) ih fit
  induction extension with
  | empty => exact prior
  | add b mem _ fit ih => exact .add b mem ih fit

#print axioms Extends.covers
#print axioms Extends.shift
#print axioms accepts_iff
#print axioms transport
end No.Worlds

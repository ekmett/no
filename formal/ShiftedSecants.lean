import SecantGroups
import Grouped

/- When the other side of a product comparison contains a third
   affine root, retain both the absolute interval and the difference
   from that target. Only matching targets have a common shift. -/
namespace No.ProductBounds
open AffineView

abbrev Target := Nat × Bool

private def displacement (a : Assignment) (t : Target) :=
  (View.mk t.2 0).eval (a t.1)

structure Reading where
  product : Fact
  difference : Option (Target × Domain) := none

private def Reading.adjusted (r : Reading) : Option (Target × Fact) :=
  r.difference.map fun (t,d) => (t,r.product.1,d)

def Reading.valid (a : Assignment) (r : Reading) :=
  holds a r.product ∧ ∀ p ∈ r.adjusted, Secants.shifted a (displacement a p.1) p.2

theorem plain_ok {a p} (h : holds a p) : Reading.valid a ⟨p,none⟩ := by
  exact ⟨h,by simp [Reading.adjusted]⟩

-- Put the product sign and translation into the comparison first.
-- The remaining target offset moves into the interval so the group
-- key needs just the target representative and its relative sign.
def relative (i j k : Nat) (l r p v : View) (less neg : Bool) (out : Domain) : Reading :=
  let unit := p.comp ⟨l.reflected != r.reflected,0⟩
  let t := unit.inverse.comp v
  ⟨observe i j l r out,some ((k,t.reflected),Window.cutoff less neg (!unit.reflected) t.offset)⟩

theorem relative_ok {a : Assignment} {i j k l r p v less neg out}
    (cmp : Window.relates less neg true
      (View.eval p (View.eval l (a i) * View.eval r (a j)) - View.eval v (a k)))
    (abs : holds a (observe i j l r out)) :
    Reading.valid a (relative i j k l r p v less neg out) := by
  let unit := p.comp ⟨l.reflected != r.reflected,0⟩
  let t := unit.inverse.comp v
  let z := value (observe i j l r out).1 a
  have origin : unit.eval z = View.eval p (View.eval l (a i) * View.eval r (a j)) := by
    unfold unit z
    rw [View.comp_eval,observed_value]
  have shifted : z - t.eval (a k) = z - displacement a (k,t.reflected) - t.offset := by
    cases h : t.reflected <;> simp [displacement,View.eval,h] <;> omega
  rw [← origin] at cmp
  have truth := Window.pull_comparison cmp
  change Window.relates less neg (!unit.reflected) (z - t.eval (a k)) at truth
  rw [shifted] at truth
  refine ⟨abs,?_⟩
  intro point member
  simp [relative,Reading.adjusted] at member
  subst point
  exact Window.cutoff_ok truth

-- Relative groups cancel a shared target on one immutable snapshot.
-- The caller can then choose how to supply the absolute columns.
def relativeBounds (rows : List Reading) :=
  let groups := (rows.filterMap Reading.adjusted).groupByKey Prod.fst
  groups.toList.flatMap fun (_,xs) => Secants.derive (xs.map Prod.snd)

theorem relativeBounds_ok {a : Assignment} {rows : List Reading}
    (ok : ∀ r ∈ rows, Reading.valid a r) :
    ∀ h ∈ relativeBounds rows, h.2.allows (a h.1) := by
  rintro ⟨i,d⟩ shifted
  obtain ⟨⟨key,xs⟩,found,part⟩ := List.mem_flatMap.mp shifted
  have table := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp found
  have grouped := Grouped.lookup Prod.fst (rows.filterMap Reading.adjusted) key
  rw [table,Option.getD_some] at grouped
  refine Secants.shifted_ok (t:=displacement a key) ?_ part
  intro p h
  obtain ⟨⟨t,f⟩,used,rfl⟩ := List.mem_map.mp h
  rw [grouped] at used
  obtain ⟨seen,eq⟩ := List.mem_filter.mp used
  obtain ⟨r,mem,rel⟩ := List.mem_filterMap.mp seen
  obtain rfl : t = key := beq_iff_eq.mp eq
  exact (ok _ mem).2 _ rel

theorem products_ok {a : Assignment} {rows : List Reading}
    (ok : ∀ r ∈ rows, Reading.valid a r) :
    ∀ p ∈ collect (rows.map Reading.product), holds a p := by
  intro p hit
  refine collect_ok ?_ hit
  intro f mem
  obtain ⟨r,seen,rfl⟩ := List.mem_map.mp mem
  exact (ok r seen).1

def summarize (rows : List Reading) : List Fact × List (Nat × Domain) :=
  let facts := collect (rows.map Reading.product)
  (facts, Secants.derive facts ++ relativeBounds rows)

theorem summarize_ok {a : Assignment} {rows : List Reading}
    (ok : ∀ r ∈ rows, Reading.valid a r) :
    (∀ p ∈ (summarize rows).1, holds a p) ∧
    ∀ h ∈ (summarize rows).2, h.2.allows (a h.1) := by
  refine ⟨products_ok ok,List.forall_mem_append.mpr ⟨?_,relativeBounds_ok ok⟩⟩
  rintro ⟨i,d⟩ mem
  exact Secants.derive_ok (products_ok ok) mem

#print axioms products_ok
#print axioms relativeBounds_ok
#print axioms relative_ok
#print axioms summarize_ok
end No.ProductBounds

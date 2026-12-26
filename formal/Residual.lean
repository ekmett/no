import BoundaryText
import CompareLink

/- The public plan decides which occurrences consume trace rows. An
   omitted definition still has to hold over bounded integers. Comparison
   gates stay with the residuals, even when no active ring rows remain. -/
namespace No.Residual
open Record Boundary AffineTape

-- Row order and multiplicity are public. Removing a definition cannot
-- remove a second occurrence of the same equation.
theorem covers {gs ds rs} (split : Split gs ds rs) : Covers ds rs gs := by
  induction split with
  | nil => simp [Covers]
  | «omit» d _ ih =>
    intro g
    simp only [List.mem_cons, List.map_cons, ih g]
    exact or_assoc.symm
  | emit g _ ih =>
    intro x
    simp only [List.mem_cons, ih x]
    exact or_left_comm

def active (gs : List Gate) := gs.filterMap Wiring.layout

theorem active_order {gs ds rs} (split : Split gs ds rs) :
    (active rs).Sublist (active gs) ∧
    (active rs).length + ds.length = (active gs).length := by
  induction split with
  | nil => exact ⟨.slnil,rfl⟩
  | «omit» d _ ih =>
    have emitted : ∃ row, Wiring.layout d.gate = some row := by
      cases op : d.op <;> simp [Def.gate, op, Wiring.layout]
    obtain ⟨row,hr⟩ := emitted
    simp only [active,List.filterMap_cons,hr,List.length_cons] at *
    exact ⟨.cons row ih.1, by omega⟩
  | emit g _ ih =>
    cases hr : Wiring.layout g with
    | none => simpa [active,hr] using ih
    | some row =>
      simp only [active,List.filterMap_cons,hr,List.length_cons] at *
      exact ⟨.cons₂ row ih.1, by omega⟩

-- Exercise the executable scan on a full-length input. Only the first
-- occurrence defines a fresh address, regardless of its numeric label.
#guard
  let gs := List.replicate 16384 (Gate.add 1 2 0)
  let p : Plan := ⟨16,[none,none,some 1],gs⟩
  (active (residuals p)).length + 1 = gs.length

-- The full vector is prepared with the original width and addresses.
-- Even a wire which disappears entirely from the reduced trace is bounded.
theorem split_check_iff {p : Plan} {inputs xs ds rs} (ready : prepare p inputs = some xs)
    (split : Split p.gates ds rs) :
    check p inputs = true ↔ Accept (ds.map Def.gate) (values xs) ∧ Accept rs (values xs) := by
  obtain ⟨binding,range⟩ := prepare_iff.mp ready
  have cover := covers split
  constructor
  · intro ok
    obtain ⟨ys,other,_,valid⟩ := Record.check_iff.mp ok
    rw [← binding.unique other] at valid
    exact ⟨fun g h => valid g ((cover g).mpr (.inl h)),
      fun g h => valid g ((cover g).mpr (.inr h))⟩
  · rintro ⟨defs,rest⟩
    exact Record.check_iff.mpr ⟨xs,binding,range,
      fun g h => ((cover g).mp h).elim (defs g) (rest g)⟩

theorem check_iff (mode : Purpose) {p : Plan} {inputs xs} (ready : prepare p inputs = some xs) :
    check p inputs = true ↔
      Accept ((definitions mode p).map Def.gate) (values xs) ∧
      Accept (remaining mode p) (values xs) :=
  split_check_iff ready (partition mode p)

-- The compact payload deterministically reconstructs a superset of
-- the equations omitted from the trace. Both ways of partitioning the
-- remaining obligations recover the original integer judgment.
theorem compact_iff (mode : Purpose) {p : Plan} {data inputs xs}
    (decoded : reconstruct p data = some inputs)
    (ready : prepare p inputs = some xs) :
    check p inputs = true ↔ Accept (remaining mode p) (values xs) := by
  obtain ⟨_,_,ran⟩ := restored mode decoded ready
  rw [check_iff mode ready]
  exact and_iff_right (((replay_iff (ordered mode p) _ _).mpr ran).2)

open Bridge

-- The original public bound remains conservative if a client has not
-- specialized its projection count to the reduced layout.
theorem bits_le (p : Plan) :
    bits p.width (residuals p) ≤ bits p.width p.gates := by
  apply bits_least.mpr
  intro g hg
  exact bits_least.mp (Nat.le_refl _) g ((covers (partition .affine p) g).mpr (.inr hg))

theorem split_pass_iff {gs ds rs v f q} (split : Split gs ds rs)
    (exactDefs : Accept (ds.map Def.gate) v) (link : Linked gs v f q) :
    Pass gs v f q ↔ Pass rs v f q := by
  have cover := covers split
  have omitted := complete (q := q) (f := f) exactDefs (fun g h => link g ((cover g).mpr (.inl h)))
  have sub : ∀ g ∈ rs, g ∈ gs := fun g h => (cover g).mpr (.inr h)
  exact ⟨fun h => ⟨fun g hg => link g (sub g hg),fun g hg => h.2 g (sub g hg)⟩,
    fun h => ⟨link, fun g hg => ((cover g).mp hg).elim (omitted.2 g) (h.2 g)⟩⟩

theorem pass_iff {p : Plan} {v f q}
    (exactDefs : Accept ((definitions .affine p).map Def.gate) v)
    (link : Linked p.gates v f q) :
    Pass p.gates v f q ↔ Pass (residuals p) v f q :=
  split_pass_iff (partition .affine p) exactDefs link

variable {F : Type} [Lean.Grind.Field F]

-- Pad the reduced layout at its own domain size. In particular a wholly
-- affine circuit can use two inactive rows, without adding an anchor gate.
def table (p : Plan) (w : Nat → F) (n : Nat) :=
  let rows := (active (residuals p)).map (Wiring.gather w)
  rows ++ List.replicate (n - rows.length) (Air.idle 0 0 0)

theorem empty_table {p : Plan} (empty : active (residuals p) = [])
    (w : Nat → F) : table p w 2 = [Air.idle 0 0 0, Air.idle 0 0 0] := by
  simp [table, empty, List.replicate_succ]

theorem table_size {p : Plan} {n : Nat} (fits : (active (residuals p)).length ≤ n)
    (w : Nat → F) : (table p w n).length = n := by
  simp [table, Nat.add_sub_of_le fits]

theorem table_iff {p : Plan} {v f q} (e : Air.Encoding F q)
    (exactDefs : Accept ((definitions .affine p).map Def.gate) v)
    (link : Linked p.gates v f q) (n : Nat) :
    Pass p.gates v f q ↔ (∀ g ∈ p.gates, Air.side v g) ∧
      Air.Valid (table p (e.cast ∘ f) n) := by
  have side : (∀ g ∈ p.gates, Air.side v g) ↔ ∀ g ∈ residuals p, Air.side v g := by
    have h := covers (partition .affine p)
    constructor
    · exact fun ok g hg => ok g ((h g).mpr (.inr hg))
    · intro ok g hg
      rcases (h g).mp hg with mem | mem
      · obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
        cases op : d.op <;> simp [Def.gate, op, Air.side]
      · exact ok g mem
  rw [pass_iff exactDefs link, side]
  simp only [table, active, Wiring.layout_agrees]
  apply Air.trace_iff e (fun g hg => link g ((covers (partition .affine p) g).mpr (.inr hg)))
  intro r hr
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hr
  exact ⟨rfl,rfl⟩

-- The actual projection uses canonical reductions, so all the original
-- reads are linked. The producer may replay directly in the field.
theorem projected_iff {p : Plan} {q} (e : Air.Encoding F q) (b : Values) (n : Nat) :
    let w := replay (definitions .affine p) b
    Pass p.gates w (fun i => w i % q) q ↔
      (∀ g ∈ p.gates, Air.side w g) ∧
      Air.Valid (table p (replay (definitions .affine p) (e.cast ∘ b)) n) := by
  let w := replay (definitions .affine p) b
  have defs := ((replay_iff (ordered .affine p) b w).mpr rfl).2
  have eq : e.cast ∘ (fun i => w i % q) = e.cast ∘ w := by
    funext i
    exact (e.eq _ _).mpr (Nat.mod_mod _ _)
  dsimp only
  rw [table_iff e defs (fun _ _ _ _ => rfl), eq, ← cast_replay]

-- The counting argument now uses the reduced table and its own domain,
-- interpolation and degree hypotheses. No opening or challenge from the
-- expanded table is substituted into the new domain.
theorem frequent {p : Plan} {inputs xs qs}
    (ready : prepare p inputs = some xs)
    (exactDefs : Accept ((definitions .affine p).map Def.gate) (values xs))
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt (residuals p) (values xs) q)
    (many : (bits p.width (residuals p) - 1) / 253 < qs.length) :
    check p inputs = true := by
  apply (check_iff .affine ready).mpr
  refine ⟨exactDefs, enough ?_ sep large ?_ many⟩
  · intro g hg
    exact range_ok (prepare_iff.mp ready).2 g ((covers (partition .affine p) g).mpr (.inr hg))
  · intro q hq
    obtain ⟨K,field,h⟩ := passes q hq
    exact @SampledTrace.frequent_pass K field _ _ _ h

theorem frequent_evidence {p inputs xs scratch ys qs query formula}
    (source : Source.certified query p formula = true)
    (ready : prepare p inputs = some xs) (positive : 0 < p.width)
    (compiled : prepare (Compare.compile p) (inputs ++ scratch) = some ys)
    (exactDefs : Accept ((definitions .affine (Compare.compile p)).map Def.gate) (values ys))
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt (residuals (Compare.compile p)) (values ys) q)
    (many : (bits p.width (residuals (Compare.compile p)) - 1) / 253 < qs.length) :
    ArithmeticLink.link query p formula inputs (ArithmeticLink.formula (values xs) formula) .decide
      = true := by
  have valid := frequent compiled exactDefs sep large passes many
  have checked := ((Compare.compile_iff ready positive scratch).mp valid).1
  exact ArithmeticLink.link_iff.mpr ⟨xs,ready,source,checked,rfl,rfl⟩

#print axioms covers
#print axioms active_order
#print axioms split_check_iff
#print axioms check_iff
#print axioms compact_iff
#print axioms bits_le
#print axioms split_pass_iff
#print axioms pass_iff
#print axioms empty_table
#print axioms table_size
#print axioms table_iff
#print axioms projected_iff
#print axioms frequent
#print axioms frequent_evidence
end No.Residual

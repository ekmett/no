import AffineTape

/- The public plan alone selects the boundary. A comparison counts as a
   use even though it emits no ring row. Neither wire numbering nor the
   direction in which the solver discovered a value affects this scan. -/
namespace No.Boundary
open Record AffineTape

private def fixed (slots : Array (Option Nat)) (i : Nat) : Bool :=
  (slots[i]?.join).isSome

private def candidate (slots : Array (Option Nat)) : Gate → Option Def
  | .add x y z => some ⟨.add, x, y, z⟩
  | .mul x y z =>
    if fixed slots y then some ⟨.scaleRight, x, y, z⟩
    else if fixed slots x then some ⟨.scaleLeft, y, x, z⟩
    else none
  | _ => none

def select (slots : Array (Option Nat)) (seen : Std.HashSet Nat)
    (gate : Gate) : Option Def := do
  let d ← candidate slots gate
  guard (slots[d.z]? = some none ∧ d.z ∉ seen ∧ d.x ≠ d.z ∧ d.y ≠ d.z)
  return d

-- Both projections advance the same seen set over every occurrence, even
-- when the occurrence itself contributes nothing to the projection.
def collectGates (slots : Array (Option Nat)) (project : Gate → Option Def → Option α) :
    List Gate → Std.HashSet Nat → List α
  | [], _ => []
  | g :: gs, seen =>
    match project g (select slots seen g) with
    | none => collectGates slots project gs (seen.insertMany g.reads)
    | some a => a :: collectGates slots project gs (seen.insertMany g.reads)

-- A plan may retain all 16,384 occurrences. As with List.filterMap,
-- use the structural equations in proofs and a tail call in the evaluator.
private def collectTR (slots : Array (Option Nat)) (project : Gate → Option Def → Option α)
    (gs : List Gate) (seen : Std.HashSet Nat) := go gs seen #[] where
  go : List Gate → Std.HashSet Nat → Array α → List α
    | [], _, acc => acc.toList
    | g :: tail, used, acc =>
      let next := match project g (select slots used g) with
        | none => acc
        | some x => acc.push x
      go tail (used.insertMany g.reads) next

@[csimp] private theorem collect_eq : @collectGates = @collectTR := by
  funext α slots project gs seen
  have go (xs used acc) : collectTR.go slots project xs used acc =
      acc.toList ++ collectGates slots project xs used := by
    induction xs generalizing used acc with
    | nil => simp [collectTR.go,collectGates]
    | cons g xs ih =>
      rw [collectTR.go,collectGates]
      cases h : project g (select slots used g) <;> simp [ih]
  exact (go gs seen #[]).symm

theorem project_collect (slots gs seen) (project : Gate → Option Def → Option α) (f : α → Option β) :
    (collectGates slots project gs seen).filterMap f =
      collectGates slots (fun g d => (project g d).bind f) gs seen := by
  induction gs generalizing seen with
  | nil => rfl
  | cons g gs ih =>
    rw [collectGates, collectGates]
    cases h : project g (select slots seen g) with
    | none => exact ih _
    | some a => cases hf : f a <;> simp [ih, hf]

def scan (slots : Array (Option Nat)) :=
  collectGates slots (fun _ d => d)

def keep (slots : Array (Option Nat)) :=
  collectGates slots (fun g d => if d.isNone then some g else none)

def definitions (p : Plan) := scan p.slots.toArray p.gates ∅

def residuals (p : Plan) := keep p.slots.toArray p.gates ∅

-- This is stronger than set coverage. In particular a repeated definition
-- contributes one omitted gate followed by a retained consistency check.
inductive Split : List Gate → List Def → List Gate → Prop where
  | nil : Split [] [] []
  | omit {gs ds rs} (d : Def) : Split gs ds rs → Split (d.gate :: gs) (d :: ds) rs
  | emit {gs ds rs} (g : Gate) : Split gs ds rs → Split (g :: gs) ds (g :: rs)

def mask (ws : Slots) (ds : List Def) : Slots :=
  let hidden := Std.HashSet.ofList (ds.map Def.z)
  ws.mapIdx fun i slot => if hidden.contains i then some 0 else slot

private structure Chosen (slots : Array (Option Nat)) (seen : Std.HashSet Nat)
    (gs : List Gate) (d : Def) : Prop where
  origin : d.gate ∈ gs
  variableSlot : slots[d.z]? = some none
  fresh : d.z ∉ seen
  distinct : d.x ≠ d.z ∧ d.y ≠ d.z
  literal : d.op ≠ .add → fixed slots d.y

private theorem shape {slots g d} (h : candidate slots g = some d) :
    d.gate = g ∧ (d.op ≠ .add → fixed slots d.y) := by
  cases g <;> simp [candidate] at h
  · subst d; simp [Def.gate]
  · split at h <;> try split at h
    all_goals simp at h
    all_goals subst d; simp_all [Def.gate]

theorem selected {slots seen g d} (pick : select slots seen g = some d) :
    d.gate = g ∧ d.z ∉ seen := by
  simp [select, guard, Option.bind_eq_some_iff] at pick
  exact ⟨(shape pick.1).1, pick.2.2.1⟩

theorem selected_literal {slots g seen d} (pick : select slots seen g = some d)
    (mul : d.op ≠ .add) : ∃ c, slots[d.y]? = some (some c) := by
  simp [select, guard, Option.bind_eq_some_iff] at pick
  have h := (shape pick.1).2 mul
  simpa [fixed, Option.isSome_iff_exists, Option.join_eq_some_iff] using h

private theorem split_scan (slots gs seen) :
    Split gs (scan slots gs seen) (keep slots gs seen) := by
  induction gs generalizing seen with
  | nil => exact .nil
  | cons g gs ih =>
    unfold scan keep at *
    rw [collectGates, collectGates]
    cases h : select slots seen g with
    | none => exact .emit g (ih _)
    | some d =>
      have eq := (selected h).1
      subst g
      exact .omit d (ih _)

theorem partition (p : Plan) : Split p.gates (definitions p) (residuals p) :=
  split_scan ..

private theorem chosen {slots gs seen d} (h : d ∈ scan slots gs seen) :
    Chosen slots seen gs d := by
  induction gs generalizing seen with
  | nil => simp [scan,collectGates] at h
  | cons g gs ih =>
    have later (mem : d ∈ scan slots gs (seen.insertMany g.reads)) :
        Chosen slots seen (g :: gs) d := by
      obtain ⟨origin,slot,fresh,distinct,literal⟩ := ih mem
      exact ⟨List.mem_cons_of_mem _ origin,slot,
        fun hit => fresh (Std.HashSet.mem_insertMany_of_mem hit), distinct, literal⟩
    rw [scan, collectGates] at h
    split at h
    · exact later h
    · rename_i defn pick
      rcases List.mem_cons.mp h with rfl | tail
      · simp [select, guard, Option.bind_eq_some_iff] at pick
        obtain ⟨h,slot,fresh,distinct⟩ := pick
        obtain ⟨eq,literal⟩ := shape h
        exact ⟨by simp [eq],slot,fresh,distinct,literal⟩
      · exact later tail

theorem fresh {slots gs seen d} (mem : d ∈ scan slots gs seen) : d.z ∉ seen :=
  (chosen mem).fresh

private theorem first_use (slots gs seen) :
    (scan slots gs seen).Pairwise (fun a b => b.z ∉ a.gate.reads) := by
  induction gs generalizing seen with
  | nil => simp [scan,collectGates]
  | cons g gs ih =>
    rw [scan, collectGates]
    split
    · exact ih _
    · rename_i d pick
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih _⟩
      intro b mem hit
      rw [(selected pick).1] at hit
      exact fresh mem (by simp [hit])

theorem ordered (p : Plan) : Ordered (definitions p) :=
  ordered_of_first_use (fun _ h => (chosen h).distinct) (first_use ..)

theorem included (p : Plan) : ∀ g ∈ (definitions p).map Def.gate, g ∈ p.gates := by
  intro g h
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
  exact (chosen hd).origin

theorem private_slot (p : Plan) : ∀ z ∈ (definitions p).map Def.z, p.slots[z]? = some none := by
  intro z h
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
  simpa using (chosen hd).variableSlot

-- The same schedule meets every hypothesis on the region used for
-- reverse accumulation, given only the public plan's address bounds.
theorem region (p : Plan)
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) :
    Region (definitions p) p.slots.length (fun i => (p.slots[i]?.join).isSome) := by
  refine ⟨ordered p, ?_, ?_, ?_⟩
  · intro d hd
    exact scope _ (chosen hd).origin
  · intro i hi mem
    simp [private_slot p i mem] at hi
  · intro d hd mul
    simpa [fixed] using (chosen hd).literal mul

private def collect : Slots → List Nat → List Nat
  | some _ :: ws, _ :: xs => collect ws xs
  | none :: ws, x :: xs => x :: collect ws xs
  | _, _ => []

-- Skip public constants and omitted addresses in declaration order.
def pack (p : Plan) (xs : List Nat) :=
  collect (mask p.slots (definitions p)) xs

private theorem seed_mask {ws full xs} (ok : Binds ws full xs) (hide : Nat → Bool) :
    let ms := ws.mapIdx (fun i slot => if hide i then some 0 else slot)
    ∃ seed, Binds ms (collect ms xs) seed ∧
      ∀ i : Nat, hide i = false → seed[i]? = xs[i]? := by
  induction ok generalizing hide with
  | nil => exact ⟨[], .nil, by simp⟩
  | @constant _ _ _ k _ ih =>
    obtain ⟨ys,bound,agree⟩ := ih (fun i => hide (i+1))
    refine ⟨(if hide 0 then 0 else k) :: ys, ?_, ?_⟩
    · simp only [List.mapIdx_cons]
      cases h : hide 0 <;> exact .constant bound
    · rintro (_|i) hi
      · simp [hi]
      · exact agree i hi
  | @variableSlot _ _ _ x _ ih =>
    obtain ⟨ys,bound,agree⟩ := ih (fun i => hide (i+1))
    refine ⟨(if hide 0 then 0 else x) :: ys, ?_, ?_⟩
    · simp only [List.mapIdx_cons]
      cases h : hide 0
      · exact .variableSlot bound
      · exact .constant bound
    · rintro (_|i) hi
      · simp [hi]
      · exact agree i hi

theorem seed_exists {p : Plan} {full xs} (ok : Binds p.slots full xs) :
    ∃ seed, Binds (mask p.slots (definitions p)) (pack p xs) seed ∧
      AffineTape.Boundary (definitions p) (values seed) (values xs) := by
  obtain ⟨ys,bound,agree⟩ := seed_mask ok ((Std.HashSet.ofList ((definitions p).map Def.z)).contains)
  refine ⟨ys, bound, ?_⟩
  intro i hi
  have h := agree i (by simp [hi])
  simp [values,h]

#print axioms project_collect
#print axioms partition
#print axioms ordered
#print axioms included
#print axioms private_slot
#print axioms region
#print axioms seed_exists

end No.Boundary

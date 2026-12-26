import AffineTape

/- The public plan alone selects the boundary. A comparison counts as a
   use even though it emits no ring row. Neither wire numbering nor the
   direction in which the solver discovered a value affects this scan. -/
namespace No.Boundary
open Record AffineTape

-- The integer payload can omit any fresh result. The residual trace
-- can omit a product only when one operand is a public literal.
inductive Purpose where
  | opening
  | affine
  deriving DecidableEq

def fixed (slots : Array (Option Nat)) (i : Nat) : Bool :=
  (slots[i]?.join).isSome

def candidate (mode : Purpose) (slots : Array (Option Nat)) : Gate → Option Def
  | .add x y z => some ⟨.add, x, y, z⟩
  | .mul x y z =>
    if mode = .opening ∨ fixed slots y then some ⟨.mul, x, y, z⟩
    else if fixed slots x then some ⟨.scaleLeft, y, x, z⟩
    else none
  | _ => none

def select (mode : Purpose) (slots : Array (Option Nat)) (seen : Std.HashSet Nat)
    (gate : Gate) : Option Def := do
  let d ← candidate mode slots gate
  guard (slots[d.z]? = some none ∧ d.z ∉ seen ∧ d.x ≠ d.z ∧ d.y ≠ d.z)
  return d

-- Both projections advance the same seen set over every occurrence, even
-- when the occurrence itself contributes nothing to the projection.
def collectGates (mode : Purpose) (slots : Array (Option Nat)) (project : Gate → Option Def → Option α) :
    List Gate → Std.HashSet Nat → List α
  | [], _ => []
  | g :: gs, seen =>
    match project g (select mode slots seen g) with
    | none => collectGates mode slots project gs (seen.insertMany g.reads)
    | some a => a :: collectGates mode slots project gs (seen.insertMany g.reads)

-- A plan may retain all 16,384 occurrences. As with List.filterMap,
-- use the structural equations in proofs and a tail call in the evaluator.
private def collectTR (mode : Purpose) (slots : Array (Option Nat)) (project : Gate → Option Def → Option α)
    (gs : List Gate) (seen : Std.HashSet Nat) := go gs seen #[] where
  go : List Gate → Std.HashSet Nat → Array α → List α
    | [], _, acc => acc.toList
    | g :: tail, used, acc =>
      let next := match project g (select mode slots used g) with
        | none => acc
        | some x => acc.push x
      go tail (used.insertMany g.reads) next

@[csimp] private theorem collect_eq : @collectGates = @collectTR := by
  funext α mode slots project gs seen
  have go (xs used acc) : collectTR.go mode slots project xs used acc =
      acc.toList ++ collectGates mode slots project xs used := by
    induction xs generalizing used acc with
    | nil => simp [collectTR.go,collectGates]
    | cons g xs ih =>
      rw [collectTR.go,collectGates]
      cases h : project g (select mode slots used g) <;> simp [ih]
  exact (go gs seen #[]).symm

theorem project_collect (mode slots gs seen) (project : Gate → Option Def → Option α) (f : α → Option β) :
    (collectGates mode slots project gs seen).filterMap f =
      collectGates mode slots (fun g d => (project g d).bind f) gs seen := by
  induction gs generalizing seen with
  | nil => rfl
  | cons g gs ih =>
    rw [collectGates, collectGates]
    cases h : project g (select mode slots seen g) with
    | none => exact ih _
    | some a => cases hf : f a <;> simp [ih, hf]

def scan (mode : Purpose) (slots : Array (Option Nat)) :=
  collectGates mode slots (fun _ d => d)

def keep (mode : Purpose) (slots : Array (Option Nat)) :=
  collectGates mode slots (fun g d => if d.isNone then some g else none)

def definitions (mode : Purpose) (p : Plan) := scan mode p.slots.toArray p.gates ∅

def remaining (mode : Purpose) (p : Plan) := keep mode p.slots.toArray p.gates ∅

abbrev residuals := remaining .affine

-- This is stronger than set coverage. In particular a repeated definition
-- contributes one omitted gate followed by a retained consistency check.
inductive Split : List Gate → List Def → List Gate → Prop where
  | nil : Split [] [] []
  | omit {gs ds rs} (d : Def) : Split gs ds rs → Split (d.gate :: gs) (d :: ds) rs
  | emit {gs ds rs} (g : Gate) : Split gs ds rs → Split (g :: gs) ds (g :: rs)

def mask (ws : Slots) (ds : List Def) : Slots :=
  let hidden := Std.HashSet.ofList (ds.map Def.z)
  ws.mapIdx fun i slot => if hidden.contains i then some 0 else slot

private structure Chosen (mode : Purpose) (slots : Array (Option Nat)) (seen : Std.HashSet Nat)
    (gs : List Gate) (d : Def) : Prop where
  origin : d.gate ∈ gs
  variableSlot : slots[d.z]? = some none
  fresh : d.z ∉ seen
  distinct : d.x ≠ d.z ∧ d.y ≠ d.z
  literal : mode = .affine → d.op ≠ .add → fixed slots d.y

private theorem shape {mode slots g d} (h : candidate mode slots g = some d) :
    d.gate = g ∧ (mode = .affine → d.op ≠ .add → fixed slots d.y) := by
  cases g <;> simp [candidate] at h
  · subst d; simp [Def.gate]
  · split at h <;> try split at h
    all_goals simp at h
    all_goals subst d; cases mode <;> simp_all [Def.gate]

theorem selected {mode slots seen g d} (pick : select mode slots seen g = some d) :
    d.gate = g ∧ d.z ∉ seen := by
  simp [select, guard, Option.bind_eq_some_iff] at pick
  exact ⟨(shape pick.1).1, pick.2.2.1⟩

theorem selected_literal {slots g seen d} (pick : select .affine slots seen g = some d)
    (mul : d.op ≠ .add) : ∃ c, slots[d.y]? = some (some c) := by
  simp [select, guard, Option.bind_eq_some_iff] at pick
  have h := (shape pick.1).2 rfl mul
  simpa [fixed, Option.isSome_iff_exists, Option.join_eq_some_iff] using h

theorem product_op {slots seen g d} (cut : select .opening slots seen g = some d)
    (kept : select .affine slots seen g = none) : d.op = .mul := by
  cases g <;> simp [select,candidate,guard,Option.bind_eq_some_iff] at cut
  · simp [select,candidate,guard] at kept
    grind
  · exact congrArg Def.op cut.2.symm

-- A multiplication with a literal on the left is oriented differently
-- in the affine sweep. Its original gate and output address still agree.
theorem also_defined {slots seen g d} (pick : select .affine slots seen g = some d) :
    ∃ e, select .opening slots seen g = some e ∧ e.gate = d.gate := by
  obtain ⟨rfl,_⟩ := selected pick
  simp [select,guard,Option.bind_eq_some_iff] at pick
  obtain ⟨_,slot,fresh,hx,hy⟩ := pick
  cases op : d.op <;> simp [Def.gate,op,select,candidate,guard,slot,fresh,hx,hy]

private theorem ordered_subset (slots gs seen) :
    ((scan .affine slots gs seen).map Def.gate).Sublist
      ((scan .opening slots gs seen).map Def.gate) := by
  induction gs generalizing seen with
  | nil => exact .slnil
  | cons g gs ih =>
    rw [scan,scan,collectGates,collectGates]
    cases h : select .affine slots seen g with
    | none =>
      cases select .opening slots seen g with
      | none => exact ih _
      | some d => exact .cons d.gate (ih _)
    | some d =>
      obtain ⟨e,also,eq⟩ := also_defined h
      rw [also]
      simp only [List.map_cons,eq]
      exact .cons₂ d.gate (ih _)

theorem affine_sublist (p : Plan) :
    ((definitions .affine p).map Def.gate).Sublist ((definitions .opening p).map Def.gate) :=
  ordered_subset ..

def nonlinear (slots : Array (Option Nat)) : Gate → Bool
  | .mul x y _ => !fixed slots x && !fixed slots y
  | _ => false

-- Preserve order and multiplicity, including squares and duplicate
-- constraints at the same addresses.
theorem products (p : Plan) :
    (residuals p).filter (nonlinear p.slots.toArray) =
      p.gates.filter (nonlinear p.slots.toArray) := by
  let slots := p.slots.toArray
  suffices ∀ gs seen, (keep .affine slots gs seen).filter (nonlinear slots) =
      gs.filter (nonlinear slots) from this _ _
  intro gs
  induction gs with
  | nil => intro; rfl
  | cons g gs ih =>
    intro seen
    rw [keep,collectGates]
    cases h : select .affine slots seen g with
    | none =>
      simp [List.filter_cons,keep] at ih ⊢
      rw [ih]
    | some d =>
      have off : nonlinear slots g = false := by
        have shape := (selected h).1
        rw [← shape]
        cases op : d.op with
        | add => simp [Def.gate,op,nonlinear]
        | scaleLeft | mul =>
          obtain ⟨c,hc⟩ := selected_literal h (by simp [op])
          simp [Def.gate,op,nonlinear,fixed,hc]
      rw [List.filter_cons_of_neg (by simp [off])]
      exact ih _

private theorem split_scan (mode slots gs seen) :
    Split gs (scan mode slots gs seen) (keep mode slots gs seen) := by
  induction gs generalizing seen with
  | nil => exact .nil
  | cons g gs ih =>
    unfold scan keep at *
    rw [collectGates, collectGates]
    cases h : select mode slots seen g with
    | none => exact .emit g (ih _)
    | some d =>
      have eq := (selected h).1
      subst g
      exact .omit d (ih _)

theorem partition (mode : Purpose) (p : Plan) : Split p.gates (definitions mode p) (remaining mode p) :=
  split_scan ..

private theorem chosen {mode slots gs seen d} (h : d ∈ scan mode slots gs seen) :
    Chosen mode slots seen gs d := by
  induction gs generalizing seen with
  | nil => simp [scan,collectGates] at h
  | cons g gs ih =>
    have later (mem : d ∈ scan mode slots gs (seen.insertMany g.reads)) :
        Chosen mode slots seen (g :: gs) d := by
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

theorem fresh {mode slots gs seen d} (mem : d ∈ scan mode slots gs seen) : d.z ∉ seen :=
  (chosen mem).fresh

private theorem first_use (mode slots gs seen) :
    (scan mode slots gs seen).Pairwise (fun a b => b.z ∉ a.gate.reads) := by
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

theorem ordered (mode : Purpose) (p : Plan) : Ordered (definitions mode p) :=
  ordered_of_first_use (fun _ h => (chosen h).distinct) (first_use ..)

theorem included (mode : Purpose) (p : Plan) : ∀ g ∈ (definitions mode p).map Def.gate, g ∈ p.gates := by
  intro g h
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
  exact (chosen hd).origin

theorem private_slot (mode : Purpose) (p : Plan) : ∀ z ∈ (definitions mode p).map Def.z, p.slots[z]? = some none := by
  intro z h
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
  simpa using (chosen hd).variableSlot

-- The same schedule meets every hypothesis on the region used for
-- reverse accumulation, given only the public plan's address bounds.
theorem region (p : Plan)
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) :
    Region (definitions .affine p) p.slots.length (fun i => (p.slots[i]?.join).isSome) := by
  refine ⟨ordered .affine p, ?_, ?_, ?_⟩
  · intro d hd
    exact scope _ (chosen hd).origin
  · intro i hi mem
    simp [private_slot .affine p i mem] at hi
  · intro d hd mul
    simpa [fixed] using (chosen hd).literal rfl mul

def collect : Slots → List Nat → List Nat
  | some _ :: ws, _ :: xs => collect ws xs
  | none :: ws, x :: xs => x :: collect ws xs
  | _, _ => []

-- Skip public constants and omitted addresses in declaration order.
def inputs (mode : Purpose) (p : Plan) (xs : List Nat) :=
  collect (mask p.slots (definitions mode p)) xs

-- There is one external compact format. The affine tape inputs are a
-- derived buffer assembled by observing the exact reconstruction.
abbrev pack := inputs .opening

-- The affine tape indexes supplied words first, followed by newly
-- reconstructed cuts in declaration order. Each cut is hidden by the
-- integer mask but still an input according to the affine mask.
def cuts : Slots → Slots → List Nat → List Nat
  | some _ :: tx, none :: ad, v :: xs => v :: cuts tx ad xs
  | _ :: tx, _ :: ad, _ :: xs => cuts tx ad xs
  | _, _, _ => []

def loadInputs : Slots → Slots → List Nat → List Nat → Option (List Nat)
  | [], [], [], [] => some []
  | none :: tx, a :: ad, v :: vs, ys => (loadInputs tx ad vs ys).map (a.getD v :: ·)
  | some _ :: tx, none :: ad, vs, y :: ys => (loadInputs tx ad vs ys).map (y :: ·)
  | some _ :: tx, some k :: ad, vs, ys => (loadInputs tx ad vs ys).map (k :: ·)
  | _, _, _, _ => none

private theorem load_collect {tx ad : Slots} {xs : List Nat}
    (x : xs.length = tx.length) (y : xs.length = ad.length) :
    (collect tx xs).length = tx.count none ∧
    loadInputs tx ad (collect tx xs) (cuts tx ad xs) = fill ad (collect ad xs) := by
  induction tx generalizing ad xs with
  | nil =>
    simp at x
    subst xs
    simp at y
    obtain rfl := List.length_eq_zero_iff.mp y.symm
    exact ⟨rfl,rfl⟩
  | cons a tx ih =>
    cases xs with
    | nil => simp at x
    | cons v xs =>
      cases ad with
      | nil => simp at y
      | cons b ad =>
        obtain ⟨count,eq⟩ := ih (xs := xs) (ad := ad) (by simpa using x) (by simpa using y)
        cases a <;> cases b <;> simp [collect,cuts,loadInputs,fill,count,eq]

theorem pack_length {p : Plan} {xs : List Nat} (size : xs.length = p.slots.length) :
    (pack p xs).length = (mask p.slots (definitions .opening p)).count none :=
  (load_collect (tx := mask p.slots (definitions .opening p))
    (ad := p.slots) (xs := xs) (by simp [mask,size]) size).1

def tapeInputs (p : Plan) (data xs : List Nat) :=
  data ++ cuts (mask p.slots (definitions .opening p)) (mask p.slots (definitions .affine p)) xs

def tapeSeed (p : Plan) (buffer : List Nat) :=
  let tx := mask p.slots (definitions .opening p)
  let ad := mask p.slots (definitions .affine p)
  let n := tx.count none
  loadInputs tx ad (buffer.take n) (buffer.drop n)

theorem tape_fill {p : Plan} {xs} (size : List.length xs = p.slots.length) :
    tapeSeed p (tapeInputs p (pack p xs) xs) =
      fill (mask p.slots (definitions .affine p)) (inputs .affine p xs) := by
  obtain ⟨count,eq⟩ := load_collect (tx := mask p.slots (definitions .opening p))
    (ad := mask p.slots (definitions .affine p)) (xs := xs)
    (by simp [mask,size]) (by simp [mask,size])
  simp only [tapeSeed,tapeInputs,pack,inputs,← count,List.take_left,List.drop_left,eq]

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

-- Any subset of omitted destinations can use the same packed format.
theorem seed_for (ds : List Def) {ws full xs} (ok : Binds ws full xs) :
    ∃ seed, Binds (mask ws ds) (collect (mask ws ds) xs) seed ∧
      AffineTape.Boundary ds (values seed) (values xs) := by
  obtain ⟨ys,bound,agree⟩ := seed_mask ok ((Std.HashSet.ofList (ds.map Def.z)).contains)
  refine ⟨ys,bound,?_⟩
  intro i hi
  have h := agree i (by simp [hi])
  simp [values,h]

theorem seed_exists (mode : Purpose) {p : Plan} {full xs} (ok : Binds p.slots full xs) :
    ∃ seed, Binds (mask p.slots (definitions mode p)) (inputs mode p xs) seed ∧
      AffineTape.Boundary (definitions mode p) (values seed) (values xs) :=
  seed_for (definitions mode p) ok

#print axioms project_collect
#print axioms affine_sublist
#print axioms products
#print axioms partition
#print axioms ordered
#print axioms included
#print axioms private_slot
#print axioms region
#print axioms seed_for
#print axioms seed_exists
#print axioms tape_fill

end No.Boundary

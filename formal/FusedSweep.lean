import DeltaSweep

/- One reverse traversal for two checked assignments in the same field.
   Only a fresh witness product that changes its field value carries a
   correction. The row, selectors and the order of weights never change. -/
namespace No.FusedSweep
open AffineTape Wiring ResidualSweep Record
variable {F : Type}

structure Line (F : Type) where
  x : F
  y : F
  bias : F

-- The old endpoint fixes the intercept. A zero difference allows its
-- own slope to be omitted, even when it is a shared computed operand.
def line [Mul F] [Sub F] [OfNat F 0] [DecidableEq F] (x₀ y₀ z₀ x₁ y₁ : F) : Line F :=
  let kx := if x₀ = x₁ then 0 else y₀
  let ky := if y₀ = y₁ then 0 else x₁
  ⟨kx,ky,z₀ - kx*x₀ - ky*y₀⟩

def record [Mul F] [Sub F] [OfNat F 0] [DecidableEq F] (u v : Nat → F) (d : Def) : Option (Line F) :=
  if d.op = .add ∨ u d.z = v d.z then none
  else some (line (u d.x) (u d.y) (u d.z) (v d.x) (v d.y))

section
variable [Add F] [Mul F]

-- A correction only has to predict this product in the current
-- field. Both operand positions participate even for a square.
abbrev Predicts (v : Nat → F) (d : Def) (m : Line F) :=
  v d.z = m.bias + m.x*v d.x + m.y*v d.y

def Agrees (v : Nat → F) (notes : Def → Option (Line F)) (t : Event) :=
  ∀ d, t.product = some d → ∀ m, notes d = some m → Predicts v d m

end

variable [Lean.Grind.Field F]

theorem product [DecidableEq F] {x₀ y₀ z₀ x₁ y₁ z₁ : F}
    (old : z₀ = x₀*y₀) (current : z₁ = x₁*y₁) :
    let m := line x₀ y₀ z₀ x₁ y₁
    z₁ = m.bias + m.x*x₁ + m.y*y₁ := by
  have diff := DeltaTape.product x₀ x₁ y₀ y₁
  simp only [line]
  split <;> split <;> grind

-- Read the weight after seeding the row. Both operand contributions
-- accumulate on top of every existing user, including a square x = y.
def move (d : Def) (m : Line F) (a : Form F) : Form F :=
  let k := a.coeff d.z
  let r := step a (.wire d.z) (-k)
  let r := step r (.wire d.x) (k*m.x)
  let r := step r (.wire d.y) (k*m.y)
  step r .one (k*m.bias)

def insert (notes : Def → Option (Line F)) (t : Event) (a : Form F) : Form F :=
  match t.product with
  | none => a
  | some d => match notes d with
    | none => a
    | some m => move d m a

def seed : Mode → Event × F → Source
  | .expanded,t => t.1.full
  | .residual,t => source t

def pair : Mode → List Event → List F → Option (List (Event × F))
  | .expanded,es,ws => if es.length = ws.length then some (es.zip ws) else none
  | .residual,es,ws => attach es ws

theorem paired {ts : List (Event × F)} {mode es ws}
    (h : pair mode es ws = some ts) : ts.map Prod.fst = es := by
  cases mode with
  | residual => exact DeltaSweep.attached_order h
  | expanded =>
    simp [pair] at h
    obtain ⟨len,rfl⟩ := h
    exact List.map_fst_zip (Nat.le_of_eq len)

def apply (mode : Mode) (width : Nat) (v : Nat → F) (notes : Def → Option (Line F))
    (t : Event × F) (a : Form F) :=
  (action t).apply width v (insert notes t.1 (step a (seed mode t) t.2))

def sweep (mode : Mode) (width : Nat) (v : Nat → F) (notes : Def → Option (Line F))
    (ts : List (Event × F)) : Form F :=
  ts.foldr (apply mode width v notes) ⟨0,fun _ => 0⟩

def total (mode : Mode) (v : Nat → F) (ts : List (Event × F)) :=
  ts.foldr (fun t acc => acc + t.2 * Wiring.read v (seed mode t)) 0

def direct (mode : Mode) (p : Plan) (j : Extraction.Slot) (v : Nat → F) (ws : List F) :=
  let gs := if mode = .expanded then p.gates else Boundary.residuals p
  let sources := (gs.filterMap layout).map (column j)
  (sources.zip ws).foldr (fun t acc => acc + t.2 * Wiring.read v t.1) 0

-- The same list of weights is consumed in the order of the chosen rows.
-- In residual mode an affine action sees a dummy zero, never a new weight.
theorem total_eq {mode} {p : Plan} {j ws ts} (v : Nat → F)
    (ok : pair mode (timeline p.slots.toArray j p.gates ∅ []) ws = some ts) :
    total mode v ts = direct mode p j v ws := by
  cases mode with
  | expanded =>
    simp [pair] at ok
    obtain ⟨_,rfl⟩ := ok
    dsimp only [direct]
    rw [if_pos rfl, ←full_columns p.slots.toArray j p.gates ∅ [],List.zip_map_left,List.foldr_map]
    rfl
  | residual =>
    dsimp only [direct]
    rw [if_neg (by decide),Boundary.residuals,Boundary.remaining,←seeds _ _ _ ∅ []]
    generalize timeline p.slots.toArray j p.gates ∅ [] = es at ok ⊢
    unfold pair at ok
    induction es generalizing ws ts with
    | nil => cases ws <;> cases ok; rfl
    | cons e es ih =>
      cases h : e.seed <;> cases ws <;> simp [attach,h] at ok
      all_goals
        obtain ⟨tail,hit,rfl⟩ := ok
        rw [List.filterMap_cons,h,total,List.foldr_cons]
        unfold total at ih
        rw [ih hit]
        simp [seed,source,h] <;> grind

theorem move_eval {v : Nat → F} {d : Def} {m : Line F} {width}
    (scope : ∀ i ∈ d.gate.reads, i < width)
    (h : v d.z = m.bias + m.x*v d.x + m.y*v d.y) (a : Form F) :
    eval width v (move d m a) = eval width v a := by
  have lim : d.x < width ∧ d.y < width ∧ d.z < width := by
    cases op : d.op <;> simp [Def.gate,op,Gate.reads] at scope <;> grind
  simp only [eval,move,step,scatter _ _ _ lim.2.1,scatter _ _ _ lim.1,scatter _ _ _ lim.2.2]
  grind

theorem outside (d : Def) (m : Line F) (a : Form F) {i} (miss : i ∉ d.gate.reads) :
    (move d m a).coeff i = a.coeff i := by
  have ne : i ≠ d.x ∧ i ≠ d.y ∧ i ≠ d.z := by
    cases op : d.op <;> simp [Def.gate,op,Gate.reads] at miss <;> grind
  simp [move,step,bump,ne.1,ne.2.1,ne.2.2]

theorem square {v : Nat → F} {d : Def} (same : d.x = d.y) (m : Line F) :
    Predicts v d m ↔ v d.z = m.bias + (m.x + m.y)*v d.x := by
  unfold Predicts
  rw [same]
  grind

theorem swap {v : Nat → F} {d : Def} {m : Line F} (ok : Predicts v d m) :
    Predicts v {d with x := d.y, y := d.x} {m with x := m.y, y := m.x} ∧
    (Predicts v {d with x := d.y, y := d.x} m ↔ (m.x-m.y)*(v d.x-v d.y) = 0) := by
  unfold Predicts at *
  dsimp only
  grind

private theorem record_ok [DecidableEq F] {q} (e : Air.Encoding F q) {l r : Values} {d : Def}
    (old : d.gate.holds l) (current : d.gate.holds r)
    {m} (found : record (e.cast ∘ l) (e.cast ∘ r) d = some m) :
    let v := e.cast ∘ r
    v d.z = m.bias + m.x*v d.x + m.y*v d.y := by
  unfold record at found
  split at found
  · contradiction
  · rename_i changed
    cases found
    apply product
    · rw [Function.comp_apply,(d.holds _).mp old]
      cases op : d.op <;> simp [Def.result,op,e.mul] <;> grind
    · rw [Function.comp_apply,(d.holds _).mp current]
      cases op : d.op <;> simp [Def.result,op,e.mul] <;> grind

theorem origin {g : Gate} {j row slots seen live d}
    (hit : (event j g row (Boundary.select .affine slots seen g)
      (Boundary.select .opening slots seen g) live).product = some d) : d.gate = g := by
  cases h : Boundary.select .affine slots seen g <;> simp [event,h] at hit
  exact (Boundary.selected hit).1

private theorem insert_ok {width v notes}
    {t : Event} {g : Gate} (matchesGate : ∀ d : Def, t.product = some d → d.gate = g)
    (scope : ∀ i ∈ g.reads, i < width) (ok : Agrees v notes t) (a : Form F) :
    let updated := insert notes t a
    eval width v updated = eval width v a ∧ ∀ i ∉ g.reads, updated.coeff i = a.coeff i := by
  dsimp only [insert]
  split
  · simp
  · rename_i d hit
    rw [← matchesGate d hit] at scope ⊢
    split
    · simp
    · rename_i m found
      exact ⟨move_eval scope (ok d hit m found) a,fun _ h => outside d m a h⟩

-- The correction preserves the ordinary current-field value, and cannot
-- keep an address live past its ordinary retirement. This second invariant
-- permits recycling a physical slot at exactly the old boundary.
private theorem balance (mode : Mode) {q width} (e : Air.Encoding F q) {r : Values} {notes}
    {slots gs seen live j} (lim : ∀ g ∈ gs, ∀ i ∈ g.reads, i < width)
    (valid : ∀ t ∈ timeline slots j gs seen live, Agrees (e.cast ∘ r) notes t)
    (current : Accept gs r)
    {ts : List (Event × F)} (order : ts.map Prod.fst = timeline slots j gs seen live) :
    let v := e.cast ∘ r
    let fused := sweep mode width v notes ts
    let fresh := LiveTape.sweep width v (seed mode) action Prod.snd ts
    eval width v fused = eval width v fresh ∧ eval width v fresh = total mode v ts ∧
    ∀ i ∉ live, fused.coeff i = 0 ∧ fresh.coeff i = 0 := by
  induction gs generalizing seen live ts with
  | nil =>
    simp [timeline] at order
    subst ts
    exact ⟨rfl,DeltaSweep.bias _ _ (fun _ => rfl),fun _ _ => ⟨rfl,rfl⟩⟩
  | cons g gs ih =>
    obtain ⟨scope,rest⟩ := List.forall_mem_cons.mp lim
    obtain ⟨hr,rs⟩ := List.forall_mem_cons.mp current
    rw [timeline] at order valid
    cases h : layout g with
    | none => rw [h] at order valid; exact ih rest valid rs order
    | some row =>
      rw [h] at order valid
      obtain ⟨here,ls⟩ := List.forall_mem_cons.mp valid
      obtain ⟨⟨_,k⟩,tail,rfl,rfl,link⟩ := List.map_eq_cons_iff.mp order
      obtain ⟨same,gathered,cleared⟩ := ih rest ls rs link
      let v := e.cast ∘ r
      let t := event j g row (Boundary.select .affine slots seen g)
        (Boundary.select .opening slots seen g) live
      let x := sweep mode width v notes tail
      let y := LiveTape.sweep width v (seed mode) action Prod.snd tail
      let src := seed mode (t,k)
      let z := insert notes t (step x src k)
      have atRow (i) (hi : src = .wire i) : i ∈ g.reads := by
        cases mode with
        | expanded => exact operand j h hi
        | residual =>
          cases defn : Boundary.select .affine slots seen g <;> simp [src,seed,source,t,event,defn] at hi
          exact operand j h hi
      have inside : inScope width src := by
        cases hs : src with
        | wire i => exact scope i (atRow i hs)
        | _ => trivial
      have keep (a : Form F) : eval width v (t.action.apply width v a) = eval width v a :=
        DeltaSweep.single_eval e a scope hr
      obtain ⟨value,unchanged⟩ := insert_ok (t:=t) (fun _ hit => origin hit) scope here
        (step x src k)
      change eval width v (t.action.apply width v z) =
        eval width v (t.action.apply width v (step y src k)) ∧ _
      constructor
      · rw [keep,keep]
        exact value.trans (by rw [eval_step _ _ _ inside,eval_step _ _ _ inside,same])
      constructor
      · change eval width v (t.action.apply width v (step y src k)) = total mode v tail + _
        rw [keep,eval_step _ _ _ inside,gathered]
      intro i early
      have release (a : Form F) (off : i ∉ g.reads → a.coeff i = 0) :
          (t.action.apply width v a).coeff i = 0 :=
        DeltaSweep.base_released v width a early off
      have absent (hx : i ∉ g.reads) : src ≠ .wire i := fun hh => hx (atRow i hh)
      have quiet (hx : i ∉ g.reads) := cleared i (by simp [hx,early])
      refine ⟨release z (fun hx => (unchanged _ hx).trans
        (DeltaSweep.seed_zero (absent hx) (quiet hx).1 k)),
        release (step y src k) (fun hx => DeltaSweep.seed_zero (absent hx) (quiet hx).2 k)⟩

theorem current_value (mode : Mode) {q plan right ys j ws notes} (e : Air.Encoding F q)
    (new : prepare plan right = some ys) (ok₁ : check plan right = true)
    (valid : ∀ t ∈ timeline plan.slots.toArray j plan.gates ∅ [], Agrees (e.cast ∘ values ys) notes t)
    {ts : List (Event × F)}
    (pairedRows : pair mode (timeline plan.slots.toArray j plan.gates ∅ []) ws = some ts) :
    let v := e.cast ∘ values ys
    let answer := (sweep mode plan.slots.length v notes ts).bias
    answer = (LiveTape.sweep plan.slots.length v (seed mode) action Prod.snd ts).bias ∧
    answer = total mode v ts := by
  obtain ⟨bound,ranges⟩ := prepare_iff.mp new
  obtain ⟨_,k,_,hy⟩ := check_iff.mp ok₁
  rw [← bound.unique k] at hy
  have lim : ∀ g ∈ plan.gates, ∀ i ∈ g.reads, i < plan.slots.length := by
    rw [← bound.width]
    exact ranges.2
  obtain ⟨same,gathered,done⟩ := balance mode e lim valid hy (paired pairedRows)
  rw [DeltaSweep.bias _ _ (fun i => (done i (by simp)).1)] at same
  exact ⟨same.trans (DeltaSweep.bias _ _ (fun i => (done i (by simp)).2)),same.trans gathered⟩

variable [DecidableEq F]

theorem generated {q plan left right xs ys} (e : Air.Encoding F q)
    (old : prepare plan left = some xs) (new : prepare plan right = some ys)
    (ok₀ : check plan left = true) (ok₁ : check plan right = true) (j : Extraction.Slot) :
    let u := e.cast ∘ values xs
    let v := e.cast ∘ values ys
    ∀ t ∈ timeline plan.slots.toArray j plan.gates ∅ [], Agrees v (record u v) t := by
  obtain ⟨_,h,_,hx⟩ := check_iff.mp ok₀
  obtain ⟨_,k,_,hy⟩ := check_iff.mp ok₁
  rw [← (prepare_iff.mp old).1.unique h] at hx
  rw [← (prepare_iff.mp new).1.unique k] at hy
  intro u v t mem d prod m hit
  obtain ⟨g,hg,_,_,_,_,rfl⟩ := occurrence mem
  have gate := origin prod
  rw [← gate] at hg
  exact record_ok e (hx _ hg) (hy _ hg) hit

theorem value (mode : Mode) {q plan left right xs ys j ws} (e : Air.Encoding F q)
    (old : prepare plan left = some xs) (new : prepare plan right = some ys)
    (ok₀ : check plan left = true) (ok₁ : check plan right = true)
    {ts : List (Event × F)}
    (pairedRows : pair mode (timeline plan.slots.toArray j plan.gates ∅ []) ws = some ts) :
    let u := e.cast ∘ values xs
    let v := e.cast ∘ values ys
    let answer := (sweep mode plan.slots.length v (record u v) ts).bias
    answer = (LiveTape.sweep plan.slots.length v (seed mode) action Prod.snd ts).bias ∧
    answer = total mode v ts := by
  exact current_value mode e new ok₁ (generated e old new ok₀ ok₁ j) pairedRows

theorem transport {q plan left right xs ys j ws} (e : Air.Encoding F q)
    (old : prepare plan left = some xs) (new : prepare plan right = some ys)
    (ok₀ : check plan left = true) (ok₁ : check plan right = true)
    {ts : List (Event × F)}
    (attached : attach (timeline plan.slots.toArray j plan.gates ∅ []) ws = some ts) :
    let u := e.cast ∘ values xs
    let v := e.cast ∘ values ys
    (sweep .residual plan.slots.length v (record u v) ts).bias = DeltaSweep.update plan.slots.length u v j ts := by
  exact (value .residual e old new ok₀ ok₁ attached).1.trans
    (DeltaSweep.transport e old new ok₀ ok₁ attached).symm

-- The selector sources are row constants in both layouts, independent
-- of any projection of the old or current values.
omit [DecidableEq F] in
theorem selectors (mode : Mode) (p : Plan) (j : Extraction.Slot)
    (fixed : j = .add ∨ j = .mul) (u v : Nat → F) (ws : List F) :
    direct mode p j u ws = direct mode p j v ws := by
  dsimp only [direct]
  generalize (if mode = Mode.expanded then p.gates else Boundary.residuals p) = gs
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    cases h : layout g with
    | none => simpa [h] using ih ws
    | some r =>
      have eq : Wiring.read u (column j r) = Wiring.read v (column j r) := by
        cases g <;> simp [layout] at h
        all_goals subst r; rcases fixed with rfl | rfl <;> rfl
      cases ws with
      | nil => simp
      | cons k ws => simp only [List.filterMap_cons,h,List.map_cons,List.zip_cons_cons,
          List.foldr_cons,ih ws,eq]

def stream (p : Plan) (u v : Nat → F) (j : Extraction.Slot) (n : Nat) (z : F)
    (active pad : List F) : Option F := do
  let ts ← weighted p j n z active pad
  return (sweep .residual p.slots.length v (record u v) ts).bias

theorem same {q plan left right xs ys} (e : Air.Encoding F q)
    (old : prepare plan left = some xs) (new : prepare plan right = some ys)
    (ok₀ : check plan left = true) (ok₁ : check plan right = true)
    (j : Extraction.Slot) (n) (z : F) (active pad : List F) :
    let u := e.cast ∘ values xs
    let v := e.cast ∘ values ys
    stream plan u v j n z active pad = DeltaSweep.stream plan u v j n z active pad := by
  unfold stream DeltaSweep.stream
  cases hit : weighted plan j n z active pad with
  | none => rfl
  | some ts =>
    unfold weighted at hit
    exact congrArg some (transport e old new ok₀ ok₁ hit)

-- Product 2 changes but sum 3 absorbs the change. Its two consumers
-- still change. Product 6 aliases its inputs, and 8 stays fixed even
-- though both its factors change. Include a second read of 8.
#guard
  let u := fun i => (#[2,5,10,12,24,60,100,3,6,4,8] : Array Rat)[i]?.getD 0
  let v := fun i => (#[3,3,9,12,36,36,81,2,6,4,12] : Array Rat)[i]?.getD 0
  let gates := [Gate.mul 0 1 2,.add 2 0 3,.mul 3 0 4,.mul 3 1 5,.mul 2 2 6,.mul 0 7 8,
    .eq 8 8,.mul 0 9 10]
  let es := fun j => timeline (Array.replicate 11 none) j gates ∅ []
  let moves := (es .x).filterMap fun t => t.product.bind fun d =>
    (record u v d).map fun m => (d.z,m.x,m.y,m.bias)
  let result := fun mode ws j => (pair mode (es j) ws).map fun ts =>
    (sweep mode 11 v (record u v) ts).bias
  moves == [(2,5,3,-15),(4,0,12,0),(5,0,12,0),(6,10,9,-90),(10,4,0,0)] &&
    Extraction.slots.mapM (result .residual [2,-1,3,5,7,11,13]) == some [201,123,759,11,29] &&
    Extraction.slots.mapM (result .expanded [2,19,-1,3,5,7,11,13]) == some [372,180,987,30,29]

#print axioms product
#print axioms move_eval
#print axioms total_eq
#print axioms square
#print axioms swap
#print axioms current_value
#print axioms generated
#print axioms value
#print axioms transport
#print axioms selectors
#print axioms same

end No.FusedSweep

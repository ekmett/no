import ResidualSweep

/- Two accepted openings share a plan, field and evaluation point. Reverse
   the residual row schedule with the old and new endpoint values. This is
   a logical wire model, independent of the physical coloring of live slots. -/
namespace No.DeltaSweep
open AffineTape Wiring ResidualSweep Record
open DeltaTape (change)
variable {F : Type} [Lean.Grind.Field F]

-- Fixed selectors are supplied by the old opening. A retained product
-- still receives its row seed before moving the weight of its output.
def varying : Source → Source
  | .wire i => .wire i
  | _ => .zero

def cross (u v : Nat → F) (e : Event) (a : Form F) : Form F :=
  match e.action.defn, e.product with
  | some d, _ => back u d a
  | none, some d => ⟨a.bias, DeltaTape.back u v d a.coeff⟩
  | none, none => a

def sweep (width : Nat) (u v : Nat → F) : List (Event × F) → Form F
  | [] => ⟨0, fun _ => 0⟩
  | t :: ts =>
    let a := step (sweep width u v ts) (varying (source t)) t.2
    specialize width t.1.action.retire (change u v) (cross u v t.1 a)

private theorem diff (width : Nat) (u v : Nat → F) (a : Form F) :
    eval width (change u v) a = eval width v a - eval width u a + a.bias := by
  simp only [eval,DeltaTape.dot_sub]
  grind

private theorem affine {q width} (e : Air.Encoding F q) (l r : Values)
    (d : Def) (a : Form F) (lim : ∀ i ∈ d.gate.reads, i < width)
    (fixed : d.op ≠ .add → r d.y = l d.y) (hl : d.gate.holds l) (hr : d.gate.holds r) :
    eval width (change (e.cast ∘ l) (e.cast ∘ r)) (back (e.cast ∘ l) d a) =
      eval width (change (e.cast ∘ l) (e.cast ∘ r)) a := by
  rw [diff, diff, back_eval e l _ d _ lim (fun _ => rfl) hl,
    back_eval e r (e.cast ∘ l) d _ lim (fun m => congrArg e.cast (fixed m)) hr]
  cases op : d.op <;> simp [back,op,step]

-- The retained product uses old y and new x. The affine case uses only
-- the fixed scale, including when the public factor was the left operand.
private theorem cross_eval {q width} (e : Air.Encoding F q) {l r : Values}
    {slots g seen row live j} (a : Form F) (lim : ∀ i ∈ g.reads, i < width)
    (fixed : ∀ i c, slots[i]? = some (some c) → r i = l i)
    (hl : g.holds l) (hr : g.holds r) :
    let u := e.cast ∘ l
    let v := e.cast ∘ r
    let t := event j g row (Boundary.select .affine slots seen g) (Boundary.select .opening slots seen g) live
    eval width (change u v) (cross u v t a) = eval width (change u v) a := by
  dsimp only
  cases h : Boundary.select .affine slots seen g with
  | some d =>
    have same := (Boundary.selected h).1
    rw [← same] at lim hl hr
    refine affine e l r d a lim ?_ hl hr
    intro mul
    obtain ⟨c,hc⟩ := Boundary.selected_literal h mul
    exact fixed _ c hc
  | none =>
    cases h : Boundary.select .opening slots seen g with
    | none => rfl
    | some d =>
      have same := (Boundary.selected h).1
      rw [← same] at lim hl hr
      exact congrArg (a.bias + ·) (DeltaTape.step_delta e a.coeff d lim hl hr)

theorem single_eval {q width} (e : Air.Encoding F q) {l : Values}
    {slots g seen row live j fresh} (a : Form F) (lim : ∀ i ∈ g.reads, i < width)
    (hl : g.holds l) :
    let u := e.cast ∘ l
    let t := event j g row (Boundary.select .affine slots seen g) fresh live
    eval width u (t.action.apply width u a) = eval width u a := by
  dsimp only [LiveTape.Action.apply,LiveTape.Action.transfer]
  rw [specialize_eval _ _ _ _ (e.cast ∘ l) _ (fun _ _ => rfl) (fun _ _ => rfl)]
  cases h : Boundary.select .affine slots seen g with
  | none => rfl
  | some d =>
    have same := (Boundary.selected h).1
    rw [← same] at lim hl
    exact back_eval e l _ d a lim (fun _ => rfl) hl

private theorem unused {d : Def} {g : Gate} {i} (eq : d.gate = g) (miss : i ∉ g.reads) :
    d.x ≠ i ∧ d.y ≠ i ∧ d.z ≠ i := by
  rw [← eq] at miss
  cases op : d.op <;> simp [Def.gate,op,Gate.reads] at miss <;> grind

-- A slot may be reused as soon as this wire's first occurrence has
-- been crossed. A repeated operand is retired once by the same mask.
private theorem released {g : Gate} {slots seen j row live i fresh}
    (extra : ∀ d : Def, fresh = some d → d.gate = g)
    (w u v : Nat → F) (width : Nat) (a : Form F) (early : i ∉ live)
    (miss : i ∉ g.reads → a.coeff i = 0) :
    let t := event j g row (Boundary.select .affine slots seen g) fresh live
    (specialize width t.action.retire w (cross u v t a)).coeff i = 0 := by
  dsimp only [specialize]
  split
  · rfl
  · rename_i notRetired
    cases h : Boundary.select .affine slots seen g with
    | some d =>
      have ne : d.x ≠ d.z ∧ d.y ≠ d.z := by
        simp [Boundary.select,guard,Option.bind_eq_some_iff] at h
        exact h.2.2.2
      by_cases eq : d.z = i
      · subst i
        exact cleared _ _ _ ne.1 ne.2
      have no : i ∉ g.reads := by simpa [event,h,eq,early] using notRetired
      obtain ⟨hx,hy,hz⟩ := unused (Boundary.selected h).1 no
      exact (unchanged _ _ d _ hx hy hz).trans (miss no)
    | none =>
      have no : i ∉ g.reads := by simpa [event,h,early] using notRetired
      cases m : fresh with
      | none => exact miss no
      | some d =>
        obtain ⟨hx,hy,hz⟩ := unused (extra d m) no
        change DeltaTape.back u v d a.coeff i = 0
        cases op : d.op <;>
          simp [DeltaTape.back,op,bump,Ne.symm hx,Ne.symm hy,Ne.symm hz,miss no]

theorem base_released {g : Gate} {slots seen j row live i fresh}
    (u : Nat → F) (width : Nat) (a : Form F) (early : i ∉ live)
    (miss : i ∉ g.reads → a.coeff i = 0) :
    let t := event j g row (Boundary.select .affine slots seen g) fresh live
    (t.action.apply width u a).coeff i = 0 := by
  have h := released (slots := slots) (seen := seen) (j := j) (row := row)
    (fresh := none) (by simp) u u u width a early miss
  cases e : Boundary.select .affine slots seen g <;>
    simpa [e,LiveTape.Action.apply,LiveTape.Action.transfer,event,cross] using h

def base (width : Nat) (u : Nat → F) (ts : List (Event × F)) :=
  LiveTape.sweep width u source action Prod.snd ts

private def selector : Extraction.Slot → Prop
  | .add | .mul => True
  | _ => False

private structure Balance (width : Nat) (u v : Nat → F) (j : Extraction.Slot)
    (live : List Nat) (ts : List (Event × F)) : Prop where
  value : eval width u (base width u ts) + eval width (change u v) (sweep width u v ts) =
    eval width v (base width v ts)
  fixed : selector j → eval width (change u v) (sweep width u v ts) = 0
  retired : ∀ i ∉ live, (base width u ts).coeff i = 0 ∧ (base width v ts).coeff i = 0 ∧
    (sweep width u v ts).coeff i = 0

theorem seed_zero {s : Source} {i} (miss : s ≠ .wire i)
    {a : Form F} (h : a.coeff i = 0) (k : F) : (step a s k).coeff i = 0 := by
  cases s <;> simp [step,bump,h] at * <;> grind

private theorem advance {q width} (e : Air.Encoding F q) {l r : Values} {slots g seen row live j}
    (lim : ∀ i ∈ g.reads, i < width)
    (fixed : ∀ i c, slots[i]? = some (some c) → r i = l i)
    (hl : g.holds l) (hr : g.holds r) (layoutEq : layout g = some row)
    {ts : List (Event × F)}
    (tail : Balance width (e.cast ∘ l) (e.cast ∘ r) j (g.reads ++ live) ts) (k : F) :
    let t := event j g row (Boundary.select .affine slots seen g) (Boundary.select .opening slots seen g) live
    Balance width (e.cast ∘ l) (e.cast ∘ r) j live ((t,k)::ts) := by
  let t := event j g row (Boundary.select .affine slots seen g) (Boundary.select .opening slots seen g) live
  let s := source (t,k)
  let u := e.cast ∘ l
  let v := e.cast ∘ r
  have wire (i) (hi : s = .wire i) : i ∈ g.reads := by
    cases pick : Boundary.select .affine slots seen g <;> simp [s,source,t,event,pick] at hi
    exact operand j layoutEq hi
  have scope : inScope width s := by
    cases h : s with
    | wire i => exact lim i (wire i h)
    | _ => trivial
  have scope' : inScope width (varying s) := by cases h : s <;> rw [h] at scope <;> exact scope
  have read : Wiring.read (change u v) (varying s) = Wiring.read v s - Wiring.read u s := by
    cases s <;> simp [varying,Wiring.read,change] <;> grind
  have baseStep (w : Values) (ok : g.holds w) :
      eval width (e.cast ∘ w) (base width (e.cast ∘ w) ((t,k)::ts)) =
        eval width (e.cast ∘ w) (base width (e.cast ∘ w) ts) + k * Wiring.read (e.cast ∘ w) s := by
    let a := base width (e.cast ∘ w) ts
    exact (single_eval (j := j) (row := row) (live := live) (seen := seen) (slots := slots)
      (fresh := Boundary.select .opening slots seen g) e (step a s k) lim ok).trans
        (eval_step _ _ _ scope)
  have deltaStep : eval width (change u v) (sweep width u v ((t,k)::ts)) =
      eval width (change u v) (sweep width u v ts) + k * (Wiring.read v s - Wiring.read u s) := by
    rw [sweep,specialize_eval _ _ _ _ (change u v) _ (fun _ _ => rfl) (fun _ _ => rfl)]
    have pull := cross_eval (j := j) (row := row) (live := live) (seen := seen)
      e (step (sweep width u v ts) (varying s) k) lim fixed hl hr
    rw [← read]
    exact pull.trans (eval_step _ _ _ scope')
  change Balance width u v j live ((t,k)::ts)
  constructor
  · have left := baseStep l hl
    have right := baseStep r hr
    have ih := tail.value
    rw [deltaStep]
    dsimp only [u,v] at *
    grind
  · intro sel
    have unchanged : Wiring.read v s = Wiring.read u s := by
      cases pick : Boundary.select .affine slots seen g <;> cases g <;> cases j <;>
        simp [selector,layout] at sel layoutEq <;> subst row <;>
        simp [s,source,t,event,pick,column,Extraction.column,Wiring.read]
    rw [deltaStep,unchanged,tail.fixed sel]
    grind
  · intro i early
    have off (hi : i ∉ g.reads) : s ≠ .wire i := fun h => hi (wire i h)
    have rest (hi : i ∉ g.reads) := tail.retired i (by simp [hi,early])
    have left (w : Nat → F) (h : i ∉ g.reads → (base width w ts).coeff i = 0) :
        (base width w ((t,k)::ts)).coeff i = 0 :=
      base_released (j := j) (row := row) (seen := seen) (slots := slots)
        (fresh := Boundary.select .opening slots seen g)
        w width (step (base width w ts) s k) early (fun hi => seed_zero (off hi) (h hi) k)
    refine ⟨left u (fun hi => (rest hi).1),left v (fun hi => (rest hi).2.1),?_⟩
    apply released (j := j) (row := row) (seen := seen) (slots := slots)
      (fresh := Boundary.select .opening slots seen g) (fun _ h => (Boundary.selected h).1)
      (change u v) u v width (step (sweep width u v ts) (varying s) k) early
    intro hi
    have miss := off hi
    have clear : varying s ≠ .wire i := by
      cases eq : s <;> simp [varying,eq] at miss ⊢ <;> assumption
    exact seed_zero clear (rest hi).2.2 k

theorem attached_order {es ws} {ts : List (Event × F)}
    (attached : attach es ws = some ts) : ts.map Prod.fst = es := by
  induction es generalizing ws ts with
  | nil =>
    cases ws <;> simp [attach] at attached
    subst ts
    rfl
  | cons e es ih =>
    cases hs : e.seed <;> cases ws <;> simp [attach,hs] at attached
    all_goals
      obtain ⟨tail,h,rfl⟩ := attached
      exact congrArg (e :: ·) (ih h)

private theorem balanced {q width} (e : Air.Encoding F q) {l r : Values}
    {slots gs seen live j} (lim : ∀ g ∈ gs, ∀ i ∈ g.reads, i < width)
    (fixed : ∀ i c, slots[i]? = some (some c) → r i = l i)
    (left : Accept gs l) (right : Accept gs r)
    {ts : List (Event × F)} (order : ts.map Prod.fst = timeline slots j gs seen live) :
    Balance width (e.cast ∘ l) (e.cast ∘ r) j live ts := by
  induction gs generalizing seen live ts with
  | nil =>
    simp [timeline] at order
    subst ts
    have zero (w : Nat → F) (n : Nat) : dot w (fun _ => 0) n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [dot,ih]; grind
    constructor <;> simp [eval,base,sweep,LiveTape.sweep,zero] <;> grind
  | cons g gs ih =>
    obtain ⟨scope,rest⟩ := List.forall_mem_cons.mp lim
    obtain ⟨hl,ls⟩ := List.forall_mem_cons.mp left
    obtain ⟨hr,rs⟩ := List.forall_mem_cons.mp right
    rw [timeline] at order
    cases h : layout g with
    | none =>
      rw [h] at order
      exact ih rest ls rs order
    | some row =>
      rw [h] at order
      obtain ⟨⟨t,k⟩,tail,rfl,rfl,link⟩ := List.map_eq_cons_iff.mp order
      exact advance e scope fixed hl hr h (ih rest ls rs link) k

theorem bias {a : Form F} (u : Nat → F) (n)
    (gone : ∀ i, a.coeff i = 0) : eval n u a = a.bias := by
  have zero (m : Nat) : dot u a.coeff m = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [dot,ih,gone]; grind
  rw [eval,zero]
  grind

def update (width : Nat) (u v : Nat → F) (j : Extraction.Slot) (ts : List (Event × F)) :=
  let prior := (base width u ts).bias
  match j with
  | .add | .mul => prior
  | _ => prior + (sweep width u v ts).bias

-- Every chronology uses the same weights for both records. The weights
-- are otherwise arbitrary, including zero, so omitted rows cannot be
-- represented by consuming a position with a zero weight.
theorem transport {q plan left right xs ys j ws} (e : Air.Encoding F q)
    (old : prepare plan left = some xs) (new : prepare plan right = some ys)
    (ok₀ : check plan left = true) (ok₁ : check plan right = true)
    {ts : List (Event × F)}
    (attached : attach (timeline plan.slots.toArray j plan.gates ∅ []) ws = some ts) :
    update plan.slots.length (e.cast ∘ values xs) (e.cast ∘ values ys) j ts =
      (base plan.slots.length (e.cast ∘ values ys) ts).bias := by
  obtain ⟨bx,rx⟩ := prepare_iff.mp old
  obtain ⟨by',_⟩ := prepare_iff.mp new
  obtain ⟨_,h,_,hx⟩ := check_iff.mp ok₀
  obtain ⟨_,k,_,hy⟩ := check_iff.mp ok₁
  rw [← bx.unique h] at hx
  rw [← by'.unique k] at hy
  have lim : ∀ g ∈ plan.gates, ∀ i ∈ g.reads, i < plan.slots.length := by
    rw [← bx.width]
    exact rx.2
  have fixed (i c) (hl : plan.slots.toArray[i]? = some (some c)) :
      values ys i = values xs i := by
    simp only [List.getElem?_toArray] at hl
    exact (Scalar.constant by' hl).trans (Scalar.constant bx hl).symm
  obtain ⟨eq,sel,done⟩ := balanced e lim fixed hx hy (attached_order attached)
  have h₀ := bias (e.cast ∘ values xs) plan.slots.length (fun i => (done i (by simp)).1)
  have h₁ := bias (e.cast ∘ values ys) plan.slots.length (fun i => (done i (by simp)).2.1)
  have h₂ := bias (change (e.cast ∘ values xs) (e.cast ∘ values ys)) plan.slots.length (fun i => (done i (by simp)).2.2)
  rw [h₀,h₁,h₂] at eq
  rw [h₂] at sel
  cases j <;> simp [update,selector] at sel ⊢ <;> grind

def stream (plan : Plan) (u v : Nat → F) (j : Extraction.Slot)
    (n : Nat) (z : F) (active pad : List F) : Option F := do
  let ts ← weighted plan j n z active pad
  return update plan.slots.length u v j ts

theorem same {q plan left right xs ys} (e : Air.Encoding F q)
    (old : prepare plan left = some xs) (new : prepare plan right = some ys)
    (ok₀ : check plan left = true) (ok₁ : check plan right = true)
    (j : Extraction.Slot) (n) (z : F) (active pad : List F) :
    stream plan (e.cast ∘ values xs) (e.cast ∘ values ys) j n z active pad =
      ResidualSweep.stream plan (e.cast ∘ values ys) j n z active pad := by
  unfold stream ResidualSweep.stream
  cases h : weighted plan j n z active pad with
  | none => rfl
  | some ts =>
    unfold weighted at h
    exact congrArg some (transport e old new ok₀ ok₁ h)

-- The prescribed table is the current residual trace, including idle
-- padding. Interpolate its five columns individually. No multiplication
-- of off-domain operand openings is used to supply a product opening.
theorem streamed_opening {q plan left right xs ys n} (e : Air.Encoding F q)
    (old : prepare plan left = some xs) (new : prepare plan right = some ys)
    (ok₀ : check plan left = true) (ok₁ : check plan right = true)
    {active pad : List F} {z : F} {table : F → Air.Row F}
    (count : active.length = (Residual.active (Boundary.residuals plan)).length)
    (positive : 0 < n) (roots : Extraction.Roots n (active ++ pad)) (away : z^n ≠ 1)
    (rows : (active ++ pad).map table = Residual.table plan (e.cast ∘ values ys) n)
    (j : Extraction.Slot) :
    stream plan (e.cast ∘ values xs) (e.cast ∘ values ys) j n z active pad =
      some (Extraction.expected n (active ++ pad) table z j) := by
  obtain ⟨b,range⟩ := prepare_iff.mp new
  have bounds : ∀ g ∈ plan.gates, ∀ i ∈ g.reads, i < plan.slots.length := by
    rw [← b.width]
    exact range.2
  have fixed := (replay_iff (Boundary.ordered .affine plan) (values ys) (values ys)).mp
    ⟨fun _ _ => rfl,((Residual.check_iff .affine new).mp ok₁).1⟩
  rw [same e old new ok₀ ok₁, Extraction.expected, Opening.eval _ _ roots.roots away]
  apply ResidualSweep.streamed_opening e plan (values ys) j bounds count positive
    roots.invertible roots.distinct roots.length roots.roots away (Opening.degree ..)
  rw [← fixed, ← rows, List.map_map]
  apply List.map_congr_left
  intro x hx
  have hit := (Opening.hits (Extraction.column table j) roots.invertible
    roots.distinct roots.roots x (roots.roots x hx)).1 hx
  rw [hit]
  cases j <;> rfl

-- Fresh product, square, public scale, repeated product and a product
-- whose destination already occurred in a comparison. Only the first
-- two products should cross a nonlinear cut. Check all five columns.
#guard
  let slots := #[none,none,none,none,none,some 3,none,none]
  let gs : List Gate := [.add 0 1 2,.mul 2 1 3,.mul 3 3 4,.mul 5 4 6,.mul 2 1 3,
    .le 0 7,.mul 6 0 7,.eq 6 6]
  let u := fun i => (#[2,3,5,15,225,3,675,1350] : Array Rat)[i]?.getD 0
  let v := fun i => (#[5,7,12,84,7056,3,21168,105840] : Array Rat)[i]?.getD 0
  let es := fun j => timeline slots j gs ∅ []
  let atColumn := fun j => (attach (es j) [2,-1,3,5,7]).map (update 8 u v j)
  ((es .x).filterMap fun t => t.product.map Def.z) == [3,4] &&
    Extraction.slots.mapM atColumn == some [253992,-24,670740,7,9]

#print axioms transport
#print axioms same
#print axioms streamed_opening
end No.DeltaSweep

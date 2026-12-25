import MaskedMix
import MaskedWire

/- Joint observations in the prospective mask-first composition.
   The field, outside point and mixing weights are public and fixed.
   No commitment, integer opening or information about the private
   coins beyond the specified observations enters this experiment. -/
namespace No.MaskedView
open PaddingMask Extraction WireOpening
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {p : Record.Plan} {q n : Nat} {xs : List F}

-- The same finite polynomial evaluation space for M and V. Zeros
-- away from xs remove any choice of representation off the domain.
abbrev Space (n : Nat) (xs : List F) :=
  {v : F → F // Composition.Fits xs (2*n-1) v ∧ ∀ x ∉ xs, v x = 0}

def mix (xs : List F) (m : F → F) (ws : List (Batch.Col F × F)) :=
  fun x => if x ∈ xs then Batch.sum m ws x else 0

theorem translation {ws : List (Batch.Col F × F)}
    (low : Composition.Fits xs (2*n-1) (Batch.sum (fun _ => 0) ws))
    (masks : List (Space n xs)) (once : masks.Nodup) (full : ∀ m, m ∈ masks) :
    (masks.map fun m => mix xs m.val ws).Perm (masks.map Subtype.val) := by
  obtain ⟨shift,degree,eq⟩ := low
  let add : Space n xs → Space n xs := fun m => ⟨mix xs m.val ws,by
    obtain ⟨⟨f,deg,onXs⟩,_⟩ := m.property
    refine ⟨⟨_,deg.add degree,fun x h => ?_⟩,fun x h => by simp [mix,h]⟩
    rw [mix,MaskedMix.sum_eq,if_pos h,onXs x h,eq x h]⟩
  let sub : Space n xs → Space n xs := fun v =>
    ⟨fun x => if x ∈ xs then v.val x - shift x else 0,by
      obtain ⟨⟨f,deg,onXs⟩,_⟩ := v.property
      refine ⟨⟨_,deg.sub degree,fun x h => ?_⟩,fun x h => by simp [h]⟩
      simp [onXs x h,h]⟩
  have inv (m : Space n xs) : sub (add m) = m ∧ add (sub m) = m := by
    constructor <;> apply Subtype.ext <;> funext x <;> by_cases h : x ∈ xs
    all_goals
      first
      | simp only [sub,add,mix,if_pos h]
        rw [MaskedMix.sum_eq]
        simp only [if_pos h,eq x h]
        grind
      | simp [sub,add,mix,h,m.property.2 x h]
  have perm := Schedule.permute_coins masks once full (fun m => (inv m).1) (fun m => (inv m).2)
  simpa only [List.map_map,Function.comp_def] using perm.map Subtype.val

def weighted (n : Nat) (u : F) (weights : List F) (t : F → Air.Row F) :=
  (MaskedMix.columns n u t (HonestFri.claims t u)).zip weights

-- A sampled payload uses only the opened row at u, the queried row
-- at x and the public parameters. The first weight is for the quotient.
def localValue (n : Nat) (u : F) (weights : List F) (a : Air.Row F) (x : F) (b : Air.Row F) :=
  let cols := MaskedMix.columns n u (fun _ => b) (HonestFri.claims (fun _ => a) u)
  Batch.sum (fun _ => 0) (cols.zip weights) x

omit [DecidableEq F] in
private theorem eval (x : F) (base : Batch.Col F) (vs : List (Batch.Col F)) (weights : List F) :
    Batch.sum base (vs.zip weights) x =
      ((vs.map (· x)).zip weights).foldl (fun z e => z + e.2*e.1) (base x) := by
  induction vs generalizing base weights with
  | nil => rfl
  | cons v vs ih =>
    cases weights with
    | nil => rfl
    | cons w ws => exact ih (Batch.mix base v w) ws

omit [DecidableEq F] in
theorem local_eq (n : Nat) (u : F) (weights : List F) (t : F → Air.Row F) (x : F) :
    localValue n u weights (t u) x (t x) = Batch.sum (fun _ => 0) (weighted n u weights t) x := by
  unfold localValue weighted
  dsimp only
  rw [eval,eval]
  rfl

variable (s : Schedule F) (r : Fixed p) (e : Air.Encoding F q) {u : F} {weights : List F}

def read (c : s.Coins) (x : F) := MaskedWire.row s e.cast p x (MaskedWire.respond s r e.cast c x)

-- Derive validity of the randomized trace from the exact record. The
-- inactive reserves leave every constraint zero for every coin choice.
omit [DecidableEq F] in
private theorem active (honest : Record.check p r.inputs = true) :
    Air.Valid ((Residual.active (Boundary.residuals p)).map
      (Wiring.gather (e.cast ∘ Record.values r.words))) := by
  obtain ⟨ys,b,range,accept⟩ := Record.check_iff.mp honest
  have eq := Option.some.inj (r.ready.symm.trans (Record.prepare_iff.mpr ⟨b,range⟩))
  subst ys
  let w := Record.values r.words
  let f := fun i => w i % q
  have link : Bridge.Linked p.gates w f q := fun _ _ _ _ => rfl
  have ok := ((Residual.table_iff e r.omitted link 0).mp (Bridge.complete accept link)).2
  have same : e.cast ∘ f = e.cast ∘ w := funext fun i => (e.eq _ _).mpr (Nat.mod_mod _ _)
  rw [same] at ok
  exact fun x h => ok x (List.mem_append_left _ h)

theorem low (valid : s.Valid) (plan : s.active.map s.selectors = MaskedWire.selectors p)
    (honest : Record.check p r.inputs = true) (dom : Domain s.n xs)
    (away : u^s.n ≠ 1) (outside : ∀ x ∈ xs, x ≠ u) (width : weights.length = 16)
    (c : s.Coins) :
    Composition.Fits xs (2*s.n-1)
      (Batch.sum (fun _ => 0) (weighted s.n u weights (read s r e c))) := by
  obtain ⟨data,bridge⟩ := MaskedWire.bridge s valid plan r e
  obtain ⟨order,_,_,answer⟩ := bridge c
  let t := s.extend data c
  have values (x : F) (hx : x^s.n ≠ 1) : read s r e c x = t x := by
    apply Extraction.ext
    intro j
    cases j <;> exact answer x hx _
  have constraints : Air.Valid (s.roots.map t) := by
    apply (s.constraints valid data c).mpr
    intro x hx
    rw [← s.real_row valid data c hx]
    have ok := active r e honest
    rw [← order] at ok
    exact ok _ (List.mem_map_of_mem hx)
  have deg : Air.TraceDegree t s.n :=
    ⟨s.degree data c .x,s.degree data c .y,s.degree data c .z,
      s.degree data c .add,s.degree data c .mul⟩
  have cols : (weighted s.n u weights t).map Prod.fst =
      MaskedMix.columns s.n u t (HonestFri.claims t u) :=
    List.map_fst_zip (by simp [MaskedMix.width,width])
  obtain ⟨v,dv,onXs⟩ := MaskedMix.payload deg valid.domain constraints dom outside cols
  refine ⟨v,dv,fun x hx => ?_⟩
  rw [onXs x hx,← local_eq,← local_eq,values u away,values x (dom.coset x hx)]

abbrev Wires (F : Type) :=
  (Schedule F × List (Air.Row F)) × List (Reply F)

structure View (F : Type) where
  mixed : F → F
  wires : Wires F
  masks : List (F × F)

-- Request locations may depend on the full mixed vector and all
-- preceding trace rows. Repeated requests spend no additional reserve.
abbrev Ask (F : Type) := (F → F) → Schedule.Observer F

def actual (xs : List F) (u : F) (weights : List F) (ask : Ask F) (steps : Nat)
    (c : s.Coins) (m : Space s.n xs) : View F :=
  let v := mix xs m.val (weighted s.n u weights (read s r e c))
  let wires := MaskedWire.observe s r e.cast (ask v) steps c
  ⟨v,wires,(wires.1.1.points.filter (· ∈ xs)).map fun x => (x,m.val x)⟩

-- The first public point is u. The simulator uses only the two
-- rows in the simulated view, even for an adaptively chosen point.
def release (xs : List F) (u : F) (weights : List F) (v : F → F) (wires : Wires F) : View F :=
  let opened := wires.1.2.headD (Air.idle 0 0 0)
  let samples := (wires.1.1.points.zip wires.1.2).filter fun p => p.1 ∈ xs
  ⟨v,wires,samples.map fun (x,b) =>
    (x,v x - localValue wires.1.1.n u weights opened x b)⟩

def simulate (p : Record.Plan) (xs : List F) (u : F) (weights : List F)
    (ask : Ask F) (steps : Nat) (v : Space s.n xs) (c : s.Coins) : View F :=
  release xs u weights v.val (MaskedWire.joint s e.cast p (s.adaptiveSim (ask v.val) steps c))

private theorem sampling (u : F) (weights : List F) (t : F → Air.Row F)
    (m : Space n xs) (ks : List F) :
    let v := mix xs m.val (weighted n u weights t)
    ((ks.zip (ks.map t)).filter fun p => p.1 ∈ xs).map (fun (x,b) =>
      (x,v x - localValue n u weights (t u) x b)) =
    (ks.filter (· ∈ xs)).map (fun x => (x,m.val x)) := by
  induction ks with
  | nil => rfl
  | cons x ks ih =>
    dsimp only at ih ⊢
    by_cases hit : x ∈ xs
    · simp only [List.map_cons,List.zip_cons_cons,List.filter_cons,decide_eq_true hit,
        if_true,ih,List.cons.injEq,Prod.mk.injEq,true_and,and_true]
      rw [local_eq,mix,if_pos hit,MaskedMix.sum_eq]
      grind
    · simpa [hit] using ih

private theorem actual_eq {ks : List F} (opening : s.points = u::ks)
    (weights : List F) (ask : Ask F) (steps : Nat)
    (c : s.Coins) (m : Space s.n xs) :
    actual s r e xs u weights ask steps c m =
      let v := mix xs m.val (weighted s.n u weights (read s r e c))
      release xs u weights v (MaskedWire.observe s r e.cast (ask v) steps c) := by
  let t := read s r e c
  let v := mix xs m.val (weighted s.n u weights t)
  have start : ∃ tail, s.branch (ask v) t steps = u :: tail := by
    induction steps with
    | zero => exact ⟨ks,opening⟩
    | succ n ih =>
      obtain ⟨tail,eq⟩ := ih
      rw [Schedule.branch,eq]
      exact ⟨_,rfl⟩
  have head : ((s.branch (ask v) t steps).map t).headD (Air.idle 0 0 0) = t u := by
    obtain ⟨tail,eq⟩ := start
    rw [eq]
    rfl
  unfold actual release
  dsimp only
  congr 1
  exact (head.symm ▸ sampling u weights t m (s.branch (ask v) t steps)).symm

private theorem groups {A B : Type} (all : List A) (f g : A → List B)
    (same : ∀ a, (f a).Perm (g a)) : (all.flatMap f).Perm (all.flatMap g) := by
  induction all with
  | nil => exact .nil
  | cons x xs ih => exact (same x).append ih

-- Exchange the independent finite draws, preserving multiplicities.
private theorem swap {A B C : Type} (as : List A) (bs : List B) (f : A → B → C) :
    (as.flatMap fun a => bs.map (f a)).Perm
      (bs.flatMap fun b => as.map (fun a => f a b)) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons]
    apply (ih.append_left _).trans
    clear ih
    induction bs with
    | nil => simp
    | cons b bs rest =>
      simp only [List.flatMap_cons,List.map_cons,List.cons_append]
      apply List.Perm.cons
      rw [← List.append_assoc]
      apply (List.perm_append_comm.append_right _).trans
      rw [List.append_assoc]
      exact rest.append_left _

/-- Equality of the complete joint distributions. Enumerate both
    independent spaces once. In the real experiment, choose M before
    observing V. In the simulated experiment, sample V directly. -/
theorem uniform {ks : List F} (valid : s.Valid) (opening : s.points = u::ks)
    (plan : s.active.map s.selectors = MaskedWire.selectors p)
    (honest : Record.check p r.inputs = true) (dom : Domain s.n xs)
    (outside : ∀ x ∈ xs, x ≠ u) (width : weights.length = 16)
    (ask : Ask F) (steps : Nat)
    (coins : List s.Coins) (once : coins.Nodup) (full : ∀ c, c ∈ coins)
    (masks : List (Space s.n xs)) (unique : masks.Nodup) (all : ∀ m, m ∈ masks) :
    (coins.flatMap fun c => masks.map (actual s r e xs u weights ask steps c)).Perm
      (masks.flatMap fun v => coins.map (simulate s e p xs u weights ask steps v)) := by
  let middle := fun (c : s.Coins) (v : F → F) =>
    release xs u weights v (MaskedWire.observe s r e.cast (ask v) steps c)
  apply List.Perm.trans (l₂:=coins.flatMap fun c => masks.map (fun v => middle c v.val))
  · apply groups
    intro c
    have away := valid.outside u (by rw [opening]; simp)
    have deg := low s r e valid plan honest dom away outside width c
    have perm := (translation deg masks unique all).map (middle c)
    simp only [List.map_map,Function.comp_def] at perm
    rw [show actual s r e xs u weights ask steps c =
        (fun m : Space s.n xs => middle c
          (mix xs m.val (weighted s.n u weights (read s r e c)))) from
      funext (actual_eq s r e opening weights ask steps c)]
    exact perm
  apply (swap coins masks (fun c v => middle c v.val)).trans
  apply groups
  intro v
  have perm := (MaskedWire.uniform s valid plan r e (ask v.val) steps coins once full).map
    (release xs u weights v.val)
  simpa only [List.map_map,Function.comp_def] using perm

-- Preserve draw order, repeated draws and both members of each pair.
def samples (g shift : F) (k : Nat) (draws : List Nat) :=
  draws.flatMap fun i =>
    let x := shift * g^(i % 2^k)
    [x,-x]

omit [DecidableEq F] in
theorem paired_eq {g : F} {k : Nat} (cert : g^(2^k : Nat) = -1) (shift : F)
    (draws : List Nat) :
    (Merkle.Batch.paired k draws).map (fun i => shift*g^i) = samples g shift k draws := by
  rw [Merkle.Batch.paired,List.map_flatMap,samples]
  congr 1
  funext i
  simp only [List.map_cons,List.map_nil]
  rw [Nat.add_comm (i%2^k),Coset.paired_index cert]

def noMore : Ask F := fun _ _ _ => none

-- Explicit real output for a fixed sequence of sampled pairs.
def pairedView (xs : List F) (u : F) (weights : List F) (g shift : F)
    (k : Nat) (draws : List Nat) (c : s.Coins) (m : Space s.n xs) : View F :=
  ⟨mix xs m.val (weighted s.n u weights (read s r e c)),
    MaskedWire.observe s r e.cast (fun _ _ => none) 0 c,
    (samples g shift k draws).map fun x => (x,m.val x)⟩

/-- The same joint counts hold after any public deterministic processing
    of the entire view, including subsequent folds of V at fixed challenges.
    The schedule starts with u and contains every paired sample. -/
theorem paired {k : Nat} {g shift : F} {draws : List Nat}
    (valid : s.Valid) (opening : s.points = u :: samples g shift k draws)
    (plan : s.active.map s.selectors = MaskedWire.selectors p)
    (honest : Record.check p r.inputs = true) (dom : Domain s.n xs)
    (coset : xs = Coset.points (2^(k+1)) g shift) (cert : g^(2^k : Nat) = -1)
    (outside : ∀ x ∈ xs, x ≠ u) (width : weights.length = 16)
    (coins : List s.Coins) (once : coins.Nodup) (full : ∀ c, c ∈ coins)
    (masks : List (Space s.n xs)) (unique : masks.Nodup) (all : ∀ m, m ∈ masks)
    {B : Type} (process : View F → B) :
    ((coins.flatMap fun c => masks.map (pairedView s r e xs u weights g shift k draws c)).map
      process).Perm
    ((masks.flatMap fun v => coins.map (simulate s e p xs u weights noMore 0 v)).map process) := by
  have every (x) (hit : x ∈ samples g shift k draws) : x ∈ xs := by
    rw [← paired_eq cert] at hit
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hit
    rw [coset]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (Merkle.Batch.paired_range k draws i hi),rfl⟩
  have keep : s.points.filter (· ∈ xs) = samples g shift k draws := by
    have away : u ∉ xs := fun hit => outside u hit rfl
    rw [opening,List.filter_cons_of_neg (by simp [away])]
    exact List.filter_eq_self.mpr fun x hx => decide_eq_true (every x hx)
  have eq (c : s.Coins) : pairedView s r e xs u weights g shift k draws c =
      actual s r e xs u weights noMore 0 c := by
    funext m
    simp only [actual,pairedView,MaskedWire.observe,Schedule.branch,keep]
  simp only [eq]
  exact (uniform s r e valid opening plan honest dom outside width noMore 0
    coins once full masks unique all).map process

#print axioms translation
#print axioms local_eq
#print axioms low
#print axioms uniform
#print axioms paired_eq
#print axioms paired
end No.MaskedView

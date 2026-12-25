import IndexPositive

/- A nullary family occupies an atom slot in Index.holds and has the
   empty argument list. Indexed families use relation slots. Both get
   their actual disjoint keys from the raw signature, so that installing
   a block always updates just one interpretation. -/
namespace No.IndexPositive
open EventText Index IndexEvents

abbrev Address := List (Nat ⊕ Prop)
abbrev Fiber := Address → Prop
abbrev World := Nat → Fiber

def address (ns : List Nat) : Address := ns.map Sum.inl

def atoms (W : World) : Props := fun i => W (3*i) []
def families (W : World) : Relations := fun i => W (3*i+1)
def initial (v : Props) (R : Relations) : World := fun i =>
  if i%3 = 0 then fun _ => v (i/3) else R (i/3)

@[simp] theorem initial_atoms (v R) : atoms (initial v R) = v := by
  funext i
  simp [atoms,initial]

@[simp] theorem initial_families (v R) : families (initial v R) = R := by
  funext i
  simp [families,initial,show (3*i+1)/3 = i by omega]

def Sub {α : Type} (X Y : α → Prop) := ∀ i, X i → Y i
def update (W : World) (k : Nat) (X : Fiber) : World :=
  fun j => if j = k then X else W j

variable {a : Ty} {k n : Nat} {W : World} {X Y : Fiber}
  {ρ : Env} {δ : Props} {μ : Motives} {i : Address}

theorem At.meaning {xs} (hit : At k a xs) (W : World) (ρ δ μ) :
    holds (atoms W) (families W) ρ a δ μ ↔ W k (arguments (atoms W) (families W) ρ δ μ xs) := by
  cases hit <;> subst_vars <;> rfl

mutual
  theorem holds_free (a : Ty) (free : Free k a) (W ρ δ μ X) :
      holds (atoms (update W k X)) (families (update W k X)) ρ a δ μ ↔
      holds (atoms W) (families W) ρ a δ μ := by
    cases a with
    | base c =>
      rcases free with rfl | ⟨_,rfl,ne⟩
      · rfl
      · simp [holds,Core.holds,atoms,update,ne]
    | family p xs =>
      rw [holds,holds,arguments_free xs free.2,families,update,if_neg free.1]
      rfl
    | pi _ b | allTy b | allMotive _ b =>
      simp only [holds]
      exact forall_congr' fun _ => holds_free b free ..
    | arr _ a b | both a b =>
      simp only [holds,holds_free a free.1,holds_free b free.2]
    | neg a => exact not_congr (holds_free a free ..)
    | _ => rfl
  termination_by structural a

  theorem arguments_free (xs : Args) (free : FreeArgs k xs) (W ρ δ μ X) :
      arguments (atoms (update W k X)) (families (update W k X)) ρ δ μ xs =
      arguments (atoms W) (families W) ρ δ μ xs := by
    cases xs with
    | nil => rfl
    | nat _ xs => rw [arguments,arguments,arguments_free xs free]
    | ty a xs => simp only [arguments,holds_free a free.1,arguments_free xs free.2]
  termination_by structural xs
end

-- One layer chooses the quantified values and satisfies every premise.
-- The result expression determines the output fiber.
def Produces (k : Nat) (W : World) (i : Address) (ρ : Env) (δ : Props) (μ : Motives) : Ty → Prop
  | .base (.atom j) => 3*j = k ∧ [] = i
  | .family j xs => 3*j+1 = k ∧ arguments (atoms W) (families W) ρ δ μ xs = i
  | .pi _ b => ∃ x, Produces k W i (Core.cons x ρ) δ μ b
  | .allTy b => ∃ P, Produces k W i ρ (Core.cons P δ) μ b
  | .allMotive _ b => ∃ P, Produces k W i ρ δ (Core.cons P μ) b
  | .arr _ a b => holds (atoms W) (families W) ρ a δ μ ∧ Produces k W i ρ δ μ b
  | _ => False

theorem At.produces {xs} (hit : At k a xs) (W : World) (i ρ δ μ) :
    Produces k W i ρ δ μ a ↔ arguments (atoms W) (families W) ρ δ μ xs = i := by
  cases hit <;> subst_vars <;> simp [Produces,arguments]

theorem produces_free {j : Nat} (clear : Free k a) :
    Produces j (update W k X) i ρ δ μ a ↔ Produces j W i ρ δ μ a := by
  induction a using Ty.rec (motive_2 := fun _ => True) generalizing ρ δ μ with
  | base t => cases t <;> rfl
  | family _ xs => rw [Produces,Produces,arguments_free xs clear.2]
  | pi _ _ ih | allTy _ ih | allMotive _ _ ih =>
    simp only [Produces]
    exact exists_congr fun _ => ih clear
  | arr _ a b _ ih => rw [Produces,Produces,holds_free a clear.1,ih clear.2]
  | nil | nat | ty => trivial
  | _ => rfl

-- The arguments of a recursive premise are unchanged. No monotonicity
-- is assumed of any previously installed family.
theorem field_mono (arg : Free k a ∨ ∃ xs, At k a xs ∧ FreeArgs k xs)
    (le : Sub X Y) (h : holds (atoms (update W k X)) (families (update W k X)) ρ a δ μ) :
    holds (atoms (update W k Y)) (families (update W k Y)) ρ a δ μ := by
  rcases arg with free | ⟨xs,hit,free⟩
  · simpa only [holds_free a free] using h
  · rw [hit.meaning,arguments_free xs free,update,if_pos rfl] at h ⊢
    exact le _ h

theorem Positive.mono (pos : Positive k n a) (le : Sub X Y)
    (ready : Produces k (update W k X) i ρ δ μ a) :
    Produces k (update W k Y) i ρ δ μ a := by
  induction pos generalizing ρ δ μ with
  | @result _ xs hit free =>
    simpa only [hit.produces,arguments_free xs free] using ready
  | ty _ ih | motive _ ih | nat _ ih =>
    rw [Produces] at ready ⊢
    obtain ⟨x,h⟩ := ready
    exact ⟨x,ih h⟩
  | field arg _ ih =>
    rw [Produces] at ready ⊢
    exact ⟨field_mono arg le ready.1,ih ready.2⟩

theorem Positive.intro (pos : Positive k n a)
    (closed : ∀ i, Produces k W i ρ δ μ a → W k i) : holds (atoms W) (families W) ρ a δ μ := by
  induction pos generalizing ρ δ μ with
  | result hit _ =>
    rw [hit.meaning]
    exact closed _ ((hit.produces ..).mpr rfl)
  | ty _ ih | motive _ ih | nat _ ih =>
    rw [holds]
    intro x
    exact ih (fun i h => closed i ⟨x,h⟩)
  | field _ _ ih =>
    rw [holds]
    intro premise
    exact ih (fun i h => closed i ⟨premise,h⟩)

def Image (d : DataBlock) (W : World) : Fiber := fun i =>
  ∃ (j : Nat) (name : String), ∃ f a ρ δ μ, d.ctors[j]? = some (name,f) ∧ readTy [] f = some a ∧
    Produces d.family.id W i ρ δ μ a

def step (d : DataBlock) (W : World) (X : Fiber) : Fiber :=
  Image d (update W d.family.id X)

def Monotone {α : Type} (F : (α → Prop) → α → Prop) := ∀ X Y, Sub X Y → Sub (F X) (F Y)

theorem monotone (d : DataBlock) (W) : Monotone (step d W) := by
  rintro X Y le i ⟨j,name,f,a,ρ,δ,μ,hit,read,ready⟩
  exact ⟨j,name,f,a,ρ,δ,μ,hit,read,(positive hit read).mono le ready⟩

-- Impredicativity here is just quantification over predicates in Prop.
-- An indexed family is generated by the least closed interpretation.
def least {α : Type} (F : (α → Prop) → α → Prop) : α → Prop := fun i => ∀ X, Sub (F X) X → X i

theorem least_sub {α : Type} {F : (α → Prop) → α → Prop} {X : α → Prop} (closed : Sub (F X) X) : Sub (least F) X :=
  fun _ mem => mem X closed

theorem fixed {α : Type} {F : (α → Prop) → α → Prop} (mono : Monotone F) (i : α) :
    least F i ↔ F (least F) i := by
  have intro : Sub (F (least F)) (least F) :=
    fun i mem X closed => closed i (mono _ _ (least_sub closed) i mem)
  exact ⟨least_sub (mono _ _ intro) i,intro i⟩

def Realizes (W : World) (ds : List DataBlock) : Prop :=
  ∀ d ∈ ds, W d.family.id = least (step d W)

variable {d old : DataBlock} {os : Objects} {ds earlier later : List DataBlock}

theorem update_self (W : World) (k : Nat) : update W k (W k) = W := by
  funext j
  unfold update
  split <;> simp_all

theorem Realizes.image (ok : Realizes W ds) (mem : d ∈ ds) (i : Address) :
    W d.family.id i ↔ Image d W i := by
  have eq := fixed (monotone d W) i
  rw [← ok d mem,step,update_self] at eq
  exact eq

-- Methods may require both the original child and its hypothesis.
def strengthen (W : World) (k : Nat) (P : Fiber) : Fiber := fun i => W k i ∧ P i

theorem Realizes.induction (ok : Realizes W ds) (mem : d ∈ ds)
    {P : Fiber} (methods : Sub (step d W (strengthen W d.family.id P)) P) :
    Sub (W d.family.id) P := by
  have closed : Sub (step d W (strengthen W d.family.id P)) (strengthen W d.family.id P) := by
    intro i given
    refine ⟨(ok.image mem i).mpr ?_,methods i given⟩
    have ready := monotone d W _ (W d.family.id) (fun _ h => h.1) i given
    rwa [step,update_self] at ready
  intro i value
  rw [ok d mem] at value
  exact (least_sub closed i value).2

theorem Realizes.constructor (ok : Realizes W ds) (mem : d ∈ ds)
    {j : Nat} {name f} (hit : d.ctors[j]? = some (name,f))
    (read : readTy [] f = some a) (ρ δ μ) : holds (atoms W) (families W) ρ a δ μ :=
  (positive hit read).intro fun i ready => (ok.image mem i).mpr
    ⟨j,name,f,a,ρ,δ,μ,hit,read,ready⟩

-- A later family cannot change even the operator for an earlier block.
theorem prior_step (hist : History os (earlier ++ d::later))
    (mem : old ∈ earlier) (W X) : step old (update W d.family.id X) = step old W := by
  have ne := distinct hist mem
  funext Y i
  have swap : update (update W d.family.id X) old.family.id Y =
      update (update W old.family.id Y) d.family.id X := by
    funext l
    by_cases eq : l = old.family.id
    · simp [update,eq,ne]
    · simp [update,eq]
  rw [step,step,swap]
  apply propext
  constructor <;> rintro ⟨n,name,f,a,ρ,δ,μ,hit,read,ready⟩
  · exact ⟨n,name,f,a,ρ,δ,μ,hit,read,(produces_free (prior_free hist mem hit read)).mp ready⟩
  · exact ⟨n,name,f,a,ρ,δ,μ,hit,read,(produces_free (prior_free hist mem hit read)).mpr ready⟩

def install (W : World) (d : DataBlock) : World := update W d.family.id (least (step d W))

private theorem install_ok (hist : History os (earlier ++ d::later))
    (ok : Realizes W earlier) : Realizes (install W d) (earlier ++ [d]) := by
  intro b mem
  rcases List.mem_append.mp mem with old | last
  · rw [install,prior_step hist old,update,if_neg (distinct hist old),ok b old]
  · obtain rfl := List.mem_singleton.mp last
    have shadow (X : Fiber) : step b (update W b.family.id X) = step b W := by
      funext Y
      have back : update (update W b.family.id X) b.family.id Y = update W b.family.id Y := by
        funext i; by_cases eq : i = b.family.id <;> simp [update,eq]
      rw [step,step,back]
    rw [install,shadow,update,if_pos rfl]

def model (W : World) (ds : List DataBlock) := ds.foldl install W

theorem realizes (hist : History os ds) (W) : Realizes (model W ds) ds := by
  suffices ∀ earlier, History os (earlier ++ ds) → Realizes W earlier →
      Realizes (model W ds) (earlier ++ ds) by
    simpa using this [] (by simpa using hist) (by simp [Realizes])
  clear hist
  induction ds generalizing W with
  | nil => intros; simpa [model]
  | cons d ds ih =>
    intro earlier hist ok
    simpa [model] using ih (install W d) (earlier ++ [d])
      (by simpa using hist) (install_ok hist ok)

theorem unrelated (W) (away : ∀ d ∈ ds, k ≠ d.family.id) : model W ds k = W k := by
  induction ds generalizing W with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨h,hs⟩ := List.forall_mem_cons.mp away
    rw [model,List.foldl_cons,← model,ih _ hs,install,update,if_neg h]

#print axioms monotone
#print axioms Realizes.induction
#print axioms fixed
#print axioms prior_step
#print axioms realizes
#print axioms Realizes.constructor
#print axioms unrelated
end No.IndexPositive

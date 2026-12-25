/- Semantic criterion for examples/isomorphism.no. The model keeps both
   actions of a map. LF linear usage and syntax are separate obligations. -/
namespace No.Chu

structure Space (R : Type) where
  Pos : Type
  Neg : Type
  cut : Pos → Neg → R

variable {R : Type} {A B C : Space R}

structure Map (A B : Space R) where
  pos : A.Pos → B.Pos
  neg : B.Neg → A.Neg
  coherent : ∀ x n, B.cut (pos x) n = A.cut x (neg n)

def dual (A : Space R) : Space R := ⟨A.Neg, A.Pos, fun n x => A.cut x n⟩

def transpose (f : Map A B) : Map (dual B) (dual A) :=
  ⟨f.neg, f.pos, fun n x => (f.coherent x n).symm⟩

theorem transpose_twice (f : Map A B) : transpose (transpose f) = f := rfl

-- The two directions of par are choices between a map from the
-- dual and its transpose. No inverse on either carrier is needed.
abbrev Par (A B : Space R) := Map (dual A) B
def swap (p : Par A B) : Par B A := transpose p

theorem swap_twice (p : Par A B) : swap (swap p) = p := transpose_twice p

theorem par_cut (p : Par A B) (na : A.Neg) (nb : B.Neg) :
    A.cut ((swap p).pos nb) na = B.cut (p.pos na) nb :=
  (p.coherent na nb).symm

def identity (A : Space R) : Map A A := ⟨id, id, fun _ _ => rfl⟩

def compose (g : Map B C) (f : Map A B) : Map A C :=
  ⟨fun x => g.pos (f.pos x), fun n => f.neg (g.neg n),
    fun x n => (g.coherent (f.pos x) n).trans (f.coherent x (g.neg n))⟩

-- A table offers a proof at each index. Its opponent chooses an index
-- and refutes that very fiber. No restriction on the cut object is needed.
def table {I : Type} (F : I → Space R) : Space R where
  Pos := (i : I) → (F i).Pos
  Neg := (i : I) × (F i).Neg
  cut f c := (F c.1).cut (f c.1) c.2

-- Specializing f to identity gives the lookup example in contra.no.
theorem lookup_cut {I : Type} (F : I → Space R) (f : Map A (table F))
    (choose : A.Pos → I) (x : A.Pos) (n : (F (choose x)).Neg) :
    (F (choose x)).cut (f.pos x (choose x)) n = A.cut x (f.neg ⟨choose x, n⟩) :=
  f.coherent x ⟨choose x, n⟩

-- An additive projection selects a proof. Its dual injects a challenge.
def offer (A B : Space R) : Space R where
  Pos := A.Pos × B.Pos
  Neg := A.Neg ⊕ B.Neg
  cut x := Sum.elim (A.cut x.1) (B.cut x.2)

inductive Projection : Space R → Space R → Type 1 where
  | done {X : Space R} : Projection X X
  | left {X Y Z : Space R} : Projection X Z → Projection (offer X Y) Z
  | right {X Y Z : Space R} : Projection Y Z → Projection (offer X Y) Z

def Projection.map {X Y : Space R} : Projection X Y → Map X Y
  | .done => identity _
  | .left p => ⟨fun x => p.map.pos x.1, fun n => .inl (p.map.neg n),
      fun x n => p.map.coherent x.1 n⟩
  | .right p => ⟨fun x => p.map.pos x.2, fun n => .inr (p.map.neg n),
      fun x n => p.map.coherent x.2 n⟩

-- The witness can depend on the whole offer, including unselected fields.
theorem projected_cut {I : Type} (F : I → Space R) (p : Projection A (table F))
    (choose : A.Pos → I) (x : A.Pos) (n : (F (choose x)).Neg) :
    A.cut x (p.map.neg ⟨choose x, n⟩) =
      (F (choose x)).cut (p.map.pos x (choose x)) n :=
  (lookup_cut F p.map choose x n).symm

-- A constant family still lets the table distinguish the index. For
-- choose f = f false, neither fixed witness works for every open f.
def bit (_ : Bool) : Space Bool := ⟨Bool, Unit, fun b _ => b⟩

theorem no_fixed_witness (i : Bool) :
    ¬ ∀ f : Bool → Bool,
      (bit (f false)).cut (f (f false)) () = (table bit).cut f ⟨i, ()⟩ := by
  intro h
  cases i
  · exact Bool.noConfusion (h Bool.not)
  · exact Bool.noConfusion (h id)

-- The relevant premise on the cut object is at most one result.
def automatic [Subsingleton R] (p : A.Pos → B.Pos) (n : B.Neg → A.Neg) : Map A B :=
  ⟨p, n, fun _ _ => Subsingleton.elim _ _⟩

def Round (f : Map A B) (g : Map B A) : Prop :=
  (∀ x, g.pos (f.pos x) = x) ∧ (∀ n, f.neg (g.neg n) = n)

theorem round_iff (f : Map A B) (g : Map B A) :
    Round f g ↔ compose g f = identity A := by
  constructor
  · rintro ⟨p,n⟩
    have hp : (compose g f).pos = (identity A).pos := funext p
    have hn : (compose g f).neg = (identity A).neg := funext n
    generalize compose g f = h at hp hn ⊢
    cases h
    cases hp
    cases hn
    rfl
  · intro h
    exact ⟨congrFun (congrArg Map.pos h), congrFun (congrArg Map.neg h)⟩

theorem iso_iff (f : Map A B) (g : Map B A) :
    Round f g ∧ Round g f ↔ compose g f = identity A ∧ compose f g = identity B :=
  and_congr (round_iff f g) (round_iff g f)

def Separates (A : Space R) : Prop :=
  ∀ n m, (∀ x, A.cut x n = A.cut x m) → n = m

theorem positive_suffices (f : Map A B) (g : Map B A)
    (sep : Separates A) (p : ∀ x, g.pos (f.pos x) = x) : Round f g := by
  refine ⟨p, fun n => sep _ _ (fun x => ?_)⟩
  exact ((compose g f).coherent x n).symm.trans (congrArg (fun y => A.cut y n) (p x))

theorem separated_subsingleton [Subsingleton R] (sep : Separates A) :
    Subsingleton A.Neg :=
  ⟨fun n m => sep n m (fun _ => Subsingleton.elim _ _)⟩

def two : Space Empty := ⟨Empty, Bool, fun x => nomatch x⟩
def forget : Map two two := automatic id (fun _ => false)

theorem negative_needed :
    (∀ x, forget.pos (forget.pos x) = x) ∧ compose forget forget ≠ identity two := by
  refine ⟨fun _ => rfl, fun h => ?_⟩
  have bad : false = true := congrFun (congrArg Map.neg h) true
  cases bad

#print axioms transpose_twice
#print axioms swap_twice
#print axioms par_cut
#print axioms lookup_cut
#print axioms projected_cut
#print axioms no_fixed_witness
#print axioms iso_iff
#print axioms positive_suffices
#print axioms separated_subsingleton
#print axioms negative_needed
end No.Chu

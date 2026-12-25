/- Semantics for examples/isomorphism.no and examples/adjunction.no.
   The model keeps both actions of a map. LF linear usage and syntax
   are separate obligations. -/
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

-- The negative carrier is Par (dual A) (dual B). Unlike an arbitrary
-- additive offer, a refutation supplies an equation between its actions.
def tensor (A B : Space R) : Space R where
  Pos := A.Pos × B.Pos
  Neg := Map A (dual B)
  cut t h := B.cut t.2 (h.pos t.1)

theorem tensor_cut (x : A.Pos) (y : B.Pos) (h : (tensor A B).Neg) :
    (tensor A B).cut (x, y) h = A.cut x (h.neg y) :=
  h.coherent x y

-- The two raw actions can exist even when no coherent pair exists.
theorem actions_need_cut :
    let A := bit false
    Nonempty ((A.Pos → A.Neg) × (A.Pos → A.Neg)) ∧ ¬ Nonempty (tensor A A).Neg := by
  refine ⟨⟨fun _ => (), fun _ => ()⟩, ?_⟩
  rintro ⟨h⟩
  exact Bool.noConfusion (h.coherent true false)

def exchange : Map (tensor A B) (tensor B A) where
  pos := Prod.swap
  neg := transpose
  coherent t h := h.coherent t.2 t.1

theorem exchange_twice :
    compose exchange exchange = identity (tensor A B) := rfl

-- Hom offers a coherent map. Its opponent supplies a proof of A
-- and a refutation of B, without a tag selecting a direction.
def hom (A B : Space R) := dual (tensor A (dual B))

def curry (f : Map (tensor A B) C) : Map A (hom B C) where
  pos x := ⟨fun y => f.pos (x, y), fun n => (f.neg n).pos x,
    fun y n => f.coherent (x, y) n⟩
  neg t := (f.neg t.2).neg t.1
  coherent x t := (f.coherent (x, t.1) t.2).trans (tensor_cut x t.1 (f.neg t.2))

def uncurry (g : Map A (hom B C)) : Map (tensor A B) C where
  pos t := (g.pos t.1).pos t.2
  neg n := ⟨fun x => (g.pos x).neg n, fun y => g.neg (y, n),
    fun x y => ((g.pos x).coherent y n).symm.trans (g.coherent x (y, n))⟩
  coherent t n := (g.pos t.1).coherent t.2 n

theorem uncurry_curry (f : Map (tensor A B) C) : uncurry (curry f) = f := rfl
theorem curry_uncurry (g : Map A (hom B C)) : curry (uncurry g) = g := rfl

variable {X Y Z : Space R}

def tensorMap (u : Map X A) (v : Map Y B) : Map (tensor X Y) (tensor A B) where
  pos t := (u.pos t.1, v.pos t.2)
  neg h := compose (transpose v) (compose h u)
  coherent t h := v.coherent t.2 (h.pos (u.pos t.1))

def homMap (v : Map Y B) (w : Map C Z) : Map (hom B C) (hom Y Z) :=
  transpose (tensorMap v (transpose w))

theorem tensor_identity : tensorMap (identity A) (identity B) = identity (tensor A B) := rfl

theorem tensor_compose (u : Map X A) (v : Map Y B) (f : Map A C) (g : Map B Z) :
    tensorMap (compose f u) (compose g v) =
      compose (tensorMap f g) (tensorMap u v) := rfl

theorem hom_identity : homMap (identity A) (identity B) = identity (hom A B) := rfl

theorem hom_compose (u : Map X A) (v : Map B Y) (f : Map C X) (g : Map Y Z) :
    homMap (compose u f) (compose g v) =
      compose (homMap f g) (homMap u v) := rfl

theorem curry_natural (u : Map X A) (v : Map Y B) (w : Map C Z) (f : Map (tensor A B) C) :
    curry (compose w (compose f (tensorMap u v))) =
      compose (homMap v w) (compose (curry f) u) := rfl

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
#print axioms tensor_cut
#print axioms actions_need_cut
#print axioms exchange_twice
#print axioms uncurry_curry
#print axioms curry_uncurry
#print axioms tensor_identity
#print axioms tensor_compose
#print axioms hom_identity
#print axioms hom_compose
#print axioms curry_natural
#print axioms iso_iff
#print axioms positive_suffices
#print axioms separated_subsingleton
#print axioms negative_needed
end No.Chu

import HoasTyping
import Worlds

/- A variable block describes one object and its typing hypothesis.
   The type may be a first-order pattern over the erased parameters.
   Local levels restart at zero in every alternative. -/
namespace No.Stlc.Hoas.OpenBlocks
open No.Core No.Coverage
open No.Coverage.Schedule (Plan Schema vars agree)
open No.Kernel (Grade)

-- Type variables must come from the parameter prefix. Rigid roles
-- come from the checked constructor diagrams, independent of spelling.
def pattern (roles : List String) : P → Bool
  | .var _ => true
  | .symbol k => decide (.symbol k = rigid roles "base")
  | .app (.app (.symbol k) a) b =>
    decide (.symbol k = rigid roles "arr") && pattern roles a && pattern roles b
  | _ => false

private def candidates : P → Tp → List (Nat × Tp)
  | .var i, a => [(i,a)]
  | .app (.app _ m) n, .arr a b => candidates m a ++ candidates n b
  | _, _ => []

variable {p : Plan} {roles : List String} {q : Grade} {Γ : Context}
  {gs : Grades} {table : List Raw} {t : P} {a : Tp}

private theorem injective (roles) {x y} (same : quoteTp roles x = quoteTp roles y) : x = y := by
  induction x generalizing y with
  | base => cases y <;> simp [quoteTp,rigid] at same ⊢
  | arr a b l r =>
    cases y <;> simp [quoteTp,rigid] at same ⊢
    exact ⟨l same.1,r same.2⟩

-- Matching a true instance recovers exactly the same parameter at
-- every occurrence, including repeated variables in different subtrees.
private theorem recovered (ok : pattern roles t = true) (σ : Nat → Tp)
    (hit : act (quoteTp roles ∘ σ) t = quoteTp roles a) :
    candidates t a = (vars t).map (fun i => (i,σ i)) := by
  induction a generalizing t with
  | base =>
    cases t with
    | var i =>
      have eq : σ i = .base := injective roles hit
      simp [candidates,vars,eq]
    | symbol => rfl
    | app => simp [act,quoteTp,rigid] at hit
  | arr a b l r =>
    cases t with
    | var i =>
      have eq : σ i = .arr a b := injective roles hit
      simp [candidates,vars,eq]
    | symbol => simp [act,quoteTp] at hit
    | app f y =>
      cases f with
      | var | symbol => simp [pattern] at ok
      | app h x =>
        cases h with
        | app | var => simp [pattern] at ok
        | symbol k =>
          simp only [pattern,Bool.and_eq_true] at ok
          simp only [act,quoteTp,P.app.injEq] at hit
          simp [candidates,vars,l ok.1.2 hit.1.2,r ok.2 hit.2]

private theorem lookup {i : Nat} {ks : List Nat} (σ : Nat → Tp) (hit : i ∈ ks) :
    (ks.map (fun j => (j,σ j))).lookup i = some (σ i) := by
  induction ks with
  | nil => contradiction
  | cons j ks ih =>
    by_cases eq : i = j
    · simp [eq]
    · simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] using ih ((List.mem_cons.mp hit).resolve_left eq)

def parameter (t : P) (a : Tp) :=
  let pairs := candidates t a
  fun i => pairs.lookup i

-- This total substitution has arbitrary values outside the pattern.
-- determined proves that a successful match supplies a candidate for
-- every declared parameter, so none of those values enters a field.
private def recover (t : P) (a : Tp) : Nat → Tp :=
  let pick := parameter t a
  fun i => (pick i).getD .base

def matchesType (roles : List String) (t : P) (a : Tp) :=
  decide (act (quoteTp roles ∘ recover t a) t = quoteTp roles a)

theorem matchesType_iff (ok : pattern roles t = true) :
    matchesType roles t a = true ↔ ∃ σ : Nat → Tp, act (quoteTp roles ∘ σ) t = quoteTp roles a := by
  rw [matchesType,decide_eq_true_eq]
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨σ,hit⟩
  refine Eq.trans (agree ?_) hit
  intro i hi
  simp [recover,parameter,recovered ok σ hit,lookup σ hi]

-- Merely covering all ground types would be too weak. The lambda
-- premise introduces a fresh variable before its type is known.
def generic : P → Bool
  | .var _ => true
  | _ => false

theorem generic_iff (t : P) (i : Nat) :
    generic t = true ↔ ∃ s : Sub, act s t = .var i := by
  cases t with
  | var => exact ⟨fun _ => ⟨fun _ => .var i,rfl⟩,fun _ => rfl⟩
  | app | symbol => simp [generic,act]

private def view (b : Schema) : Option (Grade × P) := do
  let [_,h] := b.telescope.drop b.parameters | failure
  let .app _ t := h.domain | failure
  return (h.grade,t)

private def domains (b : Schema) :=
  b.telescope.map fun x => (x.grade,x.domain)

private def supported (roles : List String) (b : Schema) (g : Grade) (t : P) : Bool :=
  let tm := rigid roles "tm"
  let tp := rigid roles "tp"
  roles.contains "tp" && pattern roles t &&
  decide (g ≠ .zero ∧ b.indices = [tm,tm,tp] ∧
    domains b = List.replicate b.parameters (.zero,tp) ++
      [(.zero,tm),(g,ofType roles (.var b.parameters) t)]) &&
  (List.range b.parameters).all (vars t).contains &&
  (vars t).all (· < b.parameters)

def schema (roles : List String) (b : Schema) : Option (Grade × P) :=
  (view b).filter fun (g,t) => supported roles b g t

private theorem classified {b : Schema} (ok : schema roles b = some (q,t)) :
    pattern roles t = true ∧ q ≠ .zero ∧
    domains b = List.replicate b.parameters (.zero,rigid roles "tp") ++
      [(.zero,rigid roles "tm"),(q,ofType roles (.var b.parameters) t)] ∧
    (∀ i, i ∈ vars t ↔ i < b.parameters) := by
  have checked := (Option.filter_eq_some_iff.mp ok).2
  simp [supported,List.all_eq_true] at checked
  obtain ⟨⟨⟨⟨_,pat⟩,grade,_,shape⟩,known⟩,bound⟩ := checked
  exact ⟨pat,grade,shape,fun i => ⟨bound i,known i⟩⟩

-- Every accepted substitution agrees on the complete erased prefix,
-- since the checked pattern mentions every declared parameter.
theorem determined {b : Schema} (ok : schema roles b = some (q,t))
    (σ : Nat → Tp) (hit : act (quoteTp roles ∘ σ) t = quoteTp roles a)
    {i : Nat} (bound : i < b.parameters) : parameter t a i = some (σ i) := by
  obtain ⟨pat,_,_,known⟩ := classified ok
  simp [parameter,recovered pat σ hit,lookup σ ((known i).mpr bound)]

def valid (p : Plan) (roles : List String) (q : Grade) : Bool :=
  p.world.all (fun b => (schema roles b).isSome) &&
    (p.world.isEmpty || p.world.any fun b =>
      (schema roles b).any fun (g,t) => g == q && generic t)

def admits (p : Plan) (roles : List String) (g : Grade) (a : Tp) : Bool :=
  p.world.any fun b => (schema roles b).any fun (h,t) => g == h && matchesType roles t a

theorem admits_iff : admits p roles q a = true ↔
    ∃ b ∈ p.world, ∃ t, schema roles b = some (q,t) ∧
      ∃ σ : Nat → Tp, act (quoteTp roles ∘ σ) t = quoteTp roles a := by
  simp only [admits,List.any_eq_true,Option.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨b,mem,⟨g,t⟩,decl,rfl,hit⟩
    exact ⟨b,mem,t,decl,(matchesType_iff (classified decl).1).mp hit⟩
  · rintro ⟨b,mem,t,decl,ok⟩
    exact ⟨b,mem,(q,t),decl,rfl,(matchesType_iff (classified decl).1).mpr ok⟩

-- The lambda field must be able to extend any ambient context at a
-- fresh type, regardless of which alternatives its other slots use.
theorem fresh {p : Plan} (ok : valid p roles q = true) (openWorld : p.world ≠ [])
    (i : Nat) : ∃ b ∈ p.world, ∃ t, schema roles b = some (q,t) ∧
        ∃ s : Sub, act s t = .var i := by
  simp [valid,openWorld,Option.any_eq_true,List.any_eq_true] at ok
  obtain ⟨b,mem,g,t,h,rfl,hg⟩ := ok.2
  exact ⟨b,mem,t,h,(generic_iff t i).mp hg⟩

def allows (p : Plan) (roles : List String) (gs : Grades) (Γ : Context) :=
  gs.length == Γ.length && gs.zipIdx.all fun (g,i) => Γ[i]?.any (admits p roles g)

theorem allows_iff : allows p roles gs Γ = true ↔
    gs.length = Γ.length ∧ ∀ (i : Nat) g a, gs[i]? = some g → Γ[i]? = some a →
      admits p roles g a = true := by
  simp only [allows,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Prod.forall,
    List.mem_zipIdx_iff_getElem?,Option.any_eq_true]
  constructor
  · rintro ⟨size,all⟩
    refine ⟨size,?_⟩
    intro i g a hg ha
    obtain ⟨x,h,yes⟩ := all g i hg
    cases h.symm.trans ha
    exact yes
  · rintro ⟨size,all⟩
    refine ⟨size,?_⟩
    intro g i hit
    have bound : i < Γ.length := size ▸ (List.getElem?_eq_some_iff.mp hit).1
    have atIx := List.getElem?_eq_getElem bound
    exact ⟨_,atIx,all i g _ hit atIx⟩

theorem extend (ok : valid p roles q = true) (openWorld : p.world ≠ [])
    (scope : allows p roles gs Γ = true) (a : Tp) :
    allows p roles (q::gs) (a::Γ) = true := by
  obtain ⟨size,all⟩ := allows_iff.mp scope
  refine allows_iff.mpr ⟨by simp [size],?_⟩
  intro i g u hg hu
  cases i with
  | succ i => exact all i g u hg hu
  | zero =>
    simp at hg hu
    subst g u
    obtain ⟨b,mem,t,decl,s,eq⟩ := fresh ok openWorld 0
    refine admits_iff.mpr ⟨b,mem,t,decl,fun _ => a,?_⟩
    cases t with
    | var => rfl
    | app | symbol => contradiction

def locals (Γ : Context) : List Raw := (List.range (2 * Γ.length)).map Raw.var

-- The erased prefix receives only quoted object types. The local
-- object occupies the next position and is unavailable in any of
-- those parameters. Apply this one substitution to the actual fields.
def instanceAt (b : Schema) (roles : List String) (gs : Grades) (table : List Raw)
    (i : Nat) (a : Tp) : Bool :=
  (schema roles b).any fun (g,t) =>
  let value := quoteTm roles table (.var i)
  let σ : Sub := fun j =>
    if j = b.parameters then value else quoteTp roles (recover t a j)
  let fields := (b.telescope.drop b.parameters).map fun x => (x.grade,act σ x.domain)
  let read := interpret (symbols roles table)
  decide (fields = [(.zero,rigid roles "tm"),(g,ofType roles value (quoteTp roles a))] ∧
    (layout gs)[2*i+1]? = some .zero ∧ (layout gs)[2*i]? = some g ∧
    read value = .var (object i) ∧ read (box roles table (.var (i*2))) = .var (i*2))

-- Worlds advances from the outermost boundary. Our de Bruijn context
-- instead indexes from the innermost local.
def binding (b : Schema) (roles : List String) (gs : Grades) (table : List Raw)
    (Γ : Context) : Worlds.Block := ⟨2,by decide,fun pos =>
  let i := Γ.length - 1 - pos / 2
  pos % 2 == 0 && pos+2 ≤ Γ.length*2 &&
    Γ[i]?.any (instanceAt b roles gs table i)⟩

def Admitted (p : Plan) (roles : List String) (gs : Grades) (table : List Raw) (Γ : Context) :=
  Worlds.accepts (p.world.map fun b => binding b roles gs table Γ) 0 (Γ.length*2) = true

-- The evidence field must have both the right grade and the entire
-- instantiated type. Its two lexical reads retain their own addresses.
private theorem slot {b : Schema} {i : Nat} {g : Grade}
    (decl : schema roles b = some (g,t)) (actual : gs[i]? = some q) :
    instanceAt b roles gs table i a = true ↔
      q = g ∧ matchesType roles t a = true ∧
      interpret (symbols roles table) (quoteTm roles table (.var i)) = .var (object i) ∧
      interpret (symbols roles table) (box roles table (.var (i*2))) = .var (i*2) := by
  obtain ⟨_,_,shape,known⟩ := classified decl
  let value := quoteTm roles table (.var i)
  let σ : Sub := fun j => if j = b.parameters then value else quoteTp roles (recover t a j)
  have ty : act σ t = act (quoteTp roles ∘ recover t a) t := by
    apply agree
    intro j mem
    simp [σ,Nat.ne_of_lt ((known j).mp mem)]
  have drop : (domains b).drop b.parameters =
      [(.zero,rigid roles "tm"),(g,ofType roles (.var b.parameters) t)] := by
    rw [shape]; simp
  unfold domains at drop
  rw [← List.map_drop] at drop
  have fields := congrArg (List.map (fun x => (x.1,act σ x.2))) drop
  rw [List.map_map] at fields
  simp only [List.map_cons,List.map_nil,ofType,rigid,act,ty] at fields
  simp only [instanceAt,decl,Option.any,decide_eq_true_eq,(field actual).1,(field actual).2]
  change ((b.telescope.drop b.parameters).map ((fun x => (x.1,act σ x.2)) ∘
      (fun x => (x.grade,x.domain))) = _ ∧ _) ↔ _
  rw [fields]
  simp [matchesType,σ,value,ofType,rigid,and_left_comm]

-- Select the field at the outer boundary of block i. All projected
-- blocks have width two and aligned starts, so the enclosing block
-- supplied by the general segmentation theorem has exactly that start.
theorem Admitted.slotAt (ok : Admitted p roles gs table Γ)
    {i : Nat} (hit : Γ[i]? = some a) :
    ∃ b ∈ p.world, instanceAt b roles gs table i a = true := by
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  have parsed := Worlds.accepts_iff.mp ok
  obtain ⟨pos,block,_,member,valid,lo,hi⟩ :=
    parsed.covers (i:=2*(Γ.length-1-i)) (by omega) (by omega)
  obtain ⟨b,mem,rfl⟩ := List.mem_map.mp member
  change 2*(Γ.length-1-i) < pos + 2 at hi
  simp only [binding,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
  have eq : Γ.length - 1 - pos / 2 = i := by omega
  rw [eq,hit] at valid
  exact ⟨b,mem,valid.2⟩

-- The table lookup for an absent reference yields an invalid term.
-- Inverting it at a local variable therefore recovers actual membership.
private theorem local_read {i : Nat}
    (ok : interpret (symbols roles table) (box roles table (.var i)) = .var i) :
    Raw.var i ∈ table := by
  simp [interpret,symbols,box] at ok
  cases index : table[table.idxOf (.var i)]? with
  | none => simp [index] at ok
  | some term =>
    simp [index] at ok
    exact ok ▸ List.mem_of_getElem? index

theorem Admitted.available (ok : Admitted p roles gs table Γ) :
    ∀ x ∈ locals Γ, x ∈ table := by
  intro x mem
  obtain ⟨j,inRange,rfl⟩ := List.mem_map.mp mem
  have bound : j / 2 < Γ.length := by have := List.mem_range.mp inRange; omega
  obtain ⟨b,_,checked⟩ := ok.slotAt (List.getElem?_eq_getElem bound)
  simp only [instanceAt,Option.any_eq_true,Prod.exists,decide_eq_true_eq] at checked
  obtain ⟨g,t,_,_,_,_,obj,proof⟩ := checked
  by_cases even : j / 2 * 2 = j
  · exact even ▸ local_read proof
  · have odd : object (j / 2) = j := by unfold object; omega
    exact odd ▸ local_read obj

-- A surplus grade outside the field tape cannot be observed by the
-- segmentation test. Matching metadata lengths are the only additional
-- premise needed for this direction.
theorem Admitted.allows (ok : Admitted p roles gs table Γ) (size : gs.length = Γ.length) :
    OpenBlocks.allows p roles gs Γ = true := by
  refine allows_iff.mpr ⟨size,?_⟩
  intro i g x grade hit
  obtain ⟨b,mem,checked⟩ := ok.slotAt hit
  cases decl : schema roles b with
  | none => simp [instanceAt,decl] at checked
  | some pair =>
    obtain ⟨q,t⟩ := pair
    obtain ⟨rfl,matched,_⟩ := (slot decl grade).mp checked
    exact admits_iff.mpr ⟨b,mem,t,decl,(matchesType_iff (classified decl).1).mp matched⟩

theorem shape (scope : allows p roles gs Γ = true) : Fits gs Γ := by
  obtain ⟨size,all⟩ := allows_iff.mp scope
  refine ⟨size,fun mem => ?_⟩
  obtain ⟨i,hg⟩ := List.mem_iff_getElem?.mp mem
  have bound : i < Γ.length := size ▸ (List.getElem?_eq_some_iff.mp hg).1
  have hit := List.getElem?_eq_getElem bound
  obtain ⟨_,_,_,decl,_⟩ := admits_iff.mp (all i _ _ hg hit)
  exact (classified decl).2.1 rfl

theorem admitted (scope : allows p roles gs Γ = true)
    (available : ∀ x ∈ locals Γ, x ∈ table) :
    Admitted p roles gs table Γ := by
  have atIx (i : Nat) (a : Tp) (h : Γ[i]? = some a) :
      ∃ b ∈ p.world, instanceAt b roles gs table i a = true := by
    obtain ⟨g,hit,_⟩ := (shape scope).atIndex h
    obtain ⟨b,mem,t,decl,accepted⟩ := admits_iff.mp ((allows_iff.mp scope).2 i g a hit h)
    have specialized := (matchesType_iff (classified decl).1).mpr accepted
    have bound := (List.getElem?_eq_some_iff.mp h).1
    have localAt (j) (lt : j < 2*Γ.length) : Raw.var j ∈ table :=
      available _ (List.mem_map.mpr ⟨j,List.mem_range.mpr lt,rfl⟩)
    exact ⟨b,mem,(slot decl hit).mpr ⟨rfl,specialized,
      interpret_box (localAt (object i) (by unfold object; omega)),
      interpret_box (localAt (i*2) (by omega))⟩⟩
  let bind := fun b => binding b roles gs table Γ
  have steps (n) (le : n ≤ Γ.length) : Worlds.Extends (p.world.map bind) 0 (n*2) := by
    induction n with
    | zero => exact .empty
    | succ n ih =>
      let i := Γ.length - 1 - n
      have bound : i < Γ.length := by unfold i; omega
      have hit := List.getElem?_eq_getElem bound
      obtain ⟨b,mem,matchAt⟩ := atIx i _ hit
      have fits : (bind b).fits (n*2) = true := by
        have eq : Γ.length - 1 - n * 2 / 2 = i := by unfold i; omega
        simp only [bind,binding,eq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
        exact ⟨⟨by omega,by omega⟩,by rw [hit]; exact matchAt⟩
      rw [Nat.succ_mul]
      exact .add (bind b) (List.mem_map_of_mem mem) (ih (by omega)) fits
  exact Worlds.accepts_iff.mpr (by rw [Nat.zero_add]; exact steps _ (Nat.le_refl _))

theorem admitted_iff (size : gs.length = Γ.length) :
    Admitted p roles gs table Γ ↔
      allows p roles gs Γ = true ∧ ∀ x ∈ locals Γ, x ∈ table :=
  ⟨fun h => ⟨h.allows size,h.available⟩,fun h => admitted h.1 h.2⟩

-- The same parameter occurs in each branch of the type. A mismatch
-- in the codomain cannot be hidden by choosing the domain first.
private def roleNames := ["arr","base"]
private def same := P.app (.app (rigid roleNames "arr") (.var 0)) (.var 0)
#guard matchesType roleNames same (.arr .base .base)
#guard matchesType roleNames same (.arr (.arr .base .base) (.arr .base .base))
#guard !matchesType roleNames same (.arr .base (.arr .base .base))
#guard !matchesType roleNames same .base

#print axioms shape
#print axioms admitted
#print axioms Admitted.slotAt
#print axioms Admitted.available
#print axioms Admitted.allows
#print axioms admitted_iff
#print axioms generic_iff
#print axioms matchesType_iff
#print axioms determined
#print axioms admits_iff
#print axioms fresh
#print axioms extend
end No.Stlc.Hoas.OpenBlocks

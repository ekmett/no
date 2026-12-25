import HoasTyping
import Worlds

/- A block describes one or two objects and their typing hypotheses.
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

-- A local judgment relates two typing facts with the same erased
-- type. One object gives self evaluation. With two distinct objects
-- both typing facts must be reusable, preserving every linear slot.
def typingFields (roles : List String) (q : Grade) (x ty : P) : List (Grade × P) :=
  [(.zero,rigid roles "tm"),(q,ofType roles x ty)]

def judgments (roles : List String) (id : Nat) (x y ty d f e : P) : List (Grade × P) :=
  [(.many,.app (.app (rigid roles "eval") x) y),
   (.many,[x,y,ty,e,d,f].foldl P.app (.symbol id))]

def selfFields (roles : List String) (id : Nat) (q : Grade) (x ty d e : P) :=
  typingFields roles q x ty ++ judgments roles id x x ty d d e

def edgeFields (roles : List String) (id : Nat) (x y ty d f e : P) :=
  typingFields roles .many x ty ++ typingFields roles .many y ty ++ judgments roles id x y ty d f e

inductive Kind where
  | typing
  | self (id : Nat)
  | edge (id : Nat)

private def fields (roles : List String) (n : Nat) (g : Grade) (t : P) :
    Kind → List (Grade × P)
  | .typing => typingFields roles g (.var n) t
  | .self id => selfFields roles id g (.var n) t (.var (n+1)) (.var (n+2))
  | .edge id => edgeFields roles id (.var n) (.var (n+2)) t (.var (n+1)) (.var (n+3)) (.var (n+4))

private def view (b : Schema) : Option (Grade × P) := do
  let _ :: h :: _ := b.telescope.drop b.parameters | failure
  let .app _ t := h.domain | failure
  return (h.grade,t)

private def domains (b : Schema) :=
  b.telescope.map fun x => (x.grade,x.domain)

-- The exported relation symbol cannot double as a constructor or
-- another family in the reconstructed role table.
private def distinct (roles : List String) : Option Nat → Bool
  | none => true
  | some id => roles.contains "eval" && id % 2 == 0 && roles[id / 2]? == some ""

private def supported (roles : List String) (b : Schema) (g : Grade) (t : P)
    (kind : Kind) : Bool :=
  let tm := rigid roles "tm"
  let tp := rigid roles "tp"
  let family := match kind with
    | .typing => true
    | .self id | .edge id => distinct roles (some id)
  family && roles.contains "tp" && pattern roles t &&
  decide (g ≠ .zero ∧ b.indices = [tm,tm,tp] ∧
    domains b = List.replicate b.parameters (.zero,tp) ++ fields roles b.parameters g t kind) &&
  (List.range b.parameters).all (vars t).contains &&
  (vars t).all (· < b.parameters)

def schema (roles : List String) (b : Schema) (kind : Kind) : Option (Grade × P) :=
  (view b).filter fun (g,t) => supported roles b g t kind

variable {kind : Kind} {targets : List (Option Nat)}

private theorem classified {b : Schema} (ok : schema roles b kind = some (q,t)) :
    pattern roles t = true ∧ q ≠ .zero ∧
    domains b = List.replicate b.parameters (.zero,rigid roles "tp") ++
      fields roles b.parameters q t kind ∧
    (∀ i, i ∈ vars t ↔ i < b.parameters) := by
  have checked := (Option.filter_eq_some_iff.mp ok).2
  simp [supported,List.all_eq_true] at checked
  obtain ⟨⟨⟨⟨_,pat⟩,grade,_,shape⟩,known⟩,bound⟩ := checked
  exact ⟨pat,grade,shape,fun i => ⟨bound i,known i⟩⟩

-- Every accepted substitution agrees on the complete erased prefix,
-- since the checked pattern mentions every declared parameter.
theorem determined {b : Schema} (ok : schema roles b kind = some (q,t))
    (σ : Nat → Tp) (hit : act (quoteTp roles ∘ σ) t = quoteTp roles a)
    {i : Nat} (bound : i < b.parameters) : parameter t a i = some (σ i) := by
  obtain ⟨pat,_,_,known⟩ := classified ok
  simp [parameter,recovered pat σ hit,lookup σ ((known i).mpr bound)]

-- A fresh lambda binder requires a two-field block at its own grade.
def valid (p : Plan) (roles : List String) (q : Grade) : Bool :=
  distinct roles p.relation && (p.world.all fun b =>
    (schema roles b .typing).isSome || p.relation.any fun id =>
      (schema roles b (.self id)).isSome || (schema roles b (.edge id)).isSome) &&
    (p.world.isEmpty || p.world.any fun b =>
      (schema roles b .typing).any fun (g,t) => g == q && generic t)

def admits (p : Plan) (roles : List String) (k : Kind) (g : Grade) (a : Tp) : Bool :=
  p.world.any fun b => (schema roles b k).any fun (h,t) => g == h && matchesType roles t a

theorem admits_iff : admits p roles kind q a = true ↔
    ∃ b ∈ p.world, ∃ t, schema roles b kind = some (q,t) ∧
      ∃ σ : Nat → Tp, act (quoteTp roles ∘ σ) t = quoteTp roles a := by
  simp only [admits,List.any_eq_true,Option.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨b,mem,⟨g,t⟩,decl,rfl,hit⟩
    exact ⟨b,mem,t,decl,(matchesType_iff (classified decl).1).mp hit⟩
  · rintro ⟨b,mem,t,decl,ok⟩
    exact ⟨b,mem,(q,t),decl,rfl,(matchesType_iff (classified decl).1).mpr ok⟩

private theorem live (ok : admits p roles kind q a = true) : q ≠ .zero := by
  obtain ⟨_,_,_,decl,_⟩ := admits_iff.mp ok
  exact (classified decl).2.1

-- The lambda field must be able to extend any ambient context at a
-- fresh type, regardless of which alternatives its other slots use.
theorem fresh {p : Plan} (ok : valid p roles q = true) (openWorld : p.world ≠ [])
    (i : Nat) : ∃ b ∈ p.world, ∃ t, schema roles b .typing = some (q,t) ∧
        ∃ s : Sub, act s t = .var i := by
  simp [valid,openWorld,Option.any_eq_true,List.any_eq_true] at ok
  obtain ⟨b,mem,g,t,h,rfl,hg⟩ := ok.2
  exact ⟨b,mem,t,h,(generic_iff t i).mp hg⟩

def localAt (p : Plan) (roles : List String) (q : Grade) (a : Tp) : Bool :=
  p.relation.any fun id => admits p roles (.self id) q a

def edgeAt (p : Plan) (roles : List String) (a : Tp) : Bool :=
  p.relation.any fun id => admits p roles (.edge id) .many a

-- Each projected position is one typing pair in de Bruijn order.
-- none marks an ordinary binding or the target of a two-object edge.
-- A grant is either reflexive or points to the immediately inner object.
def dest (targets : List (Option Nat)) (i : Nat) : Nat := targets[i]?.join.getD i

def granted (targets : List (Option Nat)) (i : Nat) : Prop := targets[i]?.join.isSome = true

def liftTargets (targets : List (Option Nat)) : List (Option Nat) :=
  none :: targets.map (Option.map Nat.succ)

-- Binding a fresh variable grants it no evaluation. Every previous
-- permission keeps the same source and target under the shift.
theorem lifted (targets : List (Option Nat)) :
    ¬granted (liftTargets targets) 0 ∧
      ∀ i, (granted (liftTargets targets) (i+1) ↔ granted targets i) ∧
        dest (liftTargets targets) (i+1) = dest targets i + 1 := by
  refine ⟨by simp [granted,liftTargets],?_⟩
  intro i
  cases old : targets[i]? with
  | none => simp [granted,liftTargets,dest,old]
  | some j => cases j <;> simp [granted,liftTargets,dest,old]

private def single (p : Plan) (roles : List String) (gs : Grades) (Γ : Context)
    (targets : List (Option Nat)) : Worlds.Block := ⟨1,by decide,fun i =>
  gs[i]?.any fun q => Γ[i]?.any fun a => targets[i]?.any fun
    | none => admits p roles .typing q a
    | some j => i == j && localAt p roles q a⟩

private def edge (p : Plan) (roles : List String) (gs : Grades) (Γ : Context)
    (targets : List (Option Nat)) : Worlds.Block := ⟨2,by decide,fun j =>
  decide (targets[j]? = some none ∧ targets[j+1]? = some (some j) ∧
    gs[j]? = some .many ∧ gs[j+1]? = some .many) &&
    Γ[j]?.any fun a => Γ[j+1]?.any fun b =>
      decide (quoteTp roles a = quoteTp roles b) && edgeAt p roles a⟩

private def blocks (p : Plan) (roles : List String) (gs : Grades) (Γ : Context)
    (targets : List (Option Nat)) : Worlds.World :=
  [single p roles gs Γ targets,edge p roles gs Γ targets]

def allowsAt (p : Plan) (roles : List String) (gs : Grades) (Γ : Context)
    (targets : List (Option Nat)) : Bool :=
  decide (gs.length = Γ.length ∧ targets.length = Γ.length) &&
    Worlds.accepts (blocks p roles gs Γ targets) 0 Γ.length

private theorem allowsAt_iff : allowsAt p roles gs Γ targets = true ↔
    (gs.length = Γ.length ∧ targets.length = Γ.length) ∧
      Worlds.Extends (blocks p roles gs Γ targets) 0 Γ.length := by
  simp [allowsAt,Worlds.accepts_iff]

theorem extendAt (ok : valid p roles q = true) (openWorld : p.world ≠ [])
    (scope : allowsAt p roles gs Γ targets = true) (a : Tp) :
    allowsAt p roles (q::gs) (a::Γ) (liftTargets targets) = true := by
  obtain ⟨⟨size,len⟩,prior⟩ := allowsAt_iff.mp scope
  refine allowsAt_iff.mpr ⟨by simp [size,len,liftTargets],?_⟩
  apply prior.shift (offset:=1)
  · apply Worlds.Extends.add (single p roles (q::gs) (a::Γ) (liftTargets targets))
      (by simp [blocks]) .empty
    change admits p roles .typing q a = true
    obtain ⟨b,mem,t,decl,s,eq⟩ := fresh ok openWorld 0
    refine admits_iff.mpr ⟨b,mem,t,decl,fun _ => a,?_⟩
    cases t with
    | var => rfl
    | app | symbol => contradiction
  · intro b mem
    simp [blocks] at mem
    rcases mem with rfl | rfl
    · refine ⟨single p roles (q::gs) (a::Γ) (liftTargets targets),by simp [blocks],rfl,?_⟩
      intro i hit
      cases old : targets[i]? with
      | none => simp [single,old] at hit
      | some z => cases z <;> simpa [single,liftTargets,old] using hit
    · refine ⟨edge p roles (q::gs) (a::Γ) (liftTargets targets),by simp [blocks],rfl,?_⟩
      intro i hit
      simp [edge] at hit
      simp [edge,liftTargets,hit.1.1,hit.1.2.1,hit.1.2.2,hit.2]

private inductive License (p : Plan) (roles : List String) (targets : List (Option Nat)) (a : Tp) :
    Nat → Nat → Grade → Prop where
  | self {q : Grade} : localAt p roles q a = true → License p roles targets a i i q
  | edge {j : Nat} : targets[j]? = some none → edgeAt p roles a = true → License p roles targets a (j+1) j .many

-- Recover the origin of a grant from a block covering its precise
-- position in the accepted segmentation. A destination never grants
-- a second edge at that position, even if some other schema could fit.
private theorem covered (ok : allowsAt p roles gs Γ targets = true) {i : Nat}
    (bound : i < Γ.length) :
    ∃ a q, Γ[i]? = some a ∧ gs[i]? = some q ∧ q ≠ .zero ∧
      ∀ j, targets[i]? = some (some j) →
        Γ[j]? = some a ∧ gs[j]? = some q ∧ License p roles targets a i j q := by
  obtain ⟨pos,b,_,mem,yes,lo,hi⟩ :=
    (allowsAt_iff.mp ok).2.covers (Nat.zero_le _) bound
  simp [blocks] at mem
  rcases mem with rfl | rfl
  · change i < pos + 1 at hi
    obtain rfl : pos = i := by omega
    simp only [single,Option.any_eq_true] at yes
    obtain ⟨g,hg,a,ha,sel,atI,used⟩ := yes
    cases sel with
    | none => exact ⟨a,g,ha,hg,live used,fun j h => by simp [atI] at h⟩
    | some j =>
      simp only [Bool.and_eq_true,beq_iff_eq] at used
      obtain ⟨rfl,matched⟩ := used
      have notZero : g ≠ .zero := by
        rw [localAt,Option.any_eq_true] at matched
        obtain ⟨_,_,admitted⟩ := matched
        exact live admitted
      refine ⟨a,g,ha,hg,notZero,?_⟩
      intro j h
      obtain rfl := Option.some.inj (Option.some.inj (atI.symm.trans h))
      exact ⟨ha,hg,.self matched⟩
  · change i < pos + 2 at hi
    simp only [edge,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at yes
    obtain ⟨⟨out,src,go,gs'⟩,a,ha,b,hb,equal,matched⟩ := yes
    obtain rfl := injective roles equal
    rcases (show i = pos ∨ i = pos+1 by omega) with rfl | rfl
    · exact ⟨a,.many,ha,go,by decide,fun j h => by simp [out] at h⟩
    · refine ⟨a,.many,hb,gs',by decide,?_⟩
      intro j h
      obtain rfl := Option.some.inj (Option.some.inj (src.symm.trans h))
      exact ⟨ha,go,.edge out matched⟩

theorem shapeAt (scope : allowsAt p roles gs Γ targets = true) : Fits gs Γ := by
  have size := (allowsAt_iff.mp scope).1.1
  refine ⟨size,fun mem => ?_⟩
  obtain ⟨i,hg⟩ := List.mem_iff_getElem?.mp mem
  have bound : i < Γ.length := size ▸ (List.getElem?_eq_some_iff.mp hg).1
  obtain ⟨_,_,_,eq,live,_⟩ := covered scope bound
  exact live (Option.some.inj (eq.symm.trans hg))

theorem granted_bound (scope : allowsAt p roles gs Γ targets = true) {i}
    (ok : granted targets i) : i < Γ.length := by
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ok
  rw [← (allowsAt_iff.mp scope).1.2]
  exact (List.getElem?_eq_some_iff.mp (Option.join_eq_some_iff.mp hit)).choose

private theorem grant (scope : allowsAt p roles gs Γ targets = true) {i}
    (ok : granted targets i) :
    let j := dest targets i
    ∃ a g, Γ[i]? = some a ∧ Γ[j]? = some a ∧ gs[i]? = some g ∧ gs[j]? = some g ∧
      License p roles targets a i j g := by
  obtain ⟨j,hit⟩ := Option.isSome_iff_exists.mp ok
  have selected : targets[i]? = some (some j) := Option.join_eq_some_iff.mp hit
  obtain ⟨a,g,ha,hg,_,reach⟩ := covered scope (granted_bound scope ok)
  obtain ⟨hb,g',allowed⟩ := reach j selected
  simp only [dest,hit,Option.getD_some]
  exact ⟨a,g,ha,hb,hg,g',allowed⟩

theorem typed (scope : allowsAt p roles gs Γ targets = true) : TypedRoute Γ (dest targets) := by
  intro i
  cases hit : targets[i]?.join with
  | none => simp [dest,hit]
  | some j =>
    obtain ⟨_,_,x,y,_⟩ := grant scope (i:=i) (by simp [granted,hit])
    exact x.trans y.symm

-- Moving to another local requires a whole two-object block. Its
-- destination is already occupied and cannot itself grant a step.
theorem exclusive (scope : allowsAt p roles gs Γ targets = true) {i}
    (moved : dest targets i ≠ i) :
    let j := dest targets i
    i = j+1 ∧ gs[i]? = some .many ∧ gs[j]? = some .many ∧ ¬granted targets j := by
  cases hit : targets[i]?.join with
  | none => simp [dest,hit] at moved
  | some k =>
    obtain ⟨_,_,_,_,x,y,cause⟩ := grant scope (i:=i) (by simp [granted,hit])
    simp only [dest,hit,Option.getD_some] at moved cause y ⊢
    cases cause with
    | self => contradiction
    | edge vacant _ => exact ⟨rfl,x,y,by simp [granted,vacant]⟩

theorem stable (scope : allowsAt p roles gs Γ targets = true) : Stable gs (dest targets) := by
  intro j linear i
  by_cases fixed : dest targets i = i
  · rw [fixed]
  obtain ⟨_,src,out,_⟩ := exclusive scope fixed
  constructor
  · intro eq
    simp [eq,linear] at out
  · intro eq
    simp [eq,linear] at src

def instantiate (b : Schema) (σ : Sub) :=
  (b.telescope.drop b.parameters).map fun x => (x.grade,act σ x.domain)

-- Specialize the complete telescope, using the same type parameters
-- in the typing and preservation fields. Local levels begin after all
-- parameters. The reader's Schema.levels identifies their declarations.
theorem realized (ok : admits p roles kind q a = true) (args : Nat → P) :
    ∃ (b : Schema) (σ : Sub), b ∈ p.world ∧
      (∀ i, i < b.parameters → ∃ a, σ i = quoteTp roles a) ∧ (∀ i, σ (b.parameters+i) = args i) ∧
      instantiate b σ = match kind with
        | .typing => typingFields roles q (args 0) (quoteTp roles a)
        | .self id => selfFields roles id q (args 0) (quoteTp roles a) (args 1) (args 2)
        | .edge id => edgeFields roles id (args 0) (args 2) (quoteTp roles a)
            (args 1) (args 3) (args 4) := by
  obtain ⟨b,mem,t,decl,types,hit⟩ := admits_iff.mp ok
  let σ : Sub := fun i =>
    if i < b.parameters then quoteTp roles (types i) else args (i - b.parameters)
  have actual (i) : σ (b.parameters+i) = args i := by
    simp [σ,Nat.not_lt_of_ge (Nat.le_add_right b.parameters i)]
  have ty : act σ t = quoteTp roles a := by
    refine (agree (s := quoteTp roles ∘ types) ?_).trans hit
    intro i hi
    simp [σ,((classified decl).2.2.2 i).mp hi]
  refine ⟨b,σ,mem,fun i hi => ⟨types i,by simp [σ,hi]⟩,actual,?_⟩
  have drop : (domains b).drop b.parameters = fields roles b.parameters q t kind := by
    rw [(classified decl).2.2.1]; simp
  unfold domains at drop
  rw [← List.map_drop] at drop
  have applied := congrArg (List.map (fun x => (x.1,act σ x.2))) drop
  rw [List.map_map] at applied
  refine applied.trans ?_
  have first : σ b.parameters = args 0 := actual 0
  cases kind <;> simp [fields,selfFields,edgeFields,judgments,typingFields,ofType,
    rigid,act,ty,actual,first]

theorem local_fields (ok : localAt p roles q a = true) (x d e : P) :
    ∃ (id : Nat) (b : Schema) (σ : Sub), p.relation = some id ∧ b ∈ p.world ∧
      σ b.parameters = x ∧ σ (b.parameters+1) = d ∧ σ (b.parameters+2) = e ∧
      instantiate b σ = selfFields roles id q x (quoteTp roles a) d e := by
  rw [localAt,Option.any_eq_true] at ok
  obtain ⟨id,r,hit⟩ := ok
  obtain ⟨b,σ,m,_,atIx,equation⟩ := realized hit (fun | 0 => x | 1 => d | _ => e)
  exact ⟨id,b,σ,r,m,atIx 0,atIx 1,atIx 2,equation⟩

def locals (Γ : Context) : List Raw := (List.range (2 * Γ.length)).map Raw.var

def Reads (roles : List String) (table : List Raw) (i : Nat) : Prop :=
  interpret (symbols roles table) (quoteTm roles table (.var i)) = .var (object i) ∧
  interpret (symbols roles table) (box roles table (.var (i*2))) = .var (i*2)

structure AdmittedAt (p : Plan) (roles : List String) (gs : Grades) (table : List Raw)
    (Γ : Context) (targets : List (Option Nat)) : Prop where
  scope : allowsAt p roles gs Γ targets = true
  slot : ∀ i g, gs[i]? = some g → (layout gs)[2*i+1]? = some .zero ∧
    (layout gs)[2*i]? = some g ∧ Reads roles table i

theorem admittedAt (scope : allowsAt p roles gs Γ targets = true)
    (available : ∀ x ∈ locals Γ, x ∈ table) :
    AdmittedAt p roles gs table Γ targets := by
  refine ⟨scope,?_⟩
  intro i g hit
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  rw [(shapeAt scope).size] at bound
  have localAtIx (j) (lt : j < 2*Γ.length) : Raw.var j ∈ table :=
    available _ (List.mem_map.mpr ⟨j,List.mem_range.mpr lt,rfl⟩)
  exact ⟨(field hit).2,(field hit).1,
    interpret_box (localAtIx (object i) (by unfold object; omega)),
    interpret_box (localAtIx (i*2) (by omega))⟩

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

theorem AdmittedAt.available (ok : AdmittedAt p roles gs table Γ targets) :
    ∀ x ∈ locals Γ, x ∈ table := by
  intro x mem
  obtain ⟨j,inRange,rfl⟩ := List.mem_map.mp mem
  have bound : j / 2 < gs.length := by
    rw [(shapeAt ok.scope).size]
    have := List.mem_range.mp inRange
    omega
  obtain ⟨_,_,obj,proof⟩ := ok.slot _ _ (List.getElem?_eq_getElem bound)
  by_cases even : j / 2 * 2 = j
  · exact even ▸ local_read proof
  · have odd : object (j / 2) = j := by unfold object; omega
    exact odd ▸ local_read obj

theorem admitted_iff : AdmittedAt p roles gs table Γ targets ↔
    allowsAt p roles gs Γ targets = true ∧ ∀ x ∈ locals Γ, x ∈ table :=
  ⟨fun h => ⟨h.scope,h.available⟩,fun h => admittedAt h.1 h.2⟩

-- Both lexical reads and the complete instantiated domains refer to
-- the same two positions selected by the permission vector.
def Installed (p : Plan) (roles : List String) (table : List Raw)
    (i j : Nat) (a : Tp) (g : Grade) (e : P) : Prop :=
  let x := quoteTm roles table (.var i)
  let y := quoteTm roles table (.var j)
  let d := box roles table (.var (i*2))
  let f := box roles table (.var (j*2))
  ∃ (id : Nat) (b : Schema) (σ : Sub), p.relation = some id ∧ b ∈ p.world ∧
    Reads roles table i ∧ Reads roles table j ∧
    σ b.parameters = x ∧ σ (b.parameters+1) = d ∧
    ((i = j ∧ σ (b.parameters+2) = e ∧
      instantiate b σ = selfFields roles id g x (quoteTp roles a) d e) ∨
     (i = j+1 ∧ g = .many ∧ σ (b.parameters+2) = y ∧ σ (b.parameters+3) = f ∧
      σ (b.parameters+4) = e ∧
      instantiate b σ = edgeFields roles id x y (quoteTp roles a) d f e))

theorem AdmittedAt.local_fields (world : AdmittedAt p roles gs table Γ targets)
    {i : Nat} (ok : granted targets i) (e : P) :
    let j := dest targets i
    ∃ (a : Tp) (g : Grade), Γ[i]? = some a ∧ Γ[j]? = some a ∧
      gs[i]? = some g ∧ gs[j]? = some g ∧ Installed p roles table i j a g e := by
  obtain ⟨a,g,src,out,gs₁,gs₂,choice⟩ := grant world.scope ok
  refine ⟨a,g,src,out,gs₁,gs₂,?_⟩
  have source := (world.slot _ _ gs₁).2.2
  have target := (world.slot _ _ gs₂).2.2
  generalize dest targets i = j at choice target ⊢
  unfold Installed
  intro x y d f
  cases choice with
  | self yes =>
    obtain ⟨id,b,σ,r,m,h1,h2,h3,eq⟩ := OpenBlocks.local_fields yes x d e
    exact ⟨id,b,σ,r,m,source,target,h1,h2,.inl ⟨rfl,h3,eq⟩⟩
  | edge _ yes =>
    rw [edgeAt,Option.any_eq_true] at yes
    obtain ⟨id,r,hit⟩ := yes
    obtain ⟨b,σ,m,_,atIx,eq⟩ := realized hit (fun | 0 => x | 1 => d | 2 => y | 3 => f | _ => e)
    exact ⟨id,b,σ,r,m,source,target,atIx 0,atIx 1,
      .inr ⟨rfl,rfl,atIx 2,atIx 3,atIx 4,eq⟩⟩

-- The same parameter occurs in each branch of the type. A mismatch
-- in the codomain cannot be hidden by choosing the domain first.
private def roleNames := ["arr","base"]
private def same := P.app (.app (rigid roleNames "arr") (.var 0)) (.var 0)
#guard matchesType roleNames same (.arr .base .base)
#guard matchesType roleNames same (.arr (.arr .base .base) (.arr .base .base))
#guard !matchesType roleNames same (.arr .base (.arr .base .base))
#guard !matchesType roleNames same .base

#print axioms local_fields
#print axioms shapeAt
#print axioms granted_bound
#print axioms typed
#print axioms exclusive
#print axioms stable
#print axioms admittedAt
#print axioms AdmittedAt.available
#print axioms AdmittedAt.local_fields
#print axioms admitted_iff
#print axioms generic_iff
#print axioms matchesType_iff
#print axioms determined
#print axioms admits_iff
#print axioms fresh
#print axioms lifted
#print axioms extendAt
end No.Stlc.Hoas.OpenBlocks

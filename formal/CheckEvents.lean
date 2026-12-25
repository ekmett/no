import Footprint
import Explicit

/- Replay decoded LF events. A logical row can refer only to earlier
   results. The public code graph and the ordered list of opaque object
   types come from the statement. No proof of a row's type is an input.
   Syntax decoding, physical table layout and row canonicality are separate. -/
namespace No.CheckEvents
open Core Footprint Usage
open Kernel (Grade)

-- Linear uses refer to the particular bind event, not its name or type.
structure Binding where
  id : Nat
  ty : Ty
  grade : Grade
  deriving DecidableEq

abbrev Bindings := List Binding
abbrev UsesList := List Nat

def keys : Bindings → List Nat
  | [] => []
  | b :: cs => if b.grade = .one then b.id :: keys cs else keys cs

def budget (cs : Bindings) (xs : UsesList) : Counts := fun i =>
  match (keys cs)[i]? with
  | some j => if j ∈ xs then 1 else 0
  | none => 0

def union (left right : UsesList) : Option UsesList :=
  if (left ++ right).Nodup then some (left.merge right (· ≥ ·)) else none

#guard union [9,4] [10,5] == some [10,9,5,4]
#guard union [9,4] [10,4] == none

@[simp] theorem empty (cs : Bindings) : budget cs [] = zero := by
  funext i
  unfold budget zero
  split <;> simp

theorem union_sound {xs ys zs} (cs : Bindings) (ok : union xs ys = some zs) :
    disjoint (budget cs xs) (budget cs ys) ∧
    budget cs zs = merge (budget cs xs) (budget cs ys) := by
  unfold union at ok
  split at ok
  · rename_i nd
    cases ok
    have sep (k : Nat) (h : k ∈ xs) : k ∉ ys :=
      fun m => (List.nodup_append.mp nd).2.2 k h k m rfl
    have mem {k : Nat} : k ∈ xs.merge ys (· ≥ ·) ↔ k ∈ xs ∨ k ∈ ys :=
      (List.merge_perm_append _).mem_iff.trans List.mem_append
    constructor
    · intro i
      cases he : (keys cs)[i]? <;> simp [budget, he] <;> grind
    · funext i
      cases he : (keys cs)[i]? <;> simp [budget, merge, he, mem] <;> grind
  · contradiction

private theorem single_index {ks : List Nat} (nd : ks.Nodup) {id i j : Nat}
    (left : ks[i]? = some id) (right : ks[j]? = some id) : i = j := by
  induction ks generalizing i j with
  | nil => simp at left
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    cases i <;> cases j <;> simp at left right ⊢
    · subst x; exact fresh (List.mem_of_getElem? right)
    · subst x; exact fresh (List.mem_of_getElem? left)
    · exact ih rest left right

private theorem index {i : Nat} {b : Binding} {cs : Bindings}
    (hit : cs[i]? = some b) (lin : b.grade = .one) :
    (keys cs)[((cs.map Binding.grade).take i).countP Quantitative.linear]? = some b.id := by
  induction cs generalizing i with
  | nil => simp at hit
  | cons x xs ih =>
    cases i with
    | zero => simp at hit; subst x; simp [keys, lin]
    | succ i =>
      have h := ih (by simpa using hit : xs[i]? = some b)
      by_cases g : x.grade = .one
      · simp [keys, g, Quantitative.linear] at h ⊢; exact h
      · simp [keys, g, Quantitative.linear] at h ⊢; exact h

private theorem read_single {i : Nat} {b : Binding} {cs : Bindings} (nd : (keys cs).Nodup)
    (hit : cs[i]? = some b) (lin : b.grade = .one) :
    budget cs [b.id] = Footprint.singleton (((cs.map Binding.grade).take i).countP Quantitative.linear) := by
  have pos := index hit lin
  funext j
  unfold Footprint.singleton
  split
  · subst j; simp [budget, pos]
  · rename_i ne
    unfold budget
    cases h : (keys cs)[j]? with
    | none => rfl
    | some k =>
      have diff : k ≠ b.id := by rintro rfl; exact ne (single_index nd h pos)
      simp [diff]

private theorem drop {cs : Bindings} {xs : UsesList} {b : Binding}
    (lin : b.grade = .one) (fresh : b.id ∉ keys cs) :
    lower (budget (b::cs) (b.id :: xs)) = budget cs xs := by
  funext j
  simp only [lower, budget, keys, lin, if_true, List.getElem?_cons_succ]
  cases h : (keys cs)[j]? with
  | none => rfl
  | some k =>
    have diff : k ≠ b.id := by
      intro eq
      exact fresh (eq ▸ List.mem_of_getElem? h)
    simp [diff]

-- Each node in the external graph has a stable id. Global names are
-- interpreted as positions in the public, unrestricted outer context.
inductive Node where
  | var (index : Nat)
  | global (index : Nat)
  | lam (body : Nat)
  | app (fn arg : Nat)
  | pair (left right : Nat)
  | proj (first : Bool) (child : Nat)
  | inj (first : Bool) (child : Nat)
  | cases (scrut left right : Nat)
  deriving DecidableEq

structure Statement where
  globals : Ctx
  code : Nat → Option Node
  atom : Nat → Option Ty
  goal : Ty
  root : Nat
  typeCode : Nat → Option Explicit.Raw := fun _ => none

def Statement.argument (s : Statement) (d : Explicit.Ctx) (k : Nat) : Option Ty :=
  match s.code k with
  | some (.var i) => Explicit.readTy d (.var i)
  | some _ => none
  | none => do Explicit.readTy d (← s.typeCode k)

-- Type and term binders share the syntax telescope but only objects
-- have evidence indices. Type arguments are part of the readback even
-- when erasure would remove the whole application.
def rank (cs : Explicit.Ctx) (i : Nat) := ((cs.take i).filterMap id).length

inductive Reads (s : Statement) : Explicit.Ctx → Nat → Evidence → Prop where
  | var : s.code k = some (.var i) → d[i]? = some (some a) → Reads s d k (.var (rank d i))
  | global : s.code k = some (.global i) → Reads s d k (.var ((d.filterMap id).length+i))
  | lam : s.code k = some (.lam i) → Reads s (some a::d) i t → Reads s d k (.lam t)
  | intro : s.code k = some (.lam i) → Reads s (Explicit.under d) i t → Reads s d k (.introTy t)
  | app : s.code k = some (.app i j) → Reads s d i f → Reads s d j x → Reads s d k (.app q a f x)
  | inst : s.code k = some (.app i j) → Reads s d i f → s.argument d j = some a →
      Reads s d k (.elimTy b a f)
  | pair : s.code k = some (.pair i j) → Reads s d i x → Reads s d j y → Reads s d k (.pair x y)
  | fst : s.code k = some (.proj true i) → Reads s d i p → Reads s d k (.fst b p)
  | snd : s.code k = some (.proj false i) → Reads s d i p → Reads s d k (.snd a p)
  | inl : s.code k = some (.inj true i) → Reads s d i p → Reads s d k (.inl p)
  | inr : s.code k = some (.inj false i) → Reads s d i p → Reads s d k (.inr p)
  | cases : s.code k = some (.cases i j l) → Reads s d i x → Reads s d j f →
      Reads s d l g → Reads s d k (.cases a b x f g)

-- One shared LF variable can denote a type and an object under
-- different binders. At a fixed occurrence the two roles are disjoint.
theorem variable_roles {s : Statement} {k i} (node : s.code k = some (.var i))
    {d : Explicit.Ctx} :
    (d[i]? = some none → s.argument d k = some (.atom (Explicit.typeCount (d.take i)))) ∧
    (∀ a, d[i]? = some (some a) → s.argument d k = none ∧
      Reads s d k (.var (rank d i))) := by
  constructor
  · intro hit
    simp [Statement.argument,node,Explicit.readTy,hit,guard]
  · intro a hit
    exact ⟨by simp [Statement.argument,node,Explicit.readTy,hit,guard],.var node hit⟩

-- Type binders retain their event identities, including under two
-- independent abstractions of the same type.
abbrev Scope := List (Nat ⊕ Binding)

def objects : Scope → Bindings
  | [] => []
  | .inl _ :: cs => objects cs
  | .inr b :: cs => b :: objects cs

def lexical : Scope → Explicit.Ctx
  | [] => []
  | .inl _ :: cs => none :: lexical cs
  | .inr b :: cs => some b.ty :: lexical cs

def shifted (Γ : Ctx) : Nat → Ctx
  | 0 => Γ
  | n+1 => (shifted Γ n).map raiseTy

def context (s : Statement) (cs : Scope) :=
  (objects cs).map Binding.ty ++ shifted s.globals (Explicit.typeCount (lexical cs))
def grades (s : Statement) (cs : Scope) :=
  (objects cs).map Binding.grade ++ List.replicate s.globals.length Grade.many

private theorem object_count (cs : Scope) :
    ((lexical cs).filterMap id).length = (objects cs).length := by
  induction cs with
  | nil => rfl
  | cons x cs ih => cases x <;> simp [lexical,objects,ih]

private theorem position {cs : Scope} {i u} (hit : cs[i]? = some (.inr u)) :
    (lexical cs)[i]? = some (some u.ty) ∧
    (objects cs)[rank (lexical cs) i]? = some u := by
  induction cs generalizing i with
  | nil => simp at hit
  | cons x cs ih =>
    cases i with
    | zero => simp at hit; subst x; exact ⟨rfl,rfl⟩
    | succ i =>
      have h := ih (i:=i) (by simpa using hit)
      cases x <;> simpa [rank,objects,lexical] using h

private def liftBinding (b : Binding) := { b with ty := raiseTy b.ty }

def under (n : Nat) (cs : Scope) : Scope :=
  .inl n :: cs.map (Sum.map id liftBinding)

private theorem lifted (cs : Scope) :
    lexical (cs.map (Sum.map id liftBinding)) = (lexical cs).map (Option.map raiseTy) ∧
    objects (cs.map (Sum.map id liftBinding)) = (objects cs).map liftBinding := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b cs ih => cases b <;> simpa [objects,lexical,liftBinding,Sum.map] using ih

private theorem keys_lift (bs : Bindings) : keys (bs.map liftBinding) = keys bs := by
  induction bs <;> simp_all [keys,liftBinding]

private theorem count_lift (cs : Explicit.Ctx) :
    Explicit.typeCount (Explicit.under cs) = Explicit.typeCount cs + 1 := by
  induction cs with
  | nil => rfl
  | cons b cs ih =>
    cases b <;> simp [Explicit.under,Explicit.typeCount] at * <;> omega

structure Fact (s : Statement) (cs : Scope) (code : Nat) (ty : Ty) (xs : UsesList) where
  term : Evidence
  source : Reads s (lexical cs) code term
  typed : Core.check (context s cs) ty term = true
  usage : Uses (Quantitative.flow (grades s cs) ty term) (budget (objects cs) xs)

variable {s : Statement} {cs : Scope} {k i j : Nat} {x y : UsesList} {a b : Ty}

def variableAt (h : s.code k = some (.var i)) (u : Binding)
    (hit : cs[i]? = some (.inr u)) (nd : (keys (objects cs)).Nodup)
    (grade : u.grade ≠ .zero) :
    Fact s cs k u.ty (if u.grade = .one then [u.id] else []) := by
  obtain ⟨seen,atSlot⟩ := position hit
  have hi := (List.getElem?_eq_some_iff.mp atSlot).choose
  refine ⟨.var (rank (lexical cs) i), .var h seen, ?_, ?_⟩
  · simp [Core.check,context,List.getElem?_append_left (by simpa using hi :
      rank (lexical cs) i < ((objects cs).map Binding.ty).length),atSlot]
  · have hj : rank (lexical cs) i < ((objects cs).map Binding.grade).length := by simpa using hi
    simp only [Quantitative.flow,Quantitative.lookup,grades,
      List.getElem?_append_left hj,List.getElem?_map,atSlot,Option.map_some,
      List.take_append_of_le_length (Nat.le_of_lt hj)]
    cases q : u.grade with
    | zero => contradiction
    | one =>
      simp only [if_true,read_single nd atSlot q]
      exact .read
    | many => simp; exact .skip

def globalAt (h : s.code k = some (.global i))
    (decl : (shifted s.globals (Explicit.typeCount (lexical cs)))[i]? = some a) :
    Fact s cs k a [] := by
  have len (n : Nat) : (shifted s.globals n).length = s.globals.length := by
    induction n <;> simp_all [shifted]
  have hi := (List.getElem?_eq_some_iff.mp decl).choose
  rw [len] at hi
  refine ⟨_,.global h, ?_, ?_⟩
  · simp [Core.check,context,object_count,List.getElem?_append_right,decl]
  · simp [Quantitative.flow,Quantitative.lookup,grades,object_count,hi]
    exact .skip

def abstractTy (src : s.code k = some (.lam i)) (n : Nat)
    (body : Fact s (under n cs) i b x) : Fact s cs k (.allTy b) x := by
  have lex : lexical (under n cs) = Explicit.under (lexical cs) := by
    simp [lexical,under,lifted,Explicit.under]
  have obj : objects (under n cs) = (objects cs).map liftBinding := by
    simp [objects,under,lifted]
  refine ⟨.introTy body.term,.intro src (lex ▸ body.source),?_,?_⟩
  · have typed := body.typed
    simpa [Core.check,context,lex,obj,count_lift,shifted,Function.comp_def,liftBinding] using typed
  · have used := body.usage
    have usage : budget ((objects cs).map liftBinding) x = budget (objects cs) x := by
      funext j; simp [budget,keys_lift]
    simpa [Quantitative.flow,grades,obj,Function.comp_def,liftBinding,usage] using used

-- Count the expanded type before building it. Substitution replaces
-- each free occurrence of the selected variable with the whole argument.
-- Raising that argument under further quantifiers preserves its size.
private def extent (slot : Nat → Nat × Nat) : Ty → Nat × Nat
  | .atom i => slot i
  | .arr a b _ | .both a b =>
    let l := extent slot a
    let r := extent slot b
    (l.1+r.1+1,max l.2 r.2+1)
  | .allTy b =>
    let t := extent (Core.cons (1,1) slot) b
    (t.1+1,t.2+1)
  | .neg b =>
    let t := extent slot b
    (t.1+1,t.2+1)
  | _ => (1,1)

def dimensions := extent fun _ => (1,1)

private theorem size_ren (a : Ty) (σ : Nat → Nat) : dimensions (ren σ a) = dimensions a := by
  have same : Core.cons (1,1) (fun _ => (1,1)) = (fun _ : Nat => (1,1)) := by
    funext i; cases i <;> rfl
  unfold dimensions
  induction a generalizing σ <;> simp_all [ren,extent]

private theorem size_replace (a : Ty) (σ : Nat → Ty) :
    dimensions (replaceTy σ a) = extent (dimensions ∘ σ) a := by
  have same : Core.cons (1,1) (fun _ => (1,1)) = (fun _ : Nat => (1,1)) := by
    funext i; cases i <;> rfl
  have lift (f : Nat → Ty) : dimensions ∘ liftTy f = Core.cons (1,1) (dimensions ∘ f) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact size_ren _ _
  unfold dimensions at *
  induction a generalizing σ <;> simp_all [replaceTy,extent,Function.comp_def]

def fitsInstance (body arg : Ty) : Bool :=
  let (n,d) := extent (Core.cons (dimensions arg) (fun _ => (1,1))) body
  n ≤ 32768 && d ≤ 256

theorem fitsInstance_iff (b a : Ty) : fitsInstance b a = true ↔
    (dimensions (inst b a)).1 ≤ 32768 ∧ (dimensions (inst b a)).2 ≤ 256 := by
  have shape : dimensions ∘ Core.cons a Ty.atom = Core.cons (dimensions a) (fun _ => (1,1)) := by
    funext i; cases i <;> rfl
  simp [fitsInstance,inst,size_replace,shape]

def instantiate (src : s.code k = some (.app i j)) (f : Fact s cs i (.allTy b) x)
    (arg : s.argument (lexical cs) j = some a) : Fact s cs k (inst b a) x :=
  ⟨.elimTy b a f.term,.inst src f.source arg,Bool.and_eq_true_iff.mpr ⟨by simp,f.typed⟩,f.usage⟩

def abstractOne (src : s.code k = some (.lam i)) (id : Nat)
    (fresh : id ∉ keys (objects cs))
    (body : Fact s (.inr ⟨id,a,.one⟩::cs) i b (id::x)) :
    Fact s cs k (.arr a b .one) x := by
  refine ⟨.lam body.term, .lam src body.source, body.typed, ?_⟩
  have used := body.usage
  have use := Uses.bind used (by simp [budget, keys,objects])
  rw [objects,drop rfl fresh] at use
  exact use

def abstractMany (src : s.code k = some (.lam i)) (id : Nat)
    (body : Fact s (.inr ⟨id,a,.many⟩::cs) i b x) :
    Fact s cs k (.arr a b .many) x := by
  refine ⟨.lam body.term, .lam src body.source, body.typed, ?_⟩
  exact body.usage

def applyOne (src : s.code k = some (.app i j))
    (f : Fact s cs i (.arr a b .one) x) (t : Fact s cs j a y)
    (joined : union x y = some z) : Fact s cs k b z := by
  refine ⟨.app .one a f.term t.term, .app src f.source t.source,
    Bool.and_eq_true_iff.mpr ⟨f.typed,t.typed⟩, ?_⟩
  obtain ⟨sep, eq⟩ := union_sound (objects cs) joined
  rw [eq]
  exact .seq f.usage t.usage sep

def applyMany (src : s.code k = some (.app i j))
    (f : Fact s cs i (.arr a b .many) x) (t : Fact s cs j a []) :
    Fact s cs k b x := by
  refine ⟨.app .many a f.term t.term, .app src f.source t.source,
    Bool.and_eq_true_iff.mpr ⟨f.typed,t.typed⟩, ?_⟩
  have no := t.usage
  rw [empty] at no
  have valid := Uses.seq f.usage (.many no) (fun _ => .inr rfl)
  rw [show merge (budget (objects cs) x) zero = budget (objects cs) x from by funext; simp [merge, zero]] at valid
  exact valid

def pair (src : s.code k = some (.pair i j))
    (l : Fact s cs i a x) (r : Fact s cs j b x) : Fact s cs k (.both a b) x :=
  ⟨.pair l.term r.term, .pair src l.source r.source, Bool.and_eq_true_iff.mpr ⟨l.typed,r.typed⟩,
    .alt l.usage r.usage⟩

def proj (first : Bool) (src : s.code k = some (.proj first i))
    (p : Fact s cs i (.both a b) x) : Fact s cs k (if first then a else b) x :=
  match first with
  | true => ⟨.fst b p.term, .fst src p.source, p.typed, p.usage⟩
  | false => ⟨.snd a p.term, .snd src p.source, p.typed, p.usage⟩

def inject (first : Bool) (src : s.code k = some (.inj first i))
    (p : Fact s cs i (if first then a else b) x) : Fact s cs k (either a b) x := by
  cases first
  · exact ⟨.inr p.term, .inr src p.source, p.typed, p.usage⟩
  · exact ⟨.inl p.term, .inl src p.source, p.typed, p.usage⟩

-- A pair of checked handlers is a pending elimination, never a term
-- that can be used on its own. Its footprint is common to both arms.
structure Arms (s : Statement) (cs : Scope) where
  code : Nat
  subject : Nat
  input : Ty
  goal : Ty
  uses : UsesList
  finish : ∀ {xs zs}, Fact s cs subject input xs → union xs uses = some zs →
    Fact s cs code goal zs

def handlers {l c} (src : s.code k = some (.cases i j l))
    (left : Fact s cs j (.arr a c) x) (right : Fact s cs l (.arr b c) x) :
    Arms s cs := by
  refine ⟨k,i,either a b,c,x,?_⟩
  intro xs zs subject joined
  refine ⟨.cases a b subject.term left.term right.term, .cases src subject.source left.source right.source,
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨subject.typed,left.typed⟩,right.typed⟩, ?_⟩
  obtain ⟨sep,eq⟩ := union_sound (objects cs) joined
  rw [eq]
  exact .seq subject.usage (.alt left.usage right.usage) sep

/- Fixed-width rows. Terms reference the external code table. Other
   references index the already processed prefix, with zero reserved for
   the empty environment and footprint. Auxiliary merge rows can only
   certify a disjoint union; applications check that same relation. -/
inductive Rule where
  | atom | tvar | all | arrow | both | sum | bind | tbind | use | merge
  | intro | inst
  | goal | num | nadd | nmul | handler
  | mref | mall | mbind | mintro | minst
  | nvar | nlit | fiber | npi | nbind | narg | napp | nintro
  | var | global | lam | app | pair | proj (first : Bool)
  | inj (first : Bool) | arms | cases

structure Row where
  rule : Rule
  code : Nat := 0
  env : Nat := 0
  ty : Nat := 0
  left : Nat := 0
  right : Nat := 0
  uses : Nat := 0

structure Result (s : Statement) (cs : Scope) where
  code : Nat
  ty : Ty
  uses : UsesList
  fact : Fact s cs code ty uses

inductive Entry (s : Statement) where
  | ty (a : Ty)
  | bind (cs : Scope)
  | usage (xs : UsesList)
  | term (cs : Scope) (out : Result s cs)
  | arms (cs : Scope) (out : Arms s cs)
  | merged

abbrev Table (s : Statement) := Array (Entry s)

def entry (db : Table s) (addr : Nat) : Option (Entry s) :=
  match addr with
  | 0 => none
  | i+1 => db[i]?

def typeAt (db : Table s) (id : Nat) : Option Ty := do
  let .ty a ← entry db id | failure
  return a

def envAt (db : Table s) (id : Nat) : Option Scope := do
  if id = 0 then return []
  let .bind cs ← entry db id | failure
  return cs

def useAt (db : Table s) (id : Nat) : Option UsesList := do
  if id = 0 then return []
  let .usage xs ← entry db id | failure
  return xs

def termAt (db : Table s) (cs : Scope) (id : Nat) : Option (Result s cs) := do
  let .term scope out ← entry db id | failure
  if eq : scope = cs then return eq ▸ out
  else failure

private def save (db : Table s) (r : Row) (out : Fact s cs r.code a x) :
    Option (Entry s) := do
  guard ((← typeAt db r.ty) = a)
  guard ((← useAt db r.uses) = x)
  return .term cs ⟨r.code,a,x,out⟩

private def ensure (p : Prop) [Decidable p] : Option (PLift p) :=
  if ok : p then some ⟨ok⟩ else none

private def appRow (db : Table s) (r : Row) (cs : Scope) : Option (Entry s) := do
  match ← termAt db cs r.left, ← termAt db cs r.right with
  | ⟨i,.arr a _ .one,x,f⟩, ⟨j,t,y,arg⟩ =>
    let ⟨src⟩ ← ensure (s.code r.code = some (.app i j))
    let ⟨same⟩ ← ensure (t = a)
    let z ← useAt db r.uses
    let ⟨ok⟩ ← ensure (union x y = some z)
    save db r (applyOne src f (same ▸ arg) ok)
  | ⟨i,.arr a _ .many,_,f⟩, ⟨j,t,[],arg⟩ =>
    let ⟨src⟩ ← ensure (s.code r.code = some (.app i j))
    let ⟨same⟩ ← ensure (t = a)
    save db r (applyMany src f (same ▸ arg))
  | _,_ => failure

private def grade : Nat → Option Grade
  | 1 => some .one
  | 2 => some .many
  | _ => none

private def armsRow (db : Table s) (r : Row) (cs : Scope) : Option (Entry s) := do
  let .cases i _ _ ← s.code r.code | failure
  match ← termAt db cs r.left, ← termAt db cs r.right with
  | ⟨j,.arr a c .one,x,left⟩, ⟨l,.arr b d .one,y,right⟩ =>
    let ⟨src⟩ ← ensure (s.code r.code = some (.cases i j l))
    let ⟨goal⟩ ← ensure (d = c)
    let ⟨same⟩ ← ensure (y = x)
    guard ((← typeAt db r.ty) = c ∧ (← useAt db r.uses) = x)
    return .arms cs (handlers (a := a) (b := b) src left (goal ▸ same ▸ right))
  | _,_ => failure

private def casesRow (db : Table s) (r : Row) (cs : Scope) : Option (Entry s) := do
  let .arms scope out ← entry db r.right | failure
  let ⟨env⟩ ← ensure (scope = cs)
  let arms : Arms s cs := env ▸ out
  let ⟨i,t,x,subject⟩ ← termAt db cs r.left
  let ⟨src⟩ ← ensure (i = arms.subject)
  let ⟨input⟩ ← ensure (t = arms.input)
  let ⟨code⟩ ← ensure (arms.code = r.code)
  let z ← useAt db r.uses
  let ⟨ok⟩ ← ensure (union x arms.uses = some z)
  save db r (code ▸ arms.finish (src ▸ input ▸ subject) ok)

private def lambdaRow (db : Table s) (r : Row) (cs : Scope) : Option (Entry s) := do
  let .arr a _ q ← typeAt db r.ty | failure
  let binder : Binding := ⟨r.left,a,q⟩
  guard ((← envAt db r.left) = .inr binder :: cs)
  match q, ← termAt db (.inr ⟨r.left,a,q⟩ :: cs) r.right with
  | .one, ⟨i,_,h :: _,body⟩ =>
    let ⟨src⟩ ← ensure (s.code r.code = some (.lam i))
    let ⟨id⟩ ← ensure (h = r.left)
    let ⟨fresh⟩ ← ensure (r.left ∉ keys (objects cs))
    save db r (abstractOne (a := a) src r.left fresh (id ▸ body))
  | .many, ⟨i,_,_,body⟩ =>
    let ⟨src⟩ ← ensure (s.code r.code = some (.lam i))
    save db r (abstractMany src r.left body)
  | _,_ => failure

def step (s : Statement) (db : Table s) (r : Row) : Option (Entry s) := do
  let cs ← envAt db r.env
  match r.rule with
  | .goal | .num | .nadd | .nmul | .handler
  | .mref | .mall | .mbind | .mintro | .minst
  | .nvar | .nlit | .fiber | .npi | .nbind | .narg | .napp | .nintro => failure
  | .atom =>
    let .atom i ← s.atom r.code | failure
    return .ty (.atom (r.left+i))
  | .tvar => return .ty (.atom r.left)
  | .all => return .ty (.allTy (← typeAt db r.left))
  | .tbind =>
    let .allTy _ ← typeAt db r.ty | failure
    return .bind (under (db.size+1) cs)
  | .intro =>
    guard ((← envAt db r.left) = under r.left cs)
    let ⟨i,_,_,body⟩ ← termAt db (under r.left cs) r.right
    let ⟨src⟩ ← ensure (s.code r.code = some (.lam i))
    save db r (abstractTy src r.left body)
  | .inst =>
    let .app _ j ← s.code r.code | failure
    let ⟨k,.allTy b,_,f⟩ ← termAt db cs r.left | failure
    let a ← typeAt db r.right
    let ⟨src⟩ ← ensure (s.code r.code = some (.app k j))
    let ⟨arg⟩ ← ensure (s.argument (lexical cs) j = some a)
    guard (fitsInstance b a)
    save db r (instantiate src f arg)
  | .arrow => return .ty (.arr (← typeAt db r.left) (← typeAt db r.right) (← grade r.ty))
  | .both => return .ty (.both (← typeAt db r.left) (← typeAt db r.right))
  | .sum => return .ty (either (← typeAt db r.left) (← typeAt db r.right))
  | .bind =>
    let .arr a _ q ← typeAt db r.ty | failure
    guard ((← typeAt db r.left) = a ∧ (← grade r.right) = q)
    return .bind (.inr ⟨db.size+1,a,q⟩ :: cs)
  | .use =>
    let .inr b :: _ ← envAt db r.left | failure
    let xs ← useAt db r.right
    guard (b.grade = .one ∧ ∀ k ∈ xs, k < r.left)
    return .usage (r.left :: xs)
  | .merge =>
    let x ← useAt db r.left
    let y ← useAt db r.right
    guard (union x y = some (← useAt db r.uses))
    return .merged
  | .var =>
    let .var i ← s.code r.code | failure
    let ⟨src⟩ ← ensure (s.code r.code = some (.var i))
    let .inr b ← cs[i]? | failure
    guard (b.id = r.left)
    let ⟨hit⟩ ← ensure (cs[i]? = some (.inr b))
    let ⟨nd⟩ ← ensure (keys (objects cs)).Nodup
    let ⟨gr⟩ ← ensure (b.grade ≠ .zero)
    save db r (variableAt src b hit nd gr)
  | .global =>
    let .global i ← s.code r.code | failure
    let ⟨src⟩ ← ensure (s.code r.code = some (.global i))
    let a ← typeAt db r.ty
    let ⟨decl⟩ ← ensure ((shifted s.globals (Explicit.typeCount (lexical cs)))[i]? = some a)
    save db r (globalAt (cs := cs) src decl)
  | .lam => lambdaRow db r cs
  | .app => appRow db r cs
  | .inj first =>
    let .neg (.both (.neg a) (.neg b)) ← typeAt db r.ty | failure
    let ⟨i,t,_,p⟩ ← termAt db cs r.left
    let ⟨src⟩ ← ensure (s.code r.code = some (.inj first i))
    let ⟨ty⟩ ← ensure (t = if first then a else b)
    save db r (inject (a := a) (b := b) first src (ty ▸ p))
  | .arms => armsRow db r cs
  | .cases => casesRow db r cs
  | .pair =>
    match ← termAt db cs r.left, ← termAt db cs r.right with
    | ⟨i,_,x,l⟩, ⟨j,_,y,q⟩ =>
      let ⟨src⟩ ← ensure (s.code r.code = some (.pair i j))
      let ⟨same⟩ ← ensure (y = x)
      save db r (pair src l (same ▸ q))
  | .proj first =>
    match ← termAt db cs r.left with
    | ⟨i,.both _ _,_,p⟩ =>
      let ⟨src⟩ ← ensure (s.code r.code = some (.proj first i))
      save db r (proj first src p)
    | _ => failure

def run (s : Statement) (rows : List Row) : Option (Fact s [] s.root s.goal []) := do
  let db ← rows.foldlM (fun db r => return db.push (← step s db r)) (∅ : Table s)
  match ← termAt db [] db.size with
  | ⟨k,a,[],out⟩ =>
    let ⟨head⟩ ← ensure (k = s.root)
    let ⟨goal⟩ ← ensure (a = s.goal)
    return head ▸ goal ▸ out
  | _ => failure

def accept (s : Statement) (rows : List Row) := (run s rows).isSome

-- No external linear resources are available. Every opaque object
-- assumption is a many binder in the supplied external signature.
theorem sound {rows} (h : accept s rows = true) :
    ∃ e, Reads s [] s.root e ∧
      Quantitative.verify s.globals (List.replicate s.globals.length .many) s.goal e [] =
        some [] ∧ Has s.globals (erase e) s.goal := by
  obtain ⟨out,_⟩ := Option.isSome_iff_exists.mp h
  have used := out.usage
  rw [empty] at used
  obtain ⟨rest,pass,len⟩ := runs used (r := []) (fun _ => Nat.zero_le _)
  have eq : rest = [] := List.length_eq_zero_iff.mp len
  rw [eq] at pass
  refine ⟨out.term,out.source,?_,Core.sound out.typed⟩
  have typed : Core.check s.globals s.goal out.term = true := out.typed
  simp [Quantitative.verify, List.countP_replicate, Quantitative.linear, typed]
  exact pass

theorem closed {rows} (h : accept s rows = true) (pure : s.globals = []) :
    ∃ e, Reads s [] s.root e ∧ Quantitative.closed s.goal e = true := by
  obtain ⟨e,code,checked,_⟩ := sound h
  rw [pure] at checked
  exact ⟨e,code,decide_eq_true checked⟩

-- Decoded tables for examples/apply.no and examples/swap.no. Row field
-- order of the original logical model, with one-based references.
private def atom : Nat → Option Ty
  | 2 => some (.atom 0)
  | 3 => some (.atom 1)
  | _ => none

private def application : Statement :=
  { globals := [], atom, root := 11,
    goal := .arr (.arr (.atom 0) (.atom 1)) (.arr (.atom 0) (.atom 1)),
    code := fun
      | 7 => some (.var 1)
      | 8 => some (.var 0)
      | 9 => some (.app 7 8)
      | 10 => some (.lam 9)
      | 11 => some (.lam 10)
      | _ => none }

private def applyRows : List Row :=
  [⟨.atom,2,0,0,0,0,0⟩, ⟨.atom,3,0,0,0,0,0⟩,
   ⟨.arrow,0,0,1,1,2,0⟩, ⟨.arrow,0,0,1,3,3,0⟩,
   ⟨.bind,11,0,4,3,1,0⟩, ⟨.bind,10,5,3,1,1,0⟩,
   ⟨.use,0,0,0,5,0,0⟩, ⟨.var,7,6,3,5,0,7⟩,
   ⟨.use,0,0,0,6,0,0⟩, ⟨.var,8,6,1,6,0,9⟩,
   ⟨.use,0,0,0,6,7,0⟩, ⟨.merge,0,0,0,7,9,11⟩,
   ⟨.app,9,6,2,8,10,11⟩, ⟨.lam,10,5,3,6,13,7⟩, ⟨.lam,11,0,4,5,14,0⟩]

#guard accept application applyRows
#guard !accept application (applyRows.set 7 ⟨.var,7,6,3,6,0,7⟩)
#guard !accept application (applyRows.set 11 ⟨.merge,0,0,0,7,7,11⟩)
#guard !accept application (applyRows.set 12 ⟨.app,9,6,2,8,10,7⟩)
#guard !accept application (applyRows.set 2 ⟨.arrow,0,0,2,1,2,0⟩)

private def swap : Statement :=
  { globals := [], atom, root := 11,
    goal := .arr (.both (.atom 0) (.atom 1)) (.both (.atom 1) (.atom 0)),
    code := fun
      | 7 => some (.var 0)
      | 8 => some (.proj false 7)
      | 9 => some (.proj true 7)
      | 10 => some (.pair 8 9)
      | 11 => some (.lam 10)
      | _ => none }

private def swapRows : List Row :=
  [⟨.atom,2,0,0,0,0,0⟩, ⟨.atom,3,0,0,0,0,0⟩,
   ⟨.both,0,0,0,1,2,0⟩, ⟨.both,0,0,0,2,1,0⟩,
   ⟨.arrow,0,0,1,3,4,0⟩, ⟨.bind,11,0,5,3,1,0⟩,
   ⟨.use,0,0,0,6,0,0⟩, ⟨.var,7,6,3,6,0,7⟩,
   ⟨.proj false,8,6,2,8,0,7⟩, ⟨.var,7,6,3,6,0,7⟩,
   ⟨.proj true,9,6,1,10,0,7⟩, ⟨.pair,10,6,4,9,11,7⟩, ⟨.lam,11,0,5,6,12,0⟩]

#guard accept swap swapRows
#guard !accept swap (swapRows.set 9 ⟨.var,7,6,3,6,0,0⟩)
#guard !accept swap (swapRows.set 10 ⟨.proj false,9,6,1,10,0,7⟩)

#print axioms variable_roles
#print axioms fitsInstance_iff
#print axioms union_sound
#print axioms sound
#print axioms closed
end No.CheckEvents

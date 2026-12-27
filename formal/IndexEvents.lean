import EventText
import IndexTyping
import IndexBounds
import UseCount

/- Decode dependent applications against the source. Graph indices use
   the mixed telescope. An index argument is read only in a natural slot,
   and a proof variable only in an object slot. -/
namespace No.IndexEvents
open Index EventText
open Kernel (Grade)
open CheckEvents (Row UsesList)

abbrev Roles := List Kind

-- Check every closed arithmetic subtree before normalization. An
-- oversized intermediate cannot hide under a later multiplication by 0.
def arithmetic : Ix → Option (Option Nat)
  | .var _ => some none
  | .lit n => do guard (n < 2^256); return some n
  | .add x y => do
    let a ← arithmetic x
    let b ← arithmetic y
    if let (some i,some j) := (a,b) then
      guard (i+j < 2^256)
      return some (i+j)
    return none
  | .mul x y => do
    let a ← arithmetic x
    let b ← arithmetic y
    if let (some i,some j) := (a,b) then
      guard (i*j < 2^256)
      return some (i*j)
    return none

mutual
  private def bounded : Ty → Bool
    | .pi _ b | .allTy b | .neg b => bounded b
    | .allMotive k b => b.arityOk 0 k && bounded b
    | .motive _ xs => xs.all fun x => (arithmetic x).isSome
    | .both x y | .arr _ x y => bounded x && bounded y
    | .family _ args => argsBounded args
    | _ => true
  private def argsBounded : Args → Bool
    | .nil => true
    | .nat x xs => (arithmetic x).isSome && argsBounded xs
    | .ty a xs => bounded a && argsBounded xs
end

def readIx (ks : Roles) : Ix → Option Ix
  | .lit n => some (.lit n)
  | .var i => do
    guard (ks[i]? = some .index)
    return .var ((ks.take i).count .index)
  | .add x y => return .add (← readIx ks x) (← readIx ks y)
  | .mul x y => return .mul (← readIx ks x) (← readIx ks y)

def atom : Nat → Ty
  | 0 => .base .nat
  | n+1 => .base (.atom (n+1))

-- The shape check also admits ordinary declared atoms. Recursive
-- children must still match the exact family and indices supplied by
-- the source-certified induction product.
def recursiveDomain : Form → Bool
  | .atom (_+2) | .head _ => true
  | .natArg f _ => recursiveDomain f
  | _ => false

private def naturals : Args → Bool
  | .nil => true
  | .nat _ xs => naturals xs
  | .ty .. => false

private def recursiveType : Ty → Bool
  | .base (.atom (_+2)) => true
  | .family _ xs => naturals xs
  | _ => false

-- Argument nodes wrap their prefixes in graph order. Reading the spine
-- backwards conses the ordered arguments without a second reversal.
def resolve (ks : Roles) : Form → Args → Option Ty
  | .head p,xs => some (.family p xs)
  | .natArg f x,xs => do resolve ks f (.nat (← readIx ks x) xs)
  | .tyArg f t,xs => do resolve ks f (.ty (← resolve ks t .nil) xs)
  | .atom i,.nil => some (atom i)
  | .bound i,.nil => do
    guard (ks[i]? = some .typeVar)
    return .tvar ((ks.take i).count .typeVar)
  | .motive i xs,.nil => do
    guard (ks[i]? = some .motive)
    return .motive ((ks.take i).count .motive) (← xs.mapM (readIx ks))
  | .allMotive _ k b,.nil => return .allMotive k (← resolve (.motive::ks) b .nil)
  | .all _ b,.nil => return .allTy (← resolve (.typeVar::ks) b .nil)
  | .implicitNat b,.nil => return .pi .zero (← resolve (.index::ks) b .nil)
  | .arr _ q (.atom 0) b,.nil => return .pi q (← resolve (.index::ks) b .nil)
  | .arr _ q a b,.nil => do
    guard (q ≠ .zero ∨ recursiveDomain a = true)
    return .arr q (← resolve ks a .nil) (← resolve (.proof::ks) b .nil)
  | .both a b,.nil => return .both (← resolve ks a .nil) (← resolve ks b .nil)
  | .neg a,.nil => return .neg (← resolve ks a .nil)
  | _,_ => none

def readTy (ks : Roles) (f : Form) : Option Ty := do
  guard f.supported
  let a ← resolve ks f .nil
  guard (inBounds a && bounded a)
  return a

structure Statement where
  graph : Graph
  declarations : List Ty
  target : Ty

def Statement.globals (s : Statement) := s.declarations.map normal
def Statement.goal (s : Statement) := normal s.target

def profile (s : Header) (extra : Objects := []) : Option (List Ty × Ty) := do
  let globals ← (s.objects ++ extra).mapM fun obj => readTy [] obj.2
  let goal ← readTy [] s.target
  return (globals,goal)

def model (s : Header) (graph : Graph) : Option Statement := do
  let (globals,goal) ← profile s (s.extra graph)
  return ⟨graph,globals,goal⟩

def statement (s : Header) (dag : String) := (readGraph s dag).bind (model s)

def argument (g : Graph) (ks : Roles) (id : Nat) : Option Ix := do
  let x ← readIx ks (← g.index id)
  guard (arithmetic x).isSome
  return x

def typeArg (g : Graph) (ks : Roles) (id : Nat) := (g.typeForm id).bind (readTy ks)

-- The original argument is a lambda for each formal index in source
-- order. Projected eliminators bind a final erased object as well.
def peelLams (g : Graph) : Nat → Nat → Option Nat
  | 0,i => some i
  | n+1,i => do
    let .lam body ← g.code i | failure
    peelLams g n body

theorem peelLams_add (g : Graph) (m n i) :
    peelLams g (m+n) i = (peelLams g m i).bind (peelLams g n) := by
  induction m generalizing i with
  | zero => simp [peelLams]
  | succ m ih =>
    rw [Nat.succ_add,peelLams,peelLams]
    cases h : g.code i with
    | none => rfl
    | some node => cases node <;> first | rfl | exact ih _

def motiveArg (g : Graph) (ks : Roles) (i j k : Nat) : Option Ty := do
  let t ← peelLams g (if g.dependent i then k+1 else k) j
  typeArg g ((if g.dependent i then [.proof] else []) ++ List.replicate k .index ++ ks) t

theorem motiveArg_iff {g ks i j k p} : motiveArg g ks i j k = some p ↔
    ∃ t, peelLams g (if g.dependent i then k+1 else k) j = some t ∧
      typeArg g ((if g.dependent i then [.proof] else []) ++ List.replicate k .index ++ ks) t = some p :=
  Option.bind_eq_some_iff

inductive Reads (g : Graph) : Roles → Nat → Proof → Prop where
  | var : g.code k = some (.var i) → d[i]? = some .proof →
      Reads g d k (.localVar ((d.take i).count .proof))
  | natural : argument g d k = some x → Reads g d k (.natural x)
  | global : g.code k = some (.global i) → Reads g d k (.localVar (d.count .proof+i))
  | lam : g.code k = some (.lam i) → Reads g (.proof::d) i t → Reads g d k (.lam q t)
  | intro : g.code k = some (.lam i) → Reads g (.index::d) i t → Reads g d k (.intro q t)
  | introTy : g.code k = some (.lam i) → Reads g (.typeVar::d) i t → Reads g d k (.introTy t)
  | introMotive : g.code k = some (.lam i) → Reads g (.motive::d) i t →
      Reads g d k (.introMotive t)
  | app : g.code k = some (.app i j) → Reads g d i f → Reads g d j x →
      Reads g d k (.app q a f x)
  | atNat : g.code k = some (.app i j) → Reads g d i f → argument g d j = some x →
      Reads g d k (.atNat q b f x)
  | atTy : g.code k = some (.app i j) → Reads g d i f → typeArg g d j = some a →
      Reads g d k (.atTy b a f)
  | atMotive : g.code k = some (.app i j) → Reads g d i f → motiveArg g d i j arity = some p →
      Reads g d k (.atMotive arity b p f)
  | pair : g.code k = some (.pair i j) → Reads g d i x → Reads g d j y →
      Reads g d k (.pair x y)
  | fst : g.code k = some (.proj true i) → Reads g d i p → Reads g d k (.fst b p)
  | snd : g.code k = some (.proj false i) → Reads g d i p → Reads g d k (.snd a p)
  | inl : g.code k = some (.inj true i) → Reads g d i p → Reads g d k (.inl p)
  | inr : g.code k = some (.inj false i) → Reads g d i p → Reads g d k (.inr p)
  | cases : g.code k = some (.cases i j l) → Reads g d i x → Reads g d j f →
      Reads g d l h → Reads g d k (.cases a b x f h)

structure Fragment (g : Graph) (ks : Roles) (id : Nat) where
  ty : Ty
  term : Proof
  source : Reads g ks id term

def value (g : Graph) (ks : Roles) (id : Nat) : Option (Fragment g ks id) :=
  match h : argument g ks id with
  | some (.var i) => some ⟨.base .nat,.natural (.var i),.natural h⟩
  | some (.lit n) => some ⟨.base .nat,.natural (.lit n),.natural h⟩
  | _ => none

-- The event rows retain the unreduced index syntax. Type specialization
-- can turn an object domain into nat. Canonicalize just this change of
-- binder sort, preserving the written arguments for graph readback.
mutual
  def rebind : Ty → Ty
    | .arr q a b => arrow q (rebind a) (rebind b)
    | .pi q b => .pi q (rebind b)
    | .allTy b => .allTy (rebind b)
    | .allMotive k b => .allMotive k (rebind b)
    | .family p xs => .family p (argsRebind xs)
    | .both a b => .both (rebind a) (rebind b)
    | .neg a => .neg (rebind a)
    | a => a
  def argsRebind : Args → Args
    | .nil => .nil
    | .nat x xs => .nat x (argsRebind xs)
    | .ty a xs => .ty (rebind a) (argsRebind xs)
end

def specializeNat (b : Ty) (x : Ix) : Option Ty := do
  guard (fitsNat b x)
  let t := inst b x
  guard (bounded t)
  return t

def specializeTy (b a : Ty) : Option Ty := do
  guard (fitsType b a)
  let t := instTy b a
  guard (bounded t)
  return rebind t

def specializeMotive (k : Nat) (b p : Ty) : Option Ty := do
  guard (b.arityOk 0 k && fitsMotive b p)
  let t := instMotive b p
  guard (bounded t)
  return rebind t

-- An arbitrary term of type nat may be used without quoting it as an
-- index only when the codomain is independent. The proposed inverse
-- shift must reconstruct the entire original body.
def strengthen? (b : Ty) : Option Ty :=
  let a := inst b (.var 0)
  if weaken a = b then some a else none

theorem strengthen_iff (a b : Ty) : strengthen? b = some a ↔ b = weaken a := by
  unfold strengthen?
  dsimp only
  constructor
  · split
    · rename_i h
      intro eq
      exact h.symm.trans (congrArg weaken (Option.some.inj eq))
    · simp
  · rintro rfl
    simp [inst_weaken]

def pairGoals : Option Ty → Option Ty × Option Ty
  | some (.both a b) => (some a,some b)
  | _ => (none,none)

-- Closed products check their bound occurrences in bounded. A type
-- argument can also mention an outer motive. Check its declared arity
-- at the occurrence, before substitution can erase the argument.
def matchesWidths (widths : List Nat) (a : Ty) :=
  widths.zipIdx.all fun (arity,slot) => a.arityOk slot arity

theorem matchesWidths_iff {widths a} : matchesWidths widths a = true ↔
    ∀ i k, widths[i]? = some k → a.arityOk i k = true := by
  rw [matchesWidths,List.all_eq_true]
  exact ⟨fun all i k hit => all (k,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hit),
    fun all ⟨k,i⟩ hit => all i k (List.mk_mem_zipIdx_iff_getElem?.mp hit)⟩

def annotate (g : Graph) : Nat → (ks : Roles) → List Nat → List Ty → (id : Nat) → Option Ty →
    Option (Fragment g ks id)
  | 0,_,_,_,_,_ => none
  | fuel+1,ks,widths,Γ,id,expected => do
    match h : g.code id with
    | some (.var i) =>
      if hit : ks[i]? = some .proof then
        let j := (ks.take i).count .proof
        return ⟨← Γ[j]?, .localVar j, .var h hit⟩
      else value g ks id
    | none => value g ks id
    | some (.global i) =>
      let j := ks.count .proof+i
      return ⟨← Γ[j]?, .localVar j, .global h⟩
    | some (.lam i) =>
      match expected with
      | some (.allMotive arity b) =>
        let t ← annotate g fuel (.motive::ks) (arity::widths) (Γ.map weakenMotive) i (some b)
        return ⟨.allMotive arity b,.introMotive t.term,.introMotive h t.source⟩
      | some (.allTy b) =>
        let t ← annotate g fuel (.typeVar::ks) widths (Γ.map weakenTy) i (some b)
        return ⟨.allTy b,.introTy t.term,.introTy h t.source⟩
      | some (.arr q a b) =>
        let t ← annotate g fuel (.proof::ks) widths (a::Γ) i (some b)
        return ⟨.arr q a b, .lam q t.term, .lam h t.source⟩
      | some (.pi q b) =>
        let t ← annotate g fuel (.index::ks) widths (Γ.map weaken) i (some b)
        return ⟨.pi q b, .intro q t.term, .intro h t.source⟩
      | _ => failure
    | some (.app i j) =>
      let f ← annotate g fuel ks widths Γ i none
      match f.ty with
      | .arr q a b =>
        let t ← annotate g fuel ks widths Γ j (some a)
        return ⟨b,.app q (normal a) f.term t.term,.app h f.source t.source⟩
      | .allMotive arity b =>
        match hp : motiveArg g ks i j arity with
        | some p => do
          guard (matchesWidths widths p)
          return ⟨← specializeMotive arity b p,.atMotive arity (normal b) p f.term,.atMotive h f.source hp⟩
        | none => failure
      | .allTy b =>
        match ha : typeArg g ks j with
        | some a => do
          guard (matchesWidths widths a)
          return ⟨← specializeTy b a,.atTy (normal b) a f.term,.atTy h f.source ha⟩
        | none => failure
      | .pi q b =>
        match hx : argument g ks j with
        | some x =>
          -- Preserve a computed argument, including every live
          -- occurrence. Proof.flow and the projected caller must agree.
          return ⟨← specializeNat b x,.atNat q (normal b) f.term x,.atNat h f.source hx⟩
        | none =>
          guard (q ≠ .zero)
          let result ← strengthen? b
          let x ← annotate g fuel ks widths Γ j (some (.base .nat))
          return ⟨result,.app q (.base .nat) f.term x.term,.app h f.source x.source⟩
      | _ => failure
    | some (.pair i j) =>
      let (l,r) := pairGoals expected
      let x ← annotate g fuel ks widths Γ i l
      let y ← annotate g fuel ks widths Γ j r
      guard (inBounds (.both x.ty y.ty))
      return ⟨.both x.ty y.ty,.pair x.term y.term,.pair h x.source y.source⟩
    | some (.proj first i) =>
      let p ← annotate g fuel ks widths Γ i none
      let .both a b := p.ty | failure
      match first with
      | true => return ⟨a,.fst (normal b) p.term,.fst h p.source⟩
      | false => return ⟨b,.snd (normal a) p.term,.snd h p.source⟩
    | some (.inj first i) =>
      let some (.neg (.both (.neg a) (.neg b))) := expected | failure
      let x ← annotate g fuel ks widths Γ i (some (if first then a else b))
      match first with
      | true => return ⟨either a b,.inl x.term,.inl h x.source⟩
      | false => return ⟨either a b,.inr x.term,.inr h x.source⟩
    | some (.cases i j k) =>
      let goal ← expected
      let t ← annotate g fuel ks widths Γ i none
      let .neg (.both (.neg a) (.neg b)) := t.ty | failure
      let l ← annotate g fuel ks widths Γ j (some (arrow .one a goal))
      let r ← annotate g fuel ks widths Γ k (some (arrow .one b goal))
      return ⟨goal,.cases (normal a) (normal b) t.term l.term r.term,.cases h t.source l.source r.source⟩

structure Program (s : Statement) where
  term : Proof
  source : Reads s.graph [] s.graph.root term
  fits : s.globals.all (Ty.fits 0) && s.goal.fits 0 && term.fits 0

-- Bound every specialization before conversion, including arguments
-- that will later reduce to a single numeral.
def annotation (s : Statement) :=
  annotate s.graph 256 [] [] s.declarations s.graph.root (some s.target)

def program (s : Statement) : Option (Program s) := do
  let t ← annotation s
  if h : s.globals.all (Ty.fits 0) && s.goal.fits 0 && t.term.fits 0 then
    return ⟨t.term,t.source,h⟩
  else failure

def Program.flow {s} (p : Program s) := p.term.flow (Index.signature s.globals)
def Program.tags {s} (p : Program s) := IndexTyping.demand s.globals s.goal p.term ∅

theorem verified {s} (p : Program s) (tags : EventTyping.Agree p.tags)
    (used : Footprint.Uses p.flow Footprint.zero) : verify s.globals s.goal p.term = true := by
  have run : Usage.run p.flow [] = some [] := congrFun (used.run_eq .skip) []
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨p.fits,
    (IndexTyping.typed tags).1⟩,decide_eq_true run⟩

-- The proof environment shifts at each quantifier of the matching sort. Only
-- object and natural slots can contribute to the resource footprint.
structure Binding where
  id : Nat
  grade : Grade
  role : Kind
  ty : Option Ty
  width : Nat
  deriving DecidableEq

abbrev Scope := List Binding

-- The checked product determines each width. No extra row is supplied.
def widths (cs : Scope) :=
  cs.filterMap fun b => if b.role == .motive then some b.width else none

def extend (id : Nat) (q : Grade) (role : Kind) (domain : Option Ty) (cs : Scope) (width := 0) :=
  ⟨id,q,role,domain,width⟩ :: (match role with
    | .proof => cs
    | .index => cs.map fun b => { b with ty := b.ty.map weaken }
    | .typeVar => cs.map fun b => { b with ty := b.ty.map weakenTy }
    | .motive => cs.map fun b => { b with ty := b.ty.map weakenMotive })

-- A checking rule consumes the demanded raw type. Synthesis may
-- return a distinct but convertible type. A pair propagates a demand
-- to each component independently, even through further pairs.
def accepts (rule : CheckEvents.Rule) (a : Ty) (expected : Ty) : Bool :=
  match rule with
  | .lam | .intro | .mintro | .nintro | .inj _ | .cases => a == expected
  | _ => normal a == normal expected

structure Result where
  code : Nat
  ty : Ty
  uses : UsesList
  accepts : Ty → Bool

inductive Entry where
  | ty (a : Ty)
  | ix (x : Ix)
  | partialTy (code : Nat) (params : List Parameter) (rev : List (Ix ⊕ Ty))
  | bind (cs : Scope)
  | usage (xs : UsesList)
  | merged
  | arg (cs : Scope) (code : Nat) (q : Grade) (x : Ix) (uses : UsesList)
  | term (cs : Scope) (out : Result)
  -- Neither a live premise nor a proof root may read this occurrence.
  | erased (cs : Scope) (code : Nat) (ty : Ty)
  | handler (cs : Scope) (out : Result)
  | arms (cs : Scope) (code : Nat) (left right : Result)
  | goal

abbrev Table := Array Entry

def get (db : Table) : Nat → Option Entry
  | 0 => none
  | i+1 => db[i]?

def typeAt (db : Table) (i : Nat) : Option Ty := do
  let .ty a ← get db i | failure
  return a

def ixAt (db : Table) (i : Nat) : Option Ix := do
  let .ix x ← get db i | failure
  return x

-- Each noninitial argument refers to a previously checked, nonempty
-- prefix at this same motive rank. Zero is the absent row address.
def mrefArgs (db : Table) (r : Row) : Option (List Ix) := do
  if r.ty = 0 then
    if r.right = 0 then return [] else return [← ixAt db r.right]
  let .motive i xs ← typeAt db r.ty | failure
  guard (r.left = i ∧ xs ≠ [])
  return xs ++ [← ixAt db r.right]

def envAt (db : Table) (i : Nat) : Option Scope := do
  if i = 0 then return []
  let .bind cs ← get db i | failure
  return cs

def useAt (db : Table) (i : Nat) : Option UsesList := do
  if i = 0 then return []
  let .usage xs ← get db i | failure
  return xs

def termAt (db : Table) (cs : Scope) (i : Nat) : Option Result := do
  let .term d out ← get db i | failure
  guard (d = cs)
  return out

-- These are the terms for which a zero object operand has a row
-- derivation. Natural and motive applications have separate rules.
def erasedNeutral : Proof → Bool
  | .localVar _ => true
  | .fst _ p | .snd _ p => erasedNeutral p
  | .app _ a f x => a != .base .nat && erasedNeutral f && erasedNeutral x
  | _ => false

def erasedAt (db : Table) (cs : Scope) (i : Nat) : Option (Nat × Ty) := do
  let .erased d code t ← get db i | failure
  guard (d = cs)
  return (code,t)

def saveErased (db : Table) (r : Row) (cs : Scope) (a : Ty) : Option Entry := do
  guard ((← typeAt db r.ty) = a ∧ r.uses = 0)
  return .erased cs r.code a

private def grade : Nat → Option Grade
  | 0 => some .zero
  | 1 => some .one
  | 2 => some .many
  | _ => none

def save (db : Table) (r : Row) (cs : Scope) (a : Ty) (uses : UsesList)
    (demand : Ty → Bool := accepts r.rule a) : Option Entry := do
  guard ((← typeAt db r.ty) = a ∧ (← useAt db r.uses) = uses)
  return .term cs ⟨r.code,a,uses,demand⟩

def familyRow (g : Graph) (db : Table) (r : Row) : Option Entry := do
  let (key,params) ← g.family r.code
  let (remaining,prev) ← if r.left = 0 then pure (params,[]) else do
    let .partialTy code rest rev ← get db r.left | failure
    guard (code = r.code)
    pure (rest,rev)
  let p :: rest := remaining | failure
  let arg ← match p with
    | .nat => Sum.inl <$> ixAt db r.right
    | .ty => Sum.inr <$> typeAt db r.right
  if !rest.isEmpty then return .partialTy r.code rest (arg::prev)
  let args := (arg::prev).foldl (fun t x => match x with
    | .inl i => Args.nat i t
    | .inr a => Args.ty a t) Args.nil
  return .ty (.family key args)

-- The graph uses mixed lexical offsets. Keep one ID per occurrence,
-- including both edges to a shared subtree. Reusable reads add no ID.
def indexReads (cs : Scope) : Ix → UsesList → Option UsesList
  | .lit _, tail => some tail
  | .var i, tail => do
    let b ← cs[i]?
    guard (b.grade ≠ .zero)
    return if b.grade = .one then b.id :: tail else tail
  | .add x y, tail | .mul x y, tail => do
    indexReads cs x (← indexReads cs y tail)

-- The referenced use list is strictly descending. Equality with the
-- sorted occurrences checks both binder identity and multiplicity.
def argUses (cs : Scope) (q : Grade) (raw : Ix) : Option UsesList := do
  if q = .zero then return []
  let xs ← indexReads cs raw []
  guard (q = .one ∨ xs = [])
  guard (xs.length ≤ cs.length)
  return xs.mergeSort (· ≥ ·)

private def argBinder (cs : Scope) : Ix → Option Nat
  | .var i => return (← cs[i]?).id
  | _ => some 0

def argRow (g : Graph) (db : Table) (r : Row) (cs : Scope) : Option Entry := do
  let q ← grade r.ty
  let x ← ixAt db r.left
  guard (argument g (cs.map Binding.role) r.code = some x)
  let uses ← useAt db r.uses
  let raw ← g.index r.code
  guard (argBinder cs raw = some r.right ∧ argUses cs q raw = some uses)
  return .arg cs r.code q x uses

def discharge (q : Grade) (id : Nat) (xs : UsesList) : Option UsesList := do
  if q ≠ .one then return xs
  let head :: tail := xs | failure
  guard (head = id)
  return tail

def abstractRow (s : Statement) (db : Table) (r : Row) (cs : Scope) :
    Option Entry := do
  let a ← typeAt db r.ty
  let (q,role,dom,b) ← match r.rule,a with
    | .lam,.arr q d b => some (q,Kind.proof,some d,b)
    | .nintro,.pi q b => some (q,.index,none,b)
    | .intro,.allTy b => some (.zero,.typeVar,none,b)
    | .mintro,.allMotive _ b => some (.zero,.motive,none,b)
    | _,_ => none
  let inner := extend r.left q role dom cs (match a with | .allMotive k _ => k | _ => 0)
  guard ((← envAt db r.left) = inner)
  let body ← termAt db inner r.right
  guard (s.graph.code r.code = some (.lam body.code) ∧ body.accepts b = true)
  save db r cs a (← discharge q r.left body.uses)

def step (s : Statement) (db : Table) (r : Row) : Option Entry := do
  let g := s.graph
  let cs ← envAt db r.env
  match r.rule with
  | .goal =>
    guard ((← typeAt db r.ty) = s.target)
    return .goal
  | .atom =>
    let .atom i ← g.atom r.code | failure
    return .ty (atom i)
  | .tvar => return .ty (.tvar r.left)
  | .nvar => return .ix (.var r.left)
  | .nlit =>
    let .lit n ← g.index r.code | failure
    return .ix (.lit n)
  | .nadd | .nmul =>
    let x ← ixAt db r.left
    let y ← ixAt db r.right
    let t := if r.rule == .nadd then Ix.add x y else Ix.mul x y
    guard (arithmetic t).isSome
    return .ix t
  | .fiber => familyRow g db r
  | .npi => return .ty (.pi (← grade r.ty) (← typeAt db r.left))
  | .all => return .ty (.allTy (← typeAt db r.left))
  | .mref => return .ty (.motive r.left (← mrefArgs db r))
  | .mall => return .ty (.allMotive (motiveArity r.right) (← typeAt db r.left))
  | .arrow =>
    let q ← grade r.ty
    let a ← typeAt db r.left
    guard ((q ≠ .zero ∨ recursiveType a = true) ∧ a ≠ .base .nat)
    return .ty (.arr q a (← typeAt db r.right))
  | .both => return .ty (.both (← typeAt db r.left) (← typeAt db r.right))
  | .sum => return .ty (either (← typeAt db r.left) (← typeAt db r.right))
  | .bind =>
    let .arr q a _ ← typeAt db r.ty | failure
    guard (grade r.right = some q ∧ (← typeAt db r.left) = a)
    return .bind (extend (db.size+1) q .proof (some a) cs)
  | .nbind =>
    let .pi q _ ← typeAt db r.ty | failure
    guard (grade r.right = some q)
    return .bind (extend (db.size+1) q .index none cs)
  | .mbind =>
    let .allMotive arity _ ← typeAt db r.ty | failure
    return .bind (extend (db.size+1) .zero .motive none cs arity)
  | .tbind =>
    let .allTy _ ← typeAt db r.ty | failure
    return .bind (extend (db.size+1) .zero .typeVar none cs)
  | .use =>
    let b :: _ ← envAt db r.left | failure
    let xs ← useAt db r.right
    guard (b.grade = .one ∧ ∀ k ∈ xs, k < r.left)
    return .usage (r.left::xs)
  | .merge =>
    let x ← useAt db r.left
    let y ← useAt db r.right
    guard (CheckEvents.union x y = some (← useAt db r.uses))
    return .merged
  | .erasedVar =>
    let .var i ← g.code r.code | failure
    let b ← cs[i]?
    guard (b.id = r.left ∧ b.role = .proof)
    saveErased db r cs (← b.ty)
  | .erasedGlobal =>
    let .global i ← g.code r.code | failure
    saveErased db r cs (← s.declarations[i]?)
  | .erasedApp =>
    let (i,.arr _ a b) ← erasedAt db cs r.left | failure
    let (j,t) ← erasedAt db cs r.right
    guard (g.code r.code = some (.app i j) ∧ normal t = normal a ∧ normal a ≠ .base .nat)
    saveErased db r cs b
  | .erasedProj side =>
    let (i,.both a b) ← erasedAt db cs r.left | failure
    guard (g.code r.code = some (.proj side i))
    saveErased db r cs (if side then a else b)
  | .zeroApp =>
    let f ← termAt db cs r.left
    let .arr .zero a b := f.ty | failure
    let (j,t) ← erasedAt db cs r.right
    guard (g.code r.code = some (.app f.code j) ∧ normal t = normal a)
    save db r cs b f.uses
  | .var =>
    let .var i ← g.code r.code | failure
    let b ← cs[i]?
    guard (b.id = r.left ∧ b.grade ≠ .zero)
    let a ← match b.role with
      | .index => some (Ty.base .nat)
      | .proof => b.ty
      | .typeVar | .motive => none
    save db r cs a (if b.grade = .one then [b.id] else [])
  | .global =>
    let .global i ← g.code r.code | failure
    save db r cs (← s.declarations[i]?) []
  | .num =>
    let .lit _ ← g.index r.code | failure
    save db r cs (.base .nat) []
  | .lam | .nintro | .intro | .mintro => abstractRow s db r cs
  | .narg => argRow g db r cs
  | .app =>
    let f ← termAt db cs r.left
    let x ← termAt db cs r.right
    guard (g.code r.code = some (.app f.code x.code))
    let (q,a,b) ← match f.ty with
      | .arr q a b => some (q,a,b)
      | .pi q body => do
        guard (q ≠ .zero ∧ (g.index x.code).isNone)
        pure (q,.base .nat,← strengthen? body)
      | _ => none
    guard (q ≠ .zero ∧ x.accepts a = true ∧ (q = .one ∨ x.uses = []))
    save db r cs b (← CheckEvents.union f.uses x.uses)
  | .napp =>
    let f ← termAt db cs r.left
    let .pi q b := f.ty | failure
    let .arg d code p x uses ← get db r.right | failure
    guard (cs = d ∧ q = p ∧ g.code r.code = some (.app f.code code))
    save db r cs (← specializeNat b x) (← CheckEvents.union f.uses uses)
  | .minst =>
    let f ← termAt db cs r.left
    let .allMotive arity b := f.ty | failure
    let .app i j ← g.code r.code | failure
    let p ← typeAt db r.right
    guard (i = f.code ∧ motiveArg g (cs.map Binding.role) i j arity = some p)
    guard (matchesWidths (widths cs) p)
    save db r cs (← specializeMotive arity b p) f.uses
  | .inst =>
    let f ← termAt db cs r.left
    let .allTy b := f.ty | failure
    let .app i j ← g.code r.code | failure
    let a ← typeAt db r.right
    guard (i = f.code ∧ typeArg g (cs.map Binding.role) j = some a)
    guard (matchesWidths (widths cs) a)
    save db r cs (← specializeTy b a) f.uses
  | .pair =>
    let x ← termAt db cs r.left
    let y ← termAt db cs r.right
    guard (g.code r.code = some (.pair x.code y.code) ∧ x.uses = y.uses)
    save db r cs (.both x.ty y.ty) x.uses fun
      | .both a b => x.accepts a && y.accepts b
      | _ => false
  | .proj first =>
    let p ← termAt db cs r.left
    let .both a b := p.ty | failure
    guard (g.code r.code = some (.proj first p.code))
    save db r cs (if first then a else b) p.uses
  | .inj first =>
    let p ← termAt db cs r.left
    let a ← typeAt db r.ty
    let .neg (.both (.neg l) (.neg u)) := a | failure
    guard (g.code r.code = some (.inj first p.code) ∧ p.accepts (if first then l else u) = true)
    save db r cs a p.uses
  | .handler =>
    let p ← termAt db cs r.left
    let a ← typeAt db r.ty
    guard (p.code = r.code ∧ p.accepts a = true ∧ (← useAt db r.uses) = p.uses)
    return .handler cs ⟨r.code,a,p.uses,(· == a)⟩
  | .arms =>
    let .handler d l ← get db r.left | failure
    let .handler e u ← get db r.right | failure
    guard (cs = d ∧ cs = e ∧ l.uses = u.uses ∧ (← useAt db r.uses) = l.uses)
    return .arms cs r.code l u
  | .cases =>
    let p ← termAt db cs r.left
    let .neg (.both (.neg a) (.neg b)) := p.ty | failure
    let .arms d code l u ← get db r.right | failure
    let goal ← typeAt db r.ty
    guard (cs = d ∧ code = r.code ∧ g.code code = some (.cases p.code l.code u.code))
    guard (l.ty = arrow .one a goal ∧ u.ty = arrow .one b goal)
    save db r cs goal (← CheckEvents.union p.uses l.uses)

def slots (cs : Scope) := (cs.filter (·.grade == .one)).map Binding.id

private def collect (cs : Scope) (xs : UsesList) (double : Bool) (tail : List Nat) :=
  let ks := slots cs
  let w := xs.foldl (fun n id => n + 2 ^ ks.idxOf id) 0
  w :: xs.length :: (if double then (w+w)::tail else tail)

-- A single narg row can account for a whole binary tree. EventProof
-- allocates a weight and count per live node in reverse postorder.
private def indexCells (gs : Grades) : Ix → List Nat → UseCount.Pair × List Nat
  | .lit _, tail => (⟨0,0⟩,0 :: 0 :: tail)
  | .var i, tail =>
    match use .index gs i 0 with
    | .read j => (⟨2^j,1⟩,2^j :: 1 :: tail)
    | _ => (⟨0,0⟩,0 :: 0 :: tail)
  | .add x y, tail | .mul x y, tail =>
    let (l,tail) := indexCells gs x tail
    let (r,tail) := indexCells gs y tail
    let w := l.weight + r.weight
    let n := l.count + r.count
    (⟨w,n⟩,w :: n :: tail)

private def emit (r : Row) (e : Entry) (inputs : List Nat) :=
  match e with
  | .arg cs _ q x xs =>
    match q,x with
    | .zero,_ | _,.lit _ | _,.var _ => collect cs xs false inputs
    | _,_ => (indexCells (cs.map fun b : Binding => (b.role,b.grade)) x inputs).2
  | .arms cs _ l _ => collect cs l.uses false inputs
  | .term cs out =>
    match r.rule,out.ty with
    -- The entire erased operand is one empty pair of flow cells.
    | .zeroApp,_ => collect cs out.uses false (0 :: 0 :: inputs)
    | .lam,.arr .one .. | .nintro,.pi .one _ => collect cs out.uses true inputs
    | .lam,_ | .nintro,_ | .intro,_ | .inst,_ | .mintro,_ | .minst,_
    | .inj _,_ | .proj _,_ => inputs
    | _,_ => collect cs out.uses false inputs
  | _ => inputs

-- Only the arithmetic producer needs the weights. Consumers see a
-- completed row and entry but can never affect the checking transition.
def foldRow (s : Statement) (write : Row → Entry → α → α) (state : Table × α) (r : Row) :
    Option (Table × α) := do
  let e ← step s state.1 r
  return (state.1.push e,write r e state.2)

def advance (s : Statement) := foldRow s emit

def consume (s : Statement) (rows : String) (write : Row → Entry → α → α) (init : α) :
    Option α := do
  let (db,result) ← (← events rows).foldlM (foldRow s write) (#[],init)
  let last ← termAt db [] db.size
  guard (last.code = s.graph.root ∧ last.accepts s.target = true ∧ last.uses = [])
  return result

def witness (s : Statement) (rows : String) := consume s rows emit []

private theorem fold_map (s : Statement) {f : Row → Entry → α → α} {g : Row → Entry → β → β}
    (h : α → β) (hom : ∀ r e a, h (f r e a) = g r e (h a))
    (rs : List Row) (db : Table) (a : α) :
    (rs.foldlM (foldRow s f) (db,a)).map (fun x => (x.1,h x.2)) =
      rs.foldlM (foldRow s g) (db,h a) := by
  induction rs generalizing db a with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldlM_cons,List.foldlM_cons]
    simp only [foldRow,Option.bind_eq_bind]
    cases hit : step s db r with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      simpa only [hom] using ih (db.push e) (f r e a)

-- A homomorphism of accumulators commutes with every replay, including
-- a rejected frame, an invalid transition and a mismatched final goal.
theorem consume_map (s : Statement) (rows : String) {f : Row → Entry → α → α} {g : Row → Entry → β → β}
    (h : α → β) (hom : ∀ r e a, h (f r e a) = g r e (h a)) (init : α) :
    (consume s rows f init).map h = consume s rows g (h init) := by
  unfold consume
  cases parsed : events rows with
  | none => rfl
  | some rs =>
    simp only [Option.bind_eq_bind,Option.bind_some,← fold_map s h hom]
    cases rs.foldlM (foldRow s f) (#[],init) with
    | none => rfl
    | some pair =>
      obtain ⟨db,a⟩ := pair
      simp only [Option.map_some,Option.bind_some]
      cases termAt db [] db.size with
      | none => rfl
      | some last =>
        simp only [Option.bind_some,guard]
        split <;> rfl

theorem consume_erased (s : Statement) (rows : String) :
    consume s rows (fun _ _ _ => ()) () = (witness s rows).map (fun _ => ()) :=
  (consume_map s rows (fun _ => ()) (f:=emit) (g:=fun _ _ _ => ()) (fun _ _ _ => rfl) []).symm

-- Framing checks the scope, sizes and inference order needed by
-- annotation. EventUsage.canonical_reading derives the whole program
-- from successful replay, including its typing and resource use.
def validate (rows dag source : String) : Bool :=
  (do
    let s ← statement (← header source) dag
    consume s rows (fun _ _ _ => ()) ()).isSome

theorem validate_witness (rows dag source : String) :
    validate rows dag source =
      (do let s ← statement (← header source) dag
          witness s rows).isSome := by
  cases h : header source with
  | none => simp [validate,h]
  | some h₁ => cases e : statement h₁ dag <;> simp [validate,h,e,consume_erased]

#print axioms consume_map
#print axioms validate_witness
#print axioms matchesWidths_iff
#print axioms motiveArg_iff
#print axioms strengthen_iff
#print axioms verified
end No.IndexEvents

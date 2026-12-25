import Pattern
import CompareText
import PermutationTape

/- A source fixes a tree of checked subterms and typed ports. Only the
   actual linear addresses flow through the opening. The producer has to
   recover the given graph, including every erased argument. -/
namespace No.PlanTree
open Index Record
open Kernel (Grade)

-- Object slots in this compiler are linear. Type, motive and natural
-- binders stay in the lexical telescope without claiming an object slot.
structure Scope where
  locals : List Ty
  globals : List Ty
  grades : Grades
  motives : Nat
  types : Nat
  indices : Nat
  rank : ∀ i < locals.length, ∀ n, use .proof grades i n = .read (n+i)

def outer (globals : List Ty) : Scope :=
  ⟨[],globals,signature globals,0,0,0,by simp⟩

def Scope.context (s : Scope) := s.locals ++ s.globals

def Scope.obj (s : Scope) (a : Ty) : Scope :=
  ⟨a::s.locals,s.globals,(.proof,.one)::s.grades,s.motives,s.types,s.indices,by
    intro i inside n
    cases i with
    | zero => simp [use]
    | succ i =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at inside
      simpa [use,Nat.add_assoc,Nat.add_comm 1] using s.rank i inside (n+1)⟩

def Scope.underType (s : Scope) : Scope :=
  ⟨s.locals.map weakenTy,s.globals.map weakenTy,(.typeVar,.zero)::s.grades,
    s.motives,s.types+1,s.indices,by
      intro i inside n
      simpa [use] using s.rank i (by simpa using inside) n⟩

def Scope.underMotive (s : Scope) : Scope :=
  ⟨s.locals.map weakenMotive,s.globals.map weakenMotive,(.motive,.zero)::s.grades,
    s.motives+1,s.types,s.indices,by
      intro i inside n
      simpa [use] using s.rank i (by simpa using inside) n⟩

def Scope.underIndex (s : Scope) (q : Grade) (ok : q ≠ .one) : Scope :=
  ⟨s.locals.map weaken,s.globals.map weaken,(.index,q)::s.grades,
    s.motives,s.types,s.indices+1,by
      intro i inside n
      simpa [use,ok] using s.rank i (by simpa using inside) n⟩

def Result (s : Scope) (goal : Ty) (e : Proof) (x : UseCount.Pair) :=
  e.fitsIn s.motives s.types s.indices = true ∧ Index.check s.context goal e = true ∧
    UseCount.Cert (e.flow s.grades) x

def Complete (s : Scope) (a : Ty) (e : Proof) :=
  Result s a e ⟨2^s.locals.length-1,s.locals.length⟩

private theorem port {s : Scope} {a j} (hit : s.locals[j]? = some a) :
    Result s a (.localVar j) ⟨2^j,1⟩ := by
  have inside := (List.getElem?_eq_some_iff.mp hit).choose
  refine ⟨rfl,decide_eq_true ?_,?_⟩
  · exact (List.getElem?_append_left inside).trans hit
  · rw [Proof.flow,s.rank j inside 0,Nat.zero_add]
    exact .read _

private theorem support {f x} (h : Footprint.Uses f x) : UseCount.Supported f := by
  induction h <;> simp_all [UseCount.Supported]

private theorem fixed {s : Scope} {a e} (fits : Proof.fitsIn s.motives s.types s.indices e)
    (typed : Index.check s.context a e) (run : Usage.run (e.flow s.grades) [] = some []) :
    Result s a e ⟨0,0⟩ :=
  ⟨fits,typed,(UseCount.run_iff (support ((Footprint.exhausts 0 _).mp run))).mpr run⟩

private theorem closeObject {s : Scope} {a b e} (body : Complete (s.obj a) b e) :
    Complete s (.arr .one a b) (.lam .one e) := by
  refine ⟨body.1,Bool.and_eq_true_iff.mpr ⟨rfl,body.2.1⟩,?_⟩
  apply UseCount.Cert.bind
  have count := body.2.2
  rw [show (s.obj a).locals.length = s.locals.length+1 from rfl,
      Nat.pow_succ,show 2^s.locals.length*2-1 =
        (2^s.locals.length-1)+(2^s.locals.length-1)+1 by
          have := Nat.two_pow_pos s.locals.length
          omega] at count
  exact count

private theorem closeType {s : Scope} {b e} (body : Complete s.underType b e) :
    Complete s (.allTy b) (.introTy e) := by
  refine ⟨body.1,?_,?_⟩
  · simpa [Index.check,Scope.context,Scope.underType] using body.2.1
  · simpa [Proof.flow,Scope.underType] using body.2.2

private theorem closeMotive {s : Scope} {b e} (body : Complete s.underMotive b e) :
    Complete s (.allMotive b) (.introMotive e) := by
  refine ⟨body.1,?_,?_⟩
  · simpa [Index.check,Scope.context,Scope.underMotive] using body.2.1
  · simpa [Proof.flow,Scope.underMotive] using body.2.2

private theorem closeIndex {s : Scope} {b e q} (ok : q ≠ .one)
    (body : Complete (s.underIndex q ok) b e) :
    Complete s (.pi q b) (.intro q e) := by
  refine ⟨body.1,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,?_⟩,?_⟩
  · simpa [Scope.context,Scope.underIndex] using body.2.1
  · cases q with
    | one => contradiction
    | zero | many => simpa [Proof.flow,Quantitative.scope,Scope.underIndex] using body.2.2

private theorem closePair {s : Scope} {a b x y}
    (l : Complete s a x) (r : Complete s b y) :
    Complete s (.both a b) (.pair x y) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨l.1,r.1⟩,
    Bool.and_eq_true_iff.mpr ⟨l.2.1,r.2.1⟩,.alt l.2.2 r.2.2⟩

def Pinned (v : Values) (i : Nat) (slots : Slots) :=
  ∀ j k, slots[j]? = some (some k) → v (i+j) = k

structure Block (s : Scope) (goal : Ty) (i : Nat) where
  slots : Slots
  gates : List Gate
  term : Values → Proof
  inputs : Proof → Option (List Nat)
  sound : ∀ {v}, Pinned v i slots → Accept gates v → Complete s goal (term v)

private def pair {s : Scope} {a b i} (l : Block s a i)
    (r : Block s b (i+l.slots.length)) : Block s (.both a b) i :=
  ⟨l.slots ++ r.slots,l.gates ++ r.gates,
    fun v => .pair (l.term v) (r.term v),
    fun e => do
      let .pair x y := e | failure
      return (← l.inputs x) ++ (← r.inputs y), by
    intro v fixed ok
    obtain ⟨left,right⟩ := (independent v).mp ok
    obtain ⟨ls,rs⟩ := PermutationTape.split_fixed fixed
    exact closePair (l.sound ls left) (r.sound rs right)⟩

open Pattern

def demand : Tree → List Ty
  | .port a => [a]
  | .fixed _ => []
  | .app _ f x => demand f ++ demand x

-- Repeated occurrences of a shared term have separate positions.
def fill : Tree → List Nat → Proof
  | .port _,js => .localVar (js.headD 0)
  | .fixed e,_ => e
  | .app a f x,js =>
    .app .one a (fill f (js.take (demand f).length)) (fill x (js.drop (demand f).length))

-- Validate the suggested shape without filling any of its ports.
-- Every fixed subtree is fully typed, scoped and independent of the
-- linear context. An application can only join two disjoint uses.
def valid (s : Scope) (goal : Ty) : Tree → Bool
  | .port a => decide (a = goal)
  | .fixed e => e.fitsIn s.motives s.types s.indices && Index.check s.context goal e &&
    decide (Usage.run (e.flow s.grades) [] = some [])
  | .app a f x => a.fitsIn s.motives s.types s.indices &&
    valid s (arrow .one a goal) f && valid s a x

theorem filled {s goal t js}
    (ok : valid s goal t) (matchReads : Permutation.Matches s.locals (demand t) js) :
    Result s goal (fill t js) ⟨Permutation.powerSum js,js.length⟩ := by
  induction t generalizing goal js with
  | port a =>
    obtain rfl := of_decide_eq_true ok
    cases matchReads with
    | cons hit rest =>
      cases rest
      simpa [fill,Permutation.powerSum] using port (s:=s) hit
  | fixed e =>
    cases matchReads
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact fixed ok.1.1 ok.1.2 ok.2
  | app d f x hf hx =>
    simp only [valid,Bool.and_eq_true] at ok
    rw [demand,Permutation.Matches.append_iff] at matchReads
    obtain ⟨left,right,rfl,l,r⟩ := matchReads
    have fn := hf ok.1.2 l
    have arg := hx ok.2 r
    rw [fill,← l.length_eq,List.take_left,List.drop_left,List.length_append]
    have sum : Permutation.powerSum (left++right) =
        Permutation.powerSum left + Permutation.powerSum right := by
      simp [Permutation.powerSum]
    rw [sum]
    refine ⟨?_,Bool.and_eq_true_iff.mpr ⟨fn.2.1,arg.2.1⟩,.seq fn.2.2 arg.2.2⟩
    simp [Proof.fitsIn,ok.1.1,fn.1,arg.1]

-- This pass recovers tentative addresses only. The producer checks
-- equality of the complete reconstructed term, including fixed parts.
private def positions : Tree → Proof → Option (List Nat)
  | .port _,.localVar i => some [i]
  | .fixed _,_ => some []
  | .app _ f x,.app .one _ g y => return (← positions f g) ++ (← positions x y)
  | _,_ => none

private abbrev Work := StateT Nat Option

private def body (s : Scope) (goal : Ty) (i : Nat) : Work (Block s goal i) := do
  guard (!s.locals.isEmpty)
  let t ← derive s.locals s.globals goal
  if ok : valid s goal t then
    match made : PermutationTape.build s.locals (demand t) i with
    | none => failure
    | some b =>
      return ⟨b.slots,b.gates,fun v => fill t (b.order v),
        fun e => (positions t e).bind b.inputs,by
          intro v fixed pass
          have h := PermutationTape.sound made fixed pass
          have use := filled ok h.1
          unfold Permutation.powerSum at use
          rw [Permutation.weight h, h.2.length_eq,List.length_range] at use
          exact use⟩
  else failure

-- Each alternative must consume the entire scope. Build the two
-- blocks independently; in particular, neither can borrow a read from
-- its sibling. The binder wrappers require no arithmetic slots.
private def build : Nat → (s : Scope) → (goal : Ty) → (i : Nat) → Work (Block s goal i)
  | 0,_,_,_ => failure
  | n+1,s,.arr .one a b,i => do
    let child ← build n (s.obj a) b i
    return ⟨child.slots,child.gates,fun v => .lam .one (child.term v),
      fun e => match e with
        | .lam .one t => child.inputs t
        | _ => none,
      fun pins ok => closeObject (child.sound pins ok)⟩
  | n+1,s,.allTy b,i => do
    let child ← build n s.underType b i
    return ⟨child.slots,child.gates,fun v => .introTy (child.term v),
      fun e => match e with
        | .introTy t => child.inputs t
        | _ => none,
      fun pins ok => closeType (child.sound pins ok)⟩
  | n+1,s,.allMotive b,i => do
    let child ← build n s.underMotive b i
    return ⟨child.slots,child.gates,fun v => .introMotive (child.term v),
      fun e => match e with
        | .introMotive t => child.inputs t
        | _ => none,
      fun pins ok => closeMotive (child.sound pins ok)⟩
  | n+1,s,.pi q b,i => do
    if h : q ≠ .one then
      let child ← build n (s.underIndex q h) b i
      return ⟨child.slots,child.gates,fun v => .intro q (child.term v),
        fun e => match e with
          | .intro _ t => child.inputs t
          | _ => none,
        fun pins ok => closeIndex h (child.sound pins ok)⟩
    else failure
  | n+1,s,.both a b,i => do
    let l ← build n s a i
    return pair l (← build n s b (i+l.slots.length))
  | _+1,s,a,i => body s a i

structure Program (h : EventText.Header) where
  declarations : List Ty
  target : Ty
  source : IndexEvents.profile h = some (declarations,target)
  fits : (declarations.map normal).all (Ty.fits 0) && (normal target).fits 0
  tree : Block (outer (declarations.map normal)) (normal target) 0

def compile (h : EventText.Header) : Option (Program h) := do
  match source : IndexEvents.profile h with
  | none => failure
  | some (Γ,a) =>
    if ok : (Γ.map normal).all (Ty.fits 0) && (normal a).fits 0 then
      -- All additive arms spend the same finite planning budget.
      let (tree,_) ← (build 256 (outer (Γ.map normal)) (normal a) 0).run 16384
      return ⟨Γ,a,source,ok,tree⟩
    else failure

variable {h : EventText.Header}

def Program.plan (p : Program h) (source : String) : Plan :=
  ⟨256,p.tree.slots ++ Compare.publicWords source,p.tree.gates⟩

def Program.evidence (p : Program h) (v : Values) := p.tree.term v

theorem transfer {source inputs xs} (p : Program h)
    (ready : prepare (p.plan source) inputs = some xs)
    (ok : Record.check (p.plan source) inputs = true) :
    verify (p.declarations.map normal) (normal p.target) (p.evidence (values xs)) = true := by
  have bind := (prepare_iff.mp ready).1
  obtain ⟨ys,also,_,pass⟩ := check_iff.mp ok
  obtain rfl := also.unique bind
  have pinned : Pinned (values ys) 0 p.tree.slots := by
    intro j k hit
    rw [Nat.zero_add]
    apply Scalar.constant bind
    change (p.tree.slots ++ Compare.publicWords source)[j]? = some (some k)
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
  obtain ⟨fits,typed,cert⟩ := p.tree.sound pinned pass
  have used := UseCount.sound cert
  have run := congrFun (used.run_eq .skip) []
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨p.fits,fits⟩,typed⟩,decide_eq_true run⟩

deriving instance DecidableEq for Core.Evidence
deriving instance DecidableEq for Index.Proof

-- The supplied graph must be an actual filling. Merely finding some
-- other proof of the right shape or of the same goal does not suffice.
def Program.inputs (p : Program h) (source : String) (g : EventText.Graph) : Option (List Nat) := do
  let term ← IndexEvents.program ⟨g,p.declarations,p.target⟩
  let words ← p.tree.inputs term.term
  let xs ← prepare (p.plan source) words
  guard (p.evidence (values xs) = term.term)
  return words

theorem readback {p : Program h} {source g words} (ok : p.inputs source g = some words) :
    ∃ xs, prepare (p.plan source) words = some xs ∧
      IndexEvents.Reads g [] g.root (p.evidence (values xs)) := by
  simp [Program.inputs,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨term,_,_,_,xs,prepared,eq,rfl⟩ := ok
  exact ⟨xs,prepared,eq.symm ▸ term.source⟩

#print axioms filled
#print axioms transfer
#print axioms readback
end No.PlanTree

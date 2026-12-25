import Pattern
import CompareText
import ChoiceTape

/- A source fixes a tree of checked head tables and linear ports.
   The opening selects one whole head per table and a typed address
   permutation. Readback recovers both selections from the evidence. -/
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
  sound : ∀ {v}, Pinned v i slots → Accept gates v →
    Complete s goal (term v) ∧ inputs (term v) = some (PermutationTape.payload v i slots)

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
    obtain ⟨a,ea⟩ := l.sound ls left
    obtain ⟨b,eb⟩ := r.sound rs right
    exact ⟨closePair a b,by simp [ea,eb,PermutationTape.payload_append]⟩⟩

open Pattern

deriving instance DecidableEq for Core.Evidence
deriving instance DecidableEq for Index.Proof

def demand : Tree → List Ty
  | .port a => [a]
  | .heads _ => []
  | .app _ f x => demand f ++ demand x

def tables : Tree → List (List Proof)
  | .port _ => []
  | .heads es => [es]
  | .app _ f x => tables f ++ tables x

-- Read addresses in linear occurrence order and head selections in
-- declaration order at each head. A shared subterm has a position for
-- every occurrence, including in separate additive arms.
def fill : Tree → List Nat → List Proof → Proof
  | .port _,js,_ => .localVar (js.headD 0)
  | .heads _,_,es => es.headD (.localVar 0)
  | .app a f x,js,es =>
    .app .one a (fill f (js.take (demand f).length) (es.take (tables f).length))
      (fill x (js.drop (demand f).length) (es.drop (tables f).length))

-- The producer routes only the given graph. An address does not
-- determine a declaration, nor can a later argument choose just one
-- field of an erased substitution.
def positions : Tree → Proof → Option (List Nat × List Proof)
  | .port _,.localVar i => some ([i],[])
  | .heads _,e => some ([],[e])
  | .app _ f x,.app .one _ g y => do
    let (js,es) ← positions f g
    let (ks,fs) ← positions x y
    return (js++ks,es++fs)
  | _,_ => none

-- Every alternative must be fully typed, scoped and independent of
-- the linear context. The ordered premises are shared by construction.
def valid (s : Scope) (goal : Ty) : Tree → Bool
  | .port a => decide (a = goal)
  | .heads es => es.all fun e =>
    e.fitsIn s.motives s.types s.indices && Index.check s.context goal e &&
    decide (Usage.run (e.flow s.grades) [] = some [])
  | .app a f x => a.fitsIn s.motives s.types s.indices &&
    valid s (arrow .one a goal) f && valid s a x

-- Correctness and a left inverse. Different head or address choices
-- cannot yield the same proof at this tree.
theorem filled {s goal t js es}
    (ok : valid s goal t) (reads : Permutation.Matches s.locals (demand t) js)
    (picks : ChoiceTape.Picks (tables t) es) :
    Result s goal (fill t js es) ⟨Permutation.powerSum js,js.length⟩ ∧
    positions t (fill t js es) = some (js,es) := by
  induction t generalizing goal js es with
  | port a =>
    obtain rfl := of_decide_eq_true ok
    cases picks
    cases reads with
    | cons hit rest =>
      cases rest
      exact ⟨by simpa [fill,Permutation.powerSum] using port (s:=s) hit,rfl⟩
  | heads candidates =>
    cases reads
    cases picks with
    | cons mem rest =>
      cases rest
      have term := List.all_eq_true.mp ok _ mem
      simp only [Bool.and_eq_true,decide_eq_true_eq] at term
      exact ⟨fixed term.1.1 term.1.2 term.2,rfl⟩
  | app d f x hf hx =>
    simp only [valid,Bool.and_eq_true] at ok
    rw [demand,Permutation.Matches.append_iff] at reads
    rw [tables,ChoiceTape.Picks.append_iff] at picks
    obtain ⟨left,right,rfl,l,r⟩ := reads
    obtain ⟨lf,rt,rfl,fst,snd⟩ := picks
    obtain ⟨fn,leftOrigin⟩ := hf ok.1.2 l fst
    obtain ⟨arg,rightOrigin⟩ := hx ok.2 r snd
    rw [fill,← l.length_eq,List.take_left,List.drop_left,List.length_append,
        ← fst.length_eq,List.take_left,List.drop_left]
    have sum : Permutation.powerSum (left++right) =
        Permutation.powerSum left + Permutation.powerSum right := by
      simp [Permutation.powerSum]
    rw [sum]
    refine ⟨⟨?_,Bool.and_eq_true_iff.mpr ⟨fn.2.1,arg.2.1⟩,.seq fn.2.2 arg.2.2⟩,?_⟩
    · simp [Proof.fitsIn,ok.1.1,fn.1,arg.1]
    · simp [positions,leftOrigin,rightOrigin]

-- Source declaration positions are strictly increasing within
-- each table. The erased arguments are retained in the actual entry.
def owner : Proof → Nat
  | .localVar i => i
  | .atTy _ _ f | .atNat _ _ f _ | .atMotive _ _ f => owner f
  | _ => 0

-- Site ordinals and linear addresses use different laws. Adjacent
-- blocks make the readback order explicit and let all candidate heads
-- share their arguments, including those containing further choices.
def assemble {s : Scope} {goal i t} {h : ChoiceTape.Block Proof} {b}
    (ok : valid s goal t)
    (heads : ChoiceTape.build owner (tables t) i = some h)
    (ports : PermutationTape.build s.locals (demand t) (i+h.slots.length) = some b) :
    Block s goal i :=
  ⟨h.slots ++ b.slots,h.gates ++ b.gates,
    fun v => fill t (b.order v) (h.choices v),
    fun e => do
      let (js,es) ← positions t e
      return (← h.inputs es) ++ (← b.inputs js),by
      intro v fixed pass
      obtain ⟨ls,rs⟩ := PermutationTape.split_fixed fixed
      obtain ⟨left,right⟩ := (independent v).mp pass
      have picks := ChoiceTape.sound heads ls left
      have assigned := PermutationTape.sound ports rs right
      obtain ⟨use,origin⟩ := filled ok assigned.1 picks
      unfold Permutation.powerSum at use
      rw [Permutation.weight assigned, assigned.2.length_eq,List.length_range] at use
      refine ⟨use,?_⟩
      simp [origin,ChoiceTape.canonical heads ls left,
        PermutationTape.canonical ports rs right,PermutationTape.payload_append]⟩

-- Every legal filling of one planned tree has bounded words. These
-- cells work in any larger plan at the declared absolute offset.
theorem complete {s : Scope} {goal i t js es} {h : ChoiceTape.Block Proof} {b}
    (ok : valid s goal t)
    (heads : ChoiceTape.build owner (tables t) i = some h)
    (ports : PermutationTape.build s.locals (demand t) (i+h.slots.length) = some b)
    (reads : Permutation.Assigned s.locals (demand t) js)
    (picks : ChoiceTape.Picks (tables t) es) :
    let r := assemble ok heads ports
    ∃ full xs, r.inputs (fill t js es) = some full ∧ Binds r.slots full xs ∧
      (∀ x ∈ xs, x < 2^256) ∧
      ∀ v, Compare.Stores v i xs → Accept r.gates v ∧ r.term v = fill t js es := by
  obtain ⟨lh,xh,eh,bh,rh,ph⟩ := ChoiceTape.complete heads picks
  obtain ⟨lp,xp,ep,bp,rp,pp⟩ := PermutationTape.complete ports reads
  refine ⟨lh ++ lp,xh ++ xp,?_,PermutationTape.bind_append bh bp,
    List.forall_mem_append.mpr ⟨rh,rp⟩,?_⟩
  · simp [assemble,(filled ok reads.1 picks).2,eh,ep]
  · intro v store
    obtain ⟨first,second⟩ := (Compare.stores_append ..).mp store
    rw [bh.width] at second
    obtain ⟨left,choices⟩ := ph v first
    obtain ⟨right,order⟩ := pp v second
    exact ⟨(independent v).mpr ⟨left,right⟩,by simp [assemble,choices,order]⟩

private abbrev Work := StateT Nat Option

private def body (s : Scope) (goal : Ty) (i : Nat) : Work (Block s goal i) := do
  let t ← derive s.locals s.globals goal
  if ok : valid s goal t then
    match heads : ChoiceTape.build owner (tables t) i with
    | none => failure
    | some h =>
      match ports : PermutationTape.build s.locals (demand t) (i+h.slots.length) with
      | none => failure
      | some _ => return assemble ok heads ports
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
      fun pins ok =>
        let cert := child.sound pins ok
        ⟨closeObject cert.1,cert.2⟩⟩
  | n+1,s,.allTy b,i => do
    let child ← build n s.underType b i
    return ⟨child.slots,child.gates,fun v => .introTy (child.term v),
      fun e => match e with
        | .introTy t => child.inputs t
        | _ => none,
      fun pins ok =>
        let cert := child.sound pins ok
        ⟨closeType cert.1,cert.2⟩⟩
  | n+1,s,.allMotive b,i => do
    let child ← build n s.underMotive b i
    return ⟨child.slots,child.gates,fun v => .introMotive (child.term v),
      fun e => match e with
        | .introMotive t => child.inputs t
        | _ => none,
      fun pins ok =>
        let cert := child.sound pins ok
        ⟨closeMotive cert.1,cert.2⟩⟩
  | n+1,s,.pi q b,i => do
    if h : q ≠ .one then
      let child ← build n (s.underIndex q h) b i
      return ⟨child.slots,child.gates,fun v => .intro q (child.term v),
        fun e => match e with
          | .intro _ t => child.inputs t
          | _ => none,
        fun pins ok =>
          let cert := child.sound pins ok
          ⟨closeIndex h cert.1,cert.2⟩⟩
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

theorem replay {source inputs xs} (p : Program h)
    (ready : prepare (p.plan source) inputs = some xs)
    (ok : Record.check (p.plan source) inputs = true) :
    verify (p.declarations.map normal) (normal p.target) (p.evidence (values xs)) = true ∧
    p.tree.inputs (p.evidence (values xs)) = some inputs := by
  have bind := (prepare_iff.mp ready).1
  obtain ⟨ys,also,_,pass⟩ := check_iff.mp ok
  obtain rfl := also.unique bind
  have pinned : Pinned (values ys) 0 p.tree.slots := by
    intro j k hit
    rw [Nat.zero_add]
    apply Scalar.constant bind
    change (p.tree.slots ++ Compare.publicWords source)[j]? = some (some k)
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
  obtain ⟨⟨fits,typed,cert⟩,encoded⟩ := p.tree.sound pinned pass
  have words : PermutationTape.payload (values ys) 0 (p.plan source).slots = inputs :=
    PermutationTape.bound_words bind (fun j x hit => by simp [values,hit])
  simp only [Program.plan,Compare.publicWords,PermutationTape.payload_append,
    PermutationTape.public_payload,List.append_nil] at words
  refine ⟨?_,words ▸ encoded⟩
  have used := UseCount.sound cert
  have run := congrFun (used.run_eq .skip) []
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨p.fits,fits⟩,typed⟩,decide_eq_true run⟩

theorem transfer {source inputs xs} (p : Program h)
    (ready : prepare (p.plan source) inputs = some xs)
    (ok : Record.check (p.plan source) inputs = true) :
    verify (p.declarations.map normal) (normal p.target) (p.evidence (values xs)) = true :=
  (replay p ready ok).1

-- Under one public plan, equality of the complete reconstructed
-- proofs is exactly equality of their private words. Boundary.unique_payload
-- also fixes the compact opening of each accepted full record.
theorem unique {source left right xs ys} (p : Program h)
    (first : prepare (p.plan source) left = some xs)
    (second : prepare (p.plan source) right = some ys)
    (okLeft : Record.check (p.plan source) left = true)
    (okRight : Record.check (p.plan source) right = true) :
    p.evidence (values xs) = p.evidence (values ys) ↔ left = right := by
  constructor
  · intro same
    have a := (replay p first okLeft).2
    rw [same,(replay p second okRight).2] at a
    exact (Option.some.inj a).symm
  · rintro rfl
    rw [Option.some.inj (first.symm.trans second)]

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
#print axioms complete
#print axioms replay
#print axioms unique
#print axioms transfer
#print axioms readback
end No.PlanTree

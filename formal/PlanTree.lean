import Pattern
import CompareText
import ChoiceTape

/- A source fixes a tree of checked head bases and linear ports.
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

private theorem closeAt {s : Scope} {a b e w n}
    (body : Result (s.obj a) b e ⟨2*w+1,n+1⟩) :
    Result s (.arr .one a b) (.lam .one e) ⟨w,n⟩ := by
  refine ⟨body.1,Bool.and_eq_true_iff.mpr ⟨rfl,body.2.1⟩,?_⟩
  apply UseCount.Cert.bind
  simpa [Nat.two_mul] using body.2.2

private theorem closeObject {s : Scope} {a b e} (body : Complete (s.obj a) b e) :
    Complete s (.arr .one a b) (.lam .one e) := by
  apply closeAt
  unfold Complete at body
  rw [show (s.obj a).locals.length = s.locals.length+1 from rfl,
      Nat.pow_succ,show 2^s.locals.length*2-1 =
        2*(2^s.locals.length-1)+1 by
          have := Nat.two_pow_pos s.locals.length
          omega] at body
  exact body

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

private theorem closePair {s : Scope} {a b x y used}
    (l : Result s a x used) (r : Result s b y used) :
    Result s (.both a b) (.pair x y) used :=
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

-- Every possible root declaration of this tree must pass the test.
-- Under an application only the function can supply the root.
private def roots (p : Nat → Bool) : Tree → Bool
  | .port _ | .lam .. | .pair .. => false
  | .heads es _ => es.all fun e => p (owner e)
  | .app _ f _ => roots p f
  | .choice _ l r => roots p l && roots p r

private theorem counted {ns : List Nat} {i} (h : boundedProduct ns 1 = some i) :
    i = ChoiceTape.count ns := by
  suffices go : ∀ ys m, boundedProduct ys m = some i → i = m * ChoiceTape.count ys by
    simpa using go ns 1 h
  intro ys
  induction ys with
  | nil => simp [boundedProduct,ChoiceTape.count]
  | cons a as ih =>
    intro m got
    simp [boundedProduct,guard,Option.bind_eq_some_iff] at got
    simpa [ChoiceTape.count,Nat.mul_assoc] using ih _ got.2

open Permutation (matches_iff)

private theorem moved {supply xs : List Ty} {js} (order : List Nat)
    (h : Permutation.Matches supply xs js) :
    Permutation.Matches supply (Exchange.move order xs) (Exchange.move order js) := by
  rw [matches_iff,← Exchange.move_map,← Exchange.move_map,matches_iff.mp h]

private theorem inserted {js : List Nat} {j} (bound : j ≤ js.length) :
    ((js.map Nat.succ).insertIdx j 0).idxOf? 0 = some j := by
  induction js generalizing j with
  | nil =>
    have : j = 0 := by simpa using bound
    subst j
    rfl
  | cons a js ih =>
    cases j with
    | zero => simp [List.idxOf?_cons]
    | succ j =>
      have := ih (Nat.le_of_succ_le_succ bound)
      simp [List.idxOf?_cons,this]

-- The body may use a strict subset of the ambient context. Independent
-- of any other demands, its one local read contributes the new low bit.
theorem entered {supply : List Ty} {c : Binding} {js j}
    (reads : Permutation.Matches supply c.captures js) (slot : j ≤ c.extra) :
    Permutation.Matches (c.domain :: supply)
      (Exchange.move c.order (c.domain::c.captures)) (c.enter j js) ∧
    c.leave (c.enter j js) = some (js,j) ∧
    Permutation.powerSum (c.enter j js) = 2 * Permutation.powerSum js + 1 ∧
    (c.enter j js).length = js.length+1 ∧ (js.Nodup → (c.enter j js).Nodup) := by
  have inside : j ≤ js.length := by
    rw [reads.length_eq]
    simp only [Binding.captures,List.length_append,List.length_replicate]
    omega
  have moved := Exchange.perm c.order ((js.map Nat.succ).insertIdx j 0)
  have order := moved.symm.trans (List.perm_insertIdx 0 _ (by simpa using inside))
  refine ⟨PlanTree.moved c.order (reads.bind slot),?_,?_,?_,?_⟩
  · simp [Binding.enter,Binding.leave,inserted inside,guard,slot,List.eraseIdx_insertIdx_self,
      Function.comp_def]
  · rw [Binding.enter,Permutation.sum_perm order]
    change 2^0 + Permutation.powerSum (js.map Nat.succ) = _
    rw [Permutation.powerSum_succ,Nat.pow_zero,Nat.add_comm]
  · simpa using order.length_eq
  · intro nd
    apply order.symm.nodup
    refine List.nodup_cons.mpr ⟨by simp,?_⟩
    rw [List.Nodup,List.pairwise_map]
    exact nd.imp (fun ne eq => ne (Nat.succ.inj eq))

-- Application nodes visit the shared arguments in the first head's order.
-- At the head, move whole subderivations into declaration order. The
-- ordinal already determines this exchange, so no extra cells are needed.
private abbrev Arg := Ty × Proof

private def applyArgs : List Arg → Proof → Proof
  | [], e => e
  | (a,x)::xs, e => applyArgs xs (.app .one a e x)

@[simp] private theorem apply_owner (args : List Arg) (e : Proof) :
    owner (applyArgs args e) = owner e := by
  induction args generalizing e with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨a,x⟩ := a
    rw [applyArgs,ih,owner]

private def peel : Nat → Proof → List Arg → Option (Proof × List Arg)
  | 0, e, xs => some (e,xs)
  | n+1, .app .one a f x, xs => peel n f ((a,x)::xs)
  | _,_,_ => none

private theorem peel_apply (args : List Arg) (e : Proof) (rest : List Arg) (n : Nat) :
    peel (args.length+n) (applyArgs args e) rest = peel n e (args ++ rest) := by
  induction args generalizing e n with
  | nil => simp [applyArgs]
  | cons a xs ih =>
    obtain ⟨a,x⟩ := a
    rw [List.length_cons,Nat.succ_add,← Nat.add_succ,applyArgs,ih,peel]
    rfl

private def fillWith : Tree → List Nat → List Nat → List Arg → Proof
  | .port _,js,_,_ => .localVar (js.headD 0)
  | .lam c t,js,es,_ =>
    .lam .one (fillWith t (c.enter (es.headD 0) js) es.tail [])
  | .heads hs orders,_,es,args =>
    let e := hs[es.headD 0]?.getD (.localVar 0)
    applyArgs (Exchange.move (orders.getD (owner e) []) args) e
  | .app a f x,js,es,args =>
    let y := fillWith x (js.drop (demand f).length) (es.drop (bases f).length) []
    fillWith f (js.take (demand f).length) (es.take (bases f).length) ((a,y)::args)
  | .pair order sizes l r,js,es,_ =>
    let ys := Relative.select (demand r) (Exchange.move order js) (es.take sizes.length)
    let choices := es.drop sizes.length
    .pair (fillWith l js (choices.take (bases l).length) [])
      (fillWith r ys (choices.drop (bases l).length) [])
  | .choice b l r,js,es,_ =>
    let k := es.headD 0
    if k < b.left then fillWith l js (ChoiceTape.unpack (bases l) k) []
    else fillWith r (Exchange.move b.order js) (ChoiceTape.unpack (bases r) (k-b.left)) []

def fill (t : Tree) (js es : List Nat) := fillWith t js es []

-- Undo exactly the selected order before following nested choices.
-- A head includes its specialized erased arguments, even when two
-- heads offer the same type and use the same argument addresses.
private def positionsWith : Tree → Proof → Nat → Option (List Arg × List Nat × List Nat)
  | .port _,.localVar i,0 => some ([],[i],[])
  | .lam c t,.lam .one e,0 => do
    let (_,xs,es) ← positionsWith t e 0
    let (js,j) ← c.leave xs
    return ([],js,j::es)
  | .heads hs orders,e,n => do
    let (f,args) ← peel n e []
    let j ← hs.idxOf? f
    return (Exchange.undo (orders.getD (owner f) []) args,[],[j])
  | .app _ f x,e,n => do
    let ((_,y)::args,js,es) ← positionsWith f e (n+1) | failure
    let (_,ks,fs) ← positionsWith x y 0
    return (args,js++ks,es++fs)
  | .pair order _ l r,.pair x y,0 => do
    let (_,js,ls) ← positionsWith l x 0
    let (_,ys,rs) ← positionsWith r y 0
    let digits ← Relative.rank (demand r) (Exchange.move order js) ys
    return ([],js,digits ++ (ls ++ rs))
  | .choice b l r,e,0 => do
    if b.first.contains (owner e) then
      let (_,js,es) ← positionsWith l e 0
      return ([],js,[ChoiceTape.pack (bases l) es])
    else
      let (_,js,es) ← positionsWith r e 0
      return ([],Exchange.undo b.order js,[b.left + ChoiceTape.pack (bases r) es])
  | _,_,_ => none

def positions (t : Tree) (e : Proof) := (positionsWith t e 0).map Prod.snd

private def domains (xs : List Ty) (goal : Ty) := xs.foldr (arrow .one) goal

-- Check each fully specialized head in its declared order. Port leaves
-- cannot take pending arguments. All head leaves use no linear resource.
private def validAt (s : Scope) (goal : Ty) : Tree → List Ty → Bool
  | .port a, args => args.isEmpty && decide (a = goal)
  | .lam c t,args =>
    match goal with
    | .arr .one a b => decide (
      args = [] ∧ c.domain = a ∧ a ∉ c.rest ∧
      Exchange.move c.order (a::c.captures) = demand t ∧ validAt (s.obj a) b t [] = true)
    | _ => false
  | .heads es orders, args => ChoiceTape.ordered owner es && es.all fun e =>
    e.fitsIn s.motives s.types s.indices &&
    Index.check s.context (domains (Exchange.move (orders.getD (owner e) []) args) goal) e &&
    decide (Usage.run (e.flow s.grades) [] = some [])
  | .app a f x, args => a.fitsIn s.motives s.types s.indices &&
    validAt s goal f (a::args) && validAt s a x []
  | .pair order sizes l r,args =>
    match goal with
    | .both a b => decide (
      args = [] ∧ sizes = Relative.bases (demand r) ∧
      Exchange.move order (demand l) = demand r ∧
      validAt s a l [] = true ∧ validAt s b r [] = true)
    | _ => false
  | .choice b l r, args => decide (
    args = [] ∧ validAt s goal l [] = true ∧ validAt s goal r [] = true ∧
    roots b.first.contains l = true ∧ roots (fun j => !b.first.contains j) r = true ∧
    Exchange.move b.order (demand l) = demand r ∧
    boundedProduct (bases l) 1 = some b.left ∧ boundedProduct (bases r) 1 = some b.right)

def valid (s : Scope) (goal : Ty) (t : Tree) := validAt s goal t []

private structure Operand (s : Scope) where
  arg : Arg
  weight : Nat
  count : Nat
  fits : arg.1.fitsIn s.motives s.types s.indices
  checked : Result s arg.1 arg.2 ⟨weight,count⟩

private def Operand.ty (a : Operand s) := a.arg.1

private theorem apply_ok {s goal e w c} (args : List (Operand s))
    (fn : Result s (domains (args.map Operand.ty) goal) e ⟨w,c⟩) :
    Result s goal (applyArgs (args.map Operand.arg) e)
      ⟨w + (args.map Operand.weight).sum,c + (args.map Operand.count).sum⟩ := by
  induction args generalizing e w c with
  | nil => simpa [domains,applyArgs] using fn
  | cons x xs ih =>
    have step : Result s (domains (xs.map Operand.ty) goal) (.app .one x.ty e x.arg.2)
        ⟨w+x.weight,c+x.count⟩ := by
      refine ⟨?_,Bool.and_eq_true_iff.mpr ⟨fn.2.1,x.checked.2.1⟩,.seq fn.2.2 x.checked.2.2⟩
      simp [Proof.fitsIn,Operand.ty,x.fits,fn.1,x.checked.1]
    simpa [applyArgs,Operand.ty,Nat.add_assoc] using ih step

private theorem sum_eq {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

private theorem filledWith {s goal t js es} (args : List (Operand s))
    (ok : validAt s goal t (args.map Operand.ty))
    (reads : Permutation.Matches s.locals (demand t) js)
    (distinct : js.Nodup) (picks : ChoiceTape.Within (bases t) es) :
    let e := fillWith t js es (args.map Operand.arg)
    Result s goal e
      ⟨Permutation.powerSum js + (args.map Operand.weight).sum,
        js.length + (args.map Operand.count).sum⟩ ∧
    positionsWith t e args.length = some (args.map Operand.arg,js,es) ∧
    ∀ p, roots p t = true → p (owner e) = true := by
  induction t generalizing s goal js es args with
  | port a =>
    simp only [validAt,Bool.and_eq_true,List.isEmpty_iff,List.map_eq_nil_iff,
      decide_eq_true_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    cases picks
    cases reads with
    | cons hit rest =>
      cases rest
      exact ⟨by simpa [fillWith,Permutation.powerSum] using port (s:=s) hit,rfl,by simp [roots]⟩
  | lam c t ih =>
    cases goal <;> try contradiction
    rename_i q a b
    cases q <;> try contradiction
    simp only [validAt,decide_eq_true_eq] at ok
    obtain ⟨empty,rfl,_,order,valid⟩ := ok
    have := List.map_eq_nil_iff.mp empty
    subst args
    cases picks with
    | cons pos more =>
      obtain ⟨hit,undo,weight,len,fresh⟩ := entered (c:=c) reads (Nat.le_of_lt_succ pos)
      rw [order] at hit
      obtain ⟨body,origin,_⟩ := ih (s:=s.obj c.domain) (goal:=b) [] valid hit (fresh distinct) more
      simp only [List.map_nil,List.length_nil,List.sum_nil,Nat.add_zero,weight,len] at body origin
      refine ⟨?_,?_,by simp [roots]⟩
      · simpa [fillWith] using closeAt body
      · simp [fillWith,positionsWith,origin,undo]
  | heads candidates orders =>
    cases reads
    cases picks with
    | cons inside rest =>
      cases rest
      rename_i j
      have hit := List.getElem?_eq_getElem inside
      let e := candidates[j]
      have mem : e ∈ candidates := List.getElem_mem inside
      obtain ⟨ord,terms⟩ := Bool.and_eq_true_iff.mp ok
      have nd : candidates.Nodup :=
        (ChoiceTape.sorted ord).imp (fun h eq => (Nat.ne_of_lt h) (congrArg owner eq))
      have rank : candidates.idxOf? e = some j := ChoiceTape.rank nd hit
      have term := List.all_eq_true.mp terms _ mem
      simp only [Bool.and_eq_true,decide_eq_true_eq] at term
      let ns := orders.getD (owner e) []
      have reordered := Exchange.perm ns args
      rw [Exchange.move_map] at term
      have assembled := apply_ok (Exchange.move ns args) (fixed term.1.1 term.1.2 term.2)
      simp only [fillWith,List.headD_cons,hit,Option.getD_some]
      rw [Exchange.move_map]
      constructor
      · rw [sum_eq (reordered.map Operand.weight),sum_eq (reordered.map Operand.count)]
        exact assembled
      · refine ⟨?_,fun p h => by rw [apply_owner]; exact List.all_eq_true.mp h _ mem⟩
        have len : (Exchange.move ns args |>.map Operand.arg).length = args.length := by
          rw [List.length_map,reordered.length_eq]
        have read := peel_apply ((Exchange.move ns args).map Operand.arg) e [] 0
        rw [len,Nat.add_zero,List.append_nil,peel] at read
        dsimp only [ns,e] at read rank
        simp only [positionsWith,read]
        simp [← Exchange.move_map,rank]
  | app d f x hf hx =>
    simp only [validAt,Bool.and_eq_true] at ok
    rw [demand,Permutation.Matches.append_iff] at reads
    rw [bases,ChoiceTape.Within.append_iff] at picks
    obtain ⟨left,right,rfl,l,r⟩ := reads
    obtain ⟨lf,rt,rfl,fst,snd⟩ := picks
    obtain ⟨arg,rightOrigin,_⟩ := hx (goal:=d) [] ok.2 r
      (distinct.sublist (List.sublist_append_right _ _)) snd
    let next : Operand s :=
      ⟨(d,fillWith x right rt []),Permutation.powerSum right,right.length,ok.1.1,arg⟩
    obtain ⟨fn,leftOrigin,source⟩ := hf (next::args) ok.1.2 l
      (distinct.sublist (List.sublist_append_left _ _)) fst
    dsimp only [fillWith]
    rw [← l.length_eq,List.take_left,List.drop_left,List.length_append,
        ← fst.length_eq,List.take_left,List.drop_left]
    constructor
    · simpa [next,Permutation.powerSum,Nat.add_assoc] using fn
    · refine ⟨?_,source⟩
      simp [next] at leftOrigin
      simp at rightOrigin
      simp [positionsWith,leftOrigin,rightOrigin]
  | pair order sizes l r hl hr =>
    cases goal <;> try contradiction
    rename_i a b
    simp only [validAt,decide_eq_true_eq,List.map_eq_nil_iff] at ok
    obtain ⟨rfl,rfl,reorder,validL,validR⟩ := ok
    rw [bases,ChoiceTape.Within.append_iff] at picks
    obtain ⟨digits,both,rfl,selected,branches⟩ := picks
    obtain ⟨ls,rs,rfl,lp,rp⟩ := ChoiceTape.Within.append_iff.mp branches
    have start : Permutation.Matches s.locals (demand r) (Exchange.move order js) :=
      reorder ▸ moved order reads
    have ex := Exchange.perm order js
    obtain ⟨mt,step,back⟩ := Relative.run start (ex.nodup distinct) selected
    have same := ex.trans step
    obtain ⟨left,origL,_⟩ := hl [] validL reads distinct lp
    obtain ⟨right,origR,_⟩ := hr [] validR mt (same.nodup distinct) rp
    simp only [List.map_nil,List.length_nil,List.sum_nil,Nat.add_zero] at left right origL origR
    simp only [fillWith,List.map_nil,List.length_nil,List.sum_nil,Nat.add_zero,
      ← selected.length_eq,List.take_left,List.drop_left,← lp.length_eq]
    rw [← Permutation.sum_perm same,← same.length_eq] at right
    refine ⟨closePair left right,?_,by simp [roots]⟩
    simp [positionsWith,origL,origR,back]

  | choice b l r hl hr =>
    rw [validAt,decide_eq_true_eq] at ok
    obtain ⟨empty,validL,validR,ownerL,ownerR,order,sizesL,sizesR⟩ := ok
    have leftCount := counted sizesL
    have rightCount := counted sizesR
    have := List.map_eq_nil_iff.mp empty
    subst args
    cases picks with
    | cons inside rest =>
      cases rest
      rename_i j
      dsimp only [fillWith,List.headD,List.map,List.length]
      split
      next left =>
        obtain ⟨range,back⟩ := ChoiceTape.pack_unpack (show j < ChoiceTape.count (bases l) by omega)
        obtain ⟨result,origin,source⟩ := hl [] validL reads distinct range
        have tag := source _ ownerL
        simp only [List.map_nil,List.length_nil] at origin tag source result
        refine ⟨result,?_,fun p h => source p (Bool.and_eq_true_iff.mp h).1⟩
        simp only [positionsWith,tag,if_true,origin]
        simp [back]
      next right =>
        have lt : j-b.left < ChoiceTape.count (bases r) := by omega
        obtain ⟨range,back⟩ := ChoiceTape.pack_unpack lt
        have mt : Permutation.Matches s.locals (demand r) (Exchange.move b.order js) :=
          order ▸ moved b.order reads
        obtain ⟨result,origin,source⟩ := hr [] validR mt
          ((Exchange.perm b.order js).nodup distinct) range
        have tag := source _ ownerR
        simp only [List.map_nil,List.length_nil,Bool.not_eq_true'] at origin tag source result
        refine ⟨?_,?_,fun p h => source p (Bool.and_eq_true_iff.mp h).2⟩
        · rw [Permutation.sum_perm (Exchange.perm b.order js),
            (Exchange.perm b.order js).length_eq]
          exact result
        · simp only [positionsWith,tag,Bool.false_eq_true,if_false,origin]
          simp [back,Nat.add_sub_of_le (Nat.le_of_not_lt right)]

-- Correctness and a left inverse. Different head or address choices
-- cannot yield the same proof at this tree.
theorem filled {s goal t js es}
    (ok : valid s goal t) (reads : Permutation.Matches s.locals (demand t) js)
    (distinct : js.Nodup) (picks : ChoiceTape.Within (bases t) es) :
    Result s goal (fill t js es) ⟨Permutation.powerSum js,js.length⟩ ∧
    positions t (fill t js es) = some (js,es) := by
  obtain ⟨term,hit,_⟩ := filledWith (s:=s) (t:=t) (goal:=goal) [] ok reads distinct picks
  simp at hit
  exact ⟨by simpa [fill] using term, by simp [positions,fill,hit]⟩

-- The shared leaf permutation represents exactly the union of branch
-- fillings. No choice of heads in a discarded subtree is recorded.
def Represents (s : Scope) (t : Tree) (e : Proof) :=
  ∃ js es, Permutation.Assigned s.locals (demand t) js ∧
    ChoiceTape.Within (bases t) es ∧ e = fill t js es

private theorem assigned_iff {supply xs ys : List Ty} {js order}
    (ok : Exchange.move order xs = ys) :
    Permutation.Assigned supply xs js ↔
      Permutation.Assigned supply ys (Exchange.move order js) := by
  subst ys
  have perm := Exchange.perm order js
  constructor
  · exact fun h => ⟨moved order h.1,perm.symm.trans h.2⟩
  · rintro ⟨matched,all⟩
    rw [matches_iff,← Exchange.move_map,← Exchange.move_map] at matched
    have same := congrArg (Exchange.undo order) matched
    simp only [Exchange.undo_move] at same
    exact ⟨matches_iff.mpr same,perm.trans all⟩

-- A complete assignment below a lambda has one local at a uniquely
-- determined occurrence of its domain. All other addresses are captures.
theorem binding_iff {s c t b e} (ok : valid s (.arr .one c.domain b) (.lam c t)) :
    Represents s (.lam c t) (.lam .one e) ↔ Represents (s.obj c.domain) t e := by
  simp only [valid,validAt,decide_eq_true_eq] at ok
  obtain ⟨_,_,other,order,_⟩ := ok
  constructor
  · rintro ⟨js,es,reads,picks,eq⟩
    cases picks with
    | cons pos more =>
      rename_i j es
      have entered := (assigned_iff order).mp
        ((Permutation.bind_iff other).mpr ⟨j,js,Nat.le_of_lt_succ pos,reads,rfl⟩)
      exact ⟨_,_,entered,more,by simpa [fill,fillWith,Binding.enter] using eq⟩
  · rintro ⟨ks,es,reads,picks,rfl⟩
    have mapped : Permutation.Assigned (c.domain::s.locals)
        (c.domain::c.captures) (Exchange.undo c.order ks) :=
      (assigned_iff order).mpr (by simpa using reads)
    obtain ⟨j,js,slot,outer,inv⟩ := (Permutation.bind_iff other).mp mapped
    refine ⟨js,j::es,outer,.cons (Nat.lt_succ_of_le slot) picks,?_⟩
    simp [fill,fillWith,Binding.enter,← inv]

-- The list records only the resources captured by this subtree. Its
-- siblings and enclosing lambdas may account for other ambient slots.
def Captures (s : Scope) (t : Tree) (e : Proof) (js : List Nat) :=
  Permutation.Matches s.locals (demand t) js ∧ js.Nodup ∧
    ∃ es, ChoiceTape.Within (bases t) es ∧ e = fill t js es

-- The right arm may rearrange the same addresses in every type-correct
-- order. Even a sibling with the same types cannot supply a fresh address.
theorem pair_iff {s a b order sizes l r x y js}
    (ok : valid s (.both a b) (.pair order sizes l r)) :
    Captures s (.pair order sizes l r) (.pair x y) js ↔
      Captures s l x js ∧ ∃ ys, js.Perm ys ∧ Captures s r y ys := by
  simp only [valid,validAt,decide_eq_true_eq] at ok
  obtain ⟨_,rfl,reorder,_,_⟩ := ok
  have ex := Exchange.perm order js
  have start (h : Permutation.Matches s.locals (demand l) js) :
      Permutation.Matches s.locals (demand r) (Exchange.move order js) :=
    reorder ▸ moved order h
  constructor
  · rintro ⟨reads,nd,es,picks,eq⟩
    rw [bases,ChoiceTape.Within.append_iff] at picks
    obtain ⟨digits,both,rfl,selected,branches⟩ := picks
    obtain ⟨ls,rs,rfl,lp,rp⟩ := ChoiceTape.Within.append_iff.mp branches
    obtain ⟨mt,step,_⟩ := Relative.run (start reads) (ex.nodup nd) selected
    have same := ex.trans step
    simp only [fill,fillWith,← selected.length_eq,List.take_left,List.drop_left,
      ← lp.length_eq,Proof.pair.injEq] at eq
    exact ⟨⟨reads,nd,ls,lp,eq.1⟩,_,same,mt,same.nodup nd,rs,rp,eq.2⟩
  · rintro ⟨⟨reads,nd,ls,lp,rfl⟩,ys,same,mt,_,rs,rp,rfl⟩
    obtain ⟨digits,selected,hit⟩ :=
      Relative.complete (start reads) mt (ex.nodup nd) (ex.symm.trans same)
    refine ⟨reads,nd,digits++(ls++rs),selected.append (lp.append rp),?_⟩
    simp only [fill,fillWith,← selected.length_eq,List.take_left,List.drop_left,
      ← lp.length_eq,hit]

theorem choice_iff {s goal b l r e} (ok : valid s goal (.choice b l r)) :
    Represents s (.choice b l r) e ↔ Represents s l e ∨ Represents s r e := by
  rw [valid,validAt,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,_,_,order,sizesL,sizesR⟩ := ok
  have leftCount := counted sizesL
  have rightCount := counted sizesR
  constructor
  · rintro ⟨js,es,reads,picks,rfl⟩
    cases picks with
    | cons inside rest =>
      cases rest
      rename_i j
      by_cases h : j < b.left
      · have lt : j < ChoiceTape.count (bases l) := by omega
        exact .inl ⟨js,_,reads,(ChoiceTape.pack_unpack lt).1,by simp [fill,fillWith,h]⟩
      · have lt : j-b.left < ChoiceTape.count (bases r) := by omega
        exact .inr ⟨_,_,(assigned_iff order).mp reads,
          (ChoiceTape.pack_unpack lt).1,by simp [fill,fillWith,h]⟩
  · rintro (⟨js,es,reads,picks,rfl⟩|⟨js,es,reads,picks,rfl⟩)
    · obtain ⟨bound,back⟩ := ChoiceTape.unpack_pack picks
      have lt : ChoiceTape.pack (bases l) es < b.left := by omega
      exact ⟨js,[ChoiceTape.pack (bases l) es],reads,.cons (by omega) .nil,
        by simp [fill,fillWith,lt,back]⟩
    · obtain ⟨bound,back⟩ := ChoiceTape.unpack_pack picks
      have inv : Permutation.Assigned s.locals (demand l) (Exchange.undo b.order js) :=
        (assigned_iff order).mpr (by simpa using reads)
      exact ⟨_,[b.left + ChoiceTape.pack (bases r) es],inv,.cons (by omega) .nil,
        by simp [fill,fillWith,back,Nat.not_lt_of_ge (Nat.le_add_right _ _)]⟩

-- Site ordinals and linear addresses use different laws. Adjacent
-- blocks make the readback order explicit and let all candidate heads
-- share their arguments, including those containing further choices.
def assemble {s : Scope} {goal i t} {h : ChoiceTape.Block} {b}
    (ok : valid s goal t)
    (heads : ChoiceTape.build (bases t) i = some h)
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
      obtain ⟨use,origin⟩ := filled ok assigned.1
        (assigned.2.symm.nodup List.nodup_range) picks
      unfold Permutation.powerSum at use
      rw [Permutation.weight assigned, assigned.2.length_eq,List.length_range] at use
      refine ⟨use,?_⟩
      simp [origin,ChoiceTape.canonical heads ls left,
        PermutationTape.canonical ports rs right,PermutationTape.payload_append]⟩

-- Every legal filling of one planned tree has bounded words. These
-- cells work in any larger plan at the declared absolute offset.
theorem complete {s : Scope} {goal i t js es} {h : ChoiceTape.Block} {b}
    (ok : valid s goal t)
    (heads : ChoiceTape.build (bases t) i = some h)
    (ports : PermutationTape.build s.locals (demand t) (i+h.slots.length) = some b)
    (reads : Permutation.Assigned s.locals (demand t) js)
    (picks : ChoiceTape.Within (bases t) es) :
    let r := assemble ok heads ports
    ∃ full xs, r.inputs (fill t js es) = some full ∧ Binds r.slots full xs ∧
      (∀ x ∈ xs, x < 2^256) ∧
      ∀ v, Compare.Stores v i xs → Accept r.gates v ∧ r.term v = fill t js es := by
  obtain ⟨lh,xh,eh,bh,rh,ph⟩ := ChoiceTape.complete heads picks
  obtain ⟨lp,xp,ep,bp,rp,pp⟩ := PermutationTape.complete ports reads
  refine ⟨lh ++ lp,xh ++ xp,?_,PermutationTape.bind_append bh bp,
    List.forall_mem_append.mpr ⟨rh,rp⟩,?_⟩
  · simp [assemble,(filled ok reads.1 (reads.2.symm.nodup List.nodup_range) picks).2,eh,ep]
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
    match heads : ChoiceTape.build (bases t) i with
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

#print axioms filled
#print axioms entered
#print axioms binding_iff
#print axioms pair_iff
#print axioms choice_iff
#print axioms complete
#print axioms replay
#print axioms unique
#print axioms transfer
end No.PlanTree

import ProofHead
import ClaimVisit

/- Visit the ground family while checking decide. Matching and key
   visits are separate. Every operand of every comparison is forced,
   even if a prior conjunct was false. -/
namespace No.ProofVisit
open SignedText WordPool ClaimBindings AnswerPhases ReplayTrace

structure Labels where
  check : Nat
  reduce : Nat
  rewrite : Nat

-- Decision::Both normalizes both children before recursing on either.
-- The parser associates to the left, so all these head descents occur
-- before the first operand is forced. Visit the last comparison first.
def children : List Atom → Nat
  | [] | [_] => 0
  | r::l::xs =>
    (if xs.isEmpty then ProofHead.atomic l else 1) + ProofHead.atomic r + children (l::xs)

inductive Action where
  | fixed (steps : Nat)
  | argument (index : Nat)

private def operand : Operand → List Action
  | .arg i _ => [.argument i]
  | .lit .. => [.fixed 1]
  | .widen x => .fixed 2 :: operand x
  | .bin _ _ x y => .fixed 3 :: (operand x ++ operand y)

-- The negation case of Decision reads its child again. Its successful
-- scalar child is a closed comparison, never another negation.
private def test (t : Atom) :=
  (if t.negated then [.fixed 3] else []) ++ operand t.lhs ++ operand t.rhs

private def body (d : Application) :=
  Action.fixed (children d.family.atoms.toList.reverse) :: d.family.atoms.toList.flatMap test

private def instruction : Action → Instruction
  | .fixed k => ⟨k+2,.fixed⟩
  | .argument i => ⟨1,.field (addr i)⟩

private def instructions (d : Application) : List Instruction :=
  ⟨0,.fixed⟩ :: (body d).map instruction

private def calls (d : Application) (m : Labels) : Nat → Visit → List Nat
  | 0,.fixed => m.check :: ProofHead.target d.family m.reduce m.rewrite
  | 1,.application _ | 1,.ofNat _ | 1,.numeral _ => [m.reduce]
  | k+2,.fixed => List.replicate k m.reduce
  | _,_ => []

def shape (d : Application) (m : Labels) (s : Shape) : Shape :=
  { s with
    proofCheck := instructions d
    sites := fun p => if p = .proofCheck then calls d m else s.sites p }

private def event (d : Application) : Action → Step
  | .fixed k => ⟨.proofCheck,k+2,[]⟩
  | .argument i => scalar d .proofCheck i

private def initial : Step := ⟨.proofCheck,0,[]⟩

def code (d : Application) := initial :: (body d).map (event d)

private def Scoped (n : Nat) : Action → Prop
  | .fixed _ => True
  | .argument i => i < n

private theorem terms_ok {n} {t : Operand} (ok : Expr.Scoped n t.erase) : ∀ a ∈ operand t, Scoped n a := by
  induction t with
  | arg i k => simp [operand,Scoped]; exact ok
  | lit => simp [operand,Scoped]
  | widen _ ih => exact List.forall_mem_cons.mpr ⟨trivial,ih ok⟩
  | bin _ _ _ _ l r =>
    exact List.forall_mem_cons.mpr ⟨trivial,List.forall_mem_append.mpr ⟨l ok.1,r ok.2⟩⟩

variable {d : Application} {source : String} {all : Bool}

private theorem body_scoped (parsed : Application.parse source all = some d) :
    ∀ a ∈ body d, Scoped d.arity a := by
  refine List.forall_mem_cons.mpr ⟨trivial,?_⟩
  intro a mem
  obtain ⟨t,hit,atT⟩ := List.mem_flatMap.mp mem
  obtain ⟨left,right⟩ := declaration_scoped (Application.legal parsed).1 _
    (Array.mem_toList_iff.mp hit)
  rw [test] at atT
  rcases List.mem_append.mp atT with front|last
  · rcases List.mem_append.mp front with first|middle
    · split at first <;> simp at first
      subst a;trivial
    · exact terms_ok left _ middle
  · exact terms_ok right _ last

private theorem resolved {a} (valid : Scoped d.arity a) :
    resolve (scope d) .proofCheck (instruction a) = some (event d a) := by
  cases a with
  | fixed => rfl
  | argument i =>
    have limit : i < d.family.sorts.size := valid
    simp [instruction,event,addr,resolve,scope,Ref.read,Ref.slot,guard,scalar,literalSort,
      limit,show i+1 ≤ d.family.sorts.size from limit]

private theorem sequence {as : List Action} (ok : ∀ a ∈ as, Scoped d.arity a) :
    (as.map instruction).mapM (resolve (scope d) .proofCheck) = some (as.map (event d)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp ok
    simp [List.mapM_cons,resolved here,ih rest]

theorem prepared (parsed : Application.parse source all = some d) (m : Labels) (base : Shape) :
    (shape d m base).proofCheck.mapM (resolve (scope d) .proofCheck) = some (code d) := by
  rw [shape]
  dsimp only
  rw [instructions,List.mapM_cons,sequence (body_scoped parsed)]
  rfl

private def cost (d : Application) (vs : Array Int) : Action → Nat
  | .fixed k => k
  | .argument i => reductions d .proofCheck i vs

private def charge (d : Application) (vs : Array Int) (as : List Action) :=
  (as.map (cost d vs)).sum

private theorem concat (d vs xs ys) :
    charge d vs (xs ++ ys) = charge d vs xs + charge d vs ys := by
  simp [charge]

private theorem enter (d : Application) (vs : Array Int) (m : Labels) (base : Shape) :
    trace (sites (shape d m base)) [initial] vs =
      (m.check :: ProofHead.target d.family m.reduce m.rewrite).map (.proofCheck,·) := by
  change (((m.check :: ProofHead.target d.family m.reduce m.rewrite) ++ []).map
    (fun i => (Phase.proofCheck,i))) ++ [] = _
  simp

private theorem one (d : Application) (vs : Array Int) (m : Labels) (base : Shape) (a : Action) :
    trace (sites (shape d m base)) [event d a] vs =
      List.replicate (cost d vs a) (.proofCheck,m.reduce) := by
  cases a with
  | fixed n =>
    change (((List.replicate n m.reduce) ++ []).map (fun i => (Phase.proofCheck,i))) ++ [] =
      List.replicate n _
    simp
  | argument i =>
    rw [event,scalar,trace_field]
    by_cases n : d.family.sorts[i]?.getD false = true <;>
      by_cases negative : vs[i]?.getD 0 < 0 <;>
      simp [sites,shape,calls,cost,addr,Ref.slot,literalSort,n,negative,
        elaborate,walk,reductions] <;> rfl

private theorem charged (d : Application) (vs : Array Int) (m : Labels) (base : Shape)
    (as : List Action) :
    trace (sites (shape d m base)) (as.map (event d)) vs =
      List.replicate (charge d vs as) (.proofCheck,m.reduce) := by
  induction as with
  | nil => simp [charge,trace]
  | cons a as ih =>
    rw [List.map_cons,← List.singleton_append,trace_append,one,ih,List.replicate_append_replicate]
    simp [charge]

def word (d : Application) (vs : Array Int) (m : Labels) :=
  m.check :: ProofHead.target d.family m.reduce m.rewrite ++
    List.replicate (charge d vs (body d)) m.reduce

theorem charged_word (d vs m base) :
    trace (sites (shape d m base)) (code d) vs = (word d vs m).map (.proofCheck,·) := by
  rw [code,← List.singleton_append,trace_append,enter,charged]
  simp [word]

theorem segment {m base p} (parsed : Application.parse source all = some d)
    (compiled : compile d (shape d m base) = some p) (vs labels) :
    ∃ earlier, ComputedReplay.ticks (shape d m base) p vs labels =
      earlier ++ (word d vs m).map (.proofCheck,·) ++
        trace (sites (shape d m base)) (keyCode d) vs := by
  have resolved := prepared parsed m base
  simp only [AnswerPhases.compile,resolved,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at compiled
  obtain ⟨ce,_,cc,_,pe,_,pc,rfl,b,_,rfl⟩ := compiled
  rw [ComputedReplay.ticks]
  dsimp only
  simp only [trace_append,charged_word]
  simp only [← List.append_assoc]
  exact ⟨_,rfl⟩

theorem paid {m base p} (parsed : Application.parse source all = some d)
    (compiled : compile d (shape d m base) = some p) (vs labels fuel) :
    let whole := ComputedReplay.ticks (shape d m base) p vs labels
    let proof := (word d vs m).map (.proofCheck,·)
    let start := whole.length - ClaimKey.keyCost (shape d m base) d vs - proof.length
    ((whole.take fuel).drop start).take proof.length = proof.take (fuel-start) := by
  obtain ⟨prior,eq⟩ := segment parsed compiled vs labels
  simp only [ClaimKey.keyCost,eq,List.length_append,Nat.add_sub_cancel]
  rw [List.append_assoc,List.drop_take,List.drop_left,List.take_take,Nat.min_comm,← List.take_take,List.take_left]

-- Quote the typed literal read from the current pool. A missing
-- argument leaves a bare primitive that cannot yield a scalar.
private def quoteWord (x : ClaimBindings.Head) (z : Int) : FamilyRewrite.Closed :=
  match x with
  | .nat _ => ⟨.head (.literal z true),rfl⟩
  | .integer _ => ⟨.head (.literal z false),rfl⟩
  | .cast _ => ⟨.binary .app (.head .ofNat) (.head (.literal z true)),rfl⟩

def arguments (d : Application) (pool : Pool) (ws : Array Word) (i : Nat) :
    FamilyRewrite.Closed :=
  ((do
    let x ← ClaimKey.atSlot pool d ws i
    let y ← LiteralSpine.read pool x
    return quoteWord x y.value) : Option FamilyRewrite.Closed).getD ⟨.head .ofNat,rfl⟩

-- Evaluate only the normalized scalar syntax. A binary primitive
-- descends through both applications and the primitive itself, then
-- forces both operands. The result is returned without a new descent.
open FamilyRewrite (Term)

def force : Term → Option (Int × Bool × Nat)
  | .head (.literal z n) => some (z,n,1)
  | .binary .app (.head .ofNat) x => do
    let (z,true,cost) ← force x | none
    return (z,false,2+cost)
  | .binary .app (.binary .app (.head (.operation op n)) x) y => do
    let (l,m,a) ← force x
    let (r,k,b) ← force y
    guard (m = n ∧ k = n ∧ (n = true → op ≠ .sub))
    return (op.eval l r,n,3+(a+b))
  | _ => none

-- Kernel::decision starts with the head exposed. Each branch of a
-- conjunction must decide, even when the left answer is false.
def decideTree : Term → Option (Bool × Nat)
  | .binary .app (.binary .app (.head (.test lt n)) x) y => do
    let (l,m,a) ← force x
    let (r,k,b) ← force y
    guard (m = n ∧ k = n)
    return (decide (if lt then l < r else l ≠ r),a+b)
  | .unary .neg child => do
    let next ← ProofHead.descend child
    let (answer,visits) ← decideTree child
    return (!answer,next+visits)
  | .binary .both x y => do
    let l ← ProofHead.descend x
    let r ← ProofHead.descend y
    let (p,a) ← decideTree x
    let (q,b) ← decideTree y
    return (p && q,l+r+(a+b))
  | _ => none

variable {vs : Array Int} {h : Hash} {s : Store} {ws : Array Word}

private theorem quoted (x : ClaimBindings.Head) (z : Int) :
    force (quoteWord x z).val = some (z,(LiteralSpine.payload x).natural,LiteralSpine.ticks x) := by
  cases x <;> rfl

private theorem argument_ok (domains : FamilyDecision.Domains d.family.sorts (d.shown vs))
    (live : History h s) (row : Row s ws (d.shown vs))
    {i : Nat} {n} (bound : d.family.sorts[i]? = some n) :
    force (arguments d s.values ws i).val =
      some ((d.shown vs)[i]?.getD 0,n,cost d vs (.argument i)) := by
  have inside : i < d.arity := (Array.getElem?_eq_some_iff.mp bound).choose
  obtain ⟨x,y,atI,value,_,tag,eq,ticks⟩ := ClaimKey.typed_field domains live row inside
  have kind := ClaimVisit.typed value tag
  simp only [ClaimKey.natural,bound,Option.getD_some] at kind
  have charge : LiteralSpine.ticks x = cost d vs (.argument i) := by
    simpa [cost,reductions,literalSort] using ticks
  simp [arguments,atI,value,eq,quoted,kind,charge]

theorem operand_typed (domains : FamilyDecision.Domains d.family.sorts (d.shown vs))
    (live : History h s) (row : Row s ws (d.shown vs))
    {x : Operand} (typed : x.Typed d.family.sorts) :
    force (FamilyRewrite.operand (fun i => (arguments d s.values ws i).val) x) =
      some (x.run (d.shown vs),x.natural,charge d vs (operand x)) := by
  induction x with
  | arg i n =>
    simpa [FamilyRewrite.operand,Operand.run,Operand.natural,operand,charge] using
      argument_ok domains live row (i:=i) typed
  | lit z n => rfl
  | widen x ih =>
    rw [FamilyRewrite.operand,force,ih typed.1,typed.2]
    simp [Operand.run,Operand.natural,charge,operand,cost]
  | bin op n x y l r =>
    obtain ⟨tx,ty,lx,ry,ok⟩ := typed
    have legal : x.natural = n ∧ y.natural = n ∧ (n = true → op ≠ .sub) := ⟨lx,ry,ok⟩
    rw [FamilyRewrite.operand,FamilyRewrite.applyTwo,force,l tx,r ty]
    simp only [bind,Option.bind,pure,guard,if_pos legal]
    simp [Operand.run,Operand.natural,charge,operand,cost]

-- Include the descent requested by the parent. This makes the
-- induction over the left-associated conjunction independent of which
-- comparison is first. All labels here are head descents.
private def reduced (t : Term) : Option (Bool × Nat) := do
  let first ← ProofHead.descend t
  let (answer,rest) ← decideTree t
  return (answer,first+rest)

private theorem pair {x y p q a b} (left : reduced x = some (p,a))
    (right : reduced y = some (q,b)) :
    reduced (.binary .both x y) = some (p && q,1+(a+b)) := by
  obtain ⟨l,head,rest⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨⟨_,i⟩,seen,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨r,next,rest⟩ := Option.bind_eq_some_iff.mp right
  obtain ⟨⟨_,j⟩,done,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  simp [reduced,show ProofHead.descend (.binary .both x y) = some 1 from rfl,
    decideTree,head,seen,next,done]
  omega

private theorem atom_ok (domains : FamilyDecision.Domains d.family.sorts (d.shown vs))
    (live : History h s) (row : Row s ws (d.shown vs))
    {a : Atom} (typed : a.Typed d.family.sorts) :
    reduced (FamilyRewrite.atom (fun i => (arguments d s.values ws i).val) a) =
      some (decide (a.holds (d.shown vs)),ProofHead.atomic a + charge d vs (test a)) := by
  obtain ⟨l,r,left,right⟩ := typed
  have ls := operand_typed domains live row l
  have rs := operand_typed domains live row r
  have code : decide (a.holds (d.shown vs)) =
      (decide (if a.less then a.lhs.run (d.shown vs) < a.rhs.run (d.shown vs)
                else a.lhs.run (d.shown vs) ≠ a.rhs.run (d.shown vs)) != a.negated) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,Atom.holds,Atom.left,Atom.right]
    cases a.less <;> cases a.negated <;> simp [Operand.run_eq]
  rw [code]
  cases neg : a.negated <;>
    simp [reduced,FamilyRewrite.atom,neg,FamilyRewrite.applyTwo,ProofHead.descend,decideTree,
      ls,rs,left,right,guard,ProofHead.atomic,test,charge,cost] <;> omega

private def root : List Atom → Nat
  | [] => 0
  | x::xs => if xs.isEmpty then ProofHead.atomic x else 1

private def total (d : Application) (vs : Array Int) (ts : List Atom) :=
  root ts.reverse + children ts.reverse + charge d vs (ts.flatMap test)

private theorem total_add (d vs) {ts : List Atom} (more : ts ≠ []) (t : Atom) :
    total d vs (ts ++ [t]) = 1 + (total d vs ts + (ProofHead.atomic t + charge d vs (test t))) := by
  simp only [total,List.reverse_append,show [t].reverse = [t] from rfl,List.singleton_append,
    List.flatMap_append,List.flatMap_singleton,concat]
  cases h : ts.reverse with
  | nil => exact (more (by simpa using h)).elim
  | cons x xs =>
    rw [children,root,root]
    simp only [List.isEmpty_cons,Bool.false_eq_true,if_false]
    omega

-- Fold the source atoms by the same nesting order as the checked
-- family body. The structural induction covers truth and refutation.
private theorem conjunction (domains : FamilyDecision.Domains d.family.sorts (d.shown vs))
    (live : History h s) (row : Row s ws (d.shown vs))
    {t ts} (typed : ∀ a ∈ t::ts, Atom.Typed d.family.sorts a) :
    let env := fun i => (arguments d s.values ws i).val
    reduced (ts.foldl (FamilyRewrite.conjoin env) (FamilyRewrite.atom env t)) =
      some ((t::ts).all (fun a => decide (a.holds (d.shown vs))),total d vs (t::ts)) := by
  rw [← List.reverse_reverse ts] at typed ⊢
  generalize ts.reverse = ys at typed ⊢
  induction ys with
  | nil =>
    have first := atom_ok domains live row (typed _ List.mem_cons_self)
    simpa [total,root,children] using first
  | cons a ts ih =>
    rw [List.reverse_cons,← List.cons_append,List.forall_mem_append] at typed
    have last := atom_ok domains live row (typed.2 a List.mem_cons_self)
    dsimp only
    rw [List.reverse_cons,← List.cons_append,List.all_append,total_add d vs (by simp),List.foldl_append]
    simpa [FamilyRewrite.conjoin] using pair (ih typed.1) last

theorem tree_typed (actual : declaration source all = some d.family)
    (domains : FamilyDecision.Domains d.family.sorts (d.shown vs))
    (live : History h s) (row : Row s ws (d.shown vs))
    {t} (built : FamilyRewrite.body d.family (fun i => (arguments d s.values ws i).val) = some t) :
    decideTree t = some (PooledClaim.specification d (d.shown vs),charge d vs (body d)) := by
  have typed := (declaration_typed actual).2
  have lawful : ∀ a ∈ d.family.atoms.toList, a.Typed d.family.sorts :=
    fun a h => typed _ (Array.mem_toList_iff.mp h)
  rw [PooledClaim.specification,← Array.all_toList]
  rw [FamilyRewrite.body] at built
  cases shape : d.family.atoms.toList with
  | nil => rw [shape] at built; contradiction
  | cons a as =>
    rw [shape] at built lawful
    cases built
    have complete := conjunction domains live row lawful
    have head :
        let env := fun i => (arguments d s.values ws i).val
        ProofHead.descend (as.foldl (FamilyRewrite.conjoin env) (FamilyRewrite.atom env a)) =
          some (root (a::as).reverse) := by
      cases as with
      | nil => exact ProofHead.atom_head _ _
      | cons x xs =>
        have nonempty : (a::x::xs).reverse.length ≥ 2 := by simp
        have head : root (a::x::xs).reverse = 1 := by
          generalize (a::x::xs).reverse = ys at *
          match ys with
          | [] | [_] => contradiction
          | _::_::_ => rfl
        rw [head]
        exact ProofHead.joined _ _ _ _
    dsimp only at complete head
    rw [reduced,head] at complete
    simp only [Option.bind_eq_bind,Option.bind_some] at complete
    obtain ⟨⟨z,k⟩,checked,ok⟩ := Option.bind_eq_some_iff.mp complete
    rw [checked]
    have pair := Prod.mk.inj (Option.some.inj ok)
    simpa [body,shape,charge,cost,total,Nat.add_assoc] using pair

private theorem realized_domains (parsed : Application.parse source all = some d)
    (ready : d.Realizes vs) : FamilyDecision.Domains d.family.sorts (d.shown vs) :=
  PooledClaim.domains (hidden:=d.hidden vs) parsed ready.2.2.1.1.symm
    (by rw [Application.rejoin];exact ready.2.1)

private theorem realized_truth (ready : d.Realizes vs) :
    PooledClaim.specification d (d.shown vs) = true := by
  simp only [PooledClaim.specification,Array.all_eq_true_iff_forall_mem,decide_eq_true_eq]
  exact ready.2.2.1.2

theorem operand_ok (parsed : Application.parse source all = some d)
    (ready : d.Realizes vs) (live : History h s) (row : Row s ws (d.shown vs))
    {x : Operand} (typed : x.Typed d.family.sorts) :
    force (FamilyRewrite.operand (fun i => (arguments d s.values ws i).val) x) =
      some (x.run (d.shown vs),x.natural,charge d vs (operand x)) := by
  exact operand_typed (realized_domains parsed ready) live row typed

theorem tree_ok (parsed : Application.parse source all = some d)
    (ready : d.Realizes vs) (live : History h s) (row : Row s ws (d.shown vs))
    {t} (built : FamilyRewrite.body d.family (fun i => (arguments d s.values ws i).val) = some t) :
    decideTree t = some (true,charge d vs (body d)) := by
  have tested := tree_typed (Application.legal parsed).1 (realized_domains parsed ready) live row built
  rwa [realized_truth ready] at tested

-- No external reduction count is an argument. The target is
-- instantiated with the displayed literal heads from the live pool.
def run (d : Application) (pool : Pool) (ws : Array Word) (m : Labels) := do
  let (t,entered) ← ProofHead.normalize d.family (arguments d pool ws) m.reduce m.rewrite
  let (answer,spent) ← decideTree t
  return (answer,m.check :: entered ++ List.replicate spent m.reduce)

-- The proof check can be reached by a well-typed but false claim.
-- Only the declaration and the displayed row are needed here. The
-- result is independent of the query equations and private inputs.
theorem check_typed (declared : declaration source all = some d.family)
    (domains : FamilyDecision.Domains d.family.sorts (d.shown vs))
    (live : History h s) (row : Row s ws (d.shown vs)) (m : Labels) :
    run d s.values ws m = some (PooledClaim.specification d (d.shown vs),word d vs m) := by
  obtain ⟨t,built,_,entered⟩ := ProofHead.entered declared
    (arguments d s.values ws) m.reduce m.rewrite
  simp [run,entered,tree_typed declared domains live row built,word]

theorem trace_ok (parsed : Application.parse source all = some d)
    (ready : d.Realizes vs) (live : History h s) (row : Row s ws (d.shown vs))
    (m : Labels) (base : Shape) :
    run d s.values ws m = some (true,word d vs m) ∧
    (shape d m base).proofCheck.mapM (resolve (scope d) .proofCheck) = some (code d) ∧
    trace (sites (shape d m base)) (code d) vs = (word d vs m).map (.proofCheck,·) := by
  have tested := check_typed (Application.legal parsed).1 (realized_domains parsed ready) live row m
  rw [realized_truth ready] at tested
  exact ⟨tested,prepared parsed m base,charged_word ..⟩

-- The pooled evaluator and the closed term visitor agree on the
-- decision for every well-typed row, including a false comparison.
theorem pooled (declared : declaration source all = some d.family)
    (domains : FamilyDecision.Domains d.family.sorts (d.shown vs))
    (live : History h s) (row : Row s ws (d.shown vs)) (m : Labels)
    (room : s.values.size + FamilyDecision.capacity d.family.atoms.toList ≤ radix) :
    ∃ answer t, FamilyDecision.all h ws s d.family.atoms.toList = some (answer,t) ∧
      SharedCalc.Pooled.Growth h s t (FamilyDecision.capacity d.family.atoms.toList) ∧
      run d s.values ws m = some (answer,word d vs m) := by
  have typed := (declaration_typed declared).2
  obtain ⟨t,done,growth⟩ := FamilyDecision.all_ok live row domains
    (fun a h => typed a (Array.mem_toList_iff.mp h)) room
  refine ⟨_,t,done,growth,?_⟩
  simpa [PooledClaim.specification] using check_typed declared domains live row m

inductive Outcome where
  | checked
  | wrongPolarity
  | exhausted
  deriving DecidableEq, Repr

-- Model the isolated reader on entry to the proof check. The last
-- tick can complete a decision, but leaving no fuel masks its result.
-- A checked proof still needs a separate key read.
def observe (d : Application) (pool : Pool) (ws : Array Word) (m : Labels) (fuel : Nat) := do
  let (answer,steps) ← run d pool ws m
  let result := if fuel ≤ steps.length then Outcome.exhausted
    else if answer then .checked else .wrongPolarity
  return (result,steps.take fuel,fuel-steps.length)

theorem exhausted_iff (declared : declaration source all = some d.family)
    (domains : FamilyDecision.Domains d.family.sorts (d.shown vs))
    (live : History h s) (row : Row s ws (d.shown vs)) (m fuel) :
    let steps := word d vs m
    observe d s.values ws m fuel = some (.exhausted,steps.take fuel,0) ↔
      fuel ≤ steps.length := by
  rw [observe,check_typed declared domains live row m]
  by_cases short : fuel ≤ (word d vs m).length
  · simp [short,Nat.sub_eq_zero_of_le short]
  · simp [short];split <;> simp

theorem rejected_iff (declared : declaration source all = some d.family)
    (domains : FamilyDecision.Domains d.family.sorts (d.shown vs))
    (live : History h s) (row : Row s ws (d.shown vs)) (m fuel) :
    let steps := word d vs m
    observe d s.values ws m fuel = some (.wrongPolarity,steps,fuel-steps.length) ↔
      steps.length < fuel ∧ ∃ a ∈ d.family.atoms, ¬ a.holds (d.shown vs) := by
  rw [observe,check_typed declared domains live row m]
  by_cases short : fuel ≤ (word d vs m).length
  · simp [short,Nat.not_lt_of_ge short]
  · have full := Nat.lt_of_not_ge short
    simp [short,full,List.take_of_length_le (Nat.le_of_lt full),
      PooledClaim.specification,Array.mem_iff_getElem]
    constructor
    · rintro ⟨i,h,failed⟩
      exact ⟨_,⟨i,h,rfl⟩,failed⟩
    · rintro ⟨_,⟨i,h,rfl⟩,failed⟩
      exact ⟨i,h,failed⟩

#print axioms pooled
#print axioms exhausted_iff
#print axioms rejected_iff
#print axioms check_typed
#print axioms prepared
#print axioms charged_word
#print axioms operand_ok
#print axioms tree_ok
#print axioms trace_ok
#print axioms paid
end No.ProofVisit

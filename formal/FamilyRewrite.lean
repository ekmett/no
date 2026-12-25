import SignedSource

/- Kernel.rewrite only charges paths to the current binder. The earlier
   arguments are closed, and the later ones are protected by lambdas.
   Distinct occurrences of a shared variable remain distinct visits. -/
namespace No.FamilyRewrite
open SignedText

private def node (x y : Nat) := if x + y = 0 then 0 else x + y + 1

-- The source binary operation is App (App op x) y. Its closed
-- operator cannot contribute a visit by itself.
private def applyCost (x y : Nat) := node (node 0 x) y

private def operandCost (i : Nat) : Operand → Nat
  | .arg j _ => if j = i then 1 else 0
  | .lit .. => 0
  | .widen x => node 0 (operandCost i x)
  | .bin _ _ x y => applyCost (operandCost i x) (operandCost i y)

private def atomCost (i : Nat) (t : Atom) :=
  let c := applyCost (operandCost i t.lhs) (operandCost i t.rhs)
  if t.negated then node 0 c else c

private def visits (i : Nat) : List Atom → Nat
  | [] => 0
  | t::ts => ts.foldl (fun c u => node c (atomCost i u)) (atomCost i t)

def cost (d : Declaration) (i : Nat) :=
  let count := visits i d.atoms.toList
  if count = 0 then 0 else count + (d.sorts.size - 1 - i)

def ticks (d : Declaration) (i site : Nat) := List.replicate (cost d i) site


-- Only the LF node kinds admitted by the source declaration reader.
-- Labels keep the selected arithmetic, comparison, coercion and sort.
inductive Head where
  | literal (value : Int) (natural : Bool)
  | operation (op : Op) (natural : Bool)
  | test (less natural : Bool)
  | ofNat
  deriving DecidableEq

inductive Unary where
  | lam | neg
  deriving DecidableEq

def Unary.binders : Unary → Nat
  | .lam => 1
  | .neg => 0

inductive Binary where
  | app | both
  deriving DecidableEq

inductive Term where
  | head (h : Head)
  | var (i : Nat)
  | unary (op : Unary) (x : Term)
  | binary (op : Binary) (l r : Term)
  deriving DecidableEq

def Term.loose : Term → Nat
  | .head _ => 0
  | .var i => i+1
  | .unary op x => x.loose - op.binders
  | .binary _ x y => max x.loose y.loose

abbrev Closed := {x : Term // x.loose = 0}

-- Kernel.rewrite visits a node only if fixed_under fails. Substituting
-- a closed literal needs no further weakening visits at any depth.
def rewrite (v : Closed) (depth : Nat) (t : Term) : Term × Nat :=
  if t.loose ≤ depth then (t,0)
  else match t with
    | .head h => (.head h,1)
    | .var j => (if j = depth then v.val else .var (j-1),1)
    | .unary op x =>
      let u := rewrite v (depth+op.binders) x
      (.unary op u.1,u.2+1)
    | .binary op x y =>
      let l := rewrite v depth x
      let r := rewrite v depth y
      (.binary op l.1 r.1,l.2+r.2+1)
termination_by structural t

theorem fixed (v : Closed) (depth : Nat) (t : Term) (h : t.loose ≤ depth) :
    rewrite v depth t = (t,0) := by
  rw [rewrite.eq_def,if_pos h]

private structure Step (v : Closed) (k : Nat) (x y : Term) (ticks : Nat) : Prop where
  before : x.loose ≤ k+1
  after : y.loose ≤ k
  skip : x.loose ≤ k ↔ ticks = 0
  exact : rewrite v k x = (y,ticks)

variable {v : Closed} {k n m : Nat} {x y r s : Term}

private theorem Step.same (h : Step v k x y n) (closed : x.loose ≤ k) :
    x = y ∧ n = 0 := by
  have eq := h.exact
  rw [fixed _ _ _ closed] at eq
  exact ⟨(Prod.mk.inj eq).1,h.skip.mp closed⟩

private theorem Step.idle (h : x.loose ≤ k) : Step v k x x 0 :=
  ⟨by omega,h,iff_of_true h rfl,fixed _ _ _ h⟩

private theorem Step.unary (op : Unary) (h : Step v (k+op.binders) x y n) :
    Step v k (.unary op x) (.unary op y) (node 0 n) := by
  have old := h.before
  have new := h.after
  have free := h.skip
  constructor
  · rw [Term.loose]; omega
  · rw [Term.loose]; omega
  · simp only [Term.loose,node,Nat.zero_add]
    split <;> omega
  · rw [rewrite,Term.loose]
    split
    · obtain ⟨rfl,rfl⟩ := h.same (by omega)
      rfl
    · have nonzero : n ≠ 0 := by omega
      simp [h.exact,node,nonzero]

private theorem Step.binary (op : Binary) (a : Step v k x y n) (b : Step v k r s m) :
    Step v k (.binary op x r) (.binary op y s) (node n m) := by
  refine ⟨Nat.max_le.mpr ⟨a.before,b.before⟩,Nat.max_le.mpr ⟨a.after,b.after⟩,?_,?_⟩
  · simp only [Term.loose,Nat.max_le,a.skip,b.skip,node]
    split <;> omega
  · rw [rewrite,Term.loose]
    split
    · next both =>
      rw [Nat.max_le] at both
      obtain ⟨rfl,rfl⟩ := a.same both.1
      obtain ⟨rfl,rfl⟩ := b.same both.2
      rfl
    · next openNode =>
      have used : n+m ≠ 0 := by rw [Nat.max_le,a.skip,b.skip] at openNode; omega
      simp only [a.exact,b.exact,node,if_neg used]

def applyTwo (h : Head) (x y : Term) :=
  Term.binary .app (.binary .app (.head h) x) y

private theorem Step.applyTwo (h : Head) (a : Step v k x y n) (b : Step v k r s m) :
    Step v k (applyTwo h x r) (applyTwo h y s) (applyCost n m) :=
  .binary .app (.binary .app (.idle (x:=.head h) (Nat.zero_le _)) a) b

def operand (env : Nat → Term) : Operand → Term
  | .arg j _ => env j
  | .lit z natural => .head (.literal z natural)
  | .widen x => .binary .app (.head .ofNat) (operand env x)
  | .bin op natural x y => applyTwo (.operation op natural) (operand env x) (operand env y)

def atom (env : Nat → Term) (t : Atom) :=
  let test := applyTwo (.test t.less t.natural) (operand env t.lhs) (operand env t.rhs)
  if t.negated then Term.unary .neg test else test

def conjoin (env : Nat → Term) (prior : Term) (t : Atom) :=
  Term.binary .both prior (atom env t)

def body (d : Declaration) (env : Nat → Term) : Option Term :=
  match d.atoms.toList with
  | [] => none
  | t::ts => some (ts.foldl (conjoin env) (atom env t))

def lambdas : Nat → Term → Term
  | 0,t => t
  | k+1,t => .unary .lam (lambdas k t)

def slots (n i : Nat) (vs : Nat → Closed) (j : Nat) :=
  if i ≤ j ∧ j < n then Term.var (n-1-j) else (vs j).val

def stage (d : Declaration) (vs : Nat → Closed) (i : Nat) :=
  (body d (slots d.sorts.size i vs)).map (lambdas (d.sorts.size-i))

def instantiate (arg : Closed) : Term → Option (Term × Nat)
  | .unary .lam t => some (rewrite arg 0 t)
  | _ => none

abbrev Scoped (d : Declaration) :=
  ∀ t ∈ d.atoms, t.left.Scoped d.sorts.size ∧ t.right.Scoped d.sorts.size

private theorem slot_step (vs : Nat → Closed) (i : Nat) {j} (inside : j < n) :
    Step (vs i) (n-1-i) (slots n i vs j) (slots n (i+1) vs j) (if j = i then 1 else 0) := by
  rcases Nat.lt_trichotomy j i with lt|rfl|gt
  · rw [slots,slots,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact .idle (by rw [(vs j).property]; omega)
  · rw [slots,slots,if_pos ⟨Nat.le_refl _,inside⟩,if_neg (by omega),if_pos rfl]
    refine ⟨Nat.le_refl _,by rw [(vs j).property]; omega,?_,?_⟩
    · simp [Term.loose]
    · simp [rewrite,Term.loose]
  · rw [slots,slots,if_pos (by omega),if_pos (by omega),if_neg (by omega)]
    exact .idle (by rw [Term.loose]; omega)

variable {d : Declaration} {i : Nat} {vs : Nat → Closed}

private theorem operand_step {e : Operand} (ok : e.erase.Scoped n) :
    Step (vs i) (n-1-i) (operand (slots n i vs) e)
      (operand (slots n (i+1) vs) e) (operandCost i e) := by
  induction e with
  | arg j _ => exact slot_step vs i (j:=j) ok
  | lit => exact .idle (Nat.zero_le _)
  | widen x ih =>
    exact .binary .app (.idle (x:=.head .ofNat) (Nat.zero_le _)) (ih ok)
  | bin op natural x y left right =>
    exact .applyTwo (.operation op natural) (left ok.1) (right ok.2)

private theorem atom_step {t : Atom} (ok : t.left.Scoped n ∧ t.right.Scoped n) :
    Step (vs i) (n-1-i) (atom (slots n i vs) t)
      (atom (slots n (i+1) vs) t) (atomCost i t) := by
  have both := Step.applyTwo (.test t.less t.natural)
    (operand_step (vs:=vs) (i:=i) (e:=t.lhs) ok.1) (operand_step (e:=t.rhs) ok.2)
  simp only [atom,atomCost]
  split
  · exact Step.unary .neg both
  · exact both

private theorem conjunction {ts : List Atom} (scope : ∀ t ∈ ts, t.left.Scoped n ∧ t.right.Scoped n)
    (prior : Step (vs i) (n-1-i) x y m) :
    Step (vs i) (n-1-i) (ts.foldl (conjoin (slots n i vs)) x)
      (ts.foldl (conjoin (slots n (i+1) vs)) y)
      (ts.foldl (fun c t => node c (atomCost i t)) m) := by
  induction ts generalizing x y m with
  | nil => exact prior
  | cons t ts ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp scope
    exact ih rest (.binary .both prior (atom_step first))

private theorem body_step (scope : Scoped d) :
    let n := d.sorts.size
    let old := body d (slots n i vs)
    let next := body d (slots n (i+1) vs)
    old = none ∧ next = none ∨ ∃ t u, old = some t ∧ next = some u ∧
      Step (vs i) (n-1-i) t u (visits i d.atoms.toList) := by
  have all : ∀ t ∈ d.atoms.toList, t.left.Scoped d.sorts.size ∧ t.right.Scoped d.sorts.size :=
    fun t h => scope t (Array.mem_toList_iff.mp h)
  cases hs : d.atoms.toList with
  | nil => exact .inl (by simp [body,hs])
  | cons t ts =>
    rw [hs,List.forall_mem_cons] at all
    refine .inr ⟨_,_,?_,?_,conjunction all.2 (vs:=vs) (i:=i) (atom_step all.1)⟩ <;>
      simp [body,hs]

private theorem Step.wrap (count : Nat) (h : Step v (k+count) x y n) :
    Step v k (lambdas count x) (lambdas count y) (if n = 0 then 0 else n+count) := by
  induction count generalizing k with
  | zero => by_cases eq : n = 0 <;> simpa [lambdas,eq] using h
  | succ count ih =>
    have prior := ih (k:=k+1) (by rwa [show k+1+count = k+(count+1) by omega])
    have outer := Step.unary (k:=k) .lam prior
    by_cases hit : n = 0 <;> simp [lambdas,node,hit] at outer ⊢ <;> exact outer

theorem instantiate_ok (scope : Scoped d) (vs : Nat → Closed) (bound : i < d.sorts.size) :
    (stage d vs i).bind (instantiate (vs i)) =
      (stage d vs (i+1)).map fun t => (t,cost d i) := by
  rcases body_step (vs:=vs) (i:=i) scope with ⟨old,next⟩ | ⟨t,u,old,next,h⟩
  · simp [stage,old,next]
  · have step := Step.wrap (k:=0) (d.sorts.size - 1 - i) (by simpa using h :
        Step (vs i) _ t u (visits i d.atoms.toList))
    simp only [stage,old,next,Option.map_some,Option.bind_some,
      show d.sorts.size-i = d.sorts.size-1-i+1 by omega,
      show d.sorts.size-(i+1) = d.sorts.size-1-i by omega]
    rw [lambdas,instantiate,step.exact]
    rfl

theorem body_some (live : d.atoms.toList ≠ []) (env : Nat → Term) :
    ∃ t, body d env = some t := by
  unfold body
  split <;> simp_all

private theorem slots_done (vs : Nat → Closed) (done : n ≤ i) :
    slots n i vs = fun j => (vs j).val := by
  funext j
  rw [slots,if_neg (by omega)]

theorem body_closed (scope : Scoped d) (vs : Nat → Closed) {t : Term}
    (hit : body d (fun j => (vs j).val) = some t) : t.loose = 0 := by
  have step := body_step (vs:=vs) (i:=d.sorts.size) scope
  simp only [slots_done vs (Nat.le_refl _),slots_done vs (Nat.le_succ _),hit] at step
  rcases step with bad | ⟨_,u,_,eq,h⟩
  · cases bad.1
  · obtain rfl := Option.some.inj eq
    have := h.after
    omega

-- An index is tested at its original depth. Even two uses of the same
-- slot that cancel arithmetically both count as syntactic occurrences.
def Term.free (k : Nat) : Term → Prop
  | .head _ => False
  | .var i => i = k
  | .unary op x => x.free (k+op.binders)
  | .binary _ x y => x.free k ∨ y.free k

theorem free_iff (bound : x.loose ≤ k+1) : x.free k ↔ k < x.loose := by
  induction x generalizing k with
  | head => simp [Term.free,Term.loose]
  | var j => rw [Term.loose] at bound; rw [Term.free,Term.loose]; omega
  | unary op x ih =>
    rw [Term.loose] at bound
    rw [Term.free,Term.loose,ih (by omega)]
    omega
  | binary op x y ih jh =>
    rw [Term.loose,Nat.max_le] at bound
    rw [Term.free,Term.loose,ih bound.1,jh bound.2]
    omega

theorem support (scope : Scoped d) (vs : Nat → Closed) (bound : i < d.sorts.size) {t}
    (entry : stage d vs i = some (.unary .lam t)) :
    (Term.unary .lam t).loose = 0 ∧ (t.free 0 ↔ 0 < cost d i) := by
  rcases body_step (vs:=vs) (i:=i) scope with ⟨old,_⟩ | ⟨x,y,old,_,h⟩
  · simp [stage,old] at entry
  · have step := Step.wrap (k:=0) (d.sorts.size - 1 - i) (by simpa using h :
        Step (vs i) _ x y (visits i d.atoms.toList))
    rw [stage,old,Option.map_some,show d.sorts.size-i = d.sorts.size-1-i+1 by omega,
      lambdas] at entry
    obtain rfl := (Term.unary.inj (Option.some.inj entry)).2
    rw [free_iff step.before,cost]
    have := step.before
    have := step.skip
    simp only [Term.loose,Unary.binders]
    omega

-- Each argument exposes the next lambda. The caller supplies the
-- descent word and rewrite site so both checking phases can replay
-- their own labels without changing the instantiation order.
def run (before : List Nat) (site : Nat) (vs : Nat → Closed) :
    Term → List Nat → Option (Term × List Nat)
  | t,[] => some (t,[])
  | t,i::is => do
    let (u,count) ← instantiate (vs i) t
    let (b,tail) ← run before site vs u is
    return (b,(before ++ List.replicate count site) ++ tail)

private theorem prefix_run (scope : Scoped d) (vs : Nat → Closed) (before : List Nat)
    (site i len : Nat) (bound : i + len ≤ d.sorts.size) :
    ((stage d vs i).bind fun t => run before site vs t (List.range' i len)) =
    (stage d vs (i+len)).map fun b =>
      (b,(List.range' i len).flatMap fun j => before ++ ticks d j site) := by
  induction len generalizing i with
  | zero => cases h : stage d vs i <;> simp [run,h]
  | succ len ih =>
    have start := instantiate_ok scope vs (i:=i) (by omega)
    have rest := ih (i+1) (by omega)
    rw [show i+len.succ=i+1+len by omega,List.range'_succ,List.flatMap_cons]
    cases entry : stage d vs i <;> cases next : stage d vs (i+1) <;>
      simp only [entry,next,Option.bind_some,Option.bind_none,Option.map_none,Option.map_some] at start rest ⊢
    · cases last : stage d vs (i+1+len) <;> simp_all
    · contradiction
    · rw [run,start]
      cases last : stage d vs (i+1+len) <;> simp_all
    · rw [run,start]
      simp only [Option.bind_eq_bind,Option.bind_some,rest,ticks]
      cases stage d vs (i+1+len) <;> rfl

theorem traversal (scope : Scoped d) (vs : Nat → Closed) (before : List Nat) (site : Nat) :
    ((stage d vs 0).bind fun t => run before site vs t (List.range d.sorts.size)) =
    (body d (fun j => (vs j).val)).map fun b =>
      (b,(List.range d.sorts.size).flatMap fun i => before ++ ticks d i site) := by
  rw [List.range_eq_range']
  rw [prefix_run scope vs before site 0 d.sorts.size (by omega),Nat.zero_add]
  simp [stage,slots_done,lambdas]

#print axioms instantiate_ok
#print axioms body_closed
#print axioms support
#print axioms traversal
end No.FamilyRewrite

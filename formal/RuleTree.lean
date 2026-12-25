import Totality

/- A structural fold over two free constructor signatures. No imports,
   implicit-argument inference or proof search here. The verifier obtains
   the projection by checking it against the intended LF source in Rust. -/
namespace No.RuleTree
open Totality

abbrev Signature := List (String × Nat)

-- Typing is intrinsic: the name is declared, the number of children is
-- exactly its arity, and all children belong to this same free family.
inductive Tree (s : Signature) where
  | node (op : {c // c ∈ s}) (args : Fin op.val.2 → Tree s)

def rank {s} : Tree s → Nat
  | .node _ args => (List.ofFn fun i => rank (args i)).sum + 1

private theorem lt_parent {s} (op : {c // c ∈ s}) (args : Fin op.val.2 → Tree s)
    (i : Fin op.val.2) : rank (args i) < rank (.node op args) := by
  have le {n : Nat} {xs : List Nat} (h : n ∈ xs) : n ≤ xs.sum := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      rw [List.mem_cons] at h
      rw [List.sum_cons]
      rcases h with rfl | more
      · omega
      · have := ih more; omega
  rw [rank]
  exact Nat.lt_succ_of_le (le (List.mem_ofFn.mpr ⟨i,rfl⟩))

-- An index is the level in the *original* clause telescope, including
-- every recursive premise. Keep parameter visibility for source binding.
inductive Binder where
  | param (hidden : Bool) (family : String)
  | call (input result : Nat)

inductive Output where
  | alias (x : Nat)
  | make (ctor : String) (args : List Nat)

structure Clause where
  name : String
  telescope : List Binder
  ctor : String
  fields : List Nat
  result : Output

structure Plan where
  family : String
  src : String
  dst : String
  inputs : Signature
  outputs : Signature
  rules : List Clause

structure Call where
  position : Nat
  input : Nat
  result : Nat

def Clause.calls (r : Clause) : List Call :=
  r.telescope.zipIdx.filterMap fun (b,i) => match b with
    | .param .. => none
    | .call x y => some ⟨i,x,y⟩

def Clause.param (r : Clause) (i : Nat) (s : String) : Bool :=
  match r.telescope[i]? with
  | some (.param _ t) => t == s
  | _ => false

def Output.valid (s : Signature) (vars : List Nat) : Output → Bool
  | .alias x => vars.contains x
  | .make h ys => decide ((h,ys.length) ∈ s) && ys.all vars.contains

def Clause.valid (p : Plan) (r : Clause) : Bool :=
  let ys := r.calls.map Call.result
  let vars := r.fields ++ ys
  decide ((r.ctor,r.fields.length) ∈ p.inputs) &&
  decide vars.Nodup &&
  r.fields.all (fun x => r.param x p.src) &&
  r.telescope.zipIdx.all (fun (b,i) => match b with
    | .param .. => vars.contains i
    | .call .. => true) &&
  r.calls.all (fun c => c.input < c.position && c.result < c.position &&
    r.fields.contains c.input && r.param c.result p.dst) &&
  r.result.valid p.outputs ys

def validate (p : Plan) : Bool :=
  let declarations := [p.family,p.src] ++ p.inputs.map Prod.fst ++
    (if p.src = p.dst then [] else p.dst :: p.outputs.map Prod.fst) ++ p.rules.map Clause.name
  decide declarations.Nodup && decide (p.src ≠ p.dst ∨ p.inputs = p.outputs) &&
    !p.inputs.isEmpty && !p.outputs.isEmpty &&
    p.rules.all (Clause.valid p) &&
    p.inputs.all (fun op => p.rules.any fun r => r.ctor == op.1 && r.fields.length == op.2)

theorem coverage {p : Plan} (h : validate p = true) :
    (∀ r ∈ p.rules, r.valid p = true) ∧
    ∀ op ∈ p.inputs, ∃ r ∈ p.rules, (r.ctor,r.fields.length) = op := by
  simp only [validate, Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at h
  exact ⟨h.1.2, fun op mem => by
    obtain ⟨r,hr,shape⟩ := h.2 op mem
    exact ⟨r,hr,Prod.ext shape.1 shape.2⟩⟩

def child {s} (r : Clause) (t : Tree s) (x : Nat) : Option (Tree s) :=
  match t with
  | .node op args =>
    let i := r.fields.idxOf x
    if h : i < op.val.2 then some (args ⟨i,h⟩) else none

def head {s} : Tree s → String × Nat
  | .node op _ => op.val

theorem child_exists {r : Clause} {s} {t : Tree s} {i}
    (shape : (r.ctor,r.fields.length) = head t) (hit : i ∈ r.fields) :
    ∃ u, child r t i = some u := by
  cases t with
  | node op args =>
    have idx := List.idxOf_lt_length_of_mem hit
    have len : r.fields.length = op.val.2 := congrArg Prod.snd shape
    rw [len] at idx
    simp [child,idx]

theorem smaller {r : Clause} {s} {t u : Tree s} {x}
    (h : child r t x = some u) : rank u < rank t := by
  cases t with
  | node op args =>
    simp [child] at h
    obtain ⟨_,rfl⟩ := h
    exact lt_parent _ _ _

abbrev Env (s : Signature) := List (Nat × Tree s)

def pick {s} (env : Env s) : List Nat → Option (List (Tree s))
  | [] => some []
  | x :: xs => return (← env.lookup x) :: (← pick env xs)

def Output.construct {s} (env : Env s) : Output → Option (Tree s)
  | .alias x => env.lookup x
  | .make name ys => do
    let args ← pick env ys
    if h : (name,args.length) ∈ s then return .node ⟨(name,args.length),h⟩ args.get
    else failure

theorem output_covered {s xs r} (valid : Output.valid s xs r = true)
    (env : Env s) (given : ∀ x ∈ xs, x ∈ env.map Prod.fst) :
    ∃ t, Output.construct env r = some t := by
  have available (x) (h : x ∈ xs) : ∃ t, env.lookup x = some t := by
    cases e : env.lookup x with
    | some y => exact ⟨y,rfl⟩
    | none =>
      obtain ⟨p,mem,rfl⟩ := List.mem_map.mp (given x h)
      simpa using List.lookup_eq_none_iff.mp e p mem
  cases r with
  | alias x => exact available x (by simpa [Output.valid] using valid)
  | make name ys =>
    simp [Output.valid] at valid
    have args : ∀ zs : List Nat, (∀ x ∈ zs, x ∈ xs) →
        ∃ us, pick env zs = some us ∧ us.length = zs.length := by
      intro zs
      induction zs with
      | nil => exact fun _ => ⟨[],rfl,rfl⟩
      | cons x xs ih =>
        intro h
        obtain ⟨u,hu⟩ := available x (h x (by simp))
        obtain ⟨us,hus,len⟩ := ih (fun y hy => h y (by simp [hy]))
        exact ⟨u :: us,by simp [pick,hu,hus],by simp [len]⟩
    obtain ⟨us,hus,len⟩ := args ys valid.2
    have ok : (name,us.length) ∈ s := by rw [len]; exact valid.1
    simp [Output.construct,hus,ok]

-- The call list and output inversion obligations come from the same
-- telescope. Distinct result levels are fresh across inputs and all calls.
theorem schedule {p r} (h : Clause.valid p r = true) :
    (r.fields ++ r.calls.map Call.result).Nodup ∧
    (∀ x ∈ r.fields, r.param x p.src = true) ∧
    (∀ c ∈ r.calls, c.input < c.position ∧ c.result < c.position ∧
      c.input ∈ r.fields ∧ r.param c.result p.dst = true) ∧
    r.result.valid p.outputs (r.calls.map Call.result) = true := by
  simp only [Clause.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.2, fun c hc => by
    obtain ⟨⟨⟨x,y⟩,i⟩,o⟩ := h.1.2 c hc
    exact ⟨x,y,i,o⟩,h.2⟩

abbrev Result (p : Plan) (_ : Tree p.inputs) := Tree p.outputs

def follow (p : Plan) (r : Clause) (t : Tree p.inputs) :
    List Call → Env p.outputs → Body (Result p) t
  | [],env =>
    match r.result.construct env with
    | some u => .done u
    | none => .fail
  | c :: more,env =>
    match child r t c.input with
    | none => .fail
    | some u => .call u fun y => follow p r t more ((c.result,y)::env)

def rules (p : Plan) (t : Tree p.inputs) : Body (Result p) t :=
  match p.rules.find? (fun r => decide ((r.ctor,r.fields.length) = head t)) with
  | none => .fail
  | some r => follow p r t r.calls []

-- Declarative consequence of the projected clauses. Each derivation has
-- an actual clause head, a derivation at every call in telescope order,
-- and a result obtained from exactly the returned arguments.
mutual
  inductive Derives (p : Plan) : Tree p.inputs → Tree p.outputs → Prop where
    | apply {r : Clause} {t : Tree p.inputs} {env out} :
        r ∈ p.rules → (r.ctor,r.fields.length) = head t →
        Premises p r t r.calls [] env → r.result.construct env = some out → Derives p t out

  inductive Premises (p : Plan) : Clause → Tree p.inputs →
      List Call → Env p.outputs → Env p.outputs → Prop where
    | nil : Premises p r t [] env env
    | cons {c : Call} : child r t c.input = some u → Derives p u y →
        Premises p r t rest ((c.result,y) :: env) final →
        Premises p r t (c :: rest) env final
end

variable {p : Plan} {r : Clause} {t : Tree p.inputs}

private theorem follow_ready (shape : (r.ctor,r.fields.length) = head t)
    (valid : r.valid p = true) (calls : List Call) (env : Env p.outputs)
    (inputs : ∀ c ∈ calls, c ∈ r.calls)
    (outputs : ∀ i ∈ r.calls.map Call.result, i ∈ calls.map Call.result ∨ i ∈ env.map Prod.fst) :
    Ready rank (follow p r t calls env) := by
  obtain ⟨_,_,scope,ok⟩ := schedule valid
  induction calls generalizing env with
  | nil =>
    obtain ⟨u,hu⟩ := output_covered ok env (fun i hi => by simpa using outputs i hi)
    rw [follow,hu]
    exact .done
  | cons c rest ih =>
    obtain ⟨u,hu⟩ := child_exists shape (scope c (inputs c (by simp))).2.2.1
    rw [follow,hu]
    refine .call (smaller hu) ?_
    intro y
    refine ih _ (fun x hx => inputs x (List.mem_cons_of_mem _ hx)) ?_
    intro i hi
    have := outputs i hi
    simp only [List.map_cons, List.mem_cons] at this ⊢
    grind

private theorem follow_builds (calls : List Call) (env : Env p.outputs)
    (safe : Ready rank (follow p r t calls env))
    (intro : ∀ ys out, Premises p r t calls env ys → r.result.construct ys = some out →
      Derives p t out) :
    Builds (Derives p) (follow p r t calls env) := by
  induction calls generalizing env with
  | nil =>
    rw [follow] at safe ⊢
    split at safe <;> rename_i h
    · exact .done (intro _ _ .nil h)
    · cases safe
  | cons c rest ih =>
    rw [follow] at safe ⊢
    split at safe <;> rename_i h
    · cases safe
    · cases safe with
      | call _ ready =>
        apply Builds.call
        intro y proof
        exact ih _ (ready y) (fun ys out prem => intro ys out (.cons h proof prem))

theorem ready_builds (ok : validate p = true) (x : Tree p.inputs) :
    Ready rank (rules p x) ∧ Builds (Derives p) (rules p x) := by
  obtain ⟨valid,cover⟩ := coverage ok
  unfold rules
  split
  · rename_i missing
    have mem : head x ∈ p.inputs := by cases x with | node op _ => exact op.property
    obtain ⟨r,hr,shape⟩ := cover _ mem
    exact absurd (decide_eq_true shape) (List.find?_eq_none.mp missing r hr)
  · rename_i r found
    have member := List.mem_of_find?_eq_some found
    have shape : (r.ctor,r.fields.length) = head x := by
      simpa using List.find?_some found
    have safe := follow_ready shape (valid r member) r.calls [] (fun _ h => h) (fun _ h => .inl h)
    exact ⟨safe,follow_builds _ _ safe (fun _ _ => .apply member shape)⟩

theorem complete (ok : validate p = true) (x : Tree p.inputs) :
    ∃ y, run (rules p) (rank x + 1) x = some y ∧ Derives p x y :=
  Totality.total (fun t => (ready_builds ok t).1) (fun t => (ready_builds ok t).2)
    _ x (Nat.lt_succ_self _)

-- Wire order is semantic. In particular, a missing binder may not shift
-- every later call into an apparently well-scoped declaration.
private def identifier (s : String) : Option String := do
  let parts := s.splitOn "::"
  guard (parts.length ≤ 2 && parts.all fun name =>
    !name.isEmpty && (name.front.isAlpha || name.front == '_') &&
    name.toList.all fun c => c.isAlphanum || c == '_' || c == '\'')
  return s

private def index (s : String) : Option Nat := do
  guard (s.length ≤ 4)
  let n ← s.toNat?
  guard (n ≤ 4096 ∧ toString n = s)
  return n

private def constructor (row : String) : Option (String × Nat) := do
  let [_,name,n] := row.splitOn " " | failure
  return (← identifier name,← index n)

private def binder (family : String) (row : String × Nat) : Option Binder := do
  match row.1.splitOn " " with
  | [kind,i,"0",sort] =>
    guard (kind == "implicit" || kind == "named")
    guard ((← index i) = row.2)
    return .param (kind == "implicit") (← identifier sort)
  | ["call",i,"w",f,x,y] =>
    guard (f = family ∧ (← index i) = row.2)
    return .call (← index x) (← index y)
  | _ => failure

private def readOutput (row : String) : Option Output := do
  match row.splitOn " " with
  | ["alias",i] => return .alias (← index i)
  | "return" :: h :: xs => return .make (← identifier h) (← xs.mapM index)
  | _ => failure

private def clause (family : String) (rows : List String) : Option Clause := do
  let intro :: tail := rows | failure
  let ["clause",name] := intro.splitOn " " | failure
  let "end" :: out :: input :: params := tail.reverse | failure
  let "head" :: f :: h :: xs := input.splitOn " " | failure
  guard (f = family ∧ params.length ≤ 4096)
  let telescope ← params.reverse.zipIdx.mapM (binder family)
  return ⟨← identifier name,telescope,← identifier h,← xs.mapM index,← readOutput out⟩

def decode (s : String) : Option Plan := do
  guard (s.utf8ByteSize ≤ 262144)
  let header :: rows := s.trim.splitOn "\n" | failure
  let ["NO-RULE-TREE-1",f,src,dst] := header.splitOn " " | failure
  let (ins,rows) := rows.span (·.startsWith "input ")
  let (outs,rows) := rows.span (·.startsWith "output ")
  let blocks := rows.splitBy (fun row _ => row != "end")
  guard (ins.length + outs.length + blocks.length ≤ 4096)
  return ⟨← identifier f,← identifier src,← identifier dst,← ins.mapM constructor,
    ← outs.mapM constructor,← blocks.mapM (clause f)⟩

def accept (s : String) : Bool :=
  match decode s with
  | some p => validate p
  | none => false

theorem checked {s : String} (h : accept s = true) :
    ∃ p, decode s = some p ∧ validate p = true ∧ ∀ x : Tree p.inputs,
      ∃ y, run (rules p) (rank x + 1) x = some y ∧ Derives p x y := by
  unfold accept at h
  split at h
  · rename_i p parsed
    exact ⟨p,parsed,h,complete h⟩
  · contradiction

#print axioms schedule
#print axioms ready_builds
#print axioms checked
end No.RuleTree

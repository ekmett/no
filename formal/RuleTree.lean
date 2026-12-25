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
  | call (family : String) (input result : Nat)

inductive Output where
  | alias (x : Nat)
  | make (ctor : String) (args : List Nat)

structure Clause where
  name : String
  family : String
  telescope : List Binder
  ctor : String
  fields : List Nat
  result : Output

structure Plan where
  family : String
  others : List String
  src : String
  dst : String
  inputs : Signature
  outputs : Signature
  rules : List Clause

def Plan.families (p : Plan) := p.family :: p.others

structure Call where
  position : Nat
  family : String
  input : Nat
  result : Nat

def Clause.calls (r : Clause) : List Call :=
  r.telescope.zipIdx.filterMap fun (b,i) => match b with
    | .param .. => none
    | .call f x y => some ⟨i,f,x,y⟩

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
  (decide ((r.ctor,r.fields.length) ∈ p.inputs) &&
    (p.families.contains r.family && r.calls.all fun c => p.families.contains c.family)) &&
  decide vars.Nodup &&
  r.fields.all (fun x => r.param x p.src) &&
  r.telescope.zipIdx.all (fun (b,i) => match b with
    | .param .. => vars.contains i
    | .call .. => true) &&
  r.calls.all (fun c => c.input < c.position && c.result < c.position &&
    r.fields.contains c.input && r.param c.result p.dst) &&
  r.result.valid p.outputs ys

-- The same input constructor is a separate obligation in every family.
-- A clause covers one pair. Check the necessary cardinality bound before
-- enumerating the product, including when the source is missing cases.
def validate (p : Plan) : Bool :=
  let declarations := p.families ++ [p.src] ++ p.inputs.map Prod.fst ++
    (if p.src = p.dst then [] else p.dst :: p.outputs.map Prod.fst) ++ p.rules.map Clause.name
  p.families.length * p.inputs.length ≤ p.rules.length &&
    decide declarations.Nodup && decide (p.src ≠ p.dst ∨ p.inputs = p.outputs) &&
    !p.inputs.isEmpty && !p.outputs.isEmpty &&
    p.rules.all (Clause.valid p) &&
    p.families.all (fun f => p.inputs.all fun op =>
      p.rules.any fun r => decide (r.family = f ∧ (r.ctor,r.fields.length) = op))

theorem names_unique {p : Plan} (ok : validate p = true) : (p.rules.map Clause.name).Nodup := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact (List.nodup_append.mp ok.1.1.1.1.1.2).2.1

theorem coverage {p : Plan} (h : validate p = true) :
    (∀ r ∈ p.rules, r.valid p = true) ∧
    ∀ f ∈ p.families, ∀ op ∈ p.inputs, ∃ r ∈ p.rules,
      r.family = f ∧ (r.ctor,r.fields.length) = op := by
  simp only [validate,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.2,h.2⟩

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

theorem members {p r} (h : Clause.valid p r = true) :
    r.family ∈ p.families ∧ ∀ c ∈ r.calls, c.family ∈ p.families := by
  simp only [Clause.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff] at h
  exact h.1.1.1.1.1.2

-- A family switch preserves the input sort. The strictly smaller
-- argument alone provides the descent measure for the whole group.
abbrev Member (p : Plan) := {f // f ∈ p.families}
def Plan.root (p : Plan) : Member p := ⟨p.family,List.mem_cons_self⟩
abbrev Request (p : Plan) := Member p × Tree p.inputs
abbrev Result (p : Plan) (_ : Request p) := Tree p.outputs

def follow (p : Plan) (f : Member p) (r : Clause) (t : Tree p.inputs) :
    List Call → Env p.outputs → Body (Result p) (f,t)
  | [],env =>
    match r.result.construct env with
    | some u => .done u
    | none => .fail
  | c :: more,env =>
    if h : c.family ∈ p.families then
      match child r t c.input with
      | none => .fail
      | some u => .call (⟨c.family,h⟩,u) fun y => follow p f r t more ((c.result,y)::env)
    else .fail

def select (p : Plan) (f : Member p) (t : Tree p.inputs) :=
  p.rules.find? (fun r => decide (r.family = f.val ∧ (r.ctor,r.fields.length) = head t))

def rules (p : Plan) (x : Request p) : Body (Result p) x :=
  match select p x.1 x.2 with
  | none => .fail
  | some r => follow p x.1 r x.2 r.calls []

-- A clause and each of its premises name their own relation. Even at
-- identical argument sorts a derivation for a sibling is insufficient.
mutual
  inductive Derives (p : Plan) : String → Tree p.inputs → Tree p.outputs → Prop where
    | apply {r : Clause} {t : Tree p.inputs} {env out} :
        r ∈ p.rules → (r.ctor,r.fields.length) = head t →
        Premises p r t r.calls [] env → r.result.construct env = some out →
        Derives p r.family t out

  inductive Premises (p : Plan) : Clause → Tree p.inputs →
      List Call → Env p.outputs → Env p.outputs → Prop where
    | nil : Premises p r t [] env env
    | cons {c : Call} : child r t c.input = some u → Derives p c.family u y →
        Premises p r t rest ((c.result,y) :: env) final →
        Premises p r t (c :: rest) env final
end

variable {p : Plan} {r : Clause} {t : Tree p.inputs} {f : Member p}

theorem selected (found : select p f t = some r) :
    r ∈ p.rules ∧ r.family = f.val ∧ (r.ctor,r.fields.length) = head t := by
  unfold select at found
  exact ⟨List.mem_of_find?_eq_some found,by simpa using List.find?_some found⟩

abbrev size (p : Plan) (x : Request p) := rank x.2
abbrev claim (p : Plan) (x : Request p) := Derives p x.1.val x.2

private theorem follow_ready (f : Member p) (shape : (r.ctor,r.fields.length) = head t)
    (valid : r.valid p = true) (calls : List Call) (env : Env p.outputs)
    (inputs : ∀ c ∈ calls, c ∈ r.calls)
    (outputs : ∀ i ∈ r.calls.map Call.result, i ∈ calls.map Call.result ∨ i ∈ env.map Prod.fst) :
    Ready (size p) (follow p f r t calls env) := by
  obtain ⟨_,_,scope,ok⟩ := schedule valid
  induction calls generalizing env with
  | nil =>
    obtain ⟨u,hu⟩ := output_covered ok env (fun i hi => by simpa using outputs i hi)
    rw [follow,hu]
    exact .done
  | cons c rest ih =>
    have hit := inputs c (by simp)
    obtain ⟨u,hu⟩ := child_exists shape (scope c hit).2.2.1
    rw [follow,dif_pos ((members valid).2 c hit),hu]
    refine .call (smaller hu) ?_
    intro y
    refine ih _ (fun x hx => inputs x (List.mem_cons_of_mem _ hx)) ?_
    intro i hi
    have := outputs i hi
    simp only [List.map_cons, List.mem_cons] at this ⊢
    grind

private theorem follow_builds (calls : List Call) (env : Env p.outputs)
    (safe : Ready (size p) (follow p f r t calls env))
    (intro : ∀ ys out, Premises p r t calls env ys → r.result.construct ys = some out →
      Derives p f.val t out) :
    Builds (claim p) (follow p f r t calls env) := by
  induction calls generalizing env with
  | nil =>
    rw [follow] at safe ⊢
    split at safe <;> rename_i h
    · exact .done (intro _ _ .nil h)
    · cases safe
  | cons c rest ih =>
    rw [follow] at safe ⊢
    split at safe
    · rename_i member
      rw [dif_pos member]
      split at safe <;> rename_i h
      · cases safe
      · cases safe with
        | call _ ready =>
          apply Builds.call
          intro y proof
          exact ih _ (ready y) (fun ys out prem => intro ys out (.cons h proof prem))
    · cases safe

theorem ready_builds (ok : validate p = true) (x : Request p) :
    Ready (size p) (rules p x) ∧ Builds (claim p) (rules p x) := by
  obtain ⟨f,t⟩ := x
  obtain ⟨valid,cover⟩ := coverage ok
  unfold rules
  dsimp only
  split
  · rename_i missing
    have mem : head t ∈ p.inputs := by cases t with | node op _ => exact op.property
    obtain ⟨r,hr,shape⟩ := cover _ f.property _ mem
    exact absurd (decide_eq_true shape) (List.find?_eq_none.mp missing r hr)
  · rename_i r found
    obtain ⟨member,family,shape⟩ := selected found
    have safe := follow_ready f shape (valid r member) r.calls [] (fun _ h => h) (fun _ h => .inl h)
    refine ⟨safe,follow_builds _ _ safe ?_⟩
    rw [← family]
    exact fun _ _ => .apply member shape

theorem complete (ok : validate p = true) (f : Member p) (x : Tree p.inputs) :
    ∃ y, run (rules p) (rank x + 1) (f,x) = some y ∧ Derives p f.val x y :=
  Totality.total (fun t => (ready_builds ok t).1) (fun t => (ready_builds ok t).2)
    _ (f,x) (Nat.lt_succ_self _)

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

private def binder (row : String × Nat) : Option Binder := do
  match row.1.splitOn " " with
  | [kind,i,"0",sort] =>
    guard (kind == "implicit" || kind == "named")
    guard ((← index i) = row.2)
    return .param (kind == "implicit") (← identifier sort)
  | ["call",i,"w",f,x,y] =>
    guard ((← index i) = row.2)
    return .call (← identifier f) (← index x) (← index y)
  | _ => failure

private def readOutput (row : String) : Option Output := do
  match row.splitOn " " with
  | ["alias",i] => return .alias (← index i)
  | "return" :: h :: xs => return .make (← identifier h) (← xs.mapM index)
  | _ => failure

private def clause (rows : List String) : Option Clause := do
  let intro :: tail := rows | failure
  let ["clause",name] := intro.splitOn " " | failure
  let "end" :: out :: input :: params := tail.reverse | failure
  let "head" :: f :: h :: xs := input.splitOn " " | failure
  guard (params.length ≤ 4096)
  let telescope ← params.reverse.zipIdx.mapM binder
  return ⟨← identifier name,← identifier f,telescope,← identifier h,← xs.mapM index,← readOutput out⟩

def decode (s : String) : Option Plan := do
  guard (s.utf8ByteSize ≤ 262144)
  let header :: rows := s.trim.splitOn "\n" | failure
  let ["NO-RULE-TREE-1",f,src,dst] := header.splitOn " " | failure
  let (members,rows) := rows.span (·.startsWith "member ")
  let others ← members.mapM fun l => do
    let ["member",g] := l.splitOn " " | failure
    identifier g
  let (ins,rows) := rows.span (·.startsWith "input ")
  let (outs,rows) := rows.span (·.startsWith "output ")
  let blocks := rows.splitBy (fun row _ => row != "end")
  guard (others.length + ins.length + outs.length + blocks.length ≤ 4096)
  return ⟨← identifier f,others,← identifier src,← identifier dst,← ins.mapM constructor,
    ← outs.mapM constructor,← blocks.mapM clause⟩

def accept (s : String) : Bool :=
  match decode s with
  | some p => validate p
  | none => false

theorem checked {s : String} (h : accept s = true) :
    ∃ p, decode s = some p ∧ validate p = true ∧ ∀ (f : Member p) (x : Tree p.inputs),
      ∃ y, run (rules p) (rank x + 1) (f,x) = some y ∧ Derives p f.val x y := by
  unfold accept at h
  split at h
  · rename_i p parsed
    exact ⟨p,parsed,h,complete h⟩
  · contradiction

#print axioms names_unique
#print axioms members
#print axioms schedule
#print axioms ready_builds
#print axioms checked
end No.RuleTree

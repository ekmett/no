import IndexEvents

/- Select a public application tree from a source telescope alone.
   A leaf is a typed linear read or a finite choice of fully specialized
   declarations. Every candidate at a leaf has the same premises. -/
namespace No.Pattern
open Index

inductive Tree where
  | port (a : Ty)
  | heads (es : List Proof)
  | app (domain : Ty) (fn arg : Tree)

-- Erased parameters are initially unknown. A position in the result
-- determines a value. Every repeated occurrence must agree with it.
private structure Answers where
  indices : Array (Option Ix)
  types : Array (Option Ty)

private def assign {α : Type} [DecidableEq α] (xs : Array (Option α)) (i : Nat)
    (a : α) : Option (Array (Option α)) := do
  match ← xs[i]? with
  | some b => guard (a = b); return xs
  | none => return xs.setIfInBounds i (some a)

-- A raised argument has a unique preimage. Lowering followed by
-- raising detects references to a binder introduced inside the pattern.
private def recover {α : Type} [DecidableEq α] (drop lift : α → α) (x : α) : Option α :=
  let y := drop x
  if lift y = x then some y else none

private theorem recover_iff {α : Type} [DecidableEq α] {drop lift : α → α}
    (cancel : ∀ x, drop (lift x) = x) (x y : α) :
    recover drop lift x = some y ↔ lift y = x := by
  constructor
  · simp only [recover]
    split
    · rintro h
      rw [← Option.some.inj h]
      assumption
    · simp
  · rintro rfl
    simp [recover,cancel]

def lowerIndex (n : Nat) :=
  recover (replace fun j => .var (j-n)) (replace fun j => .var (j+n))

theorem lowerIndex_iff (n : Nat) (x y : Ix) :
    lowerIndex n x = some y ↔ replace (fun j => .var (j+n)) y = x := by
  apply recover_iff
  intro z
  induction z <;> simp_all [replace]

def lowerType (m t n : Nat) :=
  recover (renAll (· - n) (· - t) (· - m)) (renAll (· + n) (· + t) (· + m))

theorem lowerType_iff (m t n : Nat) (x y : Ty) :
    lowerType m t n x = some y ↔ renAll (· + n) (· + t) (· + m) y = x := by
  apply recover_iff
  intro z
  have sub (i : Nat) : (fun j => j-i) ∘ (fun j => j+i) = id := by
    funext; simp
  rw [renAll_comp,sub,sub,sub]
  -- The identity renaming cancels against identity substitution.
  have undo (a : Ty) : mixed Ix.var Ty.tvar (renAll id id id a) = a :=
    mixed_ren (fun _ => rfl) (fun _ => rfl) a
  rw [← undo (renAll id id id z),renAll_comp]
  exact undo z

private structure Depth where
  n : Nat := 0
  t : Nat := 0
  m : Nat := 0

private def index (d : Depth) (a b : Ix) (s : Answers) : Option Answers := do
  match a,b with
  | .var i,_ =>
    if i < d.n then
      guard (a = b)
      return s
    let x ← lowerIndex d.n b
    return { s with indices := ← assign s.indices (i-d.n) x }
  | .add x y,.add u v | .mul x y,.mul u v =>
    index d y v (← index d x u s)
  -- Arithmetic can fold after instantiation. Leave this equality to
  -- replay. It supplies no information about an unknown operand.
  | .add ..,.lit _ | .mul ..,.lit _ => return s
  | _,_ => guard (a = b); return s

mutual
  private def matchTy (d : Depth) (a b : Ty) (s : Answers) : Option Answers := do
    match a,b with
    | .tvar i,_ =>
      if i < d.t then
        guard (a = b)
        return s
      return { s with types := ← assign s.types (i-d.t) (← lowerType d.m d.t d.n b) }
    | .family p xs,.family q ys =>
      guard (p = q)
      matchArgs d xs ys s
    | .motive i x,.motive j y =>
      guard (i = j)
      index d x y s
    | .arr q x y,.arr r u v =>
      guard (q = r)
      matchTy d y v (← matchTy d x u s)
    | .arr q x y,.pi r v =>
      -- Specializing a domain to nat introduces an extra index slot.
      guard (q = r)
      matchTy d y (← IndexEvents.strengthen? v) (← matchTy d x (.base .nat) s)
    | .pi q x,.pi r y =>
      guard (q = r)
      matchTy { d with n := d.n+1 } x y s
    | .allTy x,.allTy y => matchTy { d with t := d.t+1 } x y s
    | .allMotive x,.allMotive y => matchTy { d with m := d.m+1 } x y s
    | .both x y,.both u v => matchTy d y v (← matchTy d x u s)
    | .neg x,.neg y => matchTy d x y s
    | _,_ => guard (a = b); return s
  termination_by structural a

  private def matchArgs (d : Depth) (xs ys : Args) (s : Answers) : Option Answers := do
    match xs,ys with
    | .nil,.nil => return s
    | .nat x xs,.nat y ys => matchArgs d xs ys (← index d x y s)
    | .ty x xs,.ty y ys => matchArgs d xs ys (← matchTy d x y s)
    | _,_ => failure
  termination_by structural xs
end

-- The result must have a rigid head. Function parameters after the
-- erased prefix are ordinary linear obligations, in declaration order.
private def output : Ty → Nat → Option (Ty × Nat)
  | .arr .one _ b,i => output b (i+1)
  | a@(.base _),i | a@(.family ..),i => some (a,i)
  | _,_ => none

private def parameters : Ty → Nat → Nat → Option (Ty × Nat × Answers)
  | .allTy b,n,t => parameters b n (t+1)
  | .pi .zero b,n,t => parameters b (n+1) t
  | a,n,t => do
    let (pat,arity) ← output a 0
    return (pat,arity,⟨Array.replicate n none,Array.replicate t none⟩)

private abbrev Work := StateT Nat Option

private def spend (cost := 1) : Work Unit := do
  let n ← get
  guard (cost ≤ n)
  set (n-cost)

-- Replay from the outside in, so we consume the last slot of the
-- appropriate sort at each step. No solution is chosen for an unused
-- parameter, even if its type happens to have a known inhabitant.
private def specialize (head : Ty) (id : Nat) (s : Answers) : Work (Ty × Proof) := do
  let mut a := head
  let mut e := Proof.localVar id
  let mut s := s
  -- Each step pays for its inputs before the bounded instantiator runs
  -- and for the raw expansion before normalization can shrink it.
  spend (dimensions a).1
  for _ in [:s.indices.size + s.types.size] do
    match a with
    | .pi .zero b =>
      let some (some x) := s.indices.back? | failure
      spend x.dimensions.1
      let some t := IndexEvents.specializeNat b x | failure
      spend (dimensions t).1
      a := normal t
      e := .atNat .zero b e x
      s := { s with indices := s.indices.pop }
    | .allTy b =>
      let some (some x) := s.types.back? | failure
      spend (dimensions x).1
      let some t := IndexEvents.specializeTy b x | failure
      spend (dimensions t).1
      a := normal t
      e := .atTy b x e
      s := { s with types := s.types.pop }
    | _ => failure
  return (a,e)

-- A previously ordinary premise can specialize to nat. Recover it
-- only if weakening reconstructs the entire remaining codomain.
private def domains : Nat → Ty → Option (List Ty)
  | 0,_ => some []
  | k+1,.arr .one a b => return a :: (← domains k b)
  | k+1,.pi .one b => return .base .nat :: (← domains k (← IndexEvents.strengthen? b))
  | _,_ => none

-- Group only after replaying all erased arguments. Source order fixes
-- the head ordinals. A declaration has a single lexical address and
-- the matcher provides at most one specialization for that address.
private structure Heads where
  inputs : List Ty
  terms : List Proof
  height : Nat

private def select (locals globals : List Ty) (goal : Ty) : Work (Option Heads) := do
  let mut found := none
  for a in globals, i in [:globals.length] do
    spend
    let some (pat,arity,s) := parameters a 0 0 | continue
    let some args := matchTy {} pat goal s | continue
    let (t,e) ← specialize a (locals.length+i) args
    let some ds := domains arity t | failure
    -- Deferred arithmetic equalities must agree after specializing.
    -- PlanTree.valid checks the assembled terms against the full scope.
    if t = ds.foldr (arrow .one) goal then
      let height := 1+args.indices.size+args.types.size
      match found with
      | none => found := some (Heads.mk ds [e] height)
      | some prev =>
        guard (ds = prev.inputs)
        found := some ⟨ds,e::prev.terms,max height prev.height⟩
  return found

private def build (locals globals : List Ty) (path : List Ty) (goal : Ty) :
    Nat → Work (Tree × Nat)
  | 0 => failure
  | depth+1 => do
    spend (dimensions goal).1
    guard (!path.contains goal)
    let found ← select locals globals goal
    if locals.contains goal then
      guard found.isNone
      return (.port goal,1)
    let some head := found | failure
    let mut tree := Tree.heads head.terms.reverse
    let mut height := head.height
    for a in head.inputs do
      let (arg,h) ← build locals globals (goal::path) a depth
      height := max height h + 1
      guard (height ≤ 256)
      tree := .app a tree arg
    return (tree,height)

-- The caller shares this budget across the entire public statement.
def derive (locals globals : List Ty) (goal : Ty) : StateT Nat Option Tree := do
  guard (inBounds goal && locals.all inBounds && globals.all inBounds)
  let (tree,_) ← build locals globals [] goal 256
  return tree

#print axioms lowerIndex_iff
#print axioms lowerType_iff
end No.Pattern

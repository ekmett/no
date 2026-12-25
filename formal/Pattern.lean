import IndexEvents
import Relative

/- Build a family of applications from a source telescope alone.
   Heads sharing a multiset of premises use one argument tree. Different
   trees can still share a permutation of their linear leaves. -/
namespace No.Pattern
open Index

-- Each digit selects a position in the remaining list. Selecting the
-- first still available occurrence of a type keeps repeats in order.
namespace Exchange

def align [BEq α] (xs : List α) : List α → Option (List Nat)
  | [] => if xs.isEmpty then some [] else none
  | y::ys => do
    let i ← xs.idxOf? y
    return i :: (← align (xs.eraseIdx i) ys)

def move : List Nat → List α → List α
  | [], xs => xs
  | i::is, xs =>
    match xs[i]? with
    | some x => x :: move is (xs.eraseIdx i)
    | none => xs

def undo : List Nat → List α → List α
  | [], xs => xs
  | _::_, [] => []
  | i::is, x::xs =>
    if i ≤ xs.length then (undo is xs).insertIdx i x else x::xs

private theorem restore {xs : List α} {i x} (hit : xs[i]? = some x) :
    (xs.eraseIdx i).insertIdx i x = xs := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons a as ih =>
    cases i with
    | zero => simp at hit; simp [hit]
    | succ i =>
      change as[i]? = some x at hit
      simp [ih hit]

theorem perm (ns : List Nat) (xs : List α) : xs.Perm (move ns xs) := by
  induction ns generalizing xs with
  | nil => simp [move]
  | cons i is ih =>
    rw [move]
    split
    next x hit =>
      have inside := (List.getElem?_eq_some_iff.mp hit).choose
      have bound : i ≤ (xs.eraseIdx i).length := by
        rw [List.length_eraseIdx_of_lt inside]; omega
      have first := List.perm_insertIdx x (xs.eraseIdx i) bound
      rw [restore hit] at first
      exact first.trans (.cons x (ih _))
    · exact .refl _

@[simp] theorem undo_move (ns : List Nat) (xs : List α) : undo ns (move ns xs) = xs := by
  induction ns generalizing xs with
  | nil => rfl
  | cons i is ih =>
    rw [move]
    split
    next x hit =>
      have inside := (List.getElem?_eq_some_iff.mp hit).choose
      rw [undo,← (perm is _).length_eq,List.length_eraseIdx_of_lt inside,
        if_pos (by omega),ih,restore hit]
    next hit =>
      have := List.getElem?_eq_none_iff.mp hit
      cases xs with
      | nil => rfl
      | cons x xs =>
        rw [undo,if_neg (by simp at this; omega)]

@[simp] theorem move_undo (ns : List Nat) (xs : List α) : move ns (undo ns xs) = xs := by
  induction ns generalizing xs with
  | nil => rfl
  | cons i is ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have len := (perm is (undo is xs)).length_eq
      rw [ih] at len
      rw [undo]
      split
      next ok =>
        rw [move,List.getElem?_insertIdx_self,len,if_pos ok,List.eraseIdx_insertIdx_self,ih]
      next bad =>
        have large : (x::xs).length ≤ i := by simp; omega
        rw [move,List.getElem?_eq_none_iff.mpr large]

theorem move_map (ns : List Nat) (xs : List α) (f : α → β) :
    move ns (xs.map f) = (move ns xs).map f := by
  induction ns generalizing xs with
  | nil => rfl
  | cons i is ih =>
    have drop : (xs.map f).eraseIdx i = (xs.eraseIdx i).map f := by
      simp [List.eraseIdx_eq_take_drop_succ]
    rw [move,move,List.getElem?_map,drop,ih]
    cases xs[i]? <;> rfl

private theorem first [BEq α] [LawfulBEq α] {xs : List α} {i x}
    (hit : xs.idxOf? x = some i) : xs[i]? = some x := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons a as ih =>
    rw [List.idxOf?_cons] at hit
    split at hit
    next he => simp at he hit; subst i; simp [he]
    · obtain ⟨j,got,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ih got

theorem aligned [BEq α] [LawfulBEq α] {xs ys : List α} {ns}
    (ok : align xs ys = some ns) : move ns xs = ys := by
  induction ys generalizing xs ns with
  | nil => cases xs <;> simp_all [align,move]
  | cons y ys ih =>
    simp [align,Option.bind_eq_some_iff] at ok
    obtain ⟨i,hit,order,next,rfl⟩ := ok
    rw [move,first hit]
    exact congrArg (List.cons y) (ih next)

theorem align_iff [BEq α] [LawfulBEq α] {xs ys : List α} :
    (align xs ys).isSome ↔ xs.Perm ys := by
  constructor
  · intro ok
    obtain ⟨ns,found⟩ := Option.isSome_iff_exists.mp ok
    exact aligned found ▸ perm ns xs
  · intro p
    induction ys generalizing xs with
    | nil => cases xs <;> simp_all [align]
    | cons y ys ih =>
      have inside : y ∈ xs := p.mem_iff.mpr (by simp)
      have found : (xs.idxOf? y).isSome := by simp [Option.isSome_iff_ne_none,inside]
      obtain ⟨i,hit⟩ := Option.isSome_iff_exists.mp found
      have prev := (List.perm_cons_erase inside).symm.trans p
      rw [List.erase_eq_eraseIdx,hit] at prev
      obtain ⟨ns,next⟩ := Option.isSome_iff_exists.mp (ih prev.cons_inv)
      simp [align,hit,next]

#print axioms perm
#print axioms undo_move
#print axioms move_undo
#print axioms move_map
#print axioms aligned
#print axioms align_iff
end Exchange

-- Only heads whose argument order differs from the first need an entry.
-- Each key names a lexical declaration, including its local offset.
abbrev Orders := Std.HashMap Nat (List Nat)

def owner : Proof → Nat
  | .localVar i => i
  | .atTy _ _ f | .atNat _ _ f _ | .atMotive _ _ f | .app _ _ f _ => owner f
  | _ => 0

-- A branch is recognized by the declaration at the root of the
-- supplied application. Its linear inputs occupy the left tree's order.
structure Branch where
  first : Std.HashSet Nat
  order : List Nat
  left : Nat
  right : Nat

-- In the body, group the leaves at the binder's type first. One of
-- these becomes local address zero. The other leaves refer to captures.
structure Binding where
  domain : Ty
  extra : Nat
  rest : List Ty
  order : List Nat

def Binding.captures (c : Binding) :=
  List.replicate c.extra c.domain ++ c.rest

def Binding.enter (c : Binding) (j : Nat) (js : List Nat) :=
  Exchange.move c.order ((js.map Nat.succ).insertIdx j 0)

def Binding.leave (c : Binding) (xs : List Nat) : Option (List Nat × Nat) := do
  let ys := Exchange.undo c.order xs
  let j ← ys.idxOf? 0
  guard (j ≤ c.extra)
  return ((ys.eraseIdx j).map Nat.pred,j)

inductive Tree where
  | port (a : Ty)
  | heads (result : Ty) (es : List Proof) (orders : Orders)
  | app (domain : Ty) (fn arg : Tree)
  | lam (binding : Binding) (body : Tree)
  | intro (binding : Binding) (body : Tree)
  | pair (order sizes : List Nat) (left right : Tree)
  | choice (branch : Branch) (left right : Tree)

def demand : Tree → List Ty
  | .port a => [a]
  | .heads .. => []
  | .app _ f x => demand f ++ demand x
  | .lam c _ | .intro c _ => c.captures
  | .pair _ _ l _ | .choice _ l _ => demand l

-- Each entry is the radix of one ordinal. Independent subtrees do
-- not require materializing the Cartesian product of their choices.
def bases : Tree → List Nat
  | .port _ => []
  | .heads _ es _ => [es.length]
  | .app _ f x => bases f ++ bases x
  | .lam c t | .intro c t => (c.extra+1)::bases t
  | .pair _ sizes l r => sizes ++ (bases l ++ bases r)
  | .choice b _ _ => [b.left + b.right]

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

-- One decomposition before and after specialization. A directly written
-- nat and a type parameter instantiated at nat both introduce an index
-- binder. It is a movable premise only if the entire codomain is a
-- weakening, including any later premises referring to outer indices.
private def spine : Ty → Option (List Ty × Ty)
  | .arr .one a b => do
    let (ds,r) ← spine b
    return (a::ds,r)
  | .pi .one b => do
    let (ds,r) ← spine b
    return (.base .nat :: (← ds.mapM IndexEvents.strengthen?),← IndexEvents.strengthen? r)
  | a@(.base _) | a@(.family ..) => some ([],a)
  | _ => none

private def parameters : Ty → Nat → Nat → Option (Ty × Answers)
  | .allTy b,n,t => parameters b n (t+1)
  | .pi .zero b,n,t => parameters b (n+1) t
  | a,n,t => do
    let (_,pat) ← spine a
    return (pat,⟨Array.replicate n none,Array.replicate t none⟩)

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

-- Group only after replaying all erased arguments. Source order fixes
-- the head ordinals. A declaration has a single lexical address and
-- the matcher provides at most one specialization for that address.
private structure Heads where
  inputs : List Ty
  terms : List Proof
  orders : Orders
  height : Nat

-- Preserve declaration order within a group and first occurrence
-- between groups. Only one argument tree is built per multiset.
private def group (ds : List Ty) (e : Proof) (height : Nat) : List Heads → Work (List Heads)
  | [] => pure [⟨ds,[e],{},height⟩]
  | h::hs => do
    let order := if ds = h.inputs then some [] else Exchange.align h.inputs ds
    match order with
    | some ns =>
      let orders := if ns.isEmpty then h.orders else h.orders.insert (owner e) ns
      return ⟨h.inputs,e::h.terms,orders,max height h.height⟩ :: hs
    | none =>
      spend
      return h :: (← group ds e height hs)

private def select (objects : Nat) (globals : List Ty) (goal : Ty) : Work (List Heads) := do
  let mut found := []
  for a in globals, i in [:globals.length] do
    spend
    let some (pat,s) := parameters a 0 0 | continue
    let some args := matchTy {} pat goal s | continue
    let (t,e) ← specialize a (objects+i) args
    let some (ds,_) := spine t | failure
    -- Deferred arithmetic equalities must agree after specializing.
    -- PlanTree.valid checks the assembled terms against the full scope.
    if t = ds.foldr (arrow .one) goal then
      found ← group ds e (1+args.indices.size+args.types.size) found
  return found

-- A shape-changing choice has one bounded ordinal. Never multiply
-- unchecked cardinalities. Independent sites outside such choices
-- continue to use separate words, with no limit on their joint product.
def boundedProduct : List Nat → Nat → Option Nat
  | [], m => some m
  | n::ns, m => do
    guard (0 < n ∧ n ≤ 2^256 ∧ m*n ≤ 2^256)
    boundedProduct ns (m*n)

private def choice (head : Heads) (l r : Tree) : Option Tree := do
  let some order := Exchange.align (demand l) (demand r) | failure
  let n ← boundedProduct (bases l) 1
  let m ← boundedProduct (bases r) 1
  guard (n+m ≤ 2^256)
  return .choice ⟨Std.HashSet.ofList (head.terms.map owner),order,n,m⟩ l r

def abstractInput (a : Ty) (xs : List Ty) : Option Binding := do
  let k+1 := xs.count a | failure
  let rest := xs.filter (· != a)
  let order ← Exchange.align (List.replicate (k+1) a ++ rest) xs
  return ⟨a,k,rest,order⟩

private theorem collect (a : Ty) (xs : List Ty) :
    (List.replicate (xs.count a) a ++ xs.filter (· != a)).Perm xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases eq : x = a
    · subst x
      simpa [List.count_cons,List.replicate_succ] using List.Perm.cons a ih
    · simpa [List.count_cons,eq] using List.perm_middle.trans (List.Perm.cons x ih)

theorem abstract_iff (a : Ty) (xs : List Ty) :
    (abstractInput a xs).isSome ↔ a ∈ xs := by
  rw [← List.count_pos_iff]
  cases c : xs.count a with
  | zero => simp [abstractInput,c]; rfl
  | succ k =>
    have ok := Exchange.align_iff.mpr (collect a xs)
    rw [c] at ok
    obtain ⟨order,found⟩ := Option.isSome_iff_exists.mp ok
    simp [abstractInput,c,found]

private def build (objects : Nat) (locals globals : List Ty) (path : List Ty) (goal : Ty) :
    Nat → Work (Tree × Nat)
  | 0 => failure
  | depth+1 => do
    spend (dimensions goal).1
    -- A matching linear input is the public plan's first choice.
    -- PermutationTape checks whether all such demands fit together.
    if locals.contains goal then return (.port goal,1)
    guard (!path.contains goal)
    if let .arr .one a b := goal then
      guard (locals.length < 256)
      let (body,h) ← build (objects+1) (a::locals) globals (goal::path) b depth
      let leaves := demand body
      guard (leaves.length ≤ locals.length+1 ∧ h < 256)
      let some c := abstractInput a leaves | failure
      return (.lam c body,h+1)
    if let .pi .one b := goal then
      guard (locals.length < 256)
      let (body,h) ← build objects (.base .nat :: locals.map weaken) (globals.map weaken)
        ((goal::path).map weaken) b depth
      let leaves := demand body
      guard (leaves.length ≤ locals.length+1 ∧ h < 256)
      -- The local is a natural. All captured types must come from
      -- the outer scope, even if the body depends on the new index.
      let some prior := leaves.mapM IndexEvents.strengthen? | failure
      let some c := abstractInput (.base .nat) prior | failure
      return (.intro c body,h+1)
    if let .both a b := goal then
      let (l,hl) ← build objects locals globals (goal::path) a depth
      let (r,hr) ← build objects locals globals (goal::path) b depth
      let h := max hl hr
      let xs := demand l
      let ys := demand r
      guard (h < 256 ∧ xs.length ≤ locals.length ∧ ys.length = xs.length)
      let some order := Exchange.align xs ys | failure
      -- Keep one address vector. Each additional arm can only
      -- permute the very same captures at matching types.
      return (.pair order (Relative.bases ys) l r,h+1)
    let found ← select objects globals goal
    let mut result := none
    for head in found.reverse do
      let mut tree := Tree.heads goal head.terms.reverse head.orders
      let mut heights := []
      for a in head.inputs do
        let (arg,h) ← build objects locals globals (goal::path) a depth
        heights := h :: heights
        tree := .app a tree arg
      -- Moving a deep child to an earlier argument increases its height
      -- in a left-associated application. Charge the worst legal order.
      let hs := heights.reverse
      let extent := fun xs : List Nat => xs.foldl (fun h x => max h x + 1) head.height
      let mut height := extent hs
      for (_,order) in head.orders do
        height := max height (extent (Exchange.move order hs))
      guard (height ≤ 256)
      if let some (r,h) := result then
        let some joined := choice head tree r | failure
        tree := joined
        height := max height h
      result := some (tree,height)
    let some out := result | failure
    return out

-- The caller shares this budget across the entire public statement.
def derive (objects : Nat) (locals globals : List Ty) (goal : Ty) : StateT Nat Option Tree := do
  guard (locals.length ≤ 256)
  guard (inBounds goal && locals.all inBounds && globals.all inBounds)
  let (tree,_) ← build objects locals globals [] goal 256
  return tree

#print axioms abstract_iff
#print axioms lowerIndex_iff
#print axioms lowerType_iff
end No.Pattern

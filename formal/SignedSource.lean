import FindText

/- Decode one scalar LF family and a query. The same source determines
   both the plan and the integer predicates used to check an answer.
   Compiler temporaries never occur in the source semantics. -/
namespace No.SignedText
open FindText

inductive Op where
  | add | mul | sub
  deriving DecidableEq, Hashable

def Op.eval : Op → Int → Int → Int
  | .add => (· + ·)
  | .mul => (· * ·)
  | .sub => (· - ·)

inductive Expr where
  | arg (i : Nat)
  | lit (z : Int)
  | bin (op : Op) (l r : Expr)

def Expr.eval (a : Array Int) : Expr → Int
  | .arg i => a[i]?.getD 0
  | .lit z => z
  | .bin op l r => op.eval (l.eval a) (r.eval a)

-- The integer plan forgets the distinction between a natural operation
-- and a widened one. Keep that distinction for comparison with LF terms.
inductive Operand where
  | arg (i : Nat) (natural : Bool)
  | lit (z : Int) (natural : Bool)
  | widen (x : Operand)
  | bin (op : Op) (natural : Bool) (x y : Operand)
  deriving DecidableEq

def Operand.natural : Operand → Bool
  | .arg _ n | .lit _ n | .bin _ n .. => n
  | .widen _ => false

def Operand.promote (x : Operand) (natural : Bool) :=
  if x.natural && !natural then widen x else x

def Operand.erase : Operand → Expr
  | .arg i _ => .arg i
  | .lit z _ => .lit z
  | .widen x => x.erase
  | .bin op _ x y => .bin op x.erase y.erase

@[simp] theorem Operand.erase_promote (x : Operand) (n : Bool) :
    (x.promote n).erase = x.erase := by
  unfold promote
  split <;> rfl

structure Atom where
  lhs : Operand
  rhs : Operand
  natural : Bool
  less : Bool
  negated : Bool
  deriving DecidableEq

def Atom.left (t : Atom) := t.lhs.erase
def Atom.right (t : Atom) := t.rhs.erase

def Atom.holds (a : Array Int) (t : Atom) : Prop :=
  let x := t.left.eval a
  let y := t.right.eval a
  (if t.less then x < y else x ≠ y) ↔ t.negated = false

-- Membership may evaluate the same body for many candidate tuples.
-- Evaluate directly so the erased tree is never rebuilt per candidate.
private def Operand.run (a : Array Int) : Operand → Int
  | .arg i _ => a[i]?.getD 0
  | .lit z _ => z
  | .widen x => x.run a
  | .bin op _ x y => op.eval (x.run a) (y.run a)

private theorem Operand.run_eq (a : Array Int) (x : Operand) : x.run a = x.erase.eval a := by
  induction x <;> simp_all [run,erase,Expr.eval]

instance (a : Array Int) (t : Atom) : Decidable (t.holds a) := by
  unfold Atom.holds Atom.left Atom.right
  rw [← Operand.run_eq,← Operand.run_eq]
  dsimp
  split <;> infer_instance

structure Arg where
  natural : Bool
  value : Option Int
  -- First occurrence in the query. Each underscore has its own index.
  origin : Nat

structure Query where
  name : String
  args : Array Arg
  atoms : Array Atom

-- Repeated variables identify values, and fixed arguments pin them.
def Bindings (args : Array Arg) (a : Array Int) :=
  ∀ pair ∈ args.zip a,
    (pair.1.natural = true → 0 ≤ pair.2) ∧ a[pair.1.origin]? = some pair.2 ∧
    (pair.1.value = none ∨ pair.1.value = some pair.2)

-- The statement is independent of addresses, bias and storage width.
def Statement (q : Query) (a : Array Int) :=
  q.args.size = a.size ∧ Bindings q.args a ∧ ∀ t ∈ q.atoms, t.holds a

instance (q : Query) (a : Array Int) : Decidable (Statement q a) := by
  unfold Statement Bindings
  infer_instance

def integer (s : String) : Option Int := do
  guard (s.length ≤ 160)
  let z ← s.toInt?
  guard (toString z == s)
  return z

-- A syntactic widening is legal only on a natural operand. Its runtime
-- value is unchanged. Other mixed operations widen natural operands.
private def expr (vars : List String) (nat : Array Bool) :
    Nat → List String → Option (Operand × List String)
  | 0, _ | _, [] => none
  | fuel+1, "(" :: op :: tail => do
    let (x,rest) ← expr vars nat fuel tail
    if op == "of_nat" then
      let ")" :: more := rest | failure
      guard x.natural
      return (.widen x,more)
    let (y,")" :: more) ← expr vars nat fuel rest | failure
    let kind ← match op with
      | "add" | "int_add" => some Op.add
      | "mul" | "int_mul" => some Op.mul
      | "sub" => some Op.sub
      | _ => none
    let n := x.natural && y.natural && (op == "add" || op == "mul")
    return (.bin kind n (x.promote n) (y.promote n),more)
  | _+1, s :: tail => do
    let i := vars.idxOf s
    if let some n := nat[i]? then return (.arg i n,tail)
    let z ← integer s
    return (.lit z (decide (0 ≤ z)),tail)

private def atom (vars : List String) (nat : Array Bool) (xs : List String) :
    Option (Atom × List String) := do
  let (negated,words) := match xs with
    | "not" :: "(" :: rest => (true,rest)
    | _ => (false,xs)
  let op :: more := words | failure
  guard (op ∈ ["lt", "ne", "int_lt", "int_ne"])
  let (x,rest) ← expr vars nat 256 more
  let (y,tail) ← expr vars nat 256 rest
  let n := x.natural && y.natural && (op == "lt" || op == "ne")
  let t : Atom := ⟨x.promote n,y.promote n,n,op == "lt" || op == "int_lt",negated⟩
  if negated then
    let ")" :: after := tail | failure
    return (t,after)
  return (t,tail)

private def args (nat : Array Bool) (xs : List String) : Option (Array Arg) := do
  let mut result := #[]
  let mut names : Std.HashMap String Nat := {}
  let mut tail := xs
  for n in nat do
    let s :: more := tail | failure
    tail := more
    let i := result.size
    if s == "_" then result := result.push ⟨n,none,i⟩
    else if s.front.isUpper && identifier s then
      let j := names[s]?.getD i
      guard (nat[j]? == some n)
      result := result.push ⟨n,none,j⟩
      names := names.insert s j
    else
      let mut raw := s
      if s == "(" then
        let literal :: ")" :: rest := more | failure
        raw := literal
        tail := rest
      let x ← integer raw
      guard (x ≥ 0 ∨ (s == "(" && !n))
      result := result.push ⟨n,some x,i⟩
  guard (tail == ["."])
  return result

-- The body and family are shared by direct and computed queries.
structure Declaration where
  name : String
  sorts : Array Bool
  atoms : Array Atom
  fields : List String

-- Only an enumerator can discharge a request for all answers.
def declaration (source : String) (allowAll : Bool := false) : Option Declaration := do
  guard (source.utf8ByteSize ≤ 262144)
  let name :: ":" :: ty := tokens source | failure
  guard (constantName name)
  let mut nat := #[]
  let mut rest := ty
  for _ in [:4096] do
    let sort :: "->" :: tail := rest | break
    guard (sort == "int" || sort == "nat")
    nat := nat.push (sort == "nat")
    rest := tail
  let "type" :: "=" :: binder := rest | failure
  let vars := binder.take nat.size
  guard (!nat.isEmpty && vars.length == nat.size && vars.all identifier && vars.Nodup)
  let "=" :: ">" :: body := binder.drop nat.size | failure
  let mut atoms := #[]
  rest := body
  for _ in [:16384] do
    let (t,tail) ← atom vars nat rest
    atoms := atoms.push t
    rest := tail
    let "&" :: more := tail | break
    rest := more
  let "." :: "%query" :: goal := rest | failure
  let rel :: tail := if allowAll && goal.head? == some "all" then goal.drop 1 else goal | failure
  guard (name == rel)
  return ⟨name,nat,atoms,tail⟩

def parse (source : String) (allowAll : Bool := false) : Option Query := do
  let d ← declaration source allowAll
  return ⟨d.name,← args d.sorts d.fields,d.atoms⟩

def Expr.Scoped (n : Nat) : Expr → Prop
  | .arg i => i < n
  | .lit _ => True
  | .bin _ l r => l.Scoped n ∧ r.Scoped n

structure Query.Scoped (q : Query) : Prop where
  origin : ∀ a ∈ q.args, ∃ b, q.args[a.origin]? = some b ∧ b.origin = a.origin ∧ b.value = a.value
  terms : ∀ t ∈ q.atoms, t.left.Scoped q.args.size ∧ t.right.Scoped q.args.size

private theorem expr_scoped {vars nat fuel xs x tail}
    (ok : expr vars nat fuel xs = some (x,tail)) : x.erase.Scoped nat.size := by
  induction fuel generalizing xs x tail with
  | zero => simp [expr] at ok
  | succ fuel ih =>
    rw [expr.eq_def] at ok
    split at ok <;> try contradiction
    · rename_i m op args eq
      obtain rfl : fuel = m := Nat.succ.inj eq
      obtain ⟨⟨l,rest⟩,left,finish⟩ := Option.bind_eq_some_iff.mp ok
      have hl := ih left
      dsimp only at finish
      split at finish
      · split at finish <;> simp [guard,Option.bind_eq_some_iff] at finish
        obtain ⟨_,rfl,_⟩ := finish
        exact hl
      · simp only [pure_bind] at finish
        obtain ⟨⟨r,zs⟩,right,h⟩ := Option.bind_eq_some_iff.mp finish
        have hr := ih right
        split at h <;> try contradiction
        rename_i pair
        obtain ⟨rfl,_⟩ := Prod.mk.inj pair
        split at h <;> simp at h <;> obtain ⟨rfl,_⟩ := h <;>
          simp only [Operand.erase,Operand.erase_promote,Expr.Scoped] <;> exact ⟨hl,hr⟩
    · dsimp only at ok
      split at ok
      · rename_i hit
        simp at ok
        obtain ⟨rfl,_⟩ := ok
        exact (Array.getElem?_eq_some_iff.mp hit).choose
      · simp [Option.bind_eq_some_iff] at ok
        obtain ⟨_,_,rfl,_⟩ := ok
        exact True.intro

private theorem atom_scoped {vars nat xs t tail}
    (ok : atom vars nat xs = some (t,tail)) : t.left.Scoped nat.size ∧ t.right.Scoped nat.size := by
  unfold atom at ok
  split at ok
  split at ok <;> try contradiction
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨l,xs⟩,left,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨r,ys⟩,right,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    all_goals try split at h <;> try contradiction
    all_goals
      simp at h
      obtain ⟨rfl,_⟩ := h
      simp only [Atom.left,Atom.right,Operand.erase_promote]
      exact ⟨expr_scoped left,expr_scoped right⟩

-- The loop invariant tracks remaining iterations. A break discharges
-- its postcondition immediately, a yield spends one element.
private theorem loop {α β : Type} {xs : List α} {init out : β}
    {f : α → β → Option (ForInStep β)} (ok : forIn xs init f = some out)
    (P : Nat → β → Prop) (start : P xs.length init)
    (step : ∀ a s k t, P (k+1) s → f a s = some t →
      match t with
      | .done b => P 0 b
      | .yield b => P k b) : P 0 out := by
  induction xs generalizing init with
  | nil =>
    simp at ok
    exact ok ▸ start
  | cons a xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨t,h,finish⟩ := Option.bind_eq_some_iff.mp ok
    have next := step a init xs.length t start h
    cases t with
    | done b =>
      simp at finish
      exact finish ▸ next
    | yield b => exact ih finish next

-- Origins are fixed points. The parser's name table refers only to
-- previously emitted unpinned arguments at their canonical coordinates.
private def Origin (as : Array Arg) (i : Nat) (v : Option Int) : Prop :=
  ∃ b, as[i]? = some b ∧ b.origin = i ∧ b.value = v

private theorem Origin.push {as i v} (h : Origin as i v) (a : Arg) : Origin (as.push a) i v := by
  obtain ⟨b,slot,key,pin⟩ := h
  have inside := (Array.getElem?_eq_some_iff.mp slot).choose
  exact ⟨b,by rw [Array.getElem?_push,if_neg (Nat.ne_of_lt inside),slot],key,pin⟩

private theorem Origin.here (as : Array Arg) (n v) :
    Origin (as.push ⟨n,v,as.size⟩) as.size v :=
  ⟨_,Array.getElem?_push_eq,rfl,rfl⟩

private structure Roots (as : Array Arg) (names : Std.HashMap String Nat) : Prop where
  args : ∀ a ∈ as, Origin as a.origin a.value
  names : ∀ (s : String) i, names[s]? = some i → Origin as i none

private theorem Roots.push {as names} (h : Roots as names) {a : Arg}
    (hit : Origin (as.push a) a.origin a.value) : Roots (as.push a) names := by
  constructor
  · intro b hb
    rcases Array.mem_push.mp hb with old | rfl
    · exact (h.args _ old).push _
    · exact hit
  · intro s i atName
    exact (h.names s i atName).push _

private theorem Roots.named {as names} (h : Roots as names) (s : String) (n : Bool) :
    let j := names[s]?.getD as.size
    Roots (as.push ⟨n,none,j⟩) (names.insert s j) := by
  intro j
  have hit : Origin (as.push ⟨n,none,j⟩) j none := by
    unfold j
    cases seen : names[s]? with
    | none => exact Origin.here as n none
    | some i => exact (h.names s i seen).push _
  have next := h.push hit
  refine ⟨next.args,?_⟩
  intro t i seen
  rw [Std.HashMap.getElem?_insert] at seen
  split at seen
  · exact Option.some.inj seen ▸ hit
  · exact next.names t i seen

private theorem args_scoped {nat xs as} (ok : args nat xs = some as) :
    as.size = nat.size ∧ ∀ a ∈ as, Origin as a.origin a.value := by
  unfold args at ok
  obtain ⟨⟨names,result,tail⟩,run,finish⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp finish
  obtain rfl : result = as := Option.some.inj eq
  rw [← Array.forIn_toList] at run
  suffices Roots result names ∧ result.size + 0 = nat.size from ⟨this.2,this.1.args⟩
  apply loop run (fun k state =>
    Roots state.snd.fst state.fst ∧ state.snd.fst.size + k = nat.size)
  · exact ⟨⟨by simp,by simp⟩,by simp⟩
  rintro n ⟨env,seen,rest⟩ k out ⟨valid,size⟩ step
  dsimp only at valid size step
  have push (a : Arg) : (seen.push a).size + k = nat.size := by simp; omega
  cases rest with
  | nil => contradiction
  | cons s more =>
    dsimp only at step
    split at step
    · simp at step
      subst out
      exact ⟨valid.push (Origin.here ..),push _⟩
    · split at step
      · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp step
        simp at h
        subst out
        exact ⟨valid.named s n,push _⟩
      · split at step
        all_goals try split at step <;> try contradiction
        all_goals
          simp [Option.bind_eq_some_iff] at step
          obtain ⟨_,_,_,rfl⟩ := step
          exact ⟨valid.push (Origin.here ..),push _⟩

theorem declaration_scoped {source allowAll d} (ok : declaration source allowAll = some d) :
    ∀ t ∈ d.atoms, t.left.Scoped d.sorts.size ∧ t.right.Scoped d.sorts.size := by
  unfold declaration at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨nat,rest⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨⟨atoms,rest⟩,run,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj ok
  dsimp only
  rw [Std.Range.forIn_eq_forIn_range'] at run
  apply loop run (fun _ state => ∀ t ∈ state.fst,
    t.left.Scoped nat.size ∧ t.right.Scoped nat.size)
  · simp
  rintro _ ⟨seen,words⟩ _ out valid step
  obtain ⟨⟨t,tail⟩,hit,h⟩ := Option.bind_eq_some_iff.mp step
  have terms := atom_scoped hit
  dsimp only at h
  split at h <;> simp at h <;> subst out <;>
    exact fun u mem => (Array.mem_push.mp mem).elim (valid u) (fun eq => eq.symm ▸ terms)

theorem parse_scoped {source allowAll q} (ok : parse source allowAll = some q) : q.Scoped := by
  obtain ⟨d,read,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨as,parsed,ok⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj ok
  obtain ⟨size,roots⟩ := args_scoped parsed
  exact ⟨roots,by simpa only [size] using declaration_scoped read⟩

#print axioms declaration_scoped
#print axioms parse_scoped

end No.SignedText

import SignedSource
import QueryRows
import QueryMarks

/- A scalar application exposes the LF goal arguments first, then the
   supplied preimage variables in first-occurrence order. The two
   coordinate sets can overlap. Only direct variables impose aliasing. -/
namespace No.SignedText

namespace Calc

-- Initial indices are query-local. A source underscore always allocates
-- a new variable, including when the enclosing arithmetic repeats.
private structure Names where
  count : Nat := 0
  seen : Std.HashMap String Nat := {}

private abbrev Read := StateT Names Option

private def variableAt (s : String) : Read Calc := do
  guard (LFSyntax.variableName s)
  let ns ← get
  if s ≠ "_" then
    if let some i := ns.seen[s]? then return .var i
  set (⟨ns.count+1,if s = "_" then ns.seen else ns.seen.insert s ns.count⟩ : Names)
  return .var ns.count

private def precedence : String → Nat
  | "*" => 2
  | "+" | "-" => 1
  | _ => 0

-- Prefix add and mul resolve by the known operand sorts. The infix
-- search operators keep their own names in the public ANF rows.
private def knownInt : Calc → Bool
  | .var _ => false
  | .lit _ n => !n
  | .widen _ => true
  | .bin _ force x y => force || x.knownInt || y.knownInt

mutual
  private def term : Nat → List String → Read (Calc × List String)
    | 0, _ | _, [] => failure
    | fuel+1, "(" :: rest => do
      match rest with
      | "-" :: digits :: ")" :: tail =>
        let z ← integer digits
        guard (z ≥ 0)
        return (.lit (-z) false,tail)
      | "of_nat" :: args =>
        let (x, ")" :: tail) ← term fuel args | failure
        return (.widen x,tail)
      | name :: args =>
        if name ∈ ["add","int_add","mul","int_mul","sub"] then
          let (x,more) ← term fuel args
          let (y,")"::tail) ← term fuel more | failure
          let op := if name == "sub" then Op.sub else if name == "add" || name == "int_add"
            then Op.add else Op.mul
          let signed := (name != "add" && name != "mul") || x.knownInt || y.knownInt
          return (.bin op signed x y,tail)
        let (x,more) ← term fuel rest
        let (result,")"::tail) ← infixes fuel 1 x more | failure
        return (result,tail)
      | [] => failure
    | _+1, s :: tail => do
      if let some z := integer s then return (.lit z true,tail)
      return (← variableAt s,tail)
  private def infixes : Nat → Nat → Calc → List String → Read (Calc × List String)
    | 0,_,_,_ => failure
    | _+1,_,x,[] => return (x,[])
    | fuel+1,low,x,s::tail => do
      let level := precedence s
      if level < low then return (x,s::tail)
      let op := if s == "*" then Op.mul else if s == "+" then Op.add else Op.sub
      let (r,more) ← term fuel tail
      let (y,rest) ← infixes fuel (level+1) r more
      infixes fuel low (.bin op false x y) rest
end

private def arguments (d : Declaration) (tokens : List String) : Option (Array Calc × Nat) := do
  let mut names : Names := {}
  let mut xs := tokens
  let mut result := #[]
  for _ in d.sorts do
    let ((x,tail),next) ← term 256 xs names
    names := next
    xs := tail
    result := result.push x
  guard (xs = [";"])
  return (result,names.count)

-- The existing expression parser reads every field after the marker
-- pass has checked argument boundaries on the original tokens.
def fields (d : Declaration) : Option (Array Calc × Nat) := do
  let (tokens,_) ← QueryMarks.read d.sorts.size d.fields
  arguments d tokens

-- A source variable must precede the range used by generated arithmetic
-- definitions. The name table stores only ordinals already allocated.
private def Names.Valid (ns : Names) :=
  ∀ (name : String) i, ns.seen[name]? = some i → i < ns.count

private def Inside (x : Calc) (n : Nat) := ∀ i ∈ x.variables, i < n

private structure Parsed (ns out : Names) (x : Calc) : Prop where
  grows : ns.count ≤ out.count
  valid : out.Valid
  inside : Inside x out.count

private theorem Parsed.earlier {ns out x} (done : Parsed ns out x)
    {start : Names} (le : start.count ≤ ns.count) : Parsed start out x :=
  ⟨Nat.le_trans le done.grows,done.valid,done.inside⟩

private theorem Parsed.binary {ns out x} (done : Parsed ns out x)
    {lhs : Calc} (left : Inside lhs ns.count) (op sign) :
    Parsed ns out (.bin op sign lhs x) := by
  refine ⟨done.grows,done.valid,?_⟩
  intro i hit
  rcases List.mem_append.mp hit with h|h
  · exact Nat.lt_of_lt_of_le (left i h) done.grows
  · exact done.inside i h

-- A named occurrence can reuse an old ordinal. Each underscore and
-- every new name receive the old count, strictly below the new count.
private theorem variable_bound {name ns x out} (ok : Names.Valid ns)
    (read : (variableAt name).run ns = some (x,out)) : Parsed ns out x := by
  have allocate : Parsed ns
      ⟨ns.count+1,if name = "_" then ns.seen else ns.seen.insert name ns.count⟩
      (.var ns.count) := by
    refine ⟨Nat.le_succ _,?_,by simp [Inside,variables]⟩
    intro key i hit
    simp only at hit ⊢
    split at hit
    · exact Nat.lt_succ_of_lt (ok _ _ hit)
    · rw [Std.HashMap.getElem?_insert] at hit
      split at hit
      · cases hit; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (ok _ _ hit)
  unfold variableAt guard at read
  split at read
  · simp only [pure_bind,StateT.run_bind,StateT.run_get] at read
    by_cases anon : name = "_"
    · simp [anon,StateT.run_set] at read
      obtain ⟨rfl,rfl⟩ := read
      simpa [anon] using allocate
    · cases hit : ns.seen[name]? with
      | none =>
        simp [anon,hit,StateT.run_set] at read
        obtain ⟨rfl,rfl⟩ := read
        simpa [anon] using allocate
      | some i =>
        simp [anon,hit] at read
        obtain ⟨rfl,rfl⟩ := read
        exact ⟨Nat.le_refl _,ok,by simpa [Inside,variables] using ok _ _ hit⟩
  · contradiction

private theorem lift_same {o : Option Int} {s t v}
    (ok : (liftM o : Read Int).run s = some (v,t)) : t = s := by
  cases o <;> cases ok
  rfl

private theorem bind_read {r : Read (Calc × List String)} {f : Calc × List String → Read α}
    {ns x out} (h : (r >>= f).run ns = some (x,out)) :
    ∃ y more mid, r.run ns = some ((y,more),mid) ∧ (f (y,more)).run mid = some (x,out) := by
  rw [StateT.run_bind] at h
  obtain ⟨⟨⟨y,more⟩,mid⟩,left,right⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨y,more,mid,left,right⟩

private def Reads (ns : Names) (p : Read (Calc × List String)) :=
  ∀ {x tail out}, p.run ns = some ((x,tail),out) → Parsed ns out x

-- An infix continuation inherits the whole left operand. The terms
-- it parses next may allocate further variables before it combines them.
private theorem parser_bound (fuel : Nat) :
    (∀ input ns, Names.Valid ns → Reads ns (term fuel input)) ∧
    (∀ low lhs input ns, Names.Valid ns → Inside lhs ns.count →
      Reads ns (infixes fuel low lhs input)) := by
  induction fuel with
  | zero =>
    constructor
    · intro input ns ok x tail out read
      rw [term] at read
      contradiction
    · intro low lhs input ns ok left x tail out read
      contradiction
  | succ fuel ih =>
    constructor
    · intro input ns ok x tail out read
      rw [term.eq_def] at read
      split at read
      · contradiction
      · contradiction
      · simp_all only [Nat.succ.injEq]
        subst_vars
        split at read
        · rw [StateT.run_bind] at read
          obtain ⟨⟨z,mid⟩,transfer,rest⟩ := Option.bind_eq_some_iff.mp read
          obtain rfl := lift_same transfer
          dsimp only at rest
          unfold guard at rest
          split at rest
          · cases rest; exact ⟨Nat.le_refl _,ok,by simp [Inside,variables]⟩
          · contradiction
        · obtain ⟨y,ys,mid,first,rest⟩ := bind_read read
          have sub := ih.1 _ _ ok first
          split at rest
          · rename_i pair
            cases pair
            cases rest
            exact ⟨sub.grows,sub.valid,sub.inside⟩
          · contradiction
        · split at read
          · obtain ⟨y,ys,mid,first,rest⟩ := bind_read read
            have l := ih.1 _ _ ok first
            obtain ⟨z,zs,final,second,done⟩ := bind_read rest
            have r := ih.1 _ _ l.valid second
            split at done
            · rename_i pair
              cases pair
              cases done
              exact (r.binary l.inside _ _).earlier l.grows
            · contradiction
          · rw [pure_bind] at read
            obtain ⟨y,ys,mid,first,rest⟩ := bind_read read
            have l := ih.1 _ _ ok first
            obtain ⟨z,zs,final,second,done⟩ := bind_read rest
            have r := ih.2 _ _ _ _ l.valid l.inside second
            split at done
            · rename_i pair
              cases pair
              cases done
              exact r.earlier l.grows
            · contradiction
        · contradiction
      · dsimp only at read
        split at read
        · cases read
          exact ⟨Nat.le_refl _,ok,by simp [Inside,variables]⟩
        · rw [pure_bind,StateT.run_bind] at read
          obtain ⟨⟨y,mid⟩,first,done⟩ := Option.bind_eq_some_iff.mp read
          cases done
          exact variable_bound ok first
    · intro low lhs input ns ok left x tail out read
      cases input with
      | nil => cases read; exact ⟨Nat.le_refl _,ok,left⟩
      | cons op rest =>
        rw [infixes] at read
        dsimp only at read
        split at read
        · cases read; exact ⟨Nat.le_refl _,ok,left⟩
        · rw [pure_bind] at read
          obtain ⟨y,ys,mid,first,more⟩ := bind_read read
          have l := ih.1 _ _ ok first
          obtain ⟨z,zs,final,second,done⟩ := bind_read more
          have r := (ih.2 _ _ _ _ l.valid l.inside second).earlier l.grows
          exact (ih.2 _ _ _ _ r.valid (r.binary left _ _).inside done).earlier r.grows

-- Thread the same scope invariant through the argument loop. Reading
-- another field can allocate new names but never invalidates earlier ones.
private theorem fields_spec {d xs n} (ok : fields d = some (xs,n)) :
    xs.size = d.sorts.size ∧ ∀ x ∈ xs, Inside x n := by
  obtain ⟨⟨tokens,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  change arguments d tokens = some (xs,n) at ok
  unfold arguments at ok
  obtain ⟨⟨names,out,tail⟩,start,rest⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard,Option.bind_eq_some_iff] at rest
  obtain ⟨_,rfl,rfl⟩ := rest
  rw [← Array.forIn_toList] at start
  have done := forIn_ok start (fun k state =>
    state.2.1.size + k = d.sorts.size ∧ state.1.Valid ∧
    ∀ x ∈ state.2.1, Inside x state.1.count)
  suffices finish : out.size + 0 = d.sorts.size ∧ names.Valid ∧
      ∀ x ∈ out, Inside x names.count from ⟨finish.1,finish.2.2⟩
  apply done
  · simp [Names.Valid]
  rintro a ⟨ns,prior,input⟩ k t ⟨size,valid,seen⟩ hit
  obtain ⟨⟨⟨x,more⟩,next⟩,read,last⟩ := Option.bind_eq_some_iff.mp hit
  simp at last
  subst t
  have step := (parser_bound 256).1 input ns valid read
  refine ⟨?_,step.valid,?_⟩
  · simp at size ⊢; omega
  intro y mem
  rcases Array.mem_push.mp mem with old | rfl
  · exact fun i h => Nat.lt_of_lt_of_le (seen y old i h) step.grows
  · exact step.inside

theorem fields_bound {d xs n} (ok : fields d = some (xs,n)) :
    ∀ x ∈ xs, ∀ i ∈ x.variables, i < n := (fields_spec ok).2

#print axioms fields_bound

def remap (slots : Array Nat) : Calc → Option Calc
  | .var i => return .var (← slots[i]?)
  | .lit z n => some (.lit z n)
  | .widen x => return .widen (← remap slots x)
  | .bin op s x y => return .bin op s (← remap slots x) (← remap slots y)

end Calc

structure Equation where
  output : Nat
  natural : Bool
  expr : Calc

-- The graph uses the family telescope. The generated arithmetic query
-- also includes the erased inputs. A variable used in both places is
-- pinned to its first direct occurrence.
structure Application where
  family : Declaration
  args : Array Arg
  equations : List Equation
  casts : Array Bool
  rows : List String
  publicPositions : List Nat

namespace Application

def arity (d : Application) := d.family.sorts.size
def shown (d : Application) (a : Array Int) := a.extract 0 d.arity
def hidden (d : Application) (a : Array Int) := a.extract d.arity a.size

def base (args : Array Arg) (i : Nat) := (args[i]?.map Arg.natural).getD false

-- A directly bound integer keeps its sort, even when its value is
-- positive. A purely hidden operand has a sort determined by its sign.
def native (d : Application) (a : Array Int) (i : Nat) :=
  match d.args[i]? with
  | some x => if x.origin < d.arity then x.natural else decide (0 ≤ a[i]?.getD 0)
  | none => false

-- An equality between signed integers. A cast is computationally
-- inert but its immediate argument must be nonnegative.
def rules (args : Array Arg) (e : Equation) : List Atom :=
  let f := base args
  ⟨.arg e.output e.natural,e.expr.operand f,false,false,true⟩ ::
    e.expr.casts.map fun x => ⟨x.operand f,.lit 0 true,false,true,true⟩

def query (d : Application) : Query :=
  ⟨d.family.name,d.args,d.family.atoms ++ (d.equations.flatMap (rules d.args)).toArray⟩

private def exprFits (n : Nat) : Expr → Bool
  | .arg i => decide (i < n)
  | .lit _ => true
  | .bin _ x y => exprFits n x && exprFits n y

-- Validate the projected references once, before any plan is built.
private def typed (args : Array Arg) (e : Equation) : Bool :=
  (e.expr.require e.natural).any fun ids => ids.all (base args)

def ready (d : Application) : Bool :=
  (d.equations.all (fun e => decide (e.output < d.arity))) &&
  decide (d.arity ≤ d.args.size) &&
  (d.args.all fun a => d.args[a.origin]?.any fun b => b.origin == a.origin && b.value == a.value) &&
  (d.equations.all (typed d.args)) &&
  (d.query.atoms.all fun t => exprFits d.args.size t.left && exprFits d.args.size t.right)

-- Relocating the inputs leaves each output at its declaration
-- position, with the sort assigned to that very field.
def project (slots : Array Nat) : Nat × Bool × Calc → Option Equation :=
  fun (i,n,t) => do return Equation.mk i n (← t.remap slots)

-- Repeated direct arguments select their first occurrence. Computed
-- arguments have their own output slots, even when values coincide.
def publicOrigins (d : Application) := d.publicPositions.mapM fun i => do
  let arg ← d.args[i]?
  guard (arg.value = none)
  return arg.origin

private def layout (d : Declaration) (fields : Array Calc) (count : Nat) (marks : List Nat) :
    Option Application := do
  let mut args : Array Arg := #[]
  let mut direct : Std.HashMap Nat (Nat × Bool) := {}
  let mut required : Std.HashSet Nat := ∅
  let mut used : Std.HashSet Nat := ∅
  let mut calculations := #[]
  for (t,n) in fields.zip d.sorts do
    let j := args.size
    let needed ← t.require n
    required := required.insertMany needed
    match t.inner with
    | .lit z _ => args := args.push ⟨n,some z,j⟩
    | .var i =>
      let domain := t.cast || n
      let (index,prior) := direct.getD i (j,domain)
      guard (domain = prior)
      args := args.push ⟨domain,none,index⟩
      direct := direct.insert i (index,domain)
    | .bin .. =>
      used := used.insertMany t.variables
      calculations := calculations.push (j,n,t)
      args := args.push ⟨n,none,j⟩
    | .widen _ => failure
  let mut slots := #[]
  for i in [:count] do
    if used.contains i then
      slots := slots.push args.size
      let (origin,domain) := direct.getD i (args.size,required.contains i)
      args := args.push ⟨domain,none,origin⟩
    else
      let (j,_) ← direct[i]?
      slots := slots.push j
  let eqs ← calculations.toList.mapM (project slots)
  let result := Application.mk d args eqs (fields.map Calc.cast) (queryRows d.name count fields) marks
  guard (result.ready && result.publicOrigins.any fun ids => decide ids.Nodup)
  return result

def parse (source : String) (allowAll : Bool := false) : Option Application := do
  let d ← declaration source allowAll
  let (tokens,marks) ← QueryMarks.read d.sorts.size d.fields
  let (fields,n) ← Calc.arguments d tokens
  layout d fields n marks

private theorem expr_ok {n t} (h : exprFits n t = true) : Expr.Scoped n t := by
  induction t <;> simp_all [exprFits,Expr.Scoped]

theorem wellScoped {d : Application} (ok : d.ready = true) : d.query.Scoped := by
  simp only [ready,Bool.and_eq_true,Array.all_eq_true_iff_forall_mem] at ok
  refine ⟨?_,fun t h => ⟨expr_ok (ok.2 t h).1,expr_ok (ok.2 t h).2⟩⟩
  intro x hx
  have hit := ok.1.1.2 x hx
  simpa [Option.any_eq_true,beq_iff_eq] using hit

private theorem layout_ok {decl : Declaration} {xs n marks d}
    (ok : layout decl xs n marks = some d) :
    decl = d.family ∧ marks = d.publicPositions ∧ d.ready = true ∧
    (∃ ids, d.publicOrigins = some ids ∧ ids.Nodup) ∧
    d.rows = queryRows d.family.name n xs ∧ d.casts = xs.map Calc.cast := by
  unfold layout at ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,guarded,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  simp only [guard,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at guarded
  split at guarded <;> try contradiction
  rename_i h
  exact ⟨rfl,rfl,h.1,h.2,rfl,rfl⟩

-- The graph comparison uses the original fields, before preimage
-- variables are relocated into the suffix of the record.
theorem parsed {source allowAll d} (ok : parse source allowAll = some d) :
    declaration source allowAll = some d.family ∧ d.ready = true ∧
    ∃ xs count, Calc.fields d.family = some (xs,count) ∧
      d.rows = queryRows d.family.name count xs ∧ d.casts = xs.map Calc.cast := by
  simp [parse,Option.bind_eq_some_iff] at ok
  obtain ⟨decl,read,tokens,marks,marked,xs,n,args,built⟩ := ok
  obtain ⟨rfl,_,valid,_,rows,casts⟩ := layout_ok built
  exact ⟨read,valid,xs,n,by rw [Calc.fields,marked]; exact args,rows,casts⟩

theorem markings {source allowAll d} (ok : parse source allowAll = some d) :
    (∃ tokens, QueryMarks.read d.arity d.family.fields = some (tokens,d.publicPositions)) ∧
    d.publicPositions.Pairwise (· < ·) ∧
    (∀ i ∈ d.publicPositions, i < d.arity) ∧
    ∃ ids, d.publicOrigins = some ids ∧ ids.Nodup := by
  simp [parse,Option.bind_eq_some_iff] at ok
  obtain ⟨decl,_,tokens,marks,marked,xs,n,_,built⟩ := ok
  obtain ⟨rfl,rfl,_,origins,_⟩ := layout_ok built
  obtain ⟨_,sorted,range⟩ := QueryMarks.read_ok marked
  exact ⟨⟨_,marked⟩,sorted,range,origins⟩

theorem mark_count {source allowAll d} (ok : parse source allowAll = some d) :
    d.publicPositions.length = d.family.fields.count "public" := by
  obtain ⟨_,hit⟩ := (markings ok).1
  exact QueryMarks.count hit

#guard Id.run do
  let src := "pair : int -> int -> type = x y => not (ne x y)\n%query pair "
  let seen := fun args => (parse (src ++ args)).map Application.publicPositions
  return seen "public X X" == some [0] && seen "X public X" == some [1] &&
    seen "public _ public _" == some [0,1] &&
    seen "public (X*X) public (X*X)" == some [0,1] &&
    ["public X public X","public 1 Y","X public (-2)","public public X Y",
     "X Y public","(public X) Y","(X*public Y) Z","X public"].all fun args =>
      (seen args).isNone

-- Successful field elaboration retains a visible prefix in the
-- original declaration order. An explicit widening may strengthen a
-- signed variable's local domain, but never weakens a natural one.
theorem fields_size {f xs n} (ok : Calc.fields f = some (xs,n)) :
    xs.size = f.sorts.size := (Calc.fields_spec ok).1

-- Both layout passes visit their inputs to completion. Track the
-- consumed prefix of the zipped fields, then the next local ordinal.
private theorem prefix_loop {α β : Type} {xs : List α} {init out : β}
    {f : α → β → Option (ForInStep β)} (ok : forIn xs init f = some out)
    (P : List α → β → Prop) (initial : P [] init)
    (step : ∀ pre x s t, P pre s → f x s = some t →
      ∃ u, t = .yield u ∧ P (pre ++ [x]) u) : P xs out := by
  suffices ∀ pre, P pre init → P (pre ++ xs) out from this [] initial
  clear initial
  induction xs generalizing init with
  | nil => simp at ok; simp [← ok]
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨t,h,finish⟩ := Option.bind_eq_some_iff.mp ok
    intro pre past
    obtain ⟨u,rfl,next⟩ := step pre x init t past h
    simpa using ih finish (pre ++ [x]) next

private theorem range_loop {β : Type} {count : Nat} {init out : β}
    {f : Nat → β → Option (ForInStep β)} (ok : forIn [:count] init f = some out)
    (P : Nat → β → Prop) (initial : P 0 init)
    (step : ∀ i s t, P i s → f i s = some t → ∃ u, t = .yield u ∧ P (i+1) u) :
    P count out := by
  rw [Std.Range.forIn_eq_forIn_range'] at ok
  simp [Std.Range.size] at ok
  suffices ∀ i n s, P i s → forIn (List.range' i n) s f = some out → P (i+n) out by
    simpa using this 0 count init initial ok
  intro i n
  induction n generalizing i with
  | zero => simp; exact fun s h eq => eq ▸ h
  | succ n ih =>
    intro s past hit
    rw [List.range'_succ,List.forIn_cons] at hit
    obtain ⟨t,h,finish⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨u,rfl,next⟩ := step i s t past h
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih _ u next finish

private def localDomain (p : Calc × Bool) :=
  match p.1.inner with
  | .var _ => p.1.cast || p.2
  | _ => p.2

-- Only a computed field has a defining equation. Its address remains
-- free and canonical when later fields and private inputs are appended.
private def Output (args : Array Arg) (i : Nat) :=
  ∃ arg, args[i]? = some arg ∧ arg.origin = i ∧ arg.value = none

private def Pending (args : Array Arg) (cs : Array (Nat × Bool × Calc)) :=
  ∀ p ∈ cs, Output args p.1

private theorem Pending.push {args cs} (old : Pending args cs) (a : Arg) :
    Pending (args.push a) cs := by
  intro p member
  obtain ⟨v,hit,good⟩ := old _ member
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
  exact ⟨_,Array.getElem?_push_lt lt,good⟩

def computedField (x : Calc) : Bool :=
  match x.inner with
  | .bin .. => true
  | _ => false

-- Number every field before selecting computations. Literals and
-- direct variables still occupy positions in the original telescope.
def originals (xs : List (Calc × Bool)) : List (Nat × Bool × Calc) :=
  xs.zipIdx.filterMap fun ((t,n),i) => if computedField t then some (i,n,t) else none

private theorem originals_push (xs : List (Calc × Bool)) (t n) :
    originals (xs ++ [(t,n)]) =
      originals xs ++ if computedField t then [(xs.length,n,t)] else [] := by
  cases eq : computedField t <;>
    simp [originals,List.zipIdx_append,eq]

private structure Prefix (xs : List (Calc × Bool)) (args : Array Arg)
    (cs : Array (Nat × Bool × Calc)) (used : Std.HashSet Nat) : Prop where
  pending : Pending args cs
  domains : args.toList.map Arg.natural = xs.map localDomain
  accepted : ∀ p ∈ xs, ∃ ids, p.1.require p.2 = some ids
  computed : cs.toList = originals xs
  marked : ∀ i, i ∈ used ↔ i ∈ (xs.map Prod.fst).flatMap Calc.computedVars

-- The suffix has one address per distinct marked name. Skipped
-- names still have a slot, so the next lexical index stays aligned.
private structure Suffix (used : Std.HashSet Nat) (start n : Nat)
    (args : Array Arg) (slots : Array Nat) : Prop where
  size : args.size = start + ((List.range n).filter used.contains).length
  count : slots.size = n
  index : ∀ j i, ((List.range n).filter used.contains)[j]? = some i →
    slots[i]? = some (start + j)

private theorem Suffix.push {used start n args slots} (old : Suffix used start n args slots)
    (a : Arg) (hit : used.contains n) :
    Suffix used start (n+1) (args.push a) (slots.push args.size) := by
  have names : (List.range (n+1)).filter used.contains =
      (List.range n).filter used.contains ++ [n] := by simp [List.range_succ,hit]
  refine ⟨by simp [names,old.size,Nat.add_assoc],by simp [old.count],?_⟩
  intro j i atJ
  rw [names,List.getElem?_append] at atJ
  split at atJ
  · have before := old.index j i atJ
    have lt := (Array.getElem?_eq_some_iff.mp before).choose
    rwa [Array.getElem?_push,if_neg (Nat.ne_of_lt lt)]
  · next after =>
    have pos := (List.getElem?_eq_some_iff.mp atJ).choose
    simp at pos
    have eq : j = ((List.range n).filter used.contains).length := by omega
    simp [eq] at atJ
    subst i
    rw [← old.count,Array.getElem?_push_size,old.size,eq]

private theorem Suffix.skip {used start n args slots} (old : Suffix used start n args slots)
    (j : Nat) (miss : ¬ used.contains n) :
    Suffix used start (n+1) args (slots.push j) := by
  have names : (List.range (n+1)).filter used.contains =
      (List.range n).filter used.contains := by simp [List.range_succ,miss]
  refine ⟨by rw [names,old.size],by simp [old.count],?_⟩
  intro k i atK
  rw [names] at atK
  have before := old.index k i atK
  have lt := (Array.getElem?_eq_some_iff.mp before).choose
  rwa [Array.getElem?_push,if_neg (Nat.ne_of_lt lt)]

private theorem mapped {args : Array Arg} {xs : List (Nat × Bool × Calc)} {slots : Array Nat}
    {es : List Equation} (kept : ∀ p ∈ xs, Output args p.1)
    (ok : xs.mapM (project slots) = some es) : ∀ e ∈ es, Output args e.output := by
  induction xs generalizing es with
  | nil => simp at ok; subst es; simp
  | cons p ps ih =>
    obtain ⟨i,n,t⟩ := p
    simp [List.mapM_cons,project,Option.bind_eq_some_iff] at ok
    obtain ⟨_,⟨u,read,rfl⟩,tail,rest,rfl⟩ := ok
    obtain ⟨here,others⟩ := List.forall_mem_cons.mp kept
    exact List.forall_mem_cons.mpr ⟨here,ih others rest⟩

private theorem Prefix.extend {xs args cs used} (old : Prefix xs args cs used)
    {t : Calc} {n : Bool} {ids : List Nat} (req : t.require n = some ids)
    (arg : Arg) (domain : arg.natural = localDomain (t,n))
    {cs' : Array (Nat × Bool × Calc)} {used' : Std.HashSet Nat}
    (pending : Pending (args.push arg) cs')
    (kept : cs'.toList = cs.toList ++ if computedField t then [(args.size,n,t)] else [])
    (marks : ∀ i, i ∈ used' ↔ i ∈ used ∨ i ∈ t.computedVars) :
    Prefix (xs ++ [(t,n)]) (args.push arg) cs' used' := by
  have width : args.size = xs.length := by simpa using congrArg List.length old.domains
  refine ⟨pending,by simp [old.domains,domain],?_,?_,?_⟩
  · intro x mem
    simp only [List.mem_append,List.mem_singleton] at mem
    rcases mem with prior | rfl
    · exact old.accepted _ prior
    · exact ⟨ids,req⟩
  · rw [kept,width,old.computed,originals_push]
  · intro i
    simp [marks,old.marked]

-- The same slot vector indexes every original calculation. The suffix
-- follows the lexical ordinals, independent of repeated uses and casts.
def ordinals (count : Nat) (xs : Array Calc) :=
  QueryRows.resolve count (QueryRows.layout count xs).2.1

def InputOrder (d : Application) (xs : Array Calc) (count : Nat) : Prop :=
  (∀ t ∈ xs, Calc.supported count t) ∧
  let names := ordinals count xs
  d.args.size = d.arity + names.length ∧
  ∃ slots : Array Nat, slots.size = count ∧
    (∀ j i, names[j]? = some i → slots[i]? = some (d.arity + j)) ∧
    (originals (xs.toList.zip d.family.sorts.toList)).mapM (project slots) = some d.equations

-- The matcher sees the argument of an explicit of_nat. Repeated
-- direct occurrences must agree at that inner sort, even when their
-- displayed family positions have different sorts.
def matchSort (d : Application) (i : Nat) :=
  d.casts[i]?.getD false || d.family.sorts[i]?.getD false

private def matched (xs : List (Calc × Bool)) := xs.map fun p => p.1.cast || p.2

private def Aligned (ds : List Bool) (args : Array Arg) :=
  ∀ i < ds.length, ∀ a, args[i]? = some a → a.origin < i →
    ds[i]? = some a.natural ∧ ds[a.origin]? = some a.natural

private theorem Aligned.retain {ds args} (old : Aligned ds args) (size : ds.length ≤ args.size)
    (x : Arg) : Aligned ds (args.push x) := by
  intro i lt a hit
  rw [Array.getElem?_push_lt (Nat.lt_of_lt_of_le lt size)] at hit
  exact old i lt a ((Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le lt size)).trans hit)

private structure Tracking (ds : List Bool) (args : Array Arg)
    (direct : Std.HashMap Nat (Nat × Bool)) : Prop where
  size : args.size = ds.length
  named : ∀ (i j : Nat) (n : Bool), direct[i]? = some (j,n) → ds[j]? = some n
  earlier : Aligned ds args

private theorem Tracking.push {ds args direct} (old : Tracking ds args direct) {n : Bool} {a : Arg}
    (same : a.origin < args.size → a.natural = n ∧ ds[a.origin]? = some n) :
    Tracking (ds ++ [n]) (args.push a) direct := by
  have len := old.size
  refine ⟨by simp [len],?_,?_⟩
  · intro i j k hit
    have named := old.named i j k hit
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp named).choose,named]
  intro i bound arg hit lt
  simp at bound
  by_cases prior : i < args.size
  · have smaller : i < ds.length := by omega
    rw [Array.getElem?_push_lt prior] at hit
    rw [List.getElem?_append_left smaller,List.getElem?_append_left (by omega)]
    exact old.earlier _ smaller _ ((Array.getElem?_eq_getElem prior).trans hit) lt
  · obtain rfl : i = args.size := by omega
    rw [Array.getElem?_push_size] at hit
    obtain rfl := Option.some.inj hit
    rw [List.getElem?_append_right (by omega),List.getElem?_append_left (by omega)]
    simp [len,(same lt).1,(same lt).2]

private theorem Tracking.plain {ds args direct} (old : Tracking ds args direct)
    (n : Bool) (a : Arg) (origin : a.origin = args.size) : Tracking (ds ++ [n]) (args.push a) direct :=
  old.push (by simp [origin])

private theorem Tracking.bind {ds args direct} (old : Tracking ds args direct) (i n)
    (agrees : n = (direct.getD i (args.size,n)).2) :
    let j := (direct.getD i (args.size,n)).1
    Tracking (ds ++ [n]) (args.push ⟨n,none,j⟩) (direct.insert i (j,n)) := by
  let j := (direct.getD i (args.size,n)).1
  have found : j = args.size ∨ ds[j]? = some n := by
    rw [Std.HashMap.getD_eq_getD_getElem?] at agrees
    unfold j
    rw [Std.HashMap.getD_eq_getD_getElem?]
    cases hit : direct[i]? with
    | none => exact .inl rfl
    | some val =>
      obtain ⟨k,b⟩ := val
      rw [hit] at agrees
      exact .inr (agrees.symm ▸ old.named i k b hit)
  have extend := old.push (a:=⟨n,none,j⟩) (n:=n) (by
    intro earlier
    exact ⟨rfl,found.resolve_left (Nat.ne_of_lt earlier)⟩)
  refine ⟨extend.size,?_,extend.earlier⟩
  intro k x y hit
  rw [Std.HashMap.getElem?_insert] at hit
  split at hit
  · cases hit
    change (ds ++ [n])[j]? = some n
    rcases found with eq | eq
    · simp [eq,old.size]
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp eq).choose,eq]
  · exact extend.named _ _ _ hit

private theorem positions {source allowAll d} (ok : parse source allowAll = some d) :
    (∀ i, d.family.sorts[i]? = some true → base d.args i = true) ∧
    (∀ e ∈ d.equations, Output d.args e.output) ∧
    (∀ xs count, Calc.fields d.family = some (xs,count) → d.InputOrder xs count) ∧
    (∀ i < d.arity, ∀ a, d.args[i]? = some a → a.origin < i →
      d.matchSort i = a.natural ∧ d.matchSort a.origin = a.natural) ∧
    ∀ i : Nat, d.casts[i]? = some true → d.family.sorts[i]? = some false := by
  simp [parse,Option.bind_eq_some_iff] at ok
  obtain ⟨decl,_,tokens,marks,marked,xs,n,args,built⟩ := ok
  have fields : Calc.fields decl = some (xs,n) := by rw [Calc.fields,marked]; exact args
  unfold layout at built
  obtain ⟨⟨args,cs,direct,req,used⟩,start,rest⟩ := Option.bind_eq_some_iff.mp built
  dsimp only at rest
  obtain ⟨⟨all,slots⟩,final,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  obtain ⟨eqs,map,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have both : Prefix (xs.zip decl.sorts).toList args cs used ∧
      Tracking (matched (xs.zip decl.sorts).toList) args direct := by
    rw [← Array.forIn_toList] at start
    apply prefix_loop start (fun pre s => Prefix pre s.1 s.2.1 s.2.2.2.2 ∧
      Tracking (matched pre) s.1 s.2.2.1)
    · exact ⟨by constructor <;> simp [Pending,originals],
        by constructor <;> simp [matched,Aligned]⟩
    rintro pre ⟨t,n⟩ ⟨a,c,u,r,v⟩ out ⟨prior,track⟩ hit
    obtain ⟨_,reqT,next⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at next prior track
    split at next
    · next h =>
      simp at next; subst out
      refine ⟨_,rfl,prior.extend reqT _ ?_ (prior.pending.push _) ?_ ?_,?_⟩
      · simp [localDomain,h]
      · simp [computedField,h]
      · simp [Calc.computedVars,h]
      · rename_i z _
        simpa [matched] using track.plain (t.cast || n) ⟨n,some z,a.size⟩ rfl
    · next h =>
      simp [Option.bind_eq_some_iff] at next
      obtain ⟨agree,rfl⟩ := next
      refine ⟨_,rfl,prior.extend reqT _ ?_ (prior.pending.push _) ?_ ?_,?_⟩
      · simp [localDomain,h]
      · simp [computedField,h]
      · simp [Calc.computedVars,h]
      · rename_i i
        have same : (t.cast || n) = (u.getD i (a.size,t.cast || n)).2 := by
          simpa [guard] using agree
        simpa [matched] using track.bind i (t.cast || n) same
    · next h =>
      simp at next; subst out
      refine ⟨_,rfl,prior.extend reqT _ ?_ ?_ ?_ ?_,?_⟩
      · simp [localDomain,h]
      · intro p mem
        rcases Array.mem_push.mp mem with old | rfl
        · exact prior.pending.push _ _ old
        · exact ⟨⟨n,none,a.size⟩,by simp,rfl,rfl⟩
      · simp [computedField,h]
      · simp [Calc.computedVars,h]
      · simpa [matched] using track.plain (t.cast || n) ⟨n,none,a.size⟩ rfl
    · contradiction
  obtain ⟨first,track⟩ := both
  have zipped : (xs.zip decl.sorts).toList.map Prod.fst = xs.toList := by
    rw [Array.toList_zip,List.map_fst_zip (by simp [fields_size fields])]
  have width : args.size = decl.sorts.size := by
    have len := congrArg List.length first.domains
    simpa [fields_size fields] using len
  let natural := fun a => ∀ i, decl.sorts[i]? = some true → base a i = true
  let domains := matched (xs.zip decl.sorts).toList
  have length : domains.length = decl.sorts.size := track.size.symm.trans width
  have saved : Pending all cs ∧ natural all ∧ Suffix used decl.sorts.size n all slots ∧
      Aligned domains all := by
    apply range_loop final (fun k s =>
      Pending s.1 cs ∧ natural s.1 ∧ Suffix used decl.sorts.size k s.1 s.2 ∧
        Aligned domains s.1)
    · refine ⟨first.pending,?_,by constructor <;> simp [width],track.earlier⟩
      intro i yes
      have lt := (Array.getElem?_eq_some_iff.mp yes).choose
      have x : i < xs.size := by rw [fields_size fields]; exact lt
      have atI := congrArg (fun ls => ls[i]?) first.domains
      have both : i < (xs.zip decl.sorts).size := by simp [Nat.lt_min,x,lt]
      have val := (Array.getElem?_eq_some_iff.mp yes).choose_spec
      simp only [List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem both,
        Array.getElem_zip,val,Option.map_some] at atI
      simp [base,atI,localDomain]
      split <;> rfl
    rintro j ⟨a,s⟩ out ⟨pending,naturalOK,offset,aligned⟩ hit
    dsimp only at hit
    split at hit
    · next yes =>
      simp at hit; subst out
      refine ⟨_,rfl,pending.push _,?_,offset.push _ yes,
        aligned.retain (by rw [length,offset.size];omega) _⟩
      intro i h
      have old := naturalOK i h
      have lt : i < a.size := by
        apply Nat.lt_of_not_ge
        intro out
        simp [base,Array.getElem?_eq_none out] at old
      change base (a.push _) i = true
      simpa only [base,Array.getElem?_push_lt lt,Array.getElem?_eq_getElem lt] using old
    · next miss =>
      obtain ⟨⟨j,z⟩,_,done⟩ := Option.bind_eq_some_iff.mp hit
      simp at done; subst out
      exact ⟨_,rfl,pending,naturalOK,offset.skip _ miss,aligned⟩
  have kept : ∀ p ∈ cs.toList, Output all p.1 := by simpa [Pending] using saved.1
  refine ⟨saved.2.1,mapped kept map,?_,?_,?_⟩
  case refine_3 =>
    intro i cast
    change (xs.map Calc.cast)[i]? = _ at cast
    rw [Array.getElem?_map] at cast
    obtain ⟨t,atI,yes⟩ := Option.map_eq_some_iff.mp cast
    have ix := (Array.getElem?_eq_some_iff.mp atI).choose
    have iy : i < decl.sorts.size := by rw [← fields_size fields];exact ix
    have pair : (xs.zip decl.sorts)[i]? = some (t,decl.sorts[i]) :=
      Array.getElem?_zip_eq_some.mpr ⟨atI,Array.getElem?_eq_getElem iy⟩
    obtain ⟨ids,required⟩ := first.accepted _
      (Array.mem_toList_iff.mpr (Array.mem_iff_getElem?.mpr ⟨_,pair⟩))
    change decl.sorts[i]? = _
    rw [Array.getElem?_eq_getElem iy]
    cases t <;> cases h : decl.sorts[i] <;> simp [Calc.cast,Calc.require,h] at yes required ⊢
  case refine_2 =>
    let sort := fun i : Nat => (xs.map Calc.cast)[i]?.getD false || decl.sorts[i]?.getD false
    have atI (i : Nat) (inside : i < decl.sorts.size) : domains[i]? = some (sort i) := by
      have count : i < xs.size := by rw [fields_size fields];exact inside
      have both : i < (xs.zip decl.sorts).size := by simp [Nat.lt_min,count,inside]
      simp only [domains,matched,sort,List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem both,
          Array.getElem_zip,Array.getElem?_map,Array.getElem?_eq_getElem count,
          Array.getElem?_eq_getElem inside,Option.map_some,Option.getD_some]
    intro i hi a hit earlier
    have seen := saved.2.2.2 i (by rw [length];exact hi) a hit earlier
    rw [atI i hi,atI a.origin (Nat.lt_trans earlier hi)] at seen
    exact ⟨Option.some.inj seen.1,Option.some.inj seen.2⟩
  intro ys m read
  change Calc.fields decl = _ at read
  rw [fields] at read
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
  have marks : used.contains = (xs.toList.flatMap Calc.computedVars).contains := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [Std.HashSet.contains_iff_mem,List.contains_iff,first.marked,zipped]
  have suffix := saved.2.2.1
  have size := suffix.size
  have index := suffix.index
  rw [marks] at size index
  rw [first.computed,Array.toList_zip] at map
  have support : ∀ t ∈ xs, Calc.supported n t := by
    intro t mem
    have found : t ∈ (xs.zip decl.sorts).toList.map Prod.fst := by rwa [zipped,Array.mem_toList_iff]
    obtain ⟨⟨t,sort⟩,atI,rfl⟩ := List.mem_map.mp found
    refine ⟨⟨sort,first.accepted _ atI⟩,?_⟩
    intro i usedBy
    unfold Calc.computedVars at usedBy
    split at usedBy <;> try contradiction
    exact Calc.fields_bound fields t mem i usedBy
  refine ⟨support,?_⟩
  rw [ordinals,QueryRows.resolve_eq n xs support]
  exact ⟨size,slots,suffix.count,index,map⟩

theorem alias_sort {source all d i a} (ok : parse source all = some d)
    (publicSlot : i < d.arity) (seen : d.args[i]? = some a) (prior : a.origin < i) :
    d.matchSort i = a.natural ∧ d.matchSort a.origin = a.natural :=
  (positions ok).2.2.2.1 i publicSlot a seen prior

theorem cast_sort {source all d} {i : Nat} (ok : parse source all = some d)
    (cast : d.casts[i]? = some true) : d.family.sorts[i]? = some false :=
  (positions ok).2.2.2.2 i cast

#print axioms alias_sort

theorem input_order {source all d} (ok : parse source all = some d) {xs count}
    (read : Calc.fields d.family = some (xs,count)) : d.InputOrder xs count :=
  (positions ok).2.2.1 xs count read

#print axioms input_order

theorem declared_natural {source allowAll d} (ok : parse source allowAll = some d)
    {i : Nat} (natural : d.family.sorts[i]? = some true) : base d.args i = true :=
  (positions ok).1 i natural

theorem parsed_output {source allowAll d} (ok : parse source allowAll = some d)
    {e} (member : e ∈ d.equations) :
    ∃ arg, d.args[e.output]? = some arg ∧ arg.origin = e.output ∧ arg.value = none :=
  (positions ok).2.1 e member

#print axioms declared_natural
#print axioms parsed_output

theorem legal {source allowAll d} (ok : parse source allowAll = some d) :
    declaration source allowAll = some d.family ∧ d.ready = true :=
  ⟨(parsed ok).1,(parsed ok).2.1⟩

private theorem nonnegative {d : Application} {a : Array Int} (ok : Statement d.query a)
    {i} (yes : base d.args i = true) : native d a i = true := by
  unfold base at yes
  cases hit : d.args[i]? with
  | none => simp [hit] at yes
  | some arg =>
    simp [hit] at yes
    have bound : i < d.query.args.size := (Array.getElem?_eq_some_iff.mp hit).choose
    have lt : i < a.size := ok.1 ▸ bound
    have mem : (arg,a[i]) ∈ d.query.args.zip a := by
      have inside : i < (d.query.args.zip a).size := by simp; omega
      have pair := Array.getElem_mem inside
      rw [Array.getElem_zip] at pair
      rw [← (Array.getElem?_eq_some_iff.mp hit).choose_spec]
      exact pair
    have pos := (ok.2.1 _ mem).1 yes
    simp [native,hit,yes,lt,pos]

-- All hidden coordinates of an accepted record are interpreted at
-- their runtime sorts. An expression used twice must pass both demands.
theorem computed {d : Application} {a : Array Int}
    (ready : d.ready = true) (stmt : Statement d.query a)
    (e : Equation) (mem : e ∈ d.equations) :
    ∃ value n, (shown d a)[e.output]? = some value ∧
      e.expr.run (d.native a) a = some (value,n) ∧ (e.natural = true → n = true) := by
  simp only [Application.ready,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ready
  have within := ready.1.1.1.1 e mem
  have count : d.args.size = a.size := stmt.1
  have length := ready.1.1.1.2
  have req := ready.1.2 e mem
  simp only [typed,Option.any_eq_true,List.all_eq_true] at req
  obtain ⟨ids,pass,natural⟩ := req
  have valid (t) (hit : t ∈ rules d.args e) : Atom.holds a t :=
    stmt.2.2 t (Array.mem_append.mpr (.inr (by simp; exact ⟨e,mem,hit⟩)))
  have eq : a[e.output]?.getD 0 = (e.expr.operand (d.native a)).erase.eval a := by
    rw [Calc.erase e.expr (d.native a) (base d.args)]
    simpa [Atom.holds,Atom.left,Atom.right,Operand.erase,Expr.eval] using
      valid _ (List.mem_cons_self ..)
  have casts (x) (hit : x ∈ e.expr.casts) : 0 ≤ (x.operand (d.native a)).erase.eval a := by
    rw [Calc.erase x (d.native a) (base d.args)]
    simpa [Atom.holds,Atom.left,Atom.right,Operand.erase,Expr.eval] using
      valid _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hit,rfl⟩))
  obtain ⟨n,value,accept⟩ := (Calc.correct pass (d.native a) a).mpr
    ⟨fun i h => nonnegative stmt (natural i h),casts⟩
  refine ⟨_,n,?_,value,accept⟩
  rw [← eq]
  have inAnswer : e.output < a.size := by omega
  simp [shown,Array.getElem?_extract,inAnswer]; omega

-- The source declaration remains scoped over the visible arguments.
-- Appending hidden inputs cannot affect an occurrence in the body.
private theorem prefix_eval (a : Array Int) {n e} (ok : Expr.Scoped n e) :
    Expr.eval (a.extract 0 n) e = Expr.eval a e := by
  induction e with
  | arg i =>
    change i < n at ok
    simp [Expr.eval,Array.getElem?_extract]
    split
    · rfl
    · rw [Array.getElem?_eq_none (by omega)]
  | lit => rfl
  | bin _ _ _ l r => rw [Expr.eval,Expr.eval,l ok.1,r ok.2]

theorem visible {source allowAll d a} (read : parse source allowAll = some d) (stmt : Statement d.query a) :
    d.arity = (d.shown a).size ∧ ∀ t ∈ d.family.atoms, Atom.holds (d.shown a) t := by
  obtain ⟨decl,ready⟩ := legal read
  simp only [Application.ready,Bool.and_eq_true,decide_eq_true_eq] at ready
  have len : d.args.size = a.size := stmt.1
  have enough := ready.1.1.1.2
  refine ⟨by simp [shown]; omega,?_⟩
  intro t mem
  obtain ⟨left,right⟩ := declaration_scoped decl t mem
  have valid := stmt.2.2 t (Array.mem_append.mpr (.inl mem))
  unfold Atom.holds shown arity
  rw [prefix_eval a left,prefix_eval a right]
  exact valid

-- This relation uses only the original family, explicit argument
-- bindings and the operational interpretation of query expressions.
def Realizes (d : Application) (a : Array Int) :=
  d.args.size = a.size ∧ Bindings d.args a ∧
  (d.arity = (d.shown a).size ∧ ∀ t ∈ d.family.atoms, t.holds (d.shown a)) ∧
  ∀ e ∈ d.equations, ∃ value n, (d.shown a)[e.output]? = some value ∧
    e.expr.run (d.native a) a = some (value,n) ∧ (e.natural = true → n = true)

theorem realizes_iff {source allowAll d a} (read : parse source allowAll = some d) :
    Statement d.query a ↔ d.Realizes a := by
  obtain ⟨decl,ready⟩ := legal read
  constructor
  · intro stmt
    exact ⟨stmt.1,stmt.2.1,visible read stmt,computed ready stmt⟩
  rintro ⟨size,bindings,⟨_,holds⟩,runs⟩
  refine ⟨size,bindings,?_⟩
  intro t mem
  rcases Array.mem_append.mp mem with prior | generated
  · obtain ⟨l,r⟩ := declaration_scoped decl t prior
    have yes := holds t prior
    unfold Atom.holds shown arity at yes
    rw [prefix_eval a l,prefix_eval a r] at yes
    exact yes
  simp only [List.mem_toArray,List.mem_flatMap] at generated
  obtain ⟨e,eqn,rule⟩ := generated
  obtain ⟨z,n,val,hit,sort⟩ := runs e eqn
  have eq := (Calc.run_value hit).1
  rcases List.mem_cons.mp rule with rfl | cast
  · simp [shown,Array.getElem?_extract] at val
    rw [Calc.erase e.expr (d.native a) (base d.args)] at eq
    simpa [Atom.holds,Atom.left,Atom.right,Operand.erase,Expr.eval,val.2] using eq
  · obtain ⟨c,inside,rfl⟩ := List.mem_map.mp cast
    simp only [Application.ready,Bool.and_eq_true,List.all_eq_true] at ready
    have req := ready.1.2 e eqn
    simp only [typed,Option.any_eq_true] at req
    obtain ⟨_,pass,_⟩ := req
    rw [eq] at hit
    have pos := ((Calc.correct pass (d.native a) a).mp ⟨n,hit,sort⟩).2 c inside
    rw [Calc.erase c (d.native a) (base d.args)] at pos
    simpa [Atom.holds,Atom.left,Atom.right,Operand.erase,Expr.eval] using pos

theorem rejoin (d : Application) (a : Array Int) : d.shown a ++ d.hidden a = a := by
  simp [shown,hidden,Array.extract_append_extract,Nat.le_max_right]

#print axioms realizes_iff
#print axioms rejoin
#print axioms wellScoped
#print axioms parsed
#print axioms markings
#print axioms mark_count
#print axioms computed
#print axioms visible
end Application

-- Consumers of the unprojected integer statement use the same argument
-- reader as the signed plan and the bounded census.
def parse (source : String) (allowAll : Bool := false) : Option Query :=
  (Application.parse source allowAll).map Application.query

theorem parse_scoped {source allowAll q} (ok : parse source allowAll = some q) : q.Scoped := by
  obtain ⟨d,read,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact Application.wellScoped (Application.legal read).2

#print axioms parse_scoped
end No.SignedText

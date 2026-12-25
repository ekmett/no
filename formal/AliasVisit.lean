import LiteralSpine
import AnswerPhases

/- Direct alias comparison in Kernel::equal_at. Shared syntax and
   pairs of immediate literals bypass conversion. In the remaining
   scalar fragment conversion forces each delayed term once. -/
namespace No.AliasVisit
open SignedText LiteralSpine ClaimBindings WordPool AnswerPhases

-- The two delayed terms are evaluated independently. A widening
-- forces the primitive and then the delayed numeral. The derived
-- value is local to conversion and never extends the syntax arena.
private def force (a : Arena) (ofNat id : Nat) : Nat → Option (SharedCalc.Pooled.Handle × Nat)
  | 0 => none
  | fuel+1 => do
    if let some value := scalar a id then return (value,fuel)
    let .app f x ← a[id]? | none
    let more+1 := fuel | none
    let .widening ← a[f]? | none
    guard (f = ofNat)
    let left+1 := more | none
    let v ← scalar a x
    guard v.natural
    return (⟨v.word,false⟩,left)

private def convert (a : Arena) (ofNat i j : Nat) : Nat → Option (Bool × Nat)
  | 0 => none
  | n+1 => do
    let (x,left) ← force a ofNat i n
    let (y,rest) ← force a ofNat j left
    return (x.natural == y.natural && x.word == y.word,rest)

def equal (a : Arena) (ofNat i j fuel : Nat) : Option (Bool × Nat) :=
  if i = j then some (true,fuel) else
    match a[i]?,a[j]? with
    | some (.num x),some (.num y) | some (.integer x),some (.integer y) =>
      some (x == y,fuel)
    | _,_ => convert a ofNat i j fuel

variable {a : Arena} {ofNat i j : Nat} {x y : Head}

theorem shared (a : Arena) (ofNat i fuel : Nat) : equal a ofNat i i fuel = some (true,fuel) := by
  simp [equal]

private theorem forced (registered : a[ofNat]? = some .widening)
    (stored : At a ofNat i x) (fuel) :
    force a ofNat i fuel =
      if ticks x ≤ fuel then some (payload x,fuel-ticks x) else none := by
  cases x with
  | nat | integer =>
    rw [At] at stored
    cases fuel <;> simp [force,LiteralSpine.scalar,stored,ticks,payload]
  | cast =>
    obtain ⟨j,call,arg⟩ := stored
    match fuel with
    | 0 | 1 | 2 | _+3 =>
      simp [force,LiteralSpine.scalar,call,registered,arg,ticks,payload,guard]

private theorem converted (registered : a[ofNat]? = some .widening)
    (left : At a ofNat i x) (right : At a ofNat j y) (fuel) :
    let cost := 1 + ticks x + ticks y
    let truth := (payload x).natural == (payload y).natural &&
      (payload x).word == (payload y).word
    convert a ofNat i j fuel =
      if cost ≤ fuel then some (truth,fuel-cost) else none := by
  dsimp only
  cases fuel with
  | zero => rw [convert,if_neg (by omega : ¬1+ticks x+ticks y ≤ 0)]
  | succ n =>
    rw [convert,forced registered left]
    by_cases ok : ticks x ≤ n
    · rw [if_pos ok]
      simp only [bind,Option.bind,pure,forced registered right]
      by_cases more : ticks y ≤ n - ticks x
      · rw [if_pos more,if_pos (by omega : 1 + ticks x + ticks y ≤ n+1)]
        dsimp only
        congr 2
        omega
      · rw [if_neg more,if_neg (by omega : ¬1 + ticks x + ticks y ≤ n+1)]
    · rw [if_neg ok,if_neg (by omega : ¬1 + ticks x + ticks y ≤ n+1)]
      rfl

def cost : Head → Head → Nat
  | .nat _, .nat _ | .integer _,.integer _ => 0
  | l,r => 1 + ticks l + ticks r

-- Different positions may hold the same word. This law is for
-- different node IDs and also accounts for unsuccessful comparisons.
theorem equal_eq (registered : a[ofNat]? = some .widening)
    (left : At a ofNat i x) (right : At a ofNat j y) (distinct : i ≠ j) (fuel) :
    let truth := (payload x).natural == (payload y).natural &&
      (payload x).word == (payload y).word
    equal a ofNat i j fuel =
      if cost x y ≤ fuel then some (truth,fuel-cost x y) else none := by
  have slow := converted registered left right fuel
  rw [equal,if_neg distinct]
  cases x <;> cases y <;> simp only [At] at left right
  all_goals try obtain ⟨_,left,_⟩ := left
  all_goals try obtain ⟨_,right,_⟩ := right
  all_goals rw [left,right]
  all_goals first | exact slow | simp [cost,payload]

-- Remove a cast only when the source pattern requested it and
-- the head is the registered primitive.
def peel (a : Arena) (ofNat root : Nat) (cast : Bool) : Option Nat := do
  if !cast then return root
  let .app f child ← a[root]? | none
  guard (f = ofNat)
  return child

variable {d : Application} {source : String} {all : Bool} {c : AnswerKey.Cell}

private def visible (d : Application) (i : Nat) (w : Word) (x : AnswerKey.Cell) :=
  ClaimBindings.head (d.family.sorts[i]?.getD false) w x

private def request (d : Application) (i : Nat) := d.casts[i]?.getD false

private theorem placed (parsed : Application.parse source all = some d)
    (signed : d.matchSort i = true → Arithmetic.negative c = false)
    (a : Arena) (ofNat) (w : Word) :
    let (b,r) := emit a ofNat (visible d i w c)
    ∃ j, Extends a b ∧ peel b ofNat r (request d i) = some j ∧
      At b ofNat j (ClaimBindings.head (d.matchSort i) w c) ∧
      a.size ≤ j ∧ j < b.size := by
  by_cases cast : d.casts[i]? = some true
  · have yes : d.matchSort i = true := by simp [Application.matchSort,cast]
    have no := Application.cast_sort parsed cast
    simp only [visible,ClaimBindings.head,yes,signed yes,no,Option.getD_some,
      Bool.false_eq_true,if_false,if_true,emit]
    have pushed := newest (a.push (.num w)) (.app ofNat a.size)
    rw [Array.size_push] at pushed
    refine ⟨a.size,(push ..).trans (push ..),?_,?_,Nat.le_refl _,by simp;omega⟩
    · rw [peel,pushed];simp [request,cast,guard]
    · exact (push _ _).kept (newest ..)
  · have skip : request d i = false := by
      cases tag : d.casts[i]? <;> simp [request,tag] at cast ⊢
      exact cast
    have same : d.matchSort i = d.family.sorts[i]?.getD false := by
      simp [Application.matchSort,show d.casts[i]?.getD false = false from skip]
    rw [same,← visible]
    generalize visible d i w c = x
    have valid := emitted a ofNat x
    refine ⟨(emit a ofNat x).2,valid.1,by simp [skip,peel];rfl,valid.2,?_,?_⟩ <;>
      cases x <;> simp [emit] <;> omega

private theorem matching (d : Application) (i : Nat) :
    literalSort d .matching i = d.matchSort i := by
  cases h : d.casts[i]? with
  | none => simp [literalSort,Application.matchSort,h]
  | some b => cases b <;> simp [literalSort,Application.matchSort,h]

private theorem charge {vs : Array Int} {n : Bool} {w : Word}
    (left : vs[j]? = some c.value) (right : vs[i]? = some c.value) (prior : j < i)
    (lSort : d.matchSort j = n) (rSort : d.matchSort i = n)
    (valid : c.Valid) (shape : Shape) :
    let x := ClaimBindings.head n w c
    (ReplayTrace.trace (sites shape) [repeated d j i] vs).length = cost x x := by
  have diff : j ≠ i := Nat.ne_of_lt prior
  have sign : (Arithmetic.negative c = true) ↔ c.value < 0 := by
    by_cases neg : c.tag = .negative
    · have pos := valid.2 neg
      simp [Arithmetic.negative,AnswerKey.Cell.value,neg,pos]
    · simp [Arithmetic.negative,AnswerKey.Cell.value,neg]
  rw [repeated,ReplayTrace.trace_pair]
  cases n <;> by_cases negative : c.value < 0 <;>
    simp [addr,ReplayTrace.Ref.slot,matching,lSort,rSort,left,right,diff,
      ReplayTrace.elaborate,ReplayTrace.walk,sites,aliasSites,ClaimBindings.head,sign,negative,
      cost,ticks] <;> try rfl

-- The two root IDs are allocated in the same arena. Peeling a
-- pattern cast returns its own suspended argument, not a sibling's.
def compareAt (a : Arena) (ofNat : Nat) (d : Application) (s : Store)
    (ws : Array Word) (j i fuel : Nat) : Option (Bool × Nat) := do
  let w ← ws[j]?
  let v ← ws[i]?
  let x ← WordPool.read s.values w false
  let y ← WordPool.read s.values v false
  let (b,u) := emit a ofNat (visible d j w x)
  let (t,r) := emit b ofNat (visible d i v y)
  let first ← peel t ofNat u (request d j)
  let second ← peel t ofNat r (request d i)
  equal t ofNat first second fuel

private theorem peel_kept {b : Arena} {flag : Bool} (ext : Extends a b)
    (got : peel a ofNat i flag = some j) : peel b ofNat i flag = some j := by
  cases flag with
  | false => exact got
  | true =>
    rw [peel] at got ⊢
    cases atI : a[i]? with
    | none => simp [atI] at got
    | some entry => rw [ext.kept atI];rwa [atI] at got

theorem matching_eq {arg : Arg} {h : Hash} {s : Store} {vs : Array Int} {ws : Array Word}
    (parsed : Application.parse source all = some d) (valid : d.Realizes vs)
    (live : History h s) (row : Row s ws (d.shown vs))
    (inside : i < d.arity) (seen : d.args[i]? = some arg)
    (openArg : arg.value = none) (earlier : arg.origin < i)
    (registered : a[ofNat]? = some .widening) (shape : Shape) :
    let step := repeated d arg.origin i
    step ∈ matchFields d ∧ ∀ fuel,
      let cost := (ReplayTrace.trace (sites shape) [step] vs).length
      compareAt a ofNat d s ws arg.origin i fuel =
        if cost ≤ fuel then some (true,fuel-cost) else none := by
  constructor
  · apply List.mem_filterMap.mpr
    exact ⟨(arg,i),List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using seen),
      by simp [inside,openArg,earlier]⟩
  intro fuel
  obtain ⟨current,initial⟩ := Application.alias_sort parsed inside seen earlier
  have width := valid.2.2.1.1
  have publicBound : i < ws.size := by rw [row.size,← width];exact inside
  have slot := Array.getElem?_eq_getElem publicBound
  let w := ws[i]
  obtain ⟨x,read,placedAt⟩ := row.atWord slot
  have observed : vs[i]? = some x.value := by
    rw [Application.shown,Array.getElem?_extract] at placedAt
    split at placedAt
    · simpa using placedAt
    · contradiction
  have entry : (d.args.zip vs)[i]? = some (arg,x.value) :=
    Array.getElem?_zip_eq_some.mpr ⟨seen,observed⟩
  obtain ⟨nonnegative,bound,_⟩ := valid.2.1 _ (Array.mem_iff_getElem?.mpr ⟨_,entry⟩)
  have same : ws[arg.origin]? = some w := by
    apply (row.origin live (row.fixed _ (Array.getElem_mem publicBound)) read _).mpr
    have lt := (Array.getElem?_eq_some_iff.mp bound).choose
    change arg.origin < vs.size at lt
    rw [Application.shown,Array.getElem?_extract,if_pos (by omega),Nat.zero_add]
    exact bound
  have legal : arg.natural = true → Arithmetic.negative x = false := by
    intro natural
    have enough := nonnegative natural
    by_cases neg : x.tag = .negative
    · have positive := (live.canonical read).2 neg
      simp [AnswerKey.Cell.value,neg] at enough
      omega
    · simp [Arithmetic.negative,neg]
  have first := placed (i:=arg.origin) parsed (fun yes => legal (initial.symm.trans yes)) a ofNat w
  cases older : emit a ofNat (visible d arg.origin w x) with
  | mk b u =>
    rw [older] at first
    obtain ⟨l,old,lt,lh,_,upper⟩ := first
    have second := placed (i:=i) parsed (fun yes => legal (current.symm.trans yes)) b ofNat w
    cases fresh : emit b ofNat (visible d i w x) with
    | mk t r =>
      rw [fresh] at second
      obtain ⟨k,extended,rt,rh,lower,_⟩ := second
      have distinct : l ≠ k := Nat.ne_of_lt (Nat.lt_of_lt_of_le upper lower)
      have left := peel_kept extended lt
      rw [initial] at lh
      rw [current] at rh
      have exec := equal_eq ((old.trans extended).kept registered)
        (lh.kept extended) rh distinct fuel
      have price := charge (w:=w) bound observed earlier initial current (live.canonical read) shape
      change ws[i]? = some w at slot
      change WordPool.read s.values w false = some x at read
      rw [compareAt,price]
      simp only [same,slot,read,bind,Option.bind,older,fresh,left,rt]
      simpa using exec

#print axioms equal_eq
#print axioms matching_eq
end No.AliasVisit

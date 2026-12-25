import ClaimKey

/- Check the closed family application before reading hidden inputs.
   All declared arguments have primitive domains and closed codomains.
   Substitution into the remaining telescope and equality of identical
   primitive types are free. An inserted of_nat checks one more call. -/
namespace No.ClaimVisit
open SignedText WordPool ClaimBindings ClaimKey AnswerPhases ReplayTrace
open LiteralSpine (payload ticks build Spine Arena)

-- Names identify operations. They need not be distinct or be assigned
-- any particular line numbers in an executable checker.
structure Labels where
  check : Nat
  reduce : Nat
  infer : Nat
  descend : Nat

-- Check against type, descend the applications from the outside,
-- then infer the declared family. The outer application has already
-- paid for its own synthesis before entering the spine.
def enter (m : Labels) (argc : Nat) :=
  [m.check,m.reduce,m.infer] ++ match argc with
    | 0 => []
    | n+1 => List.replicate n m.descend ++ [m.infer]

-- Take one product from the family, check its domain and synthesize
-- the literal. A cast synthesizes an application and its function,
-- then checks a natural argument against the domain of of_nat.
def argument (m : Labels) (x : Head) :=
  [m.reduce,m.check,m.reduce,m.infer] ++ match x with
    | .cast _ => [m.infer,m.reduce,m.check,m.reduce,m.infer]
    | _ => []

def run (m : Labels) (domains : List Bool) (stack : List Head) : Option (List Nat) := do
  let args := stack.reverse
  guard (args.map (fun x => (payload x).natural) = domains)
  return enter m stack.length ++ args.flatMap (argument m)

private def field (i : Nat) : Instruction := ⟨1,.field (addr i)⟩

private def instructions (d : Application) : List Instruction :=
  ⟨0,.fixed⟩ :: (List.range d.arity).map field

private def word (m : Labels) (n : Nat) : Nat → Visit → List Nat
  | 0,.fixed => enter m n
  | _,.fixed => [m.reduce,m.check,m.reduce]
  | _,.application _ | _,.numeral _ => [m.infer]
  | _,.ofNat _ => [m.infer,m.reduce,m.check,m.reduce]
  | _,.finish _ => []

-- Replace only the claim check in a replay description. All the other
-- phases still use the original source and supplied elaboration visits.
def shape (d : Application) (m : Labels) (s : Shape) : Shape :=
  { s with
    claimCheck := instructions d
    sites := fun p => if p = .claimCheck then word m d.arity else s.sites p }

private def initial : Step := ⟨.claimCheck,0,[]⟩

def code (d : Application) :=
  initial :: (List.range d.arity).map (scalar d .claimCheck)

variable {h : Hash} {s : Store} {d : Application} {source : String} {all : Bool}
  {vs : Array Int} {ws : Array Word} {a : Arena} {ofNat family : Nat}
  {m : Labels} {base : Shape}

private theorem resolved {i : Nat} (bound : i < d.arity) :
    resolve (scope d) .claimCheck (field i) = some (scalar d .claimCheck i) := by
  have limit : i < d.family.sorts.size := bound
  simp [field,addr,scalar,resolve,Ref.read,scope,Ref.slot,guard,limit,literalSort,
    show i+1 ≤ d.family.sorts.size from limit]

theorem prepared (d : Application) :
    (instructions d).mapM (resolve (scope d) .claimCheck) = some (code d) := by
  have fields (is : List Nat) (bound : ∀ i ∈ is, i < d.arity) :
      (is.map field).mapM (resolve (scope d) .claimCheck) =
        some (is.map (scalar d .claimCheck)) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      obtain ⟨lo,hi⟩ := List.forall_mem_cons.mp bound
      simp [List.mapM_cons,resolved lo,ih hi]
  rw [instructions,List.mapM_cons,fields _ (by simp)]
  rfl

private theorem typed {pool : Pool} {x : Head} {y : AnswerKey.Cell}
    (seen : LiteralSpine.read pool x = some y) {n : Bool} (tag : y.isInt = !n) :
    (payload x).natural = n := by
  unfold LiteralSpine.read WordPool.read at seen
  split at seen
  · obtain ⟨e,_,found⟩ := Option.bind_eq_some_iff.mp seen
    cases found
    cases n <;> cases x <;> cases neg : e.negative <;> simp [AnswerKey.Cell.isInt,WordPool.field,payload,neg] at tag ⊢
  · cases seen
    cases n <;> cases x <;> simp [AnswerKey.Cell.isInt,WordPool.field,payload] at tag ⊢

private theorem one {x : Head} {i : Nat}
    (charge : ticks x = reductions d .key i vs) :
    trace (sites (shape d m base)) [scalar d .claimCheck i] vs =
      (argument m x).map (.claimCheck,·) := by
  rw [scalar,trace_field]
  cases x <;> by_cases natural : d.family.sorts[i]?.getD false = true <;>
    by_cases negative : vs[i]?.getD 0 < 0 <;>
    simp [addr,literalSort,ticks,reductions,argument,Ref.slot,elaborate,natural,negative] at charge ⊢ <;> rfl

private theorem checked (parsed : Application.parse source all = some d)
    (valid : d.Realizes vs) (live : History h s) (row : Row s ws (d.shown vs))
    (m : Labels) (base : Shape) (is : List Nat) (inside : ∀ i ∈ is, i < d.arity) :
    ∃ xs, is.reverse.mapM (atSlot s.values d ws) = some xs ∧
      xs.reverse.map (fun x => (payload x).natural) = is.map (natural d) ∧
      trace (sites (shape d m base)) (is.map (scalar d .claimCheck)) vs =
        (xs.reverse.flatMap (argument m)).map (.claimCheck,·) := by
  induction is with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons i is ih =>
    obtain ⟨lo,hi⟩ := List.forall_mem_cons.mp inside
    obtain ⟨x,_,seen,read,_,tag,_,charge⟩ := field_ok parsed valid live row lo
    obtain ⟨xs,hits,sorts,paid⟩ := ih hi
    refine ⟨xs ++ [x],?_,?_,?_⟩
    · simp [List.mapM_append,hits,seen]
    · simp [typed read tag,sorts]
    · rw [List.map_cons,← List.singleton_append,trace_append,one charge,paid]
      simp

theorem traced (parsed : Application.parse source all = some d)
    (valid : d.Realizes vs) (live : History h s) (row : Row s ws (d.shown vs))
    (registered : a[ofNat]? = some .widening) (declared : a[family]? = some (.family d.family.name))
    (m : Labels) (base : Shape) :
    ∃ xs events, (List.range d.arity).reverse.mapM (atSlot s.values d ws) = some xs ∧
      (let (b,i) := build a ofNat family xs
       b[ofNat]? = some .widening ∧ Spine b ofNat family i xs) ∧
      run m d.family.sorts.toList xs = some events ∧
      trace (sites (shape d m base)) (code d) vs = events.map (.claimCheck,·) := by
  obtain ⟨xs,hits,sorts,paid⟩ := checked parsed valid live row m base (List.range d.arity) (by simp)
  have domains : (List.range d.arity).map (natural d) = d.family.sorts.toList := by
    apply List.ext_getElem?
    intro i
    by_cases inside : i < d.arity
    · have lt : i < d.family.sorts.size := inside
      simp [List.getElem?_range inside,natural,lt]
    · have out : d.family.sorts.size ≤ i := Nat.le_of_not_gt inside
      simp [Application.arity,out]
  rw [domains] at sorts
  have size := congrArg List.length sorts
  simp only [List.length_map,List.length_reverse,Array.length_toList] at size
  refine ⟨xs,enter m d.arity ++ xs.reverse.flatMap (argument m),hits,?_,?_,?_⟩
  · have spine := LiteralSpine.built declared ofNat xs
    cases generated : build a ofNat family xs with
    | mk b i =>
      rw [generated] at spine
      exact ⟨spine.1.kept registered,spine.2.1⟩
  · simp [run,sorts,guard,size,Application.arity]
  · rw [code,← List.singleton_append,trace_append,paid,List.map_append]
    congr 1
    change ((enter m d.arity ++ []).map (fun t => (Phase.claimCheck,t))) ++ [] = _
    simp

-- The compiled claim check occupies one contiguous stretch of the
-- paid prefix, ending immediately before the first input digit.
theorem before_input {p : Program}
    (ok : AnswerPhases.compile d (shape d m base) = some p) (vs : Array Int) :
    ∃ prior, base.claimElab.mapM (resolve (scope d) .claimElab) = some prior ∧
      trace (sites (shape d m base)) p.before vs =
        trace (sites (shape d m base)) (List.replicate 3 ⟨.parse,0,[]⟩ ++ prior) vs ++
        trace (sites (shape d m base)) (code d) vs := by
  simp [AnswerPhases.compile,shape,prepared,Option.bind_eq_some_iff] at ok
  obtain ⟨prior,seen,_,_,_,_,_,_,rfl⟩ := ok
  refine ⟨prior,seen,?_⟩
  rw [← trace_append]; rfl

-- Intersect an arbitrary paid prefix with the claim phase. The right
-- endpoint is the input boundary even when the input list is empty.
theorem paid {p : Program} (ok : AnswerPhases.compile d (shape d m base) = some p)
    (vs : Array Int) (visits : List Nat) (fuel : Nat) :
    let claim := trace (sites (shape d m base)) (code d) vs
    let start := beforeInput (shape d m base) p vs - claim.length
    let prefixPaid := (ComputedReplay.ticks (shape d m base) p vs visits).take fuel
    (prefixPaid.drop start).take claim.length = claim.take (fuel-start) := by
  obtain ⟨_,_,split⟩ := before_input ok vs
  simp only [beforeInput,ComputedReplay.ticks,split,List.length_append,Nat.add_sub_cancel,
    List.append_assoc]
  rw [List.drop_take,List.drop_left,List.take_take,Nat.min_comm,← List.take_take,List.take_left]

#print axioms paid
#print axioms prepared
#print axioms traced
#print axioms before_input
end No.ClaimVisit

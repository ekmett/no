import ClaimVisit

/- From the numeral tokens of a generated scalar claim to its actual
   argument stack. Each family binder is explicit and its remaining
   telescope closed, so no hole or deferred equation can arise. -/
namespace No.ClaimElab
open SignedText WordPool ClaimBindings ClaimKey AnswerPhases ReplayTrace

structure Labels where
  term : Nat
  reduce : Nat

-- The ambient flag covers other signed constants and implicit
-- declarations. Any integer in the family telescope forces elaboration.
def enabled (d : Application) (ambient : Bool) :=
  ambient || d.family.sorts.contains false

-- Normalize the next product, visit the argument and normalize its
-- domain. At an integer domain, finish inspects the inferred type too,
-- whether the numeral is negative or must be widened.
private def visits (m : Labels) (active natural : Bool) : List Nat :=
  if active then [m.reduce,m.term,m.reduce] ++ (if natural then [] else [m.reduce])
  else []

private def lower (m : Labels) (active : Bool) (d : Application)
    (words : Array InputCharge.Literal) (ws : Array Word) (i : Nat) :
    Option (Head × List Nat) := do
  let t ← words[i]?
  let w ← ws[i]?
  let n ← d.family.sorts[i]?
  let x := if t.minus then Head.integer w else if active && !n then .cast w else .nat w
  return (x,visits m active n)

private def enclose (m : Labels) (active : Bool) (args : List Nat) :=
  if active then m.term :: args ++ [m.reduce] else []

def run (m : Labels) (ambient : Bool) (d : Application)
    (tokens : List InputCharge.Literal) (ws : Array Word) : Option (List Head × List Nat) := do
  guard (tokens.length = d.arity ∧ ws.size = d.arity)
  let active := enabled d ambient
  let args ← (List.range d.arity).mapM (lower m active d tokens.toArray ws)
  return ((args.map Prod.fst).reverse,enclose m active (args.flatMap Prod.snd))

def cost (d : Application) (m : Labels) (ambient : Bool) :=
  let active := enabled d ambient
  enclose m active (d.family.sorts.toList.flatMap (visits m active))

variable {h : Hash} {s : Store} {d : Application} {source : String} {all : Bool}
  {vs : Array Int} {ws : Array Word}
  {tokens : List InputCharge.Literal} {text : String} {tail : List String}

private theorem scalar {i} (opened : InputCharge.openWords d text = some (tokens,tail))
    (live : History h s) (row : Row s ws (tokens.map InputCharge.Literal.value).toArray)
    (bound : i < d.arity) (m : Labels) (ambient : Bool) :
    ∃ x, lower m (enabled d ambient) d tokens.toArray ws i =
      some (x,visits m (enabled d ambient) (natural d i)) ∧
      atSlot s.values d ws i = some x := by
  obtain ⟨width,signs⟩ := InputCharge.openWords_valid opened
  have word : i < ws.size := by rw [row.size];simp [width,bound]
  have index : i < tokens.length := width.symm ▸ bound
  have dom : i < d.family.sorts.size := bound
  obtain ⟨z,seen,shown⟩ := row.atWord (Array.getElem?_eq_getElem word)
  simp [index] at shown
  have signed : tokens[i].minus = Arithmetic.negative z := by
    apply Bool.eq_iff_iff.mpr
    rw [signs _ (List.getElem_mem index),shown]
    by_cases neg : z.tag = .negative
    · have pos := (live.canonical seen).2 neg
      simp [Arithmetic.negative,AnswerKey.Cell.value,neg,pos]
    · simp [Arithmetic.negative,AnswerKey.Cell.value,neg]
  have active : d.family.sorts[i] = false → enabled d ambient := by
    intro no
    have mem : false ∈ d.family.sorts := no ▸ Array.getElem_mem dom
    simp [enabled,mem]
  refine ⟨ClaimBindings.head (natural d i) ws[i] z,?_,by simp [atSlot,word,seen]⟩
  cases nat : d.family.sorts[i]
  · simp [lower,word,index,dom,natural,nat,signed,ClaimBindings.head,active nat]
  · simp [lower,word,index,dom,natural,nat,signed,ClaimBindings.head]

private theorem arguments (opened : InputCharge.openWords d text = some (tokens,tail))
    (live : History h s) (row : Row s ws (tokens.map InputCharge.Literal.value).toArray)
    (m : Labels) (ambient : Bool) (is : List Nat) (inside : ∀ i ∈ is, i < d.arity) :
    let active := enabled d ambient
    ∃ args, is.mapM (lower m active d tokens.toArray ws) = some args ∧
      is.reverse.mapM (atSlot s.values d ws) = some (args.map Prod.fst).reverse ∧
      args.flatMap Prod.snd = (is.map (natural d)).flatMap (visits m active) := by
  induction is with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons i is ih =>
    obtain ⟨lo,hi⟩ := List.forall_mem_cons.mp inside
    obtain ⟨x,one,shape⟩ := scalar opened live row lo m ambient
    obtain ⟨args,more,stack,paid⟩ := ih hi
    refine ⟨(x,visits m (enabled d ambient) (natural d i))::args,?_,?_,?_⟩
    · simp [List.mapM_cons,one,more]
    · simp [List.mapM_append,stack,shape]
    · simp [paid]

theorem lowered (opened : InputCharge.openWords d text = some (tokens,tail))
    (live : History h s) (row : Row s ws (tokens.map InputCharge.Literal.value).toArray)
    (m : Labels) (ambient : Bool) :
    ∃ xs, run m ambient d tokens ws = some (xs,cost d m ambient) ∧
      (List.range d.arity).reverse.mapM (atSlot s.values d ws) = some xs := by
  have width := InputCharge.openWords_size opened
  obtain ⟨args,seen,stack,paid⟩ := arguments opened live row m ambient (List.range d.arity) (by simp)
  refine ⟨_,?_,stack⟩
  simp [run,guard,width,row.size,seen,paid,cost,family_domains]

-- A family signature fixes all elaboration visits before any numeral
-- is read. Its fields affect the checked syntax, including the casts.
def shape (d : Application) (m : Labels) (ambient : Bool) (base : Shape) : Shape :=
  { base with
    claimElab := [⟨0,.fixed⟩]
    sites := fun phase i v =>
      if phase = .claimElab then cost d m ambient else base.sites phase i v }

variable {m : Labels} {ambient : Bool} {base : Shape} {labels : ClaimVisit.Labels}
  {p : Program} {a : LiteralSpine.Arena} {ofNat family : Nat}

theorem before (compiled : AnswerPhases.compile d
    (ClaimVisit.shape d labels (shape d m ambient base)) = some p) (vs : Array Int) :
    let visits := sites (ClaimVisit.shape d labels (shape d m ambient base))
    trace visits p.before vs = List.replicate 3 (.parse,0) ++
      (cost d m ambient).map (.claimElab,·) ++ trace visits (ClaimVisit.code d) vs := by
  obtain ⟨prior,elaborated,full⟩ := ClaimVisit.before_input compiled vs
  have same : prior = [⟨.claimElab,0,[]⟩] := Option.some.inj (elaborated.symm.trans rfl)
  rw [same,trace_append] at full
  dsimp only
  rw [full]
  congr 2
  change ((cost d m ambient ++ []).map (fun t => (Phase.claimElab,t))) ++ [] = _
  simp

-- Load the lexical claim, elaborate its arguments and feed that same
-- stack to the checker. This stage needs no hidden input allowance.
theorem issued (parsed : Application.parse source all = some d)
    (valid : d.Realizes vs) (opened : InputCharge.openClaim d text = some (d.shown vs,tail))
    (live : History h s) (cache : Numeral.Cached s)
    (room : s.values.size + d.arity ≤ radix)
    (registered : a[ofNat]? = some .widening) (declared : a[family]? = some (.family d.family.name))
    (compiled : AnswerPhases.compile d
      (ClaimVisit.shape d labels (shape d m ambient base)) = some p) :
    ∃ tokens ws u xs first second,
      InputCharge.openWords d text = some (tokens,tail) ∧
      PooledInput.load h s tokens = some (ws,u) ∧
      run m ambient d tokens ws.toArray = some (xs,first) ∧
      (let (b,i) := LiteralSpine.build a ofNat family xs
       b[ofNat]? = some .widening ∧ LiteralSpine.Spine b ofNat family i xs) ∧
      ClaimVisit.run labels d.family.sorts.toList xs = some second ∧
      trace (sites (ClaimVisit.shape d labels (shape d m ambient base))) p.before vs =
        List.replicate 3 (.parse,0) ++ first.map (.claimElab,·) ++ second.map (.claimCheck,·) := by
  obtain ⟨⟨tokens,rest⟩,words,equal⟩ := Option.map_eq_some_iff.mp opened
  obtain ⟨values,rfl⟩ := Prod.mk.inj equal
  obtain ⟨ws,u,load,growth,fixed,read⟩ :=
    PooledInput.loaded tokens live cache (by rwa [InputCharge.openWords_size words])
  have row : Row u ws.toArray (tokens.map InputCharge.Literal.value).toArray :=
    ⟨by simpa using fixed,by simpa using read⟩
  obtain ⟨xs,enter,atSlots⟩ := lowered words growth.live row m ambient
  rw [values] at row
  obtain ⟨ys,second,collected,stack,checked,paid⟩ :=
    ClaimVisit.traced parsed valid growth.live row registered declared labels (shape d m ambient base)
  obtain rfl := Option.some.inj (atSlots.symm.trans collected)
  refine ⟨tokens,ws,u,xs,_,second,words,load,enter,stack,checked,?_⟩
  rw [before compiled,paid]

#print axioms lowered
#print axioms before
#print axioms issued
end No.ClaimElab

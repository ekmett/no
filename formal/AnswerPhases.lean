import ComputedLine

/- Fixed evidence "%check decide : (p ...)." for signed applications.
   The source supplies the literal domains, repeated operands and
   shared arithmetic rows. The shape supplies the scoped visits of
   the elaborator and checker and the sites used for conversion. -/
namespace No.AnswerPhases
open SignedText ReplayTrace

structure Shape where
  claimElab : List Instruction
  claimCheck : List Instruction
  proofElab : List Instruction
  proofCheck : List Instruction
  sites : Sites

-- One tick per expression parser entry or shared definition. A weak
-- head read descends to the literal. A widening additionally visits
-- the application and the of_nat constant, with no restart on return.
private def head : Visit → List Nat
  | .fixed | .finish _ => []
  | _ => [1]

def sites (s : Shape) : Sites
  | .parse,_,.fixed | .matching,0,.fixed => [0]
  | .key,_,v | .matching,1,v => head v
  | p,i,v => s.sites p i v

-- The claim is elaborated against the declared family telescope.
-- Private input words are not additional LF arguments.
def scope (d : Application) : Query :=
  ⟨d.family.name,d.family.sorts.mapIdx fun i n =>
    ⟨n,none,(d.args[i]?.map Arg.origin).getD i⟩,#[]⟩

private def addr (i : Nat) : Ref := ⟨i+1,0⟩

def scalar (d : Application) (p : Phase) (i : Nat) : Step :=
  ⟨p,1,[(addr i,d.family.sorts[i]?.getD false)]⟩

-- Compare pins and aliases in public order. Re-reading a direct
-- operand at an input position uses its first visible occurrence.
private def matchFields (d : Application) : List Step :=
  d.args.toList.zipIdx.filterMap fun (a,i) =>
    if i < d.arity then
      if a.value.isSome then some (scalar d .matching i)
      else if a.origin < i then
        some ⟨.matching,i+2,[(addr a.origin,d.family.sorts[a.origin]?.getD false),
          (addr i,d.family.sorts[i]?.getD false)]⟩
      else none
    else if a.origin < d.arity then some (scalar d .matching a.origin) else none

-- Charge each shared definition once and weak-head read every
-- occurrence of its result in the claimed tuple.
def definition (d : Application) (fields : List QueryRows.Ref) (b : QueryRows.Binding) :=
  (⟨.matching,0,[]⟩ : Step) :: fields.zipIdx.filterMap fun (r,i) =>
    if r.index = b.out then some (scalar d .matching i) else none

def setup (d : Application) : Option (List Step) := do
  let (xs,count) ← Calc.fields d.family
  let (fields,rows,_) := QueryRows.layout count xs
  return rows.flatMap (definition d fields)

def keyCode (d : Application) := (List.range d.arity).reverse.map (scalar d .key)

structure Program where
  before : List Step
  after : List Step

def compile (d : Application) (s : Shape) : Option Program := do
  -- An outer cast has a separate slot in the query graph. Its
  -- matching read would need the wrapped term's address.
  guard (d.casts.all (!·))
  let q := scope d
  let claimElab ← s.claimElab.mapM (resolve q .claimElab)
  let claimCheck ← s.claimCheck.mapM (resolve q .claimCheck)
  let proofElab ← s.proofElab.mapM (resolve q .proofElab)
  let proofCheck ← s.proofCheck.mapM (resolve q .proofCheck)
  let work ← setup d
  let parse := List.replicate 3 (⟨.parse,0,[]⟩ : Step)
  pure ⟨parse ++ claimElab ++ claimCheck,
    matchFields d ++ work ++ proofElab ++ proofCheck ++ keyCode d⟩

theorem trace_append (s : Sites) (a b : List Step) (vs) :
    trace s (a ++ b) vs = trace s a vs ++ trace s b vs := by
  simp [trace]

private theorem one_definition (d : Application) (fields : List QueryRows.Ref)
    (b : QueryRows.Binding) :
    ((definition d fields b).filter fun t => t.site == 0).length = 1 := by
  simp [definition]
  rintro _ _ _ _ _ rfl
  simp [scalar]

theorem shared {source all d steps} (parsed : Application.parse source all = some d)
    (compiled : setup d = some steps) :
    (steps.filter fun t => t.site == 0).length = d.rows.length-1 := by
  obtain ⟨_,_,xs,count,read,rows,_⟩ := Application.parsed parsed
  simp [setup,read] at compiled
  subst steps
  rw [rows,queryRows]
  generalize QueryRows.layout count xs = out
  rcases out with ⟨fields,bindings,n⟩
  simp [List.filter_flatMap,List.length_flatMap,one_definition,List.map_const',List.sum_replicate_nat]

def reductions (d : Application) (i : Nat) (vs : Array Int) :=
  if d.family.sorts[i]?.getD false then 1 else if vs[i]?.getD 0 < 0 then 1 else 3

theorem scalar_trace (s : Shape) (d : Application) (p : Phase)
    (reading : p = .matching ∨ p = .key) (i : Nat) (vs : Array Int) :
    trace (sites s) [scalar d p i] vs = List.replicate (reductions d i vs) (p,1) := by
  rw [scalar,trace_field]
  rcases reading with rfl | rfl <;>
    simp [sites,addr,Ref.slot,elaborate,reductions] <;>
    split <;> first | rfl | split <;> rfl

theorem key_trace (s : Shape) (d : Application) (vs : Array Int) :
    trace (sites s) (keyCode d) vs =
      (List.range d.arity).reverse.flatMap fun i =>
        List.replicate (reductions d i vs) (.key,1) := by
  unfold keyCode
  induction (List.range d.arity).reverse with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,List.flatMap_cons,← List.singleton_append,trace_append,ih,
      scalar_trace s d _ (.inr rfl)]

-- Key extraction walks the outer applications first. Reverse the
-- visited values to restore the family's declared argument order.
def readScalar (d : Application) (vs : Array Int) (i : Nat) :=
  (elaborate (d.family.sorts[i]?.getD false) (vs[i]?.getD 0)).value

def readKey (d : Application) (vs : Array Int) :=
  ((List.range d.arity).reverse.map (readScalar d vs)).reverse

theorem scalar_value {source all d vs} (parsed : Application.parse source all = some d)
    (valid : d.Realizes vs) {i : Nat} (bound : i < d.arity) :
    vs[i]? = some (readScalar d vs i) := by
  have within : i < vs.size := by
    have enough := valid.2.2.1.1
    simp [Application.shown] at enough
    omega
  have nat : d.family.sorts[i]? = some true → 0 ≤ vs[i] := by
    intro yes
    have lt : i < d.args.size := by rw [valid.1]; exact within
    have pair : (d.args[i],vs[i]) ∈ d.args.zip vs :=
      Array.mem_of_getElem (i:=i) (h:=by simp; omega) Array.getElem_zip
    apply (valid.2.1 _ pair).1
    simpa [Application.base,lt] using Application.declared_natural parsed yes
  have present : i < d.family.sorts.size := bound
  rw [Array.getElem?_eq_getElem present] at nat
  simp only [readScalar,Array.getElem?_eq_getElem present,Array.getElem?_eq_getElem within,
    Option.getD_some,elaborate,Option.some.injEq]
  split
  · have pos := nat (congrArg some (by assumption))
    simp [Literal.value]; omega
  split <;> simp [Literal.value] <;> omega

theorem key_value {source all d vs} (parsed : Application.parse source all = some d)
    (valid : d.Realizes vs) : readKey d vs = (d.shown vs).toList := by
  rw [readKey,← List.map_reverse,List.reverse_reverse]
  apply List.ext_getElem?
  intro i
  by_cases inside : i < d.arity
  · have enough := valid.2.2.1.1
    simp [Application.shown] at enough
    rw [List.getElem?_map,List.getElem?_range inside,Option.map_some,
      Array.getElem?_toList,Application.shown,Array.getElem?_extract,if_pos (by omega),
      Nat.zero_add,scalar_value parsed valid inside]
  · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by
      simp [← valid.2.2.1.1]; omega)]

#print axioms key_value
#print axioms scalar_trace
#print axioms key_trace
#print axioms shared
end No.AnswerPhases

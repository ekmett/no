import Candidates
import CompareText
import EventText
import ReadMask
import Residual
import Scalar
import TermLink
import UseCount

/- A closed linear application. The checked source fixes the telescope
   and the domains of the head function. The record chooses each read,
   independently of every other occurrence, without a public term graph. -/
namespace No.Spine
open Core Record
open Kernel (Grade)

deriving instance Hashable for Grade, Ty

-- Read the telescope outside in. Entering the last binder first gives
-- de Bruijn slot zero. Different binders of one type share a bit mask.
abbrev Directory := Std.HashMap Ty Nat

def mask (table : Directory) (a : Ty) := table[a]?.getD 0

-- Carry the next weight through the fold, avoiding a length traversal
-- of every suffix of the public telescope.
private def index : Ctx → Nat × Directory
  | [] => (1, ∅)
  | a::xs =>
    let (w,t) := index xs
    (w+w, t.insert a (mask t a ||| w))

def directory (xs : Ctx) := (index xs).2

private theorem weight (xs : Ctx) : (index xs).1 = 2^xs.length := by
  induction xs <;> simp_all [index,Nat.pow_succ,Nat.mul_two]

private theorem enter (a : Ty) (xs : Ctx) :
    directory (a::xs) = (directory xs).insert a (mask (directory xs) a ||| 2^xs.length) := by
  simp [directory,index,weight]

theorem lookup (xs : Ctx) (a : Ty) (j : Nat) :
    (mask (directory xs) a).testBit j = true ↔ xs.reverse[j]? = some a := by
  induction xs with
  | nil => simp [directory,index,mask]
  | cons x xs ih =>
    simp only [enter,mask,Std.HashMap.getElem?_insert,beq_iff_eq,
      List.reverse_cons,List.getElem?_append,List.length_reverse]
    unfold mask at ih
    by_cases within : j < xs.length
    · rw [if_pos within]
      split
      · rename_i eq
        subst x
        simp [Ne.symm (Nat.ne_of_lt within),ih]
      · exact ih
    · rw [if_neg within]
      have absent : xs.reverse[j]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_lt within)
      rw [absent] at ih
      by_cases last : j = xs.length
      · subst j
        split <;> simp_all
      · rw [List.getElem?_eq_none (by simp; omega)]
        split
        · rename_i eq
          subst x
          simp [Ne.symm last,ih]
        · exact ih

def arrows : Ctx → Ty → Ty
  | [], r => r
  | a::as, r => .arr a (arrows as r) .one

structure Problem where
  locals : Ctx
  args : Ctx
  result : Ty

def Problem.context (p : Problem) := p.locals.reverse ++ [arrows p.args p.result]
def grades (Γ : Ctx) := List.replicate Γ.length Grade.one
def Problem.goal (p : Problem) := TermLink.target p.context (grades p.context) p.result

-- A block stores a public mask, the nine read slots and the running sum.
def blocks (extra : Slots) : List Nat → Slots
  | [] => extra
  | m::ms => some m :: (List.replicate 10 none ++ blocks extra ms)

def gates : Nat → Nat → Nat → List Gate
  | 0, _, prev => [.eq prev 3]
  | n+1, i, prev => ReadMask.gates 1 2 i (i+1) ++
    [.add prev (i+1) (i+10)] ++ gates n (i+11) (i+10)

def plan (source : String) (p : Problem) : Plan :=
  let ms := p.args.map (mask (directory p.locals))
  ⟨256, some 0 :: some 1 :: some (2^255) :: some (2^p.locals.length-1) ::
    blocks (Compare.publicWords source) ms, gates p.args.length 4 0⟩

-- Reconstruct exactly the term named by the address at each read.
-- Only the theorem uses this interpretation. The linker checks gates.
def applyArgs (v : Values) : Ctx → Nat → Evidence → Evidence
  | [], _, e => e
  | a::as, i, e =>
    applyArgs v as (i+11) (.app .one a e (.var (v (i+1)).log2))

def term (p : Problem) (v : Values) : Evidence :=
  TermLink.binders (grades p.context) (applyArgs v p.args 4 (.var p.locals.length))

def Result (Γ : Ctx) (t : Ty) (e : Evidence) (w c : Nat) :=
  Core.check Γ t e = true ∧
    UseCount.Cert (Quantitative.flow (grades Γ) t e) ⟨w,c⟩

theorem varRead {Γ : Ctx} {i a} (slot : Γ[i]? = some a) :
    Result Γ a (.var i) (2^i) 1 := by
  have within := (List.getElem?_eq_some_iff.mp slot).choose
  refine ⟨decide_eq_true slot,?_⟩
  simp [Quantitative.flow,Quantitative.lookup,grades,within,
    List.take_replicate,Nat.min_eq_left (Nat.le_of_lt within),
    List.countP_replicate,Quantitative.linear]
  exact .read _

theorem compiled {p : Problem} {as : Ctx} {i prev c extra e} {v : Values}
    (unit : v 1 = 1) (power : v 2 = 2^255)
    (fixed : ∀ j k, (blocks extra (as.map (mask (directory p.locals))))[j]? = some (some k) →
      v (i+j) = k)
    (start : Result p.context (arrows as p.result) e (2^p.locals.length + v prev) c)
    (pass : Accept (gates as.length i prev) v) :
    Result p.context p.result (applyArgs v as i e)
      (2^p.locals.length + v 3) (c+as.length) := by
  induction as generalizing i prev c e with
  | nil =>
    have eq : v prev = v 3 := pass (.eq prev 3) (by simp [gates])
    rw [← eq]
    exact start
  | cons a as ih =>
    simp only [List.length_cons,gates,independent] at pass
    obtain ⟨⟨read,add⟩,more⟩ := pass
    obtain ⟨j,_,hz,bit⟩ := ReadMask.read unit power read
    have m : v i = mask (directory p.locals) a := fixed 0 _ rfl
    rw [m,lookup] at bit
    have hit : p.context[j]? = some a := by
      rw [Problem.context,List.getElem?_append_left (List.getElem?_eq_some_iff.mp bit).choose]
      exact bit
    have arg := varRead hit
    have step : v prev + v (i+1) = v (i+10) := by simpa [Accept, Gate.holds] using add
    simp only [applyArgs,hz,Nat.log2_two_pow]
    rw [List.length_cons,show c+(as.length+1) = c+1+as.length by omega]
    refine ih (prev := i+10) ?_ ?_ more
    · intro l k h
      rw [Nat.add_assoc,Nat.add_comm 11]
      exact fixed (l+11) k h
    · refine ⟨Bool.and_eq_true_iff.mpr ⟨start.1,arg.1⟩,?_⟩
      rw [← step,hz,← Nat.add_assoc]
      exact .seq start.2 arg.2

-- All n+1 inputs are linear, including the function. Exactly n+1 reads
-- with the full weight have no carries, by UseCount.Cert.tight.
private theorem full (n : Nat) :
    UseCount.population (2^n-1) = n ∧ UseCount.bits (2^n-1) = Footprint.full n := by
  induction n with
  | zero =>
    refine ⟨by simp,?_⟩
    funext i
    simp [Footprint.full,Usage.units,Footprint.zero]
  | succ n ih =>
    rw [show 2^(n+1)-1 = (2^n-1)+(2^n-1)+1 by
      rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega]
    refine ⟨by rw [UseCount.pop_bind,ih.1],?_⟩
    funext i
    cases i with
    | zero => simp [UseCount.bits,Footprint.full,Usage.units]; omega
    | succ i =>
      rw [UseCount.bits,show ((2^n-1)+(2^n-1)+1)/2 = 2^n-1 by omega,ih.2]
      simp [Footprint.full,List.replicate_succ,Usage.units]

theorem transfer {p : Problem} {source inputs xs}
    (size : p.args.length = p.locals.length)
    (ready : prepare (plan source p) inputs = some xs)
    (ok : Record.check (plan source p) inputs = true) :
    Levels.accepts p.goal (term p (values xs)) = true := by
  have bind := (prepare_iff.mp ready).1
  obtain ⟨ys,also,_,pass⟩ := check_iff.mp ok
  obtain rfl := also.unique bind
  let v := values ys
  have zero : v 0 = 0 := Scalar.constant bind rfl
  have one : v 1 = 1 := Scalar.constant bind rfl
  have power : v 2 = 2^255 := Scalar.constant bind rfl
  have last : v 3 = 2^p.locals.length-1 := Scalar.constant bind rfl
  have head : p.context[p.locals.length]? = some (arrows p.args p.result) := by
    simp [Problem.context]
  have start := varRead head
  have fixed (j k) (h : (blocks (Compare.publicWords source)
      (p.args.map (mask (directory p.locals))))[j]? = some (some k)) : v (4+j) = k := by
    rw [Nat.add_comm]
    exact Scalar.constant bind h
  have built := compiled (p:=p) (as:=p.args) (prev:=0) one power fixed
    (by simpa only [zero,Nat.add_zero] using start :
      Result p.context (arrows p.args p.result) (.var p.locals.length)
        (2^p.locals.length + v 0) 1) pass
  obtain ⟨typed,used⟩ := built
  have width : p.context.length = p.locals.length+1 := by simp [Problem.context]
  rw [last,show 2^p.locals.length + (2^p.locals.length-1) = 2^p.context.length-1 by
      rw [width,Nat.pow_succ]; have := Nat.two_pow_pos p.locals.length; omega,
    show 1 + p.args.length = p.context.length by omega] at used
  have all := used.tight (full p.context.length).1
  rw [(full p.context.length).2] at all
  apply TermLink.close
  simp only [TermLink.Exhausted,Quantitative.verify]
  have count : (grades p.context).countP Quantitative.linear = p.context.length := by
    simp [grades,List.countP_replicate,Quantitative.linear]
  rw [if_pos ⟨List.length_replicate,List.length_replicate,typed⟩,count]
  exact (Footprint.exhausts _ _).mpr all

theorem cost (p : Problem) (source : String) :
    (plan source p).slots.length = 4 + 11 * p.args.length + (Compare.publicWords source).length ∧
    (plan source p).gates.length = 8 * p.args.length + 1 := by
  have words (ms : List Nat) (extra : Slots) :
      (blocks extra ms).length = 11 * ms.length + extra.length := by
    induction ms with
    | nil => simp [blocks]
    | cons m ms ih => simp [blocks,ih]; omega
  have rows (n i prev : Nat) : (gates n i prev).length = 8*n + 1 := by
    induction n generalizing i prev with
    | zero => simp [gates]
    | succ n ih => simp [gates,ReadMask.gates,ih]; omega
  simp [plan,words,rows]
  omega

-- The signature parser independently caps depth at 256. The producer
-- also obeys the graph decoder's depth and expansion bounds. Neither
-- decoder supplies a routing permutation to the verifier.
private def peel : Ty → Ctx × Ty
  | .arr a b .one =>
    let (as,r) := peel b
    (a::as,r)
  | r => ([],r)

structure Target (source : String) where
  signature : EventText.Signature
  problem : Problem
  parsed : EventText.signature source = some signature
  size : problem.args.length = problem.locals.length
  goal : signature.target.ty = problem.goal
  tape : Plan
  text : String
  layout : tape = plan source problem
  rendered : text = Compare.render tape
  decoded : TextRecord.decodePlan text = some tape

def target (source : String) : Option (Target source) := do
  match parsed : EventText.signature source with
  | none => failure
  | some s =>
    let .arr f g .one := s.target.ty | failure
    let (args,r) := peel f
    let (locals,_) := peel g
    let p := Problem.mk locals args r
    guard (0 < args.length ∧ args.length ≤ 255)
    if size : p.args.length = p.locals.length then
      if goal : s.target.ty = p.goal then
        let tape := plan source p
        let text := Compare.render tape
        if h : TextRecord.decodePlan text = some tape then
          return ⟨s,p,parsed,size,goal,tape,text,rfl,rfl,h⟩
        else failure
      else failure
    else failure

def planText (source : String) : Option String := do
  let t ← target source
  return t.text

-- Only the producer visits a term. Strip the lambdas, then read the
-- arguments from right to left. A binder identity is a de Bruijn index.
private def indices (g : EventText.Graph) (n : Nat) : Option (List Nat) := do
  let mut i := g.root
  for _ in [:n+1] do
    let .lam b ← g.code i | failure
    i := b
  let mut order := []
  for _ in [:n] do
    let .app f x ← g.code i | failure
    let .var j ← g.code x | failure
    guard (j < n)
    order := j :: order
    i := f
  guard (g.code i = some (.var n))
  return order

private def assignment (p : Problem) (order : List Nat) : List Nat := Id.run do
  let table := directory p.locals
  let mut total := 0
  let mut inputs := #[]
  for j in order, a in p.args do
    total := total + 2^j
    for x in ReadMask.witness 255 (mask table a) j do
      inputs := inputs.push x
    inputs := inputs.push total
  return inputs.toList

def valuesText (dag source : String) : Option String := do
  let t ← target source
  let g ← EventText.graph t.signature dag
  let js ← indices g t.problem.locals.length
  let inputs := assignment t.problem js
  guard (Record.check t.tape inputs)
  let record := Compare.words inputs ++ "\n"
  guard (Boundary.record t.tape record = some inputs)
  return record

def linkText (source tape record : String) : Bool :=
  let result : Option Bool := do
    let t ← target source
    guard (tape = t.text)
    let inputs ← Boundary.record t.tape record
    return Record.check t.tape inputs
  result == some true

theorem produced {dag source record} (ok : valuesText dag source = some record) :
    ∃ tape, planText source = some tape ∧ linkText source tape record = true := by
  simp [valuesText,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨t,ht,g,_,js,_,valid,read,rfl⟩ := ok
  exact ⟨t.text, by simp [planText,ht], by simp [linkText,ht,read,valid,guard]⟩

theorem text_evidence {source tape record} (ok : linkText source tape record = true) :
    ∃ s p inputs xs, EventText.signature source = some s ∧
      s.target.ty = p.goal ∧ tape = Compare.render (plan source p) ∧
      TextRecord.decodePlan tape = some (plan source p) ∧
      Boundary.record (plan source p) record = some inputs ∧
      prepare (plan source p) inputs = some xs ∧
      Quantitative.closed s.target.ty (term p (values xs)) = true ∧
      Has [] (erase (term p (values xs))) s.target.ty := by
  simp [linkText,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨t,_,rfl,inputs,data,checked⟩ := ok
  have rendered := t.rendered
  have decoded := t.decoded
  rw [t.layout] at checked data decoded rendered
  obtain ⟨xs,bind,ran,_⟩ := check_iff.mp checked
  have ready := prepare_iff.mpr (And.intro bind ran)
  have proof := transfer t.size ready checked
  refine ⟨t.signature,t.problem,inputs,xs,t.parsed,t.goal,rendered,decoded,data,ready,?_⟩
  rw [t.goal]
  exact ⟨by rwa [← Levels.accepts_eq], Levels.derives proof⟩

-- Multiplication of two witness words has a 512-bit bound. Frequent
-- acceptance at three distinct, certified primes suffices under the
-- residual theorem's authentication and exact-definition hypotheses.
theorem frequent_link {source tape record p inputs xs qs}
    (built : planText source = some tape)
    (decoded : TextRecord.decodePlan tape = some p)
    (opening : Boundary.record p record = some inputs)
    (ready : prepare p inputs = some xs)
    (exactDefs : Accept ((Boundary.definitions p).map AffineTape.Def.gate) (values xs))
    (unique : List.Nodup qs) (cert : ∀ q ∈ qs, Candidates.Certified q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt (Boundary.residuals p) (values xs) q)
    (many : 2 < qs.length) :
    linkText source tape record = true := by
  obtain ⟨sep,large⟩ := Candidates.bounds unique cert
  simp [planText,Option.bind_eq_some_iff] at built
  obtain ⟨t,ht,rfl⟩ := built
  obtain rfl := Option.some.inj (t.decoded.symm.trans decoded)
  have bound : Bridge.bits t.tape.width (Boundary.residuals t.tape) ≤ 512 := by
    rw [t.layout]
    apply Bridge.bits_least.mpr
    intro g _
    cases g <;> simp [Bridge.exponent,plan]
  have checked := Residual.frequent ready exactDefs sep large passes (by omega)
  simp [linkText,ht,opening,checked,guard]

#print axioms lookup
#print axioms compiled
#print axioms transfer
#print axioms cost
#print axioms produced
#print axioms text_evidence
#print axioms frequent_link
end No.Spine

import CompareText
import EventText
import ReadMask
import PermutationTape
import Scalar
import TermLink
import UseCount

/- The atomic linear application is a typed permutation of the local
   arguments. Only the producer reads the proof graph. Reconstruct the
   Core term from the checked addresses in argument order. -/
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

def applyArgs (as : Ctx) (order : List Nat) (head : Evidence) : Evidence :=
  (as.zip order).foldl (fun e arg => .app .one arg.1 e (.var arg.2)) head

def body (p : Problem) (order : List Nat) :=
  applyArgs p.args order (.var p.locals.length)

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

-- Keep the application lemma independent of how the permutation was
-- encoded. Each supplied position has its original de Bruijn index.
private theorem apply_ok {p : Problem} {as order e w c}
    (hits : Permutation.Matches p.locals.reverse as order)
    (start : Result p.context (arrows as p.result) e w c) :
    Result p.context p.result (applyArgs as order e)
      (w + Permutation.powerSum order) (c + as.length) := by
  induction hits generalizing e w c with
  | nil => exact start
  | @cons j a as js hit _ ih =>
    have slot : p.context[j]? = some a := by
      rw [Problem.context,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
      exact hit
    have arg := varRead slot
    have step : Result p.context (arrows as p.result) (.app .one a e (.var j))
        (w + 2^j) (c+1) :=
      ⟨Bool.and_eq_true_iff.mpr ⟨start.1,arg.1⟩,.seq start.2 arg.2⟩
    simpa [applyArgs,Permutation.powerSum,Nat.add_assoc,Nat.add_comm 1] using ih step

theorem compiled {p : Problem} {order}
    (assigned : Permutation.Assigned p.locals.reverse p.args order) :
    Result p.context p.result (body p order) (2^p.context.length-1) p.context.length := by
  have head : p.context[p.locals.length]? = some (arrows p.args p.result) := by
    simp [Problem.context]
  have built := apply_ok assigned.1 (varRead head)
  have weight : Permutation.powerSum order = 2^p.locals.length-1 := by
    simpa [Permutation.powerSum] using Permutation.weight assigned
  have length : p.args.length = p.locals.length := by
    simpa using assigned.1.length_eq.symm.trans assigned.2.length_eq
  have width : p.context.length = p.locals.length+1 := by simp [Problem.context]
  rw [weight,show 2^p.locals.length + (2^p.locals.length-1) = 2^p.context.length-1 by
      rw [width,Nat.pow_succ]; have := Nat.two_pow_pos p.locals.length; omega,
    show 1 + p.args.length = p.context.length by omega] at built
  exact built

-- All n+1 inputs are linear, including the function. Exactly n+1 reads
-- with the full weight have no carries, by UseCount.Cert.tight.
private theorem full (n : Nat) :
    UseCount.population (2^n-1) = n ∧ UseCount.bits (2^n-1) = Footprint.full n := by
  have hits := Permutation.sparse (show (List.range n).Nodup from List.nodup_range)
  rw [Permutation.sum_range,List.length_range] at hits
  refine ⟨hits.1,?_⟩
  funext i
  rw [hits.2,List.nodup_range.count]
  simp [Footprint.full,Usage.units,List.getElem?_replicate]

theorem close {p : Problem} {order}
    (assigned : Permutation.Assigned p.locals.reverse p.args order) :
    Levels.accepts p.goal (TermLink.binders (grades p.context) (body p order)) = true := by
  obtain ⟨typed,used⟩ := compiled assigned
  have all := used.tight (full p.context.length).1
  rw [(full p.context.length).2] at all
  apply TermLink.close
  simp only [TermLink.Exhausted,Quantitative.verify]
  have count : (grades p.context).countP Quantitative.linear = p.context.length := by
    simp [grades,List.countP_replicate,Quantitative.linear]
  rw [if_pos ⟨List.length_replicate,List.length_replicate,typed⟩,count]
  exact (Footprint.exhausts _ _).mpr all

-- The signature parser independently caps depth at 256. The producer
-- also obeys the graph decoder's depth and expansion bounds. Neither
-- decoder supplies a routing permutation to the verifier.
private def peel : Ty → Ctx × Ty
  | .arr a b .one =>
    let (as,r) := peel b
    (a::as,r)
  | r => ([],r)

-- Use the compact arithmetic only when the arguments have no further
-- eliminations. In particular, a product may supply either projection
-- to a function even when a direct read would have the wrong type.
structure Shape (s : EventText.Signature) where
  problem : Problem
  size : problem.args.length = problem.locals.length
  goal : s.target.ty = problem.goal

private def atomic : Ty → Bool
  | .atom _ => true
  | _ => false

def shape (s : EventText.Signature) : Option (Shape s) := do
  let .arr f g .one := s.target.ty | failure
  let (args,r) := peel f
  let (locals,_) := peel g
  let p := Problem.mk locals args r
  guard (0 < args.length ∧ args.length ≤ 255)
  guard (atomic r && args.all atomic && locals.all atomic)
  if size : p.args.length = p.locals.length then
    if goal : s.target.ty = p.goal then
      return ⟨p,size,goal⟩
    else failure
  else failure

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

-- The nearest argument has de Bruijn index zero. The function at
-- index n is read exactly once and is absent from the permutation.
def compile (p : Problem) : Option PermutationTape.Block :=
  PermutationTape.build p.locals.reverse p.args 0

def plan (source : String) (b : PermutationTape.Block) : Plan :=
  ⟨256,b.slots ++ Compare.publicWords source,b.gates⟩

def inputs (p : Problem) (b : PermutationTape.Block) (g : EventText.Graph) : Option (List Nat) :=
  (indices g p.locals.length).bind b.inputs

def term (p : Problem) (b : PermutationTape.Block) (v : Values) : Evidence :=
  TermLink.binders (grades p.context) (body p (b.order v))

variable {p : Problem} {b : PermutationTape.Block} {source : String} {record xs : List Nat}

theorem assigned (emitted : compile p = some b)
    (ready : prepare (plan source b) record = some xs)
    (ok : Record.check (plan source b) record = true) :
    Permutation.Assigned p.locals.reverse p.args (b.order (values xs)) := by
  have bind := (prepare_iff.mp ready).1
  obtain ⟨ys,also,_,pass⟩ := check_iff.mp ok
  obtain rfl := also.unique bind
  apply PermutationTape.sound emitted _ pass
  intro j k hit
  rw [Nat.zero_add]
  apply Scalar.constant bind
  change (b.slots ++ Compare.publicWords source)[j]? = some (some k)
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]

theorem transfer (emitted : compile p = some b)
    (ready : prepare (plan source b) record = some xs)
    (ok : Record.check (plan source b) record = true) :
    Levels.accepts p.goal (term p b (values xs)) = true :=
  close (assigned emitted ready ok)

theorem derives (emitted : compile p = some b)
    (ready : prepare (plan source b) record = some xs)
    (ok : Record.check (plan source b) record = true) :
    Core.Has [] (erase (term p b (values xs))) p.goal :=
  Levels.derives (transfer emitted ready ok)

theorem cost (emitted : compile p = some b) (source : String) :
    (plan source b).slots.length ≤ 1 + 3*p.args.length + (Compare.publicWords source).length ∧
    (plan source b).gates.length ≤ 2*p.args.length := by
  obtain ⟨slots,gates⟩ := PermutationTape.cost emitted
  exact ⟨by simpa [plan] using Nat.add_le_add_right slots (Compare.publicWords source).length,gates⟩

#print axioms lookup
#print axioms compiled
#print axioms close
#print axioms assigned
#print axioms transfer
#print axioms derives
#print axioms cost
end No.Spine

import EliminatorStep
import Footprint

/- Resource side of the same principal computation. Use the existing
   projection of applications to Flow. A projection inherits the whole
   additive tuple's flow. Motive and index arguments are erased. -/
namespace No.Eliminators
open Kernel (Grade)
open Usage Footprint
open Quantitative (arg)

private theorem swap {a b r s} (ok : run (.seq a b) r = some s) :
    run (.seq b a) r = some s := by
  obtain ⟨x,u,_⟩ := extract ok
  cases u with
  | @seq _ x _ y ha hb split =>
    have u := Uses.seq hb ha (fun i => (split i).symm)
    rw [show merge y x = merge x y by funext i; exact Nat.add_comm ..] at u
    exact (Uses.seq ha hb split).replay u ok

private theorem commute (a b : Flow) : run (.seq a b) = run (.seq b a) := by
  funext r
  cases left : run (.seq a b) r with
  | some s => exact (swap left).symm
  | none =>
    cases right : run (.seq b a) r with
    | none => rfl
    | some s => exact left.symm.trans (swap right)

private theorem reorder (a b c d : Flow) :
    run (.seq (.seq a b) (.seq c d)) = run (.seq (.seq a c) (.seq b d)) := by
  funext r
  have assoc (x y z : Flow) : run (.seq (.seq x y) z) = run (.seq x (.seq y z)) := by
    funext s; simp [run,Option.bind_assoc]
  rw [assoc,assoc a c]
  apply congrArg (fun k => (run a r).bind k)
  rw [← assoc b,← assoc c]
  funext t
  exact congrArg (fun k => (k t).bind (run d)) (commute b c)

abbrev Row := (Grade × Explicit.Raw) × Nat

def chain : List Flow → Flow
  | [] => .skip
  | t :: ts => .seq t (chain ts)

-- flows i is the flow of the ith actual field before applying its
-- constructor grade, so even a blocked erased argument is permitted.
def original (flows : Nat → Flow) (b : Row) := arg b.1.1 (flows b.2)

def fieldFlow (flows : Nat → Flow) (b : Row) (slot : Grade × Explicit.Raw) :=
  arg slot.1 (flows b.2)

def callFlow (flows : Nat → Flow) (h : Flow) (c : Child) :=
  arg c.grade (.seq (flows c.level) (.many h))

private def retained (m f) (flows : Nat → Flow) (b : Row) :=
  fieldFlow flows b (splitField m f b).1

private def calls (m f) (flows : Nat → Flow) (h : Flow) (rows : List Row) :=
  chain (((rows.map (splitField m f)).filterMap Prod.snd).map (callFlow flows h))

private def extra (flows : Nat → Flow) (h : Flow) (c : Option Child) :=
  (c.map (callFlow flows h)).getD .skip

private theorem one_field (m f flows h b) (algebra : m = .induction → run h [] = some []) :
    run (.seq (retained m f flows b) (extra flows h (splitField m f b).2)) =
      run (original flows b) := by
  funext r
  rcases b with ⟨⟨q,a⟩,i⟩
  cases m <;> cases hit : direct f a <;> cases q <;>
    simp [retained,fieldFlow,splitField,original,extra,callFlow,arg,run,hit] <;>
    simp [algebra rfl]

private theorem regroup (m f flows h) (algebra : m = .induction → run h [] = some [])
    (rows : List Row) :
    run (.seq (chain (rows.map (retained m f flows))) (calls m f flows h rows)) =
      run (chain (rows.map (original flows))) := by
  induction rows with
  | nil => rfl
  | cons b bs ih =>
    have unfoldCalls :
        run (calls m f flows h (b::bs)) =
          run (.seq (extra flows h (splitField m f b).2) (calls m f flows h bs)) := by
      unfold calls
      simp only [List.map_cons,List.filterMap_cons]
      cases (splitField m f b).2 <;> rfl
    have congr {x y x' y'} (a : run x = run x') (b : run y = run y') :
        run (.seq x y) = run (.seq x' y') := by
      funext r; simp only [run,a,b]
    simp only [List.map_cons,chain]
    exact (congr rfl unfoldCalls).trans
      ((reorder ..).trans (congr (one_field m f flows h b algebra) ih))

def redexFlow (m : Rule) (c : Nat × Explicit.Raw) (flows : Nat → Flow) (h : Flow) :=
  Flow.seq (chain ((telescope c.2).1.zipIdx.map (original flows))) (arg (handlerGrade m) h)

def reductFlow (m : Rule) (f : Nat) (c : Nat × Explicit.Raw) (flows : Nat → Flow) (h : Flow) :=
  let fields := chain ((telescope c.2).1.zipIdx.map (retained m f flows))
  let ihs := chain ((children m f c).map (callFlow flows h))
  Flow.seq h (.seq fields ihs)

-- An unrestricted algebra must pass the empty-budget check even at
-- leaves. Derive this condition from the original redex, including
-- when a recursive field itself has quantity zero.
theorem preserve_usage {m c flows h r s} (f : Nat)
    (ok : run (redexFlow m c flows h) r = some s) :
    run (reductFlow m f c flows h) r = some s := by
  rw [redexFlow,run] at ok
  have usable : m = .induction → run h [] = some [] := by
    rintro rfl
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp ok
    simp [arg,handlerGrade,run] at last
    exact last.1
  have same : run h = run (arg (handlerGrade m) h) := by
    cases m with
    | simple | dependent => rfl
    | induction =>
      obtain ⟨x,hx,fit⟩ := extract (usable rfl)
      have eq : x = Footprint.zero := by
        funext i; simpa [units,Footprint.zero] using fit i
      rw [eq] at hx
      exact hx.run_eq (.many hx)
  rw [reductFlow,commute,run]
  exact Option.bind_eq_some_iff.mpr (by
    obtain ⟨mid,first,last⟩ := Option.bind_eq_some_iff.mp ok
    refine ⟨mid,?_,?_⟩
    · exact (congrFun (regroup m f flows h usable (telescope c.2).1.zipIdx) r).trans first
    · exact (congrFun same mid).trans last)

-- For the selected arm of an actual step, the declaration supplies
-- the same final type and the graded application consumes the same
-- resources. Operand typing and the flows of those operands remain inputs.
theorem checked_step {s types m elim lhs rhs} (accepted : validate s types = true)
    (reduced : step s m elim lhs = some rhs) :
    ∃ i c p h xs method,
      let is := indicesAt c xs
      let subject := apps (.atom c.1) xs
      let args := arguments m s.id elim c p h xs
      let branch := arm m s.id s.indices.length c
      s.ctors[i]? = some c ∧ xs.length = (telescope c.2).1.length ∧
      lhs = apps (.atom elim) ([p] ++ is ++ [subject,h]) ∧
      project h i (s.ctors.map (arm m s.id s.indices.length)) = some (method,branch) ∧
      rhs = apps method args ∧
      instantiate xs.reverse 0 (telescope c.2).2 =
        instantiate (is.reverse ++ [p]) 0 s.subject ∧
      args.length = (telescope branch).1.length ∧
      instantiate (args.reverse ++ outer p is subject) 0 (telescope branch).2 =
        resultAt (types m) p is subject h ∧
      ∀ flows algebra r rest, run (redexFlow m c flows algebra) r = some rest →
        run (reductFlow m s.id c flows algebra) r = some rest := by
  obtain ⟨i,c,p,h,xs,method,atSlot,n,l,chosen,rhsEq⟩ := step_shape reduced
  have spec := principal accepted (List.mem_of_getElem? atSlot) m elim p h xs n
  exact ⟨i,c,p,h,xs,method,atSlot,n,l,chosen,rhsEq,spec.1,spec.2.1,
    spec.2.2.2 _ spec.2.2.1,
    fun _ _ _ _ => preserve_usage _⟩

-- A spent slot stays spent. The ghost argument can have a blocked
-- live flow, and only the middle recursive call spends a linear slot.
private def mixed : Nat × Explicit.Raw :=
  (1,.pi .zero (.atom 0) (.pi .one (.atom 0) (.pi .many (.atom 0) (.atom 0))))

private def uses : Nat → Flow
  | 0 => .blocked
  | 1 => .read 1
  | _ => .skip

example : run (reductFlow .induction 0 mixed uses .skip) [false,true] = some [false,false] := by
  apply preserve_usage
  decide

example : run (redexFlow .induction mixed uses (.read 0)) [true,true] = none := by decide
example : run (redexFlow .dependent mixed uses (.read 0)) [true,true] = some [false,false] := by decide

#print axioms checked_step
#print axioms preserve_usage
end No.Eliminators

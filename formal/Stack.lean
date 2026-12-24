import Footprint

/- A stack transition describes only public types and resource sets.
   Simulation reconstructs the erased evidence component of each entry. -/
namespace No.Stack
open No.Postfix No.Core No.Usage No.Footprint

abbrev Entry := Ty × Counts
abbrev Machine := List Entry

inductive AtomMask (sig : Signature) (i : Nat) : Counts → Prop where
  | many : sig.grades[i]? = some .many → AtomMask sig i zero
  | linear : sig.grades[i]? = some .one →
      AtomMask sig i (singleton ((sig.grades.take i).countP Quantitative.linear))

inductive Step (sig : Signature) : Machine → Op → Machine → Prop where
  | push : s.length < 12 → sig.context[i]? = some a → AtomMask sig i m →
      Step sig s (.push i) ((a,m)::s)
  | linear : disjoint f x →
      Step sig ((.arr a b .one,f)::(a,x)::s) .apply ((b,merge f x)::s)
  | many : Step sig ((.arr a b .many,f)::(a,zero)::s) .apply ((b,f)::s)
  | pair : Ty.both a b ∈ sig.types →
      Step sig ((a,x)::(b,x)::s) .pair ((.both a b,x)::s)
  | fst : Step sig ((.both a b,x)::s) .fst ((a,x)::s)
  | snd : Step sig ((.both a b,x)::s) .snd ((b,x)::s)

inductive Sim (sig : Signature) : Machine → List (Cell sig.context) → Prop where
  | empty : Sim sig [] []
  | cons {e : Evidence} {h : check sig.context a e = true} :
      Uses (Quantitative.flow sig.grades a e) x → Sim sig s cells →
      Sim sig ((a,x)::s) (⟨a,e,h⟩::cells)

theorem Sim.length {sig s cells} (h : Sim sig s cells) : cells.length = s.length := by
  induction h <;> simp_all

theorem single {sig before op after cells} (tr : Step sig before op after)
    (related : Sim sig before cells) :
    ∃ out, step sig cells op = some out ∧ Sim sig after out := by
  cases tr with
  | @push i a m s room hit use =>
    have ok : cells.length < 12 := by rw [related.length]; exact room
    have flow : Uses (Quantitative.flow sig.grades a (.var i)) m := by
      cases use with
      | many read =>
        simp [Quantitative.flow, Quantitative.lookup, read]
        exact .skip
      | linear read =>
        simp [Quantitative.flow, Quantitative.lookup, read]
        exact .read
    refine ⟨⟨a,.var i,decide_eq_true hit⟩::cells,?_,.cons flow related⟩
    simp only [step, if_pos ok]
    split <;> grind
  | linear dis =>
    cases related with
    | @cons _ _ _ _ ef vf f tail =>
      cases tail with
      | @cons _ _ _ _ ex vx x rest =>
        refine ⟨_, ?_, .cons (e:=.app .one _ ef ex) (h:=Bool.and_eq_true_iff.mpr ⟨vf,vx⟩) (.seq f x dis) rest⟩
        simp [step]
  | @many _ _ f _ =>
    cases related with
    | @cons _ _ _ _ e ve hf tail =>
      cases tail with
      | @cons _ _ _ _ x vx hx rest =>
        have no : disjoint f zero := fun _ => .inr rfl
        have eq : merge f zero = f := by funext i; simp [merge,zero]
        have merged := Uses.seq hf (.many hx) no
        rw [eq] at merged
        refine ⟨_,?_,.cons (e:=.app .many _ e x) (h:=Bool.and_eq_true_iff.mpr ⟨ve,vx⟩) merged rest⟩
        simp [step]
  | @pair a b _ _ mem =>
    cases related with
    | @cons _ _ _ _ e ve left tail =>
      cases tail with
      | @cons _ _ _ _ x vx right rest =>
        refine ⟨_,?_,.cons (a:=.both a b) (e:=.pair e x) (h:=Bool.and_eq_true_iff.mpr ⟨ve,vx⟩) (.alt left right) rest⟩
        simp [step, mem]
  | fst =>
    cases related with
    | @cons _ _ _ _ e ve p rest =>
      refine ⟨_,?_,.cons (e:=.fst _ e) (h:=ve) p rest⟩
      rfl
  | snd =>
    cases related with
    | @cons _ _ _ _ e ve p rest =>
      refine ⟨_,?_,.cons (e:=.snd _ e) (h:=ve) p rest⟩
      rfl

inductive Trace (sig : Signature) : Machine → List Op → Machine → Prop where
  | stop : Trace sig s [] s
  | more : Step sig s op t → Trace sig t rest u → Trace sig s (op::rest) u

theorem simulation {sig before code after cells} (tr : Trace sig before code after)
    (start : Sim sig before cells) :
    ∃ out, code.foldlM (step sig) cells = some out ∧ Sim sig after out := by
  induction tr generalizing cells with
  | stop => exact ⟨cells,rfl,start⟩
  | more first _ ih =>
    obtain ⟨middle,one,mid⟩ := single first start
    obtain ⟨last,run,valid⟩ := ih mid
    exact ⟨last,by simp [List.foldlM_cons,one,run],valid⟩

theorem checked {sig : Signature} {code : List Op}
    (header : sig.grades.length = sig.context.length)
    (size : code.length ≤ 65535)
    (tr : Trace sig [] code [(sig.goal, full (slots sig))]) :
    accept sig code = true := by
  obtain ⟨out,run,valid⟩ := simulation tr .empty
  cases valid with
  | @cons _ _ _ _ e he used rest =>
    cases rest
    let cell : Cell sig.context := ⟨sig.goal,e,he⟩
    have done : build sig code = some cell := by
      unfold build
      simp [size,run,cell,guard]
    exact (stack_iff done).mpr ⟨rfl,header,used⟩

theorem typed {sig : Signature} {code : List Op}
    (header : sig.grades.length = sig.context.length)
    (size : code.length ≤ 65535)
    (tr : Trace sig [] code [(sig.goal, full (slots sig))]) :
    ∃ c, build sig code = some c ∧ Has sig.context (erase c.e) sig.goal ∧
      ∀ counts, Path (Quantitative.flow sig.grades sig.goal c.e) counts →
        ∀ i, i < slots sig → counts i = 1 :=
  Postfix.sound (checked header size tr)

#print axioms simulation
#print axioms typed
#print axioms single
end No.Stack

import AmbientOrder
import MixedRun

/- The interpreter charges the actual program dictionary. On a typed
   request only the source constructors and the freshly allocated local
   labels are reachable, including after earlier calls supply evidence. -/
namespace No.Coverage.Schedule.Data.Live.Ambient

theorem runnable {d ctx} (ok : Covered d ctx) :
    Runnable d (extend d ctx) (program d ctx) := by
  refine ⟨rfl,ok.steps,ok.rules,fun q h => ⟨ok.shapesAt q h,ok.inputs q h⟩,?_,?_⟩
  · intro k t hit
    rcases split hit with old | ⟨i,a,seen,rfl,_⟩
    · obtain ⟨name,pos⟩ := d.named _ _ old
      have lt := (List.getElem?_eq_some_iff.mp pos).choose
      refine ⟨name,?_⟩
      rw [program,Source.required,List.append_assoc,List.append_assoc,List.getElem?_append_left lt]
      exact pos
    · obtain ⟨_,pos,_⟩ := Option.map_eq_some_iff.mp seen
      have lt := (List.getElem?_eq_some_iff.mp pos).choose
      exact ⟨s!"var {i+1}",by
        simp [program,marker,lt]⟩
  · intro x ty typed
    exact (recovered ok.valid typed).2

def attempt (d : Checked) (ctx : Context) (x : P) :=
  Fold.run (program d ctx) [act (close d) x]

-- Only the rule interpreter is metered here. Serialization and the LF
-- compiler retain their own independent checks and limits.
def Bounded (d : Checked) (ctx : Context) (family : String) (x : P) :=
    (∃ w, attempt d ctx x = .ok w ∧ choose d ctx x = some w ∧
      typed d ctx family x (reopen d w.value) ∧
      (∃ t, object d (reopen d w.value) = some t) ∧
      Fold.Execution d.group (argument d ctx) ordered family [x] (reopen d w.value) w.proof ∧
      ∀ bits : Usage.Env, bits.length ≤ (Levels.keys (ctx.map Prod.fst)).length →
        execute d ctx bits x = execute d ctx bits (reopen d w.value)) ∨
    ∃ e, attempt d ctx x = .error (.exhausted e)

theorem outcome_of_balance {d p ctx x} (balance : balancedGroup d)
    (ok : uniform d) (member : p ∈ d.group.members) (root : p.family = d.group.root)
    (world : admits d ctx p)
    (given : argumentsAt d.sig (env ctx) (d.family p.family).params [x]) :
    Bounded d ctx p.family x := by
  have full := repetitions ok member world
  have valid := covered full
  obtain ⟨entry,_⟩ := close_arguments valid member given
  rw [root] at entry
  have accepted := (runnable valid).run_allowed entry
  change Allowed _ (attempt d ctx x) at accepted
  unfold Bounded
  cases hit : attempt d ctx x with
  | error e =>
    cases e with
    | invalid => rw [hit] at accepted; cases accepted
    | exhausted s => exact .inr ⟨s,rfl⟩
  | ok w =>
    rw [hit] at accepted
    cases accepted with
    | ok typedValue =>
      have run : choose d ctx x = some w := Fold.option_ok.mpr hit
      obtain ⟨types,proof⟩ := chosen full member root given run
      exact .inl ⟨w,rfl,run,types,(recovered valid.valid typedValue).2,proof,
        transport balance proof _⟩

theorem outcome {metadata headers frozen plan d p ctx x}
    (built : Live.check metadata headers frozen plan = some d)
    (ok : uniform d) (member : p ∈ d.group.members) (root : p.family = d.group.root)
    (world : admits d ctx p)
    (given : argumentsAt d.sig (env ctx) (d.family p.family).params [x]) :
    Bounded d ctx p.family x := by
  simp [Live.check,guard,Option.bind_eq_some_iff] at built
  obtain ⟨_,_,_,_,⟨_,_,_,balance⟩,rfl⟩ := built
  exact outcome_of_balance balance ok member root world given

#print axioms runnable
#print axioms outcome
end No.Coverage.Schedule.Data.Live.Ambient

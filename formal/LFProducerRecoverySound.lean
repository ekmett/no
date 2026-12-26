import LFProducerRecovery
import LFRelativeReadbackSound

/- A successful display witnesses both the legacy check on those cells
   and a closed LF check on exactly their recovered object syntax. -/
namespace No.LFProducer
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Preflight)
open Applications (Target Program)
variable {source path : String} {old : Target source path} {p : Preflight source path}

namespace Recovery

-- This specification has no search, fuel or conversion rules.
inductive Shape {α : Type} (view : α → Node α) : Nat → α → Raw → Prop where
  | bound {d e i} (head : view e = .ref i) (localRef : i < d) :
      Shape view d e (.var i)
  | global {d e i} (head : view e = .ref i) (slot : d ≤ i) :
      Shape view d e (.atom (EventText.objectKey (i-d)))
  | primitive {d e p} (head : view e = .primitive p) : Shape view d e p.raw
  | lam {d e body b} (head : view e = .lam body) (inside : Shape view (d+1) body b) :
      Shape view d e (.lam b)
  | app {d e fn arg f x} (head : view e = .app fn arg)
      (left : Shape view d fn f) (right : Shape view d arg x) : Shape view d e (.app f x)
  | pair {d e x y a b} (head : view e = .pair x y)
      (left : Shape view d x a) (right : Shape view d y b) : Shape view d e (.pair a b)
  | proj {d e side p a} (head : view e = .proj side p)
      (inside : Shape view d p a) : Shape view d e (.proj side a)

theorem walk_sound {α : Type} {view : α → Node α}
    {h fuel d : Nat} {e : α} {raw : Raw} {rest : Nat}
    (hit : walk view h fuel d e = some (raw,rest)) : Shape view d e raw := by
  induction h generalizing fuel d e raw rest with
  | zero => simp [walk] at hit
  | succ h ih =>
    cases fuel with
    | zero => simp [walk] at hit
    | succ fuel =>
      rw [walk] at hit
      cases head : view e with
      | unsupported => simp [head] at hit
      | primitive p =>
        simp [head] at hit
        exact hit.1 ▸ .primitive head
      | ref i =>
        by_cases small : i < d
        · simp [head,small] at hit
          exact hit.1 ▸ .bound head small
        · simp [head,small] at hit
          exact hit.1 ▸ .global head (Nat.le_of_not_gt small)
      | lam body =>
        simp only [head,Option.map_eq_some_iff] at hit
        obtain ⟨⟨b,left⟩,inner,eq⟩ := hit
        cases eq
        exact .lam head (ih inner)
      | app fn arg =>
        simp only [head,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
        obtain ⟨⟨a,left⟩,first,⟨b,last⟩,second,eq⟩ := hit
        cases eq
        exact .app head (ih first) (ih second)
      | pair x y =>
        simp only [head,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
        obtain ⟨⟨a,left⟩,first,⟨b,last⟩,second,eq⟩ := hit
        cases eq
        exact .pair head (ih first) (ih second)
      | proj side p =>
        simp only [head,Option.map_eq_some_iff] at hit
        obtain ⟨⟨a,left⟩,inner,eq⟩ := hit
        cases eq
        exact .proj head (ih inner)

def Represents {h : EventText.Header} (v : Values) (raw : Raw) : Program source h → Prop
  | .core _ _ c => Shape core 0 (c.evidence v) raw
  | .mixed c => Shape mixed 0 (c.evidence v) raw

theorem decode_sound {h : EventText.Header} {v : Values} {pr : Program source h}
    {raw : Raw} (hit : decode v pr = some raw) : Represents v raw pr := by
  cases pr <;> rw [decode,Option.map_eq_some_iff] at hit <;>
    obtain ⟨⟨_,_⟩,ok,rfl⟩ := hit <;> exact walk_sound ok

end Recovery

variable {ws : List Nat} {term : Raw}

/-- The same prepared assignment determines both the validated evidence
    and the exact syntax, including all original application positions. -/
structure Origin (old : Target source path) (p : Preflight source path)
    (ws xs : List Nat) (term : Raw) : Prop where
  ready : Record.prepare old.program.tape ws = some xs
  checked : Record.check old.program.tape ws = true
  valid : old.program.Valid (Record.values xs)
  syntaxOf : ∃ n raw, names old p = some n ∧
      Recovery.Represents (Record.values xs) raw old.program ∧
      n.backward raw = some term ∧ n.forward term = some raw

structure Solution (old : Target source path) (p : Preflight source path) (term : Raw) : Prop where
  origin : ∃ ws xs, Origin old p ws xs term
  checked : ∃ u, p.s.signature.check p.s.goal term = some u ∧ Usage.run u [] = some []

theorem recovered_exact (hit : recover old p ws = some term) :
    (∃ xs, Origin old p ws xs term) ∧
    (∃ u, p.s.signature.check p.s.goal term = some u ∧ Usage.run u [] = some []) := by
  simp only [recover,recoverWith,recoverReady,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨n,mapped,cells,filled,raw,dec,e,moved,⟨u,left⟩,meter,used⟩ := hit
  obtain ⟨xs,ready,checked,rfl⟩ := Record.checkedValues_iff.mp filled
  simp [guard] at used
  obtain ⟨balance,rfl⟩ := used
  refine ⟨⟨xs,ready,checked,old.program.sound ready checked,n,raw,mapped,
    Recovery.decode_sound dec,moved,n.forward_backward moved⟩,u,?_,balance⟩
  simpa only [LFRelative.Source.signature,List.size_toArray,LFRelative.Source.array_eq]
    using LFRelative.check_eq meter

theorem reject_invalid (bad : Record.check old.program.tape ws = false) :
    recover old p ws = none := by
  cases hit : recover old p ws with
  | none => rfl
  | some e =>
    obtain ⟨xs,origin⟩ := (recovered_exact hit).1
    exact Bool.noConfusion (bad.symm.trans origin.checked)

theorem recovered (_checked : Record.check old.program.tape ws = true)
    (hit : recover old p ws = some term) : Solution old p term := by
  obtain ⟨⟨xs,origin⟩,closed⟩ := recovered_exact hit
  exact ⟨⟨ws,xs,origin⟩,closed⟩

theorem displayed {out : String} (checked : Record.check old.program.tape ws = true)
    (hit : display old p ws = some out) :
    ∃ e, recover old p ws = some e ∧ Solution old p e ∧
      LFRelative.Readback.readProof p.s out = some e ∧ out.utf8ByteSize ≤ 262144 ∧
      LFRelative.Readback.Sized p.s out := by
  obtain ⟨e,ok,printed⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨e,ok,recovered checked ok,LFRelative.Readback.read_render p.parsed printed⟩

-- Projection fixes the actual evidence annotations even when the
-- unannotated graph admits more than one typing derivation.
theorem projected {g : EventText.Graph}
    {o : Program.Opening old.program.tape (fun v => old.program.Reads g v)}
    (projection : old.program.openGraph g = some o)
    (hit : recover old p o.words = some term) :
    Solution old p term ∧ Origin old p o.words o.xs term ∧
      old.program.Reads g (Record.values o.xs) ∧
      old.program.Annotated g (Record.values o.xs) := by
  obtain ⟨xs,origin⟩ := (recovered_exact hit).1
  have eq := Option.some.inj (origin.ready.symm.trans o.ready)
  subst xs
  exact ⟨recovered o.checked hit,origin,o.origin,old.program.annotation projection⟩

#print axioms Recovery.walk_sound
#print axioms recovered_exact
#print axioms reject_invalid
#print axioms recovered
#print axioms displayed
#print axioms projected

end No.LFProducer

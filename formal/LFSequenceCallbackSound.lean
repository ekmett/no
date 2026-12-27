import LFSequenceCallback
import LFSequenceOpenSound

namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature)
open LFRelative (Entry arrayPrefix InScope Derives)
open LFRelative.Sequence (History scope)

-- Installed bodies extend the available reductions. Local variables
-- retain their exact indices, lifted types and quantitative lookup.
theorem Transport.Along.pureTerm_ok {σ τ : Signature} {x a : Raw} {u : Usage.Flow}
    (le : Along σ τ) (locals : σ.locals = τ.locals) (typed : Derives σ x a u)
    (form : pureTerm x) : Derives τ x a u := by
  induction typed generalizing τ with
  | global hit => exact .global (le.same ▸ hit)
  | localVar hit =>
    rw [locals] at hit ⊢
    exact .localVar hit
  | app _ _ f arg =>
    rw [pureTerm,Bool.and_eq_true] at form
    exact .app (f le locals form.1) (arg le locals form.2)
  | lam _ body =>
    apply Derives.lam
    exact body ⟨le.same,le.steps⟩ (congrArg (List.cons _) locals) form
  | convert _ joined ih => exact .convert (ih le locals form) (le.join joined)
  | productArg => simp [pureTerm] at form
  | _ => contradiction

variable {ds : Array Entry} {stop fuel left : Nat} {q : Kernel.Grade}
  {a x : Raw} {b : Bool}

-- For every completed attempt, capture both outcomes against the
-- primitive prefix, before installing any chosen definition bodies.
private theorem completed (hit : callbackCheck ds stop q a x fuel = some (b,left)) :
    left < fuel ∧ (b = true ↔ callbackForm x ∧ pureTerm x ∧ InScope stop x ∧
      ∃ u, (arrayPrefix ds stop).check a x true = some u ∧
        Usage.run (Quantitative.arg q u) [] = some []) := by
  obtain ⟨⟨n,paid⟩,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  simp only [pure_bind,Option.bind_eq_bind,Bool.and_eq_true] at rest
  split at rest
  case isFalse =>
    rename_i invalid
    cases rest
    exact ⟨paid,by simp; grind⟩
  rename_i scope
  obtain ⟨kind,form⟩ := scope
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  case isFalse =>
    rename_i invalid
    cases rest
    exact ⟨by omega,by simp [← LFRelative.inScope_iff,invalid]⟩
  rename_i valid
  obtain ⟨⟨out,k⟩,check,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq,lt⟩ := LFRelative.attemptAt_ok check
  cases out <;> cases rest <;>
    exact ⟨by omega,by simp [kind,form,← LFRelative.inScope_iff,valid,eq]⟩

theorem callbackCheck_lt (hit : callbackCheck ds stop q a x fuel = some (b,left)) :
    left < fuel := (completed hit).1

theorem callbackCheck_iff (hit : callbackCheck ds stop q a x fuel = some (b,left)) :
    b = true ↔ callbackForm x ∧ pureTerm x ∧ InScope stop x ∧
      ∃ u, (arrayPrefix ds stop).check a x true = some u ∧
        Usage.run (Quantitative.arg q u) [] = some [] := (completed hit).2

theorem callbackCheck_ok (past : History) (size : past.size = stop)
    (hit : callbackCheck ds stop q a x fuel = some (true,left)) :
    InScope stop x ∧ ∃ u, Derives (scope ds past) x a u ∧
      Usage.run (Quantitative.arg q u) [] = some [] := by
  obtain ⟨_,form,seen,u,checked,used⟩ := (callbackCheck_iff hit).mp rfl
  exact ⟨seen,u,(Transport.installed stop size).pureTerm_ok rfl
    (LFRelative.derive checked) form,used⟩

open EventText.CoreReduct (dimensions)

-- A successful attempt pays the syntax scan and scope/usage reserve
-- in addition to the ordinary kernel preflight of both inputs.
theorem callbackCheck_cost (hit : callbackCheck ds stop q a x fuel = some (true,left)) :
    let n := (dimensions x).1
    left + 4*n + n*(3 * min n 256 + 5) + 2*(dimensions a).1 ≤ fuel := by
  obtain ⟨kind,form,seen,_⟩ := (callbackCheck_iff hit).mp rfl
  have valid := LFRelative.inScope_iff.mpr seen
  simp [callbackCheck,kind,form,valid,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨n,⟨_,scan⟩,budget,out,k,check,done⟩ := hit
  cases out <;> simp at done
  rw [done.2] at check
  have read := ((LFRelative.Meter.reserve_cost ..).2 scan).1
  have paid := (LFRelative.checkAt_cost (LFRelative.attemptAt_exact.mp check)).2.2
  dsimp only at read ⊢
  have nodes : (fuel-n)/2 = (dimensions x).1 := by omega
  rw [nodes] at budget paid
  omega

private def decls : Array Entry :=
  #[⟨"u",.universe,[]⟩,⟨"v",.universe,[]⟩,
    ⟨"f",.pi .one (.atom 3) (.atom 4),["arrow"]⟩,⟨"c",.atom 4,[]⟩]

private def trial (stop : Nat) (q : Kernel.Grade) (domain term : Raw) :=
  (callbackCheck decls stop q domain term 1000).map Prod.fst

private def uv : Raw := .pi .one (.atom 3) (.atom 4)
#guard trial 2 .many (.pi .one (.atom 4) (.atom 4)) (.lam (.var 0)) == some true
#guard trial 2 .many uv (.lam (.var 0)) == some false
#guard trial 2 .one uv (.lam (.app (.atom 5) (.var 0))) == some false
#guard trial 3 .one uv (.lam (.app (.atom 5) (.var 0))) == some true
#guard trial 3 .many (.pi .one uv uv) (.lam (.lam (.app (.var 1) (.var 0)))) == some true
#guard trial 4 .one uv (.lam (.atom 6)) == some false
#guard trial 4 .zero uv (.lam (.atom 6)) == some true
#guard trial 4 .one uv (.lam (.app (.atom 5) (.var 1))) == some false
#guard trial 4 .one (.pi .many (.atom 3) .nat) (.lam (.num 3)) == some false
#guard trial 4 .one uv (.atom 5) == some false
#guard (callbackCheck decls 3 .one uv (.lam (.app (.atom 5) (.var 0))) 10).isNone

-- The receiving grade governs the entire nested call. Visibility
-- and type mismatches still reject a call in an erased position.
#guard Id.run do
  let ds := decls.push ⟨"use",.pi .many uv (.atom 4),["arrow","arrow"]⟩
  let test := fun stop q arg =>
    (callbackCheck ds stop q (.atom 4) (.app (.atom 7) arg) 4096).map Prod.fst
  let eta := Raw.lam (.app (.atom 5) (.var 0))
  return test 5 .one (.atom 5) == some true &&
    test 5 .many eta == some true && test 4 .zero eta == some false &&
    test 5 .zero (.lam (.var 0)) == some false &&
    test 5 .zero (.lam (.atom 6)) == some true &&
    test 5 .one (.lam (.atom 6)) == some false

#print axioms Transport.Along.pureTerm_ok
#print axioms callbackCheck_iff
#print axioms callbackCheck_lt
#print axioms callbackCheck_ok
#print axioms callbackCheck_cost
end No.LFSequencePlan

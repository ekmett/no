import BatchModel
import ReleaseSupport

/- A simulated state is the full optional frame paired with the leaf
   response function. Neither changes under another protected overlay
   when its own typed table and all public streams stay fixed. -/
namespace No.BatchModel
open OrdinaryPrivacy (Setup shape)
open ProtectedPrefix (Prefix)
open ProtectedSetup (Chosen script)
open ProtectedPrivacy (run)
open ProtectedOracle (parents)
open ProtectedCausal (base)
open SaltedBatch (Key Salts)
open SaltedBatch.Schedule (Roots)
open SaltedOracle (Oracle)

variable {P : Record.Plan} {p : Prefix} {full : NativeFri.Suite}
    (d : Setup p P) (e : Setup {p with hash:=full} P)
    (same : ProtectedSuite.Agrees p.hash full)
    {sel : NativeProjection.Selection} {u : LinkedComplete.Field sel} (ok : Chosen P sel u)

include same in
private theorem simulated_eq (rs : Roots) (x : AdaptiveMerkle.Reference (script d.plan.limits ok)) :
    let a := (run {p with hash:=full} d.plan.limits ok).c
    let b := (run p d.plan.limits ok).c
    AdaptiveMerkle.simulate a.p a.policy a.early a.ask rs x =
      AdaptiveMerkle.simulate b.p b.policy b.early b.ask rs x := by
  let render := fun policy early ask =>
    AdaptiveMerkle.simulate (script d.plan.limits ok) policy early ask rs x
  have eq := congr (congr (congrArg render (same.policy d.plan.parsed d.plan.limits ok))
    (same.early d.plan.parsed sel u)) (same.observer d.plan.parsed d.plan.limits ok)
  exact eq

private theorem geometry : shape e sel = shape d sel := rfl

include same

theorem equal_one (bg : Oracle) (c : SaltedBatch.Coins)
    (x : AdaptiveMerkle.Reference (script d.plan.limits ok)) :
    one e ok bg c x = one d ok bg c x := by
  let roots := (base P).roots c.labels c.node
  unfold one
  dsimp only
  rw [ProtectedPrivacy.simulated _ _ ok roots x,ProtectedPrivacy.simulated p _ ok roots x]
  rw [same.streams d.plan.parsed,simulated_eq d same ok roots x,same.bytes d.plan.parsed,
    geometry d e]
  rfl

theorem equal_branch (labels : Salts) (bg : Oracle) :
    branch e labels bg ok = branch d labels bg ok := by
  unfold branch
  dsimp only
  rw [geometry d e,SingleRelease.protected_parents same]
  simp only [equal_one d e same]
  rfl

theorem equal_statesAt (world : SaltedOracle.Tape) :
    statesAt e world = statesAt d world := by
  have choose : OrdinaryPrivacy.select {p with hash:=full} P world.1 =
      OrdinaryPrivacy.select p P world.1 := by
    simp only [OrdinaryPrivacy.select,OrdinaryPrivacy.atRoots,SingleRelease.protected_parents same,
      same.field d.plan.parsed]
  have point (sel) : OrdinaryPrivacy.point {p with hash:=full} P world.1 sel =
      OrdinaryPrivacy.point p P world.1 sel := by
    simp only [OrdinaryPrivacy.point,OrdinaryPrivacy.atRoots,SingleRelease.protected_parents same,
      same.outside d.plan.parsed]
  unfold statesAt
  rw [choose]
  split
  · rfl
  · rename_i s _
    have eq := point s
    split <;> symm <;> split
    · rfl
    · rename_i hv u hu; exact Option.noConfusion (hv.symm.trans (eq.trans hu))
    · rename_i u hv hu; exact Option.noConfusion (hv.symm.trans (eq.trans hu))
    · rename_i v hv u hu
      cases Option.some.inj (hv.symm.trans (eq.trans hu))
      exact (equal_branch d e same _ _ _).symm

theorem congruent (ks : List Key) : states e ks = states d ks := by
  rw [states,states,funext (equal_statesAt d e same)]

#print axioms congruent
end No.BatchModel

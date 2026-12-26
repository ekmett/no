import SimulationSetup
import SimulationChallenges

/- Feed a single measured pass to the actual row and frame renderer.
   Setup counts parent and prefix calls as in SimulationSetup. The
   continuation counts the adaptive challenges and path draws only.
   Both counters stay outside the observation. -/
namespace No.SimulationContinuation
open NativeCalls (Entry Program)
open Encoding (Bytes)
open NativeFri (Suite)
open ProtectedPrefix (Prefix height gold)
open ProtectedSetup (Limits Chosen script)
open SaltedBatch (Salts Schedule)
open SaltedBatch.Schedule (Roots)
open SingleRelease (Source Observation)
open SimulationTraffic (Usage)
open SimulationChallenges (Within)
open SimulationIndexed (setup)
open SimulationWords (labels stream)

variable {P : Record.Plan} {n : Nat} {A B : Type}

section Branch
variable (p : Prefix) (okNonce : p.nonce.length = 32) (lim : Limits P)
    (observe : ProtectedPrivacy.Observer A n) (ls : Salts)
    {s : NativeProjection.Selection} {u : LinkedComplete.Field s} (ok : Chosen P s u)
    (rs : Roots) (salts : Salts) (t : SimulationTape.Tape (script lim ok))

def requests : Usage × Schedule.Reads A n :=
  let (x,i) := SimulationMasks.prepare p lim ok t
  let (usage,pass) := SimulationChallenges.drive p P s u rs i
  (usage,SimulationBranch.render p okNonce lim observe ls ok rs salts x pass)

theorem requests_eq :
    (requests p okNonce lim observe ls ok rs salts t).2 =
      SimulationBranch.requestsAt p okNonce lim observe ls ok rs salts t := by
  simp only [requests,SimulationChallenges.drive_eq,SimulationBranch.requestsAt]

theorem requests_bound :
    Within P p.fuel (requests p okNonce lim observe ls ok rs salts t).1 :=
  SimulationChallenges.drive_bound ..

end Branch

private def zero : Usage := ⟨0,0⟩

private theorem zero_work (P : Record.Plan) (fuel : Nat) : Within P fuel zero :=
  ⟨Nat.zero_le _,Nat.zero_le _⟩

-- Both actions see the same five roots, selector and point. This
-- relation is also used for refusal before selecting a field.
private theorem along {X Y : Type} {p : Prefix} {ls : Salts}
    {left : Unit → X} {right : Unit → Y}
    {issue : Roots → (s : NativeProjection.Selection) → (u : LinkedComplete.Field s) →
      Chosen P s u → X}
    {send : Roots → (s : NativeProjection.Selection) → (u : LinkedComplete.Field s) →
      Chosen P s u → Y}
    (R : X → Y → Prop)
    (stop : R (left ()) (right ()))
    (draw : ∀ rs s u ok, R (issue rs s u ok) (send rs s u ok)) :
    R (SimulationSetup.withSetup p P ls left issue).2
      (SimulationSetup.withSetup p P ls right send).2 := by
  unfold SimulationSetup.withSetup
  dsimp only
  split
  · exact stop
  · exact draw ..

variable (c : Source P) (h : Suite) (nonce : Bytes) (budget : Nat)
    (before : Program B) (after : List Entry × B → RawPrivacy.Observer A)
    (prior back salt : ByteArray) (fields : Bytes)

def run : Usage × Usage × Observation B A :=
  let p := setup c h nonce
  let ls := labels P prior
  let first := before.run h
  let observe := RawPrivacy.compile p P (after first) budget
  let reply := fun q => (first,SimulationBackground.run q (stream back))
  let stop := fun _ : Unit => (zero,reply (observe .none))
  SimulationSetup.withSetup p P ls stop fun rs _ _ ok =>
    match SimulationFields.run c.limits ok fields with
    | .none => stop ()
    | some t =>
      let (work,q) := requests p (NativeMerkle.pin nonce).property c.limits
        observe ls ok rs (labels P salt) t
      (work,reply q)

private theorem continuation :
    let result := run c h nonce budget before after prior back salt fields
    Within P c.fuel result.2.1 ∧
      result.2.2 = SimulationBytes.run c h budget before after nonce prior back salt fields := by
  rw [← SimulationSetup.run_eq c h nonce budget before after prior back salt fields]
  unfold run SimulationSetup.run SimulationSetup.action
  dsimp only
  apply along (P:=P) (X:=Usage × Observation B A) (Y:=SimulationIndexed.Action c (Observation B A))
    (fun x y => Within P c.fuel x.1 ∧
      x.2 = SimulationBytes.finish y (labels P salt) fields)
  · exact ⟨zero_work ..,rfl⟩
  intro rs s u ok
  dsimp only [SimulationBytes.finish]
  cases SimulationFields.run c.limits ok fields with
  | none => exact ⟨zero_work ..,rfl⟩
  | some t =>
    dsimp only
    rw [requests_eq]
    exact ⟨requests_bound ..,rfl⟩

theorem run_eq :
    (run c h nonce budget before after prior back salt fields).2.2 =
      SimulationBytes.run c h budget before after nonce prior back salt fields :=
  (continuation ..).2

theorem run_bound :
    let r := run c h nonce budget before after prior back salt fields
    r.1.calls ≤ SimulationSetup.callsBound P c.fuel ∧
      r.1.bytes ≤ SimulationSetup.bytesBound P c.fuel ∧ Within P c.fuel r.2.1 := by
  have bound := (continuation c h nonce budget before after prior back salt fields).1
  refine ⟨?_,?_,bound⟩
  · unfold run
    exact (SimulationSetup.setup_bound (setup c h nonce) c.limits _ _ _).1
  · unfold run
    exact (SimulationSetup.setup_bound (setup c h nonce) c.limits _ _ _).2

-- These are separate caps for the two measured scopes. In particular,
-- they are not a bound on every digest used to render the whole file.
theorem production (fuel : c.fuel = 256) :
    let r := run c h nonce budget before after prior back salt fields
    r.1.calls ≤ 3540646 ∧ r.1.bytes ≤ 246994112 ∧
      r.2.1.calls ≤ 14359 ∧ r.2.1.bytes ≤ 59002880 := by
  have start := SimulationSetup.production c h nonce budget before after prior back salt fields fuel
  refine ⟨start.1,start.2,?_⟩
  have low : 2 ≤ ProtectedPrefix.rows P := Nat.le_max_left ..
  have high := c.limits.native
  have l : height P < 16 := (Nat.log2_lt (by omega : ProtectedPrefix.rows P ≠ 0)).mpr (by omega)
  have g := (GoldEnvelope.depth_bounds c.limits).2
  have limit := (continuation c h nonce budget before after prior back salt fields).1
  rw [Within,fuel] at limit
  omega

#print axioms requests_eq
#print axioms requests_bound
#print axioms run_eq
#print axioms run_bound
#print axioms production
end No.SimulationContinuation

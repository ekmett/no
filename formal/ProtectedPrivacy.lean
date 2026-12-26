import ProtectedWeights
import ProtectedPolicy
import ProtectedRandom

/- A byte observer receives one serialized frame or failure. Its next
   protected-leaf request may depend on all previous replies. The budget
   counts only these extra queries, after the proof's own openings. -/
namespace No.ProtectedPrivacy
open ProtectedPrefix ProtectedSetup ProtectedWeights
open NativeProjection (Selection)
open LinkedComplete (Field)
open Encoding (Bytes)
open SaltedBatch.Schedule (Roots)
open ProtectedDraws.Profile (policy openings)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} (p : Prefix) (lim : Limits P)
    {sel : Selection} {u : Field sel} (ok : Chosen P sel u)

-- The observer receives no arithmetic view, internal roots, branch
-- reports, salt tapes or protected row maps.
abbrev Observer (A : Type) (n : Nat) := Option Bytes → SaltedBatch.Schedule.Reads A n

def identity : Observer (Option Bytes) 0 := fun proof => .done proof

variable {A : Type} {n : Nat} (observe : Observer A n)

-- Establish the public geometry with an empty request before installing
-- the actual observers. Their domain and budget proofs use this geometry.
private def base : Script P A n sel u :=
  let a := script lim ok
  let codec := ProtectedBatch.codec sel ((layout P).latePoint sel) (layout P).earlyPoint
  let empty := fun roots : Roots =>
    (⟨fun h => (weights p P sel u roots h).val,fun h => (weights p P sel u roots h).property,
      fun _ _ => [],by simp,fun _ _ => by
        simpa using List.length_pos_of_mem a.late.layout.hit⟩ : AdaptiveScaled.Policy a.late)
  let c : ProtectedBranch.Config P sel Goldilocks.F GoldCubic.E A n
      (ProtectedBatch.schedule (height P) (ProtectedPrefix.gold P)) :=
    ⟨a,ProtectedRandom.draws a,empty,early p P sel u,fun _ _ _ _ _ => none,codec,
      AdaptiveMerkle.all a empty codec _,
      fun roots _ o packets => observe (bytes p P sel u roots o packets)⟩
  ⟨c,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by rw [count]; exact ok.ok,rfl⟩

def runWith : Script P A n sel u :=
  let a := base p lim ok observe
  let d := streams p P sel u
  let ws := weights p P sel u
  { a with c := { a.c with
      policy := policy a lim.native d ws
      ask := d.observer a.c.p
      openings := openings a lim.native d ws } }

open Classical in
def scriptsWith : Scripts p P A n where
  build sel u := if yes : Chosen P sel u then some (runWith p lim yes observe) else none
  ready := by
    intro bits trace aux sel u _ hit
    rw [dif_pos (accepted p hit)]
    rfl

def run := runWith p lim ok identity

def scripts := scriptsWith p lim identity

-- The observer's entire query program depends only on the serialized
-- option. This holds equally for arbitrary actual and simulated views.
theorem requests (roots : Roots) (node : SaltedBatch.Parents)
    (o : ScalarView.Script.Observation sel Goldilocks.F GoldCubic.E)
    (packets : SaltedBatch.Schedule.View) :
    (runWith p lim ok observe).c.see roots node o packets =
      observe (bytes p P sel u roots o packets) := rfl

theorem same_requests (left right : Roots) (node : SaltedBatch.Parents)
    (a b : ScalarView.Script.Observation sel Goldilocks.F GoldCubic.E)
    (xs ys : SaltedBatch.Schedule.View)
    (same : bytes p P sel u left a xs = bytes p P sel u right b ys) :
    let c := (runWith p lim ok observe).c
    c.see left node a xs = c.see right node b ys :=
  congrArg observe same

-- The generated views never take the malformed-view fallback. The
-- address lists are precisely the signed and rotated protocol batches.
theorem actualWith (roots : Roots) (z : List LateMask.Coin → ScalarView.Script.Data Goldilocks.F)
    (data : PaddingMask.Schedule.Data (Field sel)) (x : (script lim ok).Input) :
    let c := (runWith p lim ok observe).c
    let o := AdaptiveMerkle.emit c.p c.policy c.early c.ask z data roots x
    let ids := (streams p P sel u).ids roots o
    c.openings.pick roots o = ProtectedBatch.choice (height P) (ProtectedPrefix.gold P)
      ids.1 ids.2 :=
  ProtectedDraws.Profile.actual (base p lim ok observe) lim.native (streams p P sel u)
    (weights p P sel u) rfl z data roots x

theorem simulatedWith (roots : Roots) (x : AdaptiveMerkle.Reference (script lim ok)) :
    let c := (runWith p lim ok observe).c
    let o := AdaptiveMerkle.simulate c.p c.policy c.early c.ask roots x
    let ids := (streams p P sel u).ids roots o
    c.openings.pick roots o = ProtectedBatch.choice (height P) (ProtectedPrefix.gold P)
      ids.1 ids.2 :=
  ProtectedDraws.Profile.simulated (base p lim ok observe) lim.native (streams p P sel u)
    (weights p P sel u) rfl roots x

theorem actual (roots : Roots) (z : List LateMask.Coin → ScalarView.Script.Data Goldilocks.F)
    (data : PaddingMask.Schedule.Data (Field sel)) (x : (script lim ok).Input) :
    let c := (run p lim ok).c
    let o := AdaptiveMerkle.emit c.p c.policy c.early c.ask z data roots x
    let ids := (streams p P sel u).ids roots o
    c.openings.pick roots o = ProtectedBatch.choice (height P) (ProtectedPrefix.gold P)
      ids.1 ids.2 :=
  actualWith p lim ok identity roots z data x

theorem simulated (roots : Roots) (x : AdaptiveMerkle.Reference (script lim ok)) :
    let c := (run p lim ok).c
    let o := AdaptiveMerkle.simulate c.p c.policy c.early c.ask roots x
    let ids := (streams p P sel u).ids roots o
    c.openings.pick roots o = ProtectedBatch.choice (height P) (ProtectedPrefix.gold P)
      ids.1 ids.2 :=
  simulatedWith p lim ok identity roots x

def release : ProtectedSelection.Report (Option Bytes) → Option Bytes
  | .done _ _ _ proof => proof
  | _ => none

variable (r : Rows.Witness (MaskedSound.layout P)) (valid : RetainedRecord.Valid P)
    (background : SaltedBatch.Key → SaltedBatch.Word) (node : SaltedBatch.Parents)

-- If field selection or the outside draw aborts, there is no branch
-- oracle in this prefix experiment. In both worlds use the same background
-- for queries on none. This convention alone does not cover partially
-- committed trees. A renderer failure within an established branch uses
-- that branch's oracle, just as a successful serialization does.
def answer : ProtectedSelection.Report A → A
  | .done _ _ _ a => a
  | _ => (observe none).run background

theorem answer_identity : answer identity background = release := by
  funext report
  cases report <;> rfl

def realWith :=
  ((protocol p P (scriptsWith p lim observe)).real r valid background node).map
    (answer observe background)

def modelWith :=
  ((protocol p P (scriptsWith p lim observe)).model background node).map
    (answer observe background)

-- No conditioning on success. LateMask.Close uses denominator 2^512,
-- so the second term contributes at most n / 2^256.
theorem jointWith (pass : Record.check (Compare.compile P) r.inputs = true) :
    0 < (realWith p lim observe r valid background node).length ∧
    0 < (modelWith p lim observe background node).length ∧
    LateMask.Close 1 (3*2^254 + 2^256*n)
      (realWith p lim observe r valid background node) (modelWith p lim observe background node) := by
  obtain ⟨left,right,law⟩ := privacy p P (scriptsWith p lim observe) r valid pass background node
  refine ⟨by rw [realWith,List.length_map]; exact left,
    by rw [modelWith,List.length_map]; exact right,?_⟩
  exact law.map (answer observe background)

def real := ((protocol p P (scripts p lim)).real r valid background node).map release

def model := ((protocol p P (scripts p lim)).model background node).map release

-- One frame or a public failure, without any auxiliary leaf reads.
-- This comparison uses uniform ideal occupied labels and fresh
-- independent row salts. It is not a claim about a concrete hash.
theorem joint (pass : Record.check (Compare.compile P) r.inputs = true) :
    0 < (real p lim r valid background node).length ∧
    0 < (model p lim background node).length ∧
    LateMask.Close 3 (2^254) (real p lim r valid background node) (model p lim background node) := by
  have law := jointWith p lim identity r valid background node pass
  unfold realWith modelWith at law
  rw [answer_identity] at law
  exact ⟨law.1,law.2.1,fun event => law.2.2 event⟩

end
#print axioms scriptsWith
#print axioms requests
#print axioms same_requests
#print axioms actualWith
#print axioms simulatedWith
#print axioms jointWith
#print axioms scripts
#print axioms actual
#print axioms simulated
#print axioms joint
end No.ProtectedPrivacy

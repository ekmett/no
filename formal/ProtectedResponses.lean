import ProtectedRouting
import ReleaseSupport

/- The observer can adapt to any earlier raw transcript and the
   producer's actual bytes or refusal. Changing which *additional*
   framed addresses use an independent table does not alter their
   joint law as long as every honest address remains covered. -/
namespace No.ProtectedResponses
open Encoding ProtectedPrefix
open ProtectedCausal (Tape base rank)
open ProtectedOracle (Instance parents)
open ProtectedXof (Manifest World)
open ProtectedOverlay (lookup_iff)
open SaltedBatch (Salts Key Site)
open SaltedOracle (Oracle)
open OrdinaryPrivacy (RecordInput prior)
open SingleRelease (Source Space)
noncomputable section

variable {P : Record.Plan} {p : Prefix} (i : Instance p P)

private theorem induced {x y : Oracle}
    (same : ∀ a, (base P).live a →
      x (SaltedOracle.input i.salts i.rows (i.labels x) a) =
      y (SaltedOracle.input i.salts i.rows (i.labels x) a))
    (a : Site) : i.labels x a = i.labels y a := by
  by_cases live : (base P).live a
  · have row : i.rows (i.labels x) a = i.rows (i.labels y) a :=
      i.causal a live _ _ (fun b _ _ => induced same b)
    have left : i.labels x a = x (SaltedOracle.input i.salts i.rows (i.labels x) a) :=
      SaltedOracle.answer _ _ _ _ i.causal _ _ live
    have right : i.labels y a = y (SaltedOracle.input i.salts i.rows (i.labels y) a) :=
      SaltedOracle.answer _ _ _ _ i.causal _ _ live
    rw [left,right,same _ live,SaltedOracle.input,SaltedOracle.input,row]
  · simp only [Instance.labels]
    rw [SaltedOracle.induced,if_neg live,SaltedOracle.induced,if_neg live]
termination_by rank a

private theorem issue (labels : Salts) (x y : Oracle) : i.issue labels x = i.issue labels y := by
  unfold Instance.issue
  dsimp only
  congr 1
  funext sel
  congr 1
  funext u
  split
  · simp only [GoldHonest.output,GoldHonest.packets]
    rw [SaltedBatch.Schedule.packets_eq _ _ _ _ _ (fun _ _ _ => rfl),
      SaltedBatch.Schedule.packets_eq _ _ _ _ _ (fun _ _ _ => rfl)]
    rfl
  · rfl

-- This predicate covers every admissible selected field, without
-- assuming anything about headers using other moduli.
def Covers (keep : Bytes → Prop) (nonce : Bytes) (P : Record.Plan) :=
  ∀ q : ProtectedWire.Shape, q.nonce = nonce → q.l = height P → q.g = gold P →
  ∀ t i s row, i < 2^q.base.height t.tag → keep (q.message t i s row)

variable {d : Manifest} {keep : Bytes → Prop}

private theorem retain (nonce : d.nonce = p.nonce) (l : d.l = height P)
    (g : d.g = gold P) (all : Covers keep p.nonce P) (x : Oracle)
    {b : Bytes} (hit : i.ordinary x = some b) (a : Site) (live : (base P).live a) :
    d.Retained keep (SaltedOracle.input i.salts i.rows (i.labels x) a) := by
  obtain ⟨sel,u,chosen,point⟩ := i.selected _ hit
  let ok := ProtectedSetup.accepted p point
  let q := GoldEnvelope.geometry p sel i.nonce i.plan.limits
  let row := (ProtectedPrivacy.run p i.plan.limits ok).rows i.witness i.valid
    (i.tape.input i.plan.limits ok)
  rcases a with ⟨tag,j⟩
  have seen : tag ∈ ProtectedWire.order.map SaltedMerkle.Tree.tag := live.1
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp seen
  have atSite : i.rows (i.labels x) (t.tag,j) = q.header t ++ row (t.tag,j) :=
    ProtectedCausal.selected p i.plan.limits i.nonce i.witness i.valid i.tape
      (parents p) (i.labels x) ok chosen point t j
  intro m found
  rw [nonce,l,g,SaltedOracle.input,atSite] at found
  have same := ProtectedOverlay.injective (lookup_iff.mp found)
    (lookup_iff.mp (ProtectedOverlay.honest q t j (i.salts (t.tag,j)) (row (t.tag,j)) live.2))
  rw [same]
  exact all q rfl rfl rfl t j _ _ live.2

theorem ordinary_eq (nonce : d.nonce = p.nonce) (l : d.l = height P)
    (g : d.g = gold P) (all : Covers keep p.nonce P) {x y : Oracle}
    (same : ∀ k, d.Retained keep k → x k = y k) :
    i.ordinary x = i.ordinary y := by
  have forward {z v : Oracle} (eq : ∀ k, d.Retained keep k → z k = v k)
      {b : Bytes} (hit : i.ordinary z = some b) : i.ordinary z = i.ordinary v := by
    have labels : i.labels z = i.labels v :=
      funext (induced i (fun a live => eq _ (retain i nonce l g all z hit a live)))
    rw [Instance.ordinary,Instance.ordinary,labels,issue i _ z v]
  cases left : i.ordinary x with
  | some _ => exact left.symm.trans (forward same left)
  | none =>
    cases right : i.ordinary y with
    | none => rfl
    | some _ => exact (left.symm.trans (forward (fun k h => (same k h).symm) right).symm).trans right

variable (c : Source P) (s : Space P) (r : RecordInput P) (t : Tape P)
    (salts : Salts) (nonce : Bytes)

def result (w : World) :=
  (prior (c.setup (w.1,nonce)) r t salts).ordinary w.2.2

-- An arbitrary observation can include pre-release queries, the
-- optional file, its verification and adaptive post-release reads.
-- The sampled nonce and all producer randomness are held fixed.
theorem observations {B : Type} (see : NativeFri.Suite → Option Bytes → B)
    (width : nonce.length = 32) (all : Covers keep nonce P)
    (closed : (s.manifest nonce).Closed) (nd : (s.keys nonce).Nodup) :
    let d := s.manifest nonce
    let out := result c r t salts nonce
    let worlds := d.pool (base P) s.blocks
    (worlds.map fun w => see (d.installed w) (out w)).Perm
      (worlds.map fun w => see (d.partialSuite keep w) (out w)) := by
  apply (s.manifest nonce).routing keep (base P) s.blocks closed nd _ _ see
  intro x y same keys
  have eq : (s.manifest nonce).nonce = (c.start (x.1,nonce)).nonce := by
    simp [Source.start,Space.manifest,NativeMerkle.pin,width]
  have cover : Covers keep (c.start (x.1,nonce)).nonce P := by
    rw [← eq]
    exact all
  have raw := SingleRelease.protected_eq (c.setup (x.1,nonce)) (c.setup (y.1,nonce))
    same r t salts y.2.2
  exact raw.trans (ordinary_eq _ eq rfl rfl cover keys)

#print axioms ordinary_eq
#print axioms observations
end
end No.ProtectedResponses

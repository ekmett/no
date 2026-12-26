import SimulationTraffic
import ProtectedWeights

/- Meter the adaptive native weight draws, including rejected prefixes.
   The fixed 32-byte digests defining the messages are public inputs to
   this accounting. Their failures still stop the program. -/
namespace No.SimulationWeights
open Encoding (Bytes)
open NativeFri (Suite)
open PrimeField (Modulus Residue)
open NativeProjection (Selection)
open LinkedComplete (Field)
open SaltedBatch.Schedule (Roots)
open AdaptiveScaled (Head)
open ProtectedPrefix ProtectedDraws
open GoldRouteCalls (Step eval load fieldDraw)
open SimulationTraffic

def mix (fuel : Nat) (p : Modulus) (pin : Bytes) (header : NativeFri.Public)
    (shift : Residue p) (claim : Air.Row (Residue p)) : Step (List (Residue p)) :=
  GoldRouteCalls.read (NativeCalls.weights fuel p (NativeAddress.scope pin header shift)
    (NativeAddress.row claim) (List.range 15))

theorem mix_eq (hash : Suite) (fuel : Nat) (p : Modulus) (pin : Bytes) (header : NativeFri.Public)
    (shift : Residue p) (claim : Air.Row (Residue p)) :
    eval hash (mix fuel p pin header shift claim) =
      (NativeFri.mix hash fuel p pin header shift claim).toOption := by
  rw [mix,GoldRouteCalls.eval_read,NativeCalls.weights_eq]

section Cost
variable (w : Nat → Nat) (hash : Suite) (fuel : Nat) (p : Modulus)

private theorem weights (sc : NativeAddress.Scope) (claim : Bytes) (ids : List Nat) :
    charge w ((NativeCalls.weights fuel p sc claim ids).run.run hash).1 ≤
      ids.length * prefixes w 0 fuel := by
  induction ids with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact Nat.le_refl _
  | cons i is ih =>
    rw [NativeCalls.weights,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine extend w hash (blocks w hash ..) fun _ => ?_
    exact extend w hash ih (b:=0) fun _ => Nat.le_refl _

theorem mix_bound (pin : Bytes) (header : NativeFri.Public)
    (shift : Residue p) (claim : Air.Row (Residue p)) :
    fee w hash (mix fuel p pin header shift claim) ≤ 15 * prefixes w 0 fuel := by
  rw [mix,fee_read]
  exact weights w hash fuel p _ _ (List.range 15)

private theorem draw (msg : Bytes) :
    fee w hash (fieldDraw fuel p msg) ≤ prefixes w 0 fuel := by
  rw [fieldDraw,fee_read]
  exact blocks w hash ..

private theorem triple {A B : Type} {x y z : Step A} {n : Nat}
    (combine : A → A → A → B)
    (a : fee w hash x ≤ n) (b : fee w hash y ≤ n) (c : fee w hash z ≤ n) :
    fee w hash (do return combine (← x) (← y) (← z)) ≤ 3*n := by
  refine step w hash a (b:=2*n) (by omega) fun _ _ => ?_
  refine step w hash b (b:=n) (by omega) fun _ _ => ?_
  exact step w hash c (b:=0) (Nat.le_refl _) fun _ _ => Nat.le_refl _

private theorem extra (msg : Bytes) :
    fee w hash (GoldRouteCalls.extra fuel p msg) ≤ 9 * prefixes w 0 fuel := by
  unfold GoldRouteCalls.extra
  dsimp only
  rw [show 9 = 3*3 from rfl,Nat.mul_assoc]
  apply triple
  all_goals apply triple
  all_goals exact draw w hash ..

end Cost

variable (p : Prefix) (P : Record.Plan) (sel : Selection) (u : Field sel)
    (roots : Roots) (a : Head (Field sel))

def native : Step (ProtectedWeights.Native sel) := do
  let pin := start p P roots
  let base ← load (binding p P pin (word (roots[1]?.getD 0)) (word (roots[2]?.getD 0)))
  let digest ← load (table p P sel u roots a)
  let shift := (layout P).shift sel
  let header := GoldLateHonest.header digest (height P)
  let ordinary ← mix p.fuel sel.field pin header shift a.1
  let rot := GoldRotatedLate.rotation sel (4*rows P) shift
  let more ← GoldRouteCalls.extra p.fuel sel.field (GoldRotatedLate.message base u rot a.1 a.2)
  let c ← GoldRouteCalls.quotient p.fuel (p:=sel.field)
    ⟨header,a.1,0,0,u,[],[],[],0,[]⟩
  let ws := c :: (ordinary ++ GoldRotatedLate.coefficients more)
  load (if h : ws.length = 25 then some ⟨ws,h⟩ else none)

theorem native_eq : eval p.hash (native p P sel u roots a) =
    ProtectedWeights.native p P sel u roots a := by
  simp only [native,GoldRouteCalls.eval_bind,GoldRouteCalls.eval_load,mix_eq,
    GoldRouteCalls.extra_eq,GoldRouteCalls.quotient_eq]
  rfl

theorem native_bound (w : Nat → Nat) (p : Prefix) (P : Record.Plan) (sel : Selection)
    (u : Field sel) (roots : Roots) (a : Head (Field sel)) :
    fee w p.hash (native p P sel u roots a) ≤ 25 * prefixes w 0 p.fuel := by
  unfold native
  dsimp only
  let n := prefixes w 0 p.fuel
  refine step w p.hash (a:=0) (b:=25*n) (Nat.le_refl _) (by omega) fun _ _ => ?_
  refine step w p.hash (a:=0) (b:=25*n) (Nat.le_refl _) (by omega) fun _ _ => ?_
  refine step w p.hash (mix_bound ..) (b:=10*n) (by omega) fun _ _ => ?_
  refine step w p.hash (extra ..) (b:=n) (by omega) fun _ _ => ?_
  unfold GoldRouteCalls.quotient
  exact step w p.hash (draw ..) (b:=0) (Nat.le_refl _) fun _ _ => Nat.le_refl _

#print axioms mix_eq
#print axioms mix_bound
#print axioms native_eq
#print axioms native_bound
end No.SimulationWeights

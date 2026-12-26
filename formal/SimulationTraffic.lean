import GoldRouteCalls

/- Count the actual XOF requests in a public program, including
   unsuccessful scans. This interpreter keeps counters rather than
   the chronological reply buffers. The original log gives its law. -/
namespace No.SimulationTraffic
open NativeCalls (Program Entry Read)
open NativeFri (Suite)
open Encoding (Bytes)
open PrimeField (Modulus Residue)
open GoldRouteCalls (Step eval)
variable {A B : Type} {hash : Suite}

structure Usage where
  calls : Nat
  bytes : Nat

def count (h : Suite) : Program A → Usage → Usage × A
  | .done x, t => (t,x)
  | .ask q next, t =>
    count h (next (q.answer h)) ⟨t.calls+1,t.bytes+q.width⟩

def charge (w : Nat → Nat) (es : List Entry) := (es.map fun e => w e.query.width).sum

theorem counted (h : Suite) (p : Program A) (t : Usage) :
    count h p t =
      (⟨t.calls + (p.run h).1.length, t.bytes + charge id (p.run h).1⟩,p.value h) := by
  unfold Program.value
  induction p generalizing t with
  | done => rfl
  | ask q next ih =>
    simp only [count,Program.run,ih,charge,List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.add_assoc,Nat.add_comm 1,Nat.add_assoc]
    rfl

theorem reply_bytes (p : Program A) (law : NativeJoint.Xof hash) :
    charge id (p.run hash).1 = ((p.run hash).1.map fun e => e.reply.length).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro e mem
  rw [← p.agrees e mem]
  exact (law.size _ _ _).symm

theorem calls (es : List Entry) : charge (fun _ => 1) es = es.length := by
  simp [charge,List.map_const',List.sum_replicate_nat]

private theorem append (w : Nat → Nat) (xs ys : List Entry) :
    charge w (xs ++ ys) = charge w xs + charge w ys := by
  simp [charge]

-- Use the same bound for the number of calls and for their requested
-- bytes. The only two charges needed are the constant one and identity.
def fee (w : Nat → Nat) (h : Suite) (p : Step A) := charge w (p.run.run h).1

variable (w : Nat → Nat) (h : Suite)

theorem fee_read (p : Read A) :
    fee w h (GoldRouteCalls.read p) = charge w (p.run.run h).1 := by
  change charge w ((p.run >>= _).run h).1 = _
  rw [Program.run_bind,append]
  exact Nat.add_zero _

theorem step {p : Step A} {k : A → Step B} {a b z : Nat}
    (start : fee w h p ≤ a) (total : a+b ≤ z)
    (next : ∀ x, eval h p = some x → fee w h (k x) ≤ b) :
    fee w h (p >>= k) ≤ z := by
  change charge w ((p.run >>= _).run h).1 ≤ z
  rw [Program.run_bind,append]
  refine Nat.le_trans (Nat.add_le_add start ?_) total
  cases found : (p.run.run h).2 with
  | none => exact Nat.zero_le _
  | some x => exact next x found

theorem extend {p : Read A} {k : A → Read B} {a b : Nat}
    (start : charge w (p.run.run h).1 ≤ a)
    (next : ∀ x, charge w ((k x).run.run h).1 ≤ b) :
    charge w (((p >>= k).run).run h).1 ≤ a+b := by
  change charge w ((p.run >>= ExceptT.bindCont k).run h).1 ≤ a+b
  rw [Program.run_bind,append]
  apply Nat.add_le_add start
  cases (p.run.run h).2 with
  | error => exact Nat.zero_le _
  | ok x => exact next x

-- Each retry asks for the entire longer prefix, including previously
-- rejected words. Charge all f distinct request widths.
def prefixes : Nat → Nat → Nat
  | _,0 => 0
  | offset,f+1 => w (offset+32) + prefixes (offset+32) f

theorem prefix_calls (offset f : Nat) :
    prefixes (fun _ => 1) offset f = f := by
  induction f generalizing offset with
  | zero => rfl
  | succ f ih => rw [prefixes,ih,Nat.add_comm]

theorem prefix_bytes (offset f : Nat) :
    prefixes id offset f = f*offset + 16*f*(f+1) := by
  induction f generalizing offset with
  | zero => simp [prefixes]
  | succ f ih =>
    rw [prefixes,ih]
    simp only [id,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega

theorem blocks (p : Modulus) (msg : Bytes) (offset fuel : Nat) :
    charge w (((NativeCalls.blocksAt p msg offset fuel).run).run h).1 ≤
      prefixes w offset fuel := by
  induction fuel generalizing offset with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [NativeCalls.blocksAt,prefixes]
    apply extend w h (Nat.le_refl _)
    intro bs
    dsimp only
    split
    · exact Nat.zero_le _
    · exact ih _

theorem points (fuel : Nat) (p : Modulus) (pin : Bytes) (header : NativeFri.Public)
    (z : Residue p) (js : List Nat) :
    fee w h (GoldRouteCalls.read (NativeCalls.point fuel p pin header z js)) ≤
    js.length * prefixes w 0 fuel := by
  have scan (ls : List Nat) :
      charge w ((NativeCalls.point fuel p pin header z ls).run.run h).1 ≤
      ls.length * prefixes w 0 fuel := by
    induction ls with
    | nil => rw [List.length_nil,Nat.zero_mul]; exact Nat.le_refl _
    | cons j js ih =>
      rw [NativeCalls.point,List.length_cons,Nat.succ_mul,Nat.add_comm]
      apply extend w h (blocks w h ..)
      intro x
      split
      · exact Nat.zero_le _
      · exact ih
  rw [fee_read]
  exact scan js

theorem selector (pin : Bytes) :
    fee w h (GoldRouteCalls.select pin) ≤ NativeProjection.limit * w 32 := by
  let es := ((NativeCalls.selector pin).run h).1
  have same : es.map (fun e => w e.query.width) = es.map (fun _ => w 32) := by
    apply List.map_congr_left
    exact fun e mem => congrArg w (NativeCalls.selector_width h pin e mem)
  change (es.map (fun e => w e.query.width)).sum ≤ _
  rw [same,List.map_const',List.sum_replicate_nat]
  exact Nat.mul_le_mul_right _ (NativeCalls.selector_count ..)

#print axioms counted
#print axioms reply_bytes
#print axioms prefix_bytes
#print axioms points
#print axioms selector
end No.SimulationTraffic

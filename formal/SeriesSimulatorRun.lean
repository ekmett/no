import SeriesSimulatorData

/- Check the producer's actual plan at each position. The first
   recognized request wins, including a miss in that local table.
   A repeated nonce alone need not match the row geometry. -/
namespace No.SeriesSimulator
set_option autoImplicit false
open NativeCalls (Program Request)
open NativeFri (Suite)
open SaltedBatch (Word Schedule)
open SaltedOracle (Oracle)
open BatchAdaptive (Output Strategy)
open SimulationBatch (resolve join observe join_run translateWith)
open Series (install xof)
variable {A B : Type}

def answer (h : Suite) (r i : Nat) (q : Request) :=
  SimulationBatch.answerWith (I:=Tagged) Prod.fst Prod.snd h r i q

def translate (h : Suite) (vs : List Tagged) :
    Program A → (n : Nat) → Schedule.Reads A n :=
  translateWith h (fun q => answer h vs.length 0 q vs)

private def cached (h : Suite) (vs : List Tagged) :=
  SimulationBatch.prepared (A:=A) Prod.fst Prod.snd h vs

@[csimp] theorem translate_prepared : @translate = @cached := by
  funext A h vs
  rw [cached,SimulationBatch.prepared_eq]
  rfl

#print axioms translate_prepared

def run (h : Suite) (n : Nat) (pre : Program B) (k : Strategy B A)
    (vs : List Tagged) (draw : Nat → Word) : Output B A :=
  SimulationBackground.run (translate h vs (join pre k (vs.map Prod.snd)) n) draw

-- Tagging every slot with one plan recovers the existing interpreter
-- on the same background stream, even when its budget runs out.
theorem uniform (P : Record.Plan) (h : Suite) (n : Nat)
    (pre : Program B) (k : Strategy B A) (vs : List SimulationBatch.Slot) (draw : Nat → Word) :
    run h n pre k (vs.map (P,·)) draw = SimulationBatch.run P h n pre k vs draw := by
  have eq : (vs.map (P,·)).map Prod.snd = vs := by
    rw [List.map_map]
    exact List.map_id _
  simp only [run,SimulationBatch.run,translate,SimulationBatch.translate,eq,
    List.length_map,answer,SimulationBatch.answer_map]
  rfl

#print axioms uniform

theorem answer_eq (h : Suite) (law : NativeJoint.Xof h) (r i : Nat)
    (bg : Oracle) (q : Request) (vs : List Tagged) :
    resolve bg (answer h r i q vs) = q.answer (install h (layers r i bg vs)) :=
  SimulationBatch.answer_with_eq Prod.fst Prod.snd h law r i bg q vs
    (fun j ts => install h (layers r j bg ts)) (fun _ => rfl) (fun _ _ _ => rfl)

theorem translates (h : Suite) (law : NativeJoint.Xof h)
    (vs : List Tagged) (bg : Oracle) (p : Program A) (n : Nat)
    (room : (p.run (install h (layers vs.length 0 bg vs))).1.length ≤ n) :
    (translate h vs p n).run bg =
      p.value (install h (layers vs.length 0 bg vs)) := by
  exact SimulationBatch.translates_with (h:=h) (handle:=fun q => answer h vs.length 0 q vs)
    (fun q => answer_eq h law vs.length 0 bg q vs) p n room

theorem translate_eq (h : Suite) (vs : List Tagged)
    (pre : Program B) (k : Strategy B A) (n : Nat) (bg : Oracle)
    (law : NativeJoint.Xof h) (bound : NativeIdeal.Budget (join pre k (vs.map Prod.snd)) n) :
    (translate h vs (join pre k (vs.map Prod.snd)) n).run bg =
      observe pre k (vs.map (fun v => v.2.frame)) (install h (layers vs.length 0 bg vs)) := by
  rw [translates h law _ _ _ _ (bound _ (xof _ _ law)),Program.value,join_run,List.map_map]
  rfl

#print axioms answer_eq
#print axioms translate_eq

theorem replay_eq (h : Suite) (vs : List Tagged)
    (pre : Program B) (k : Strategy B A) (n : Nat) (draw : Nat → Word)
    (law : NativeJoint.Xof h) (bound : NativeIdeal.Budget (join pre k (vs.map Prod.snd)) n) :
    ∃ bg, run h n pre k vs draw =
      observe pre k (vs.map (fun v => v.2.frame)) (install h (layers vs.length 0 bg vs)) := by
  obtain ⟨bg,eq⟩ := SimulationBackground.realized (translate h vs (join pre k (vs.map Prod.snd)) n) draw
  exact ⟨bg,eq.trans (translate_eq h vs pre k n bg law bound)⟩

#print axioms replay_eq

-- Three positions share a nonce. The narrow plan does not own this
-- row. The next position owns it but has no local reply. The last
-- position's local reply must not take over that miss.
open ProtectedPrefix (height gold) in
#guard Id.run do
  let a : Record.Plan := ⟨16,[none,none],[.eq 0 1]⟩
  let b : Record.Plan :=
    ⟨240,List.replicate 80 none,(List.range 40).map fun i => .eq (2*i) (2*i+1)⟩
  if ok : height b + 2 ≤ 17 ∧ gold b + 2 ≤ 20 then
    let t : ProtectedOverlay.Frame := ⟨List.replicate 32 1,rfl,0,height b,gold b,ok.1,ok.2⟩
    let h : Suite := ⟨fun _ n => List.replicate n 47,fun _ n => List.replicate n 74⟩
    let msg := t.message .bits 0 7 (GoldMerkle.early.emit fun _ => 0)
    let v : SimulationBatch.Slot := ⟨t.nonce,none,fun _ => some 3⟩
    let vs := [(a,v),(b,{v with localWord := fun _ => none}),(b,v)]
    let bg : Oracle := fun k => if k.site.1.stage % vs.length == 1 then 5 else 9
    let reply := resolve bg (answer h vs.length 0 ⟨.blake,msg,35⟩ vs)
    return gold a != gold b && reply == ProtectedWire.Shape.word 5 ++ [47,47,47]
  return false
end No.SeriesSimulator

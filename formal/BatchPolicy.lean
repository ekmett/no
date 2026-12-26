import BatchAdaptive

/- Private choices depend on the public prelude and the events already
   visible at each request. No private input is passed to the observer. -/
namespace No.BatchPolicy
open Encoding (Bytes)
open NativeWorld (Tape hashes)
open NativeCalls (Program)
open NativeFri (Suite)
open OrdinaryPrivacy (RecordInput prior)
open SingleRelease (Source Space Allocated nonces)
open BatchAdaptive (Strategy Output Event Prelude compile)
open BatchRows (Slot)
open BatchSuite (Overlay oracleAt install)
open BatchHybrid (product)
open DependentMixture (mix)
open SaltedOracle (Oracle)
noncomputable section

abbrev History (B : Type) := Prelude B × List Event
abbrev Policy (B : Type) (P : Record.Plan) := History B → RecordInput P
abbrev Frames := List (Option Bytes)

structure Writer (P : Record.Plan) where
  nonce : Bytes
  table : Oracle
  emit : RecordInput P → Oracle → Option Bytes
  simulated : Option Bytes

variable {P : Record.Plan} {A B : Type}

def Writer.pick (w : RecordInput P) (v : Writer P) : Slot := ⟨v.nonce,v.table,v.emit w⟩
def Writer.layer (v : Writer P) : Overlay := (v.nonce,v.table)
def layers (vs : List (Writer P)) := vs.map Writer.layer

def actual (c : Source P) (s : Space P) (x : Tape) (b : Bytes) : List (Writer P) :=
  let d := c.setup (x,b)
  s.tapes.flatMap fun t => (ProtectedCausal.base P).independent.flatMap fun u =>
    (SaltedOracle.population (ProtectedCausal.base P) (s.keys b)).map fun a =>
      ⟨b,a.2,fun w => (prior d w t u).ordinary,none⟩

def model (c : Source P) (s : Space P) (x : Tape) (b : Bytes) : List (Writer P) :=
  (BatchModel.states (c.setup (x,b)) (s.keys b)).map fun z =>
    ⟨b,z.2,fun _ _ => z.1,z.1⟩

variable {c : Source P} {s : Space P} {x : Tape} {b : Bytes} {v : Writer P}

theorem actual_pick (c : Source P) (s : Space P) (x : Tape) (b : Bytes) (w : RecordInput P) :
    (actual c s x b).map (Writer.pick w) = BatchRows.real c s x (b,w) := by
  simp only [actual,BatchRows.real,List.map_flatMap,List.map_map,Function.comp_def,Writer.pick]

theorem model_pick (c : Source P) (s : Space P) (x : Tape) (b : Bytes) (w : RecordInput P) :
    (model c s x b).map (Writer.pick w) = BatchRows.ideal c s x b := by
  simp only [model,BatchRows.ideal,List.map_map,Function.comp_def,Writer.pick]

theorem actual_nonce (hit : v ∈ actual c s x b) : v.nonce = b := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem model_nonce (hit : v ∈ model c s x b) : v.nonce = b := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  rfl

def Sim (v : Writer P) :=
  (∀ w o, v.emit w o = v.simulated) ∧ BatchManifest.Short [v.simulated]

theorem model_sim (hit : v ∈ model c s x b) : Sim v := by
  obtain ⟨z,h,rfl⟩ := List.mem_map.mp hit
  refine ⟨fun _ _ => rfl,?_⟩
  intro f hf
  obtain rfl := List.mem_singleton.mp hf
  exact BatchModel.short _ _ z h

def Real (c : Source P) (s : Space P) (x : Tape) (v : Writer P) :=
  ∃ b ∈ nonces, v ∈ actual c s x b

theorem actual_short (hit : Real c s x v) (w : RecordInput P) (o : Oracle) :
    BatchManifest.Short [v.emit w o] := by
  obtain ⟨b,_,h⟩ := hit
  obtain ⟨t,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨u,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  intro f hf bs eq
  obtain rfl := List.mem_singleton.mp hf
  have issued := (prior (c.setup (x,b)) w t u).verifies o eq
  obtain ⟨_,_,_,_,read,_⟩ := GoldVerifier.verify_iff.mp issued
  obtain ⟨_,_,_,_,_,_,_,parsed,_⟩ := GoldProtocol.linked read
  exact (GoldProtocol.canonical parsed).2.1

theorem emitted {vs : List (Writer P)} (hit : Real c s x v) (mem : v ∈ vs)
    (w : RecordInput P) {bs : Bytes} (yes : v.emit w (oracleAt v.nonce (layers vs)) = some bs) :
    GoldCRTReader.verify (install P (hashes x) (layers vs)) c.fuel .padded c.text bs = true := by
  obtain ⟨b,hb,h⟩ := hit
  have picked := List.mem_map_of_mem (f:=Writer.pick w) h
  rw [actual_pick] at picked
  have present := List.mem_map_of_mem (f:=Writer.pick w) mem
  have eq : BatchRows.layers (vs.map (Writer.pick w)) = layers vs := by
    rw [BatchRows.layers,List.map_map]; rfl
  have ver := BatchRows.verify_slot picked (LateMask.draw_length hb) present (bs:=bs)
  rw [BatchRows.full,eq] at ver
  exact ver yes

-- Replay the public observer only up to its request for the next
-- frame. A stopped observer never sees any of the remaining positions.
variable (k : Strategy B A) (policy : Policy B P) (h : Suite) (first : Prelude B)
  (os : List Overlay)

def choose (past : Frames) :=
  policy (first,((compile (k first) past).value h).1)

def produce : Frames → List (Writer P) → Frames
  | _, [] => []
  | past, v::vs =>
      let f := v.emit (choose k policy h first past) (oracleAt v.nonce os)
      f :: produce (past ++ [f]) vs

theorem length (past : Frames) (vs : List (Writer P)) :
    (produce k policy h first os past vs).length = vs.length := by
  induction vs generalizing past with
  | nil => rfl
  | cons v vs ih => rw [produce,List.length_cons,List.length_cons,ih]

theorem append (past : Frames) (l r : List (Writer P)) :
    produce k policy h first os past (l ++ r) =
      let left := produce k policy h first os past l
      left ++ produce k policy h first os (past ++ left) r := by
  induction l generalizing past with
  | nil => simp [produce]
  | cons v vs ih =>
    simp only [List.cons_append,produce,ih,List.append_assoc,List.nil_append]

theorem simulated (past : Frames) {vs : List (Writer P)} (ok : ∀ v ∈ vs, Sim v) :
    produce k policy h first os past vs = vs.map Writer.simulated := by
  induction vs generalizing past with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    rw [produce,List.map_cons,head.1,ih _ tail]

theorem short (past : Frames) {vs : List (Writer P)} (ok : ∀ v ∈ vs, Real c s x v) :
    BatchManifest.Short (produce k policy h first os past vs) := by
  induction vs generalizing past with
  | nil => simp [BatchManifest.Short,produce]
  | cons v vs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    rw [produce]
    exact List.forall_mem_cons.mpr ⟨actual_short head _ _ _ List.mem_cons_self,ih _ tail⟩

variable (pre : Program B)

def interact (x : Tape) (vs : List (Writer P)) : Output B A :=
  let hash := install P (hashes x) (layers vs)
  let first := pre.run hash
  let fs := produce k policy hash first (layers vs) [] vs
  (first,(compile (k first) fs).value hash)

def simulate (x : Tape) (vs : List (Writer P)) : Output B A :=
  let hash := install P (hashes x) (layers vs)
  let first := pre.run hash
  (first,(compile (k first) (vs.map Writer.simulated)).value hash)

theorem agree {vs : List (Writer P)} (ok : ∀ v ∈ vs, Sim v) :
    interact k policy pre x vs = simulate k pre x vs := by
  simp only [interact,simulate,simulated _ _ _ _ _ _ ok]

theorem verified {vs : List (Writer P)} (ok : ∀ v ∈ vs, Real c s x v)
    (past : Frames) {rest : List (Writer P)} (sub : rest ⊆ vs) :
    ∀ f ∈ produce k policy h first (layers vs) past rest, ∀ bs, f = some bs →
      GoldCRTReader.verify (install P (hashes x) (layers vs)) c.fuel .padded c.text bs = true := by
  induction rest generalizing past with
  | nil => simp [produce]
  | cons v rest ih =>
    rw [produce]
    have mem := sub List.mem_cons_self
    exact List.forall_mem_cons.mpr ⟨fun _ => emitted (ok _ mem) mem _,ih _ (fun _ m => sub (.tail _ m))⟩

#print axioms actual_pick
#print axioms model_pick
#print axioms short
#print axioms agree
#print axioms verified
end
end No.BatchPolicy

/- The prefix replay defining interact has the following single-pass
   semantics. A request consumes one writer. The policy receives only
   public events preceding that request. Stopping skips all later writers. -/
namespace No.BatchPolicy
open NativeCalls (Program)
open NativeFri (Suite)
open BatchAdaptive (Strategy Observer Output Event Prelude Transcript compile)
open BatchSuite (Overlay oracleAt install)
noncomputable section

variable {P : Record.Plan} {A B : Type}
    (policy : Policy B P) (h : Suite) (first : Prelude B) (os : List Overlay)

private def before (es : List Event) (out : Transcript A) : Transcript A :=
  (es ++ out.1,out.2)

def run : Observer A → List Event → List (Writer P) → Transcript A
  | .stop a, _, _ => ([],some a)
  | .ask q next, es, vs =>
    let reply := q.answer h
    let event := Event.read ⟨q,reply⟩
    before [event] (run (next reply) (es ++ [event]) vs)
  | .attempt _, _, [] => ([],none)
  | .attempt next, es, v::vs =>
    let f := v.emit (policy (first,es)) (oracleAt v.nonce os)
    let event := Event.release f
    before [event] (run (next f) (es ++ [event]) vs)

private theorem ask (q : NativeCalls.Request) (next : Encoding.Bytes → Observer A)
    (fs : Frames) :
    (compile (.ask q next) fs).value h = before [.read ⟨q,q.answer h⟩]
      ((compile (next (q.answer h)) fs).value h) := by
  rw [compile]
  change Program.value h (_ >>= _) = _
  rw [Program.value_bind]
  rfl

private theorem attempt (next : Option Encoding.Bytes → Observer A)
    (f : Option Encoding.Bytes) (fs : Frames) :
    (compile (.attempt next) (f::fs)).value h =
      before [.release f] ((compile (next f) fs).value h) := by
  rw [compile,Program.value_bind]
  rfl

private theorem history (k : Strategy B A) (p : Observer A) (es : List Event)
    (past : Frames) (vs : List (Writer P))
    (earlier : ∀ fs, (compile (k first) (past ++ fs)).value h =
      before es ((compile p fs).value h)) :
    (compile (k first) (past ++ produce k policy h first os past vs)).value h =
      before es (run policy h first os p es vs) := by
  induction p generalizing es past vs with
  | stop => rw [earlier]; rfl
  | ask q next ih =>
    let event := Event.read ⟨q,q.answer h⟩
    have keep (fs) : (compile (k first) (past ++ fs)).value h =
        before (es ++ [event]) ((compile (next (q.answer h)) fs).value h) := by
      rw [earlier,ask]
      simp only [before,event,List.append_assoc]
    rw [ih _ _ _ _ keep,run]
    simp only [before,event,List.append_assoc]
  | attempt next ih =>
    cases vs with
    | nil => rw [earlier]; rfl
    | cons v vs =>
      let f := v.emit (policy (first,es)) (oracleAt v.nonce os)
      have keep (fs) : (compile (k first) (past ++ [f] ++ fs)).value h =
          before (es ++ [.release f]) ((compile (next f) fs).value h) := by
        rw [List.append_assoc,List.singleton_append,earlier,attempt]
        simp only [before,List.append_assoc]
      have pick : choose k policy h first past = policy (first,es) := by
        have eq := earlier []
        rw [List.append_nil] at eq
        rw [choose,eq]
        change policy (first,es ++ []) = _
        rw [List.append_nil]
      have rest := ih f _ _ vs keep
      rw [List.append_assoc,List.singleton_append] at rest
      rw [produce,pick,rest,run]
      simp only [before,f,List.append_assoc]

theorem online (k : Strategy B A) (pre : Program B) (x : NativeWorld.Tape)
    (vs : List (Writer P)) :
    let os := layers vs
    let h := install P (NativeWorld.hashes x) os
    let first := pre.run h
    interact k policy pre x vs = (first,run policy h first os (k first) [] vs) := by
  intro os h first
  have eq := history policy h first os k (k first) [] [] vs (fun _ => rfl)
  exact congrArg (fun out => (first,out)) eq

#print axioms online
end
end No.BatchPolicy

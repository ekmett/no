import BatchRelease

/- A bounded sequence of release attempts. The observer chooses when
   to ask for the next attempt and can stop at any time. Only requests
   for a release consume a position in the fixed input list. -/
namespace No.BatchAdaptive
open Encoding (Bytes)
open NativeFri (Suite)
open NativeCalls (Request Entry Program)
open SingleRelease (Source Space Allocated)
open BatchHybrid (product)
open BatchRows (Slot After View files full layers)
open BatchRelease (Index indices)
open DependentMixture (mix width pad)

inductive Event where
  | read (e : Entry)
  | release (result : Option Bytes)

inductive Observer (A : Type) where
  | stop (a : A)
  | ask (q : Request) (next : Bytes → Observer A)
  | attempt (next : Option Bytes → Observer A)

-- A missing final result means the observer tried to exceed its cap.
-- A refusal is a release event with no bytes.
abbrev Transcript (A : Type) := List Event × Option A
abbrev Prelude (B : Type) := List Entry × B
abbrev Strategy (B A : Type) := Prelude B → Observer A
abbrev Output (B A : Type) := Prelude B × Transcript A

variable {A B : Type}

private def record (e : Event) (out : Transcript A) : Transcript A :=
  (e::out.1,out.2)

def compile : Observer A → List (Option Bytes) → Program (Transcript A)
  | .stop result, _ => .done ([],some result)
  | .ask q next, fs => .ask q fun reply =>
      (compile (next reply) fs) >>= fun out => .done (record (.read ⟨q,reply⟩) out)
  | .attempt _, [] => .done ([],none)
  | .attempt next, f::fs =>
      (compile (next f) fs) >>= fun out => .done (record (.release f) out)

-- Keep the prefix in reverse order. Wrapping the remaining program
-- in a new bind per event revisits every earlier bind at each request.
private def gather : Observer A → List (Option Bytes) → List Event → Program (Transcript A)
  | .stop a, _, rev => .done (rev.reverse,some a)
  | .ask q next, fs, rev => .ask q fun b => gather (next b) fs (.read ⟨q,b⟩::rev)
  | .attempt _, [], rev => .done (rev.reverse,none)
  | .attempt next, f::fs, rev => gather (next f) fs (.release f :: rev)

private def prepend (rev : List Event) (p : Program (Transcript A)) :=
  p.bind fun out => .done (rev.reverse ++ out.1,out.2)

private theorem prepend_record (p : Program (Transcript A)) (rev : List Event) (e : Event) :
    prepend rev (p.bind fun out => .done (record e out)) = prepend (e::rev) p := by
  induction p with
  | done x => simp [prepend,Program.bind,record]
  | ask q k ih => exact congrArg (Program.ask q) (funext ih)

private theorem gather_eq (o : Observer A) (fs : List (Option Bytes)) (rev : List Event) :
    gather o fs rev = prepend rev (compile o fs) := by
  induction o generalizing rev fs with
  | stop => simp [prepend,Program.bind,gather,compile]
  | ask q k ih =>
    rw [gather,compile]
    apply congrArg (Program.ask q)
    funext b
    exact (ih b _ _).trans (prepend_record ..).symm
  | attempt k ih =>
    cases fs with
    | nil => simp [prepend,Program.bind,gather,compile]
    | cons f fs =>
      rw [gather,compile]
      exact (ih f _ _).trans (prepend_record ..).symm

private def chronological (o : Observer A) (fs : List (Option Bytes)) := gather o fs []

@[csimp] theorem compile_eq : @compile = @chronological := by
  funext A o fs
  rw [chronological,gather_eq]
  generalize compile o fs = p
  induction p with
  | done => rfl
  | ask q k ih => exact congrArg (Program.ask q) (funext ih)

#print axioms compile_eq

def post (k : Strategy B A) : After B (Transcript A) := fun first => compile (k first)

noncomputable section

-- One suite for the full history. Installation fixes the shared
-- tables up front. The observer sees a writer's result only when
-- requesting the corresponding attempt, even on repeated nonces.
def run (h : Suite) (os : List BatchSuite.Overlay) : Observer A → List Slot → Transcript A
  | .stop result, _ => ([],some result)
  | .ask q next, vs =>
      let reply := q.answer h
      record (.read ⟨q,reply⟩) (run h os (next reply) vs)
  | .attempt _, [] => ([],none)
  | .attempt next, v::vs =>
      let f := v.emit (BatchSuite.oracleAt v.nonce os)
      record (.release f) (run h os (next f) vs)

theorem compiled (h : Suite) (os : List BatchSuite.Overlay) (p : Observer A) (vs : List Slot) :
    Program.value h (compile p (vs.map fun v =>
      v.emit (BatchSuite.oracleAt v.nonce os))) = run h os p vs := by
  induction p generalizing vs with
  | stop => rfl
  | ask q next ih =>
    rw [run,compile]
    change Program.value h (_ >>= _) = _
    rw [Program.value_bind,ih]
    rfl
  | attempt next ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      rw [run,List.map_cons,compile,Program.value_bind,ih]
      rfl

variable {P : Record.Plan} (pre : Program B) (k : Strategy B A)

def project (v : View B (Transcript A)) : Output B A := (v.1,v.2.2.2)

def interact (P : Record.Plan) (x : NativeWorld.Tape) (vs : List Slot) : Output B A :=
  let h := full P x vs
  let first := pre.run h
  (first,run h (layers vs) (k first) vs)

theorem projection (P : Record.Plan) (x : NativeWorld.Tape) (vs : List Slot) :
    project (BatchRows.view P x pre (post k) vs) = interact pre k P x vs :=
  congrArg (fun out => (pre.run (full P x vs),out))
    (compiled (full P x vs) (layers vs) (k (pre.run (full P x vs))) vs)

theorem map_mix {I X Y : Type} (is : List I) (f : I → List X) (g : X → Y) :
    (mix is f).map g = mix is (fun i => (f i).map g) := by
  have same : width is (fun i => (f i).map g) = width is f := by
    induction is with
    | nil => rfl
    | cons i is ih => simp only [width,List.foldr_cons,List.length_map] at ih ⊢
  simp only [mix,same,List.map_flatMap,pad,List.map_flatten,List.map_replicate,List.length_map]

variable (c : Source P) (s : Space P) (r : Nat) (ws : List (OrdinaryPrivacy.RecordInput P))

def real := mix (indices s ws.length) fun i =>
  (product ((i.2.zip ws).map (BatchRows.real c s i.1))).map (interact pre k P i.1)

def ideal := mix (indices s r) fun i =>
  (product (i.2.map (BatchRows.ideal c s i.1))).map (interact pre k P i.1)

theorem real_eq :
    (BatchRelease.real c s pre (post k) ws).map project = real pre k c s ws := by
  simp only [BatchRelease.real,BatchRelease.actual,map_mix,List.map_map,Function.comp_def,
    projection,real]

theorem ideal_eq :
    (BatchRelease.ideal c s pre (post k) r).map project = ideal pre k c s r := by
  simp only [BatchRelease.ideal,BatchRelease.model,map_mix,List.map_map,Function.comp_def,
    projection,ideal]

open BatchRelease (Stable Logs Records Uniform Verified error)

variable {pre k r s c ws} (old : List Bytes) (f : BatchManifest.Profile r pre (post k))

theorem transfer (left : 0 < (BatchRelease.real c s pre (post k) ws).length)
    (right : 0 < (BatchRelease.ideal c s pre (post k) r).length)
    (close : LateMask.Close 1 (error r f.Q f.N old.length)
      (BatchRelease.real c s pre (post k) ws) (BatchRelease.ideal c s pre (post k) r)) :
    0 < (real pre k c s ws).length ∧ 0 < (ideal pre k c s r).length ∧
      LateMask.Close 1 (error r f.Q f.N old.length) (real pre k c s ws) (ideal pre k c s r) := by
  rw [← real_eq,← ideal_eq,List.length_map,List.length_map]
  exact ⟨left,right,close.map project⟩

def Conclusion (c : Source P) (s : Space P) :=
  Logs f s ∧
  ∀ xs, xs.length = r → (∀ x ∈ xs, Record.check P x = true) →
    ∃ ws, Records P xs ws ∧ Uniform c s ws ∧ Verified c s pre old ws ∧
      0 < (real pre k c s ws).length ∧ 0 < (ideal pre k c s r).length ∧
      LateMask.Close 1 (error r f.Q f.N old.length)
        (real pre k c s ws) (ideal pre k c s r)

theorem privacy (ok : BatchRelease.Conclusion old f c s) : Conclusion old f c s := by
  refine ⟨ok.1,?_⟩
  intro xs len checked
  obtain ⟨w,orig,uniform,verified,left,right,close⟩ := ok.2.2 xs len checked
  exact ⟨w,orig,uniform,verified,transfer old f left right close⟩

/-- The cap bounds all potential attempts. Observation and stopping
    depend on replies, frames and refusals as they arrive. The input
    list itself is fixed independently of the interaction. -/
theorem adaptive (c : Source P) (r : Nat) (pre : Program B) (k : Strategy B A)
    (extra : NativeRaw.Support) (blocks : Nat) :
    let profile := BatchManifest.plan r pre (post k)
    ∃ L s, Allocated c s (profile.support ++ extra ++ PublicSupport.addresses L)
      (max (max profile.W blocks) L) ∧ Stable c s ∧ Conclusion old profile c s := by
  obtain ⟨L,s,ok,stable,batch⟩ := BatchRelease.batch old c r pre (post k) extra blocks
  exact ⟨L,s,ok,stable,privacy old _ batch⟩

#print axioms compiled
#print axioms projection
#print axioms real_eq
#print axioms ideal_eq
#print axioms transfer
#print axioms adaptive
end
end No.BatchAdaptive

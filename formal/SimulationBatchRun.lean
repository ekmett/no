import LinkedBatch
import SimulationBytes

namespace No.SimulationBatch
set_option autoImplicit false
open Encoding (Bytes)
open NativeCalls (Entry Program Request)
open NativeFri (Suite)
open SaltedBatch (Key Word Schedule)
open SaltedOracle (Oracle)
open BatchAdaptive (Prelude Output Strategy)
open BatchSuite (Overlay)
open ProtectedPrefix (height gold)

structure Slot where
  nonce : Bytes
  frame : Option Bytes
  localWord : Key → Option Word

def Slot.oracle (v : Slot) (bg : Oracle) : Oracle := fun k => (v.localWord k).getD (bg k)
def Slot.state (v : Slot) (bg : Oracle) : BatchModel.State := (v.frame,v.oracle bg)
def Slot.layer (v : Slot) (bg : Oracle) : Overlay := (v.nonce,v.oracle bg)

/-- Reserve a disjoint range of cache keys for each independently drawn
    overlay, including repeated nonces. Only the cache uses this tag. -/
def stamp (r i : Nat) (k : Key) : Key :=
  {k with site := (⟨i+r*k.site.1.stage,k.site.1.purpose⟩,k.site.2)}

def lift (r i : Nat) (bg : Oracle) : Oracle := fun k => bg (stamp r i k)

def layers (r i : Nat) (bg : Oracle) : List Slot → List Overlay
  | [] => []
  | v::vs => v.layer (lift r i bg) :: layers r (i+1) bg vs

variable {A B : Type}

/-- Make the exact prelude transcript available to the caller. -/
def capture : Program B → Program (Prelude B)
  | .done x => .done ([],x)
  | .ask q next => .ask q fun b => do
    let out ← capture (next b)
    return (⟨q,b⟩::out.1,out.2)

theorem capture_run (h : Suite) (pre : Program B) :
    (capture pre).run h = ((pre.run h).1,pre.run h) := by
  induction pre with
  | done => rfl
  | ask q next ih =>
    simp only [capture,Program.run,Program.run_bind,ih]
    simp

def join (pre : Program B) (k : Strategy B A) (vs : List Slot) : Program (Output B A) := do
  let first ← capture pre
  let out ← BatchAdaptive.compile (k first) (vs.map Slot.frame)
  return (first,out)

def observe (pre : Program B) (k : Strategy B A) (fs : List (Option Bytes)) (h : Suite) :=
  (pre.run h,(BatchAdaptive.compile (k (pre.run h)) fs).value h)

def scope (h : Suite) (v : Slot) : ProtectedPrefix.Prefix := ⟨h,0,"",v.nonce⟩

-- Pick the first recognized key. A miss in that slot's local
-- table still belongs to that position, even with repeated nonces.
def answerWith {I : Type} (plan : I → Record.Plan) (slot : I → Slot)
    (h : Suite) (r i : Nat) (q : Request) :
    List I → Sum Bytes (Key × (Word → Bytes))
  | [] => .inl (q.answer h)
  | v::vs =>
    match RawPrivacy.key (scope h (slot v)) (plan v) q with
    | none => answerWith plan slot h r (i+1) q vs
    | some key =>
      let reply := RawPrivacy.answer (scope h (slot v)) q
      match (slot v).localWord key with
      | some w => .inl (reply w)
      | none => .inr (stamp r i key,reply)

theorem answer_map {I J : Type} (plan : I → Record.Plan) (slot : I → Slot)
    (g : J → I) (h : Suite) (r i : Nat) (q : Request) (vs : List J) :
    answerWith plan slot h r i q (vs.map g) =
      answerWith (plan ∘ g) (slot ∘ g) h r i q vs := by
  induction vs generalizing i with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,answerWith,answerWith,ih]
    rfl

def answer (P : Record.Plan) (h : Suite) (r i : Nat) (q : Request) :=
  answerWith (fun _ => P) id h r i q

abbrev Handler := Request → Sum Bytes (Key × (Word → Bytes))

-- Reuse the same fuel discipline for every choice of protected rows.
-- Only a cache request consumes a step of the background schedule.
def translateWith (h : Suite) (handle : Handler) :
    Program A → (n : Nat) → Schedule.Reads A n
  | .done a,_ => .done a
  | .ask q next,n =>
    match handle q with
    | .inl b => translateWith h handle (next b) n
    | .inr (key,reply) =>
      match n with
      | 0 => .done ((Program.ask q next).value h)
      | m+1 => .ask key fun w => translateWith h handle (next (reply w)) m

def translate (P : Record.Plan) (h : Suite) (vs : List Slot) :
    Program A → (n : Nat) → Schedule.Reads A n :=
  translateWith h (fun q => answer P h vs.length 0 q vs)

-- Prepare each plan's query recognizer before entering the request
-- loop. A local miss belongs to the first matching slot, even if a
-- later slot recognizes the same nonce.
private abbrev Prepared := Slot × (Request → Option Key)

private def prepare (h : Suite) (p : Record.Plan) (v : Slot) : Prepared :=
  (v,RawPrivacy.identify (scope h v) (height p) (gold p))

private def lookup (h : Suite) (r : Nat) (q : Request) : Nat → List Prepared →
    Sum Bytes (Key × (Word → Bytes))
  | _,[] => .inl (q.answer h)
  | i,v::vs =>
    match v.2 q with
    | none => lookup h r q (i+1) vs
    | some k =>
      let reply := RawPrivacy.answer (scope h v.1) q
      match v.1.localWord k with
      | some w => .inl (reply w)
      | none => .inr (stamp r i k,reply)

private theorem lookup_eq {I : Type} (plan : I → Record.Plan) (slot : I → Slot)
    (h : Suite) (r : Nat) (q : Request) (i : Nat) (vs : List I) :
    lookup h r q i (vs.map fun v => prepare h (plan v) (slot v)) =
      answerWith plan slot h r i q vs := by
  induction vs generalizing i with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,lookup,ih]
    conv => rhs; rw [answerWith]
    rfl

def prepared {I : Type} (plan : I → Record.Plan) (slot : I → Slot)
    (h : Suite) (vs : List I) : Program A → (n : Nat) → Schedule.Reads A n :=
  let table := vs.map fun v => prepare h (plan v) (slot v)
  let r := vs.length
  translateWith h (fun q => lookup h r q 0 table)

theorem prepared_eq {I : Type} (plan : I → Record.Plan) (slot : I → Slot)
    (h : Suite) (vs : List I) :
    prepared (A:=A) plan slot h vs =
      translateWith h (fun q => answerWith plan slot h vs.length 0 q vs) := by
  simp only [prepared,lookup_eq]

private def cached (P : Record.Plan) (h : Suite) (vs : List Slot) :=
  prepared (A:=A) (fun _ : Slot => P) id h vs

@[csimp] theorem translate_prepared : @translate = @cached := by
  funext A P h vs
  rw [cached,prepared_eq]
  rfl

#print axioms prepared_eq
#print axioms translate_prepared

def run (P : Record.Plan) (h : Suite) (n : Nat) (pre : Program B) (k : Strategy B A)
    (vs : List Slot) (draw : Nat → Word) : Output B A :=
  SimulationBackground.run (translate P h vs (join pre k vs) n) draw

theorem stamp_inj {r i j : Nat} {k l : Key} (hi : i < r) (hj : j < r)
    (eq : stamp r i k = stamp r j l) : i = j ∧ k = l := by
  rcases k with ⟨⟨⟨a,b⟩,n⟩,s,x⟩
  rcases l with ⟨⟨⟨c,d⟩,m⟩,t,y⟩
  simp only [stamp,Key.mk.injEq,Prod.mk.injEq,SaltedBatch.Tag.mk.injEq] at eq
  obtain ⟨⟨⟨e,rfl⟩,rfl⟩,rfl,rfl⟩ := eq
  have ij := congrArg (· % r) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at ij
  subst j
  have ac := Nat.eq_of_mul_eq_mul_left (show 0 < r by omega) (Nat.add_left_cancel e)
  subst c
  exact ⟨rfl,rfl⟩

theorem join_run (pre : Program B) (k : Strategy B A) (vs : List Slot) (h : Suite) :
    (join pre k vs).run h =
      ((pre.run h).1 ++ ((BatchAdaptive.compile (k (pre.run h)) (vs.map Slot.frame)).run h).1,
        observe pre k (vs.map Slot.frame) h) := by
  simp only [join,Program.run_bind,capture_run,observe,Program.value]
  simp
  exact ⟨rfl,rfl⟩

#print axioms stamp_inj
#print axioms join_run

def resolve (bg : Oracle) : Sum Bytes (Key × (Word → Bytes)) → Bytes
  | .inl b => b
  | .inr (key,reply) => reply (bg key)

-- Both installation laws add one protected table at a time.
-- Preserve the unpatched suffix while peeling off the first one.
theorem answer_with_eq {I : Type} (plan : I → Record.Plan) (slot : I → Slot)
    (h : Suite) (law : NativeJoint.Xof h) (r i : Nat) (bg : Oracle)
    (q : Request) (vs : List I) (full : Nat → List I → Suite)
    (nil : ∀ i, full i [] = h)
    (cons : ∀ i v vs, full i (v::vs) =
      ProtectedOverlay.install (full (i+1) vs) (slot v).nonce (height (plan v))
        (gold (plan v)) ((slot v).oracle (lift r i bg))) :
    resolve bg (answerWith plan slot h r i q vs) = q.answer (full i vs) := by
  suffices NativeJoint.Xof (full i vs) ∧
      ((full i vs).b3 q.input q.width).drop 32 = (h.b3 q.input q.width).drop 32 ∧
      resolve bg (answerWith plan slot h r i q vs) = q.answer (full i vs) from this.2.2
  induction vs generalizing i with
  | nil => rw [nil]; exact ⟨law,rfl,rfl⟩
  | cons v vs ih =>
    obtain ⟨ok,suffix,rest⟩ := ih (i+1)
    rw [cons]
    refine ⟨ProtectedOverlay.xof _ _ _ _ _ ok,
      (ProtectedOverlay.suffix _ _ _ _ _ ok _ _).trans suffix,?_⟩
    let t := full (i+1) vs
    have step := RawPrivacy.lookup (scope t (slot v)) (plan v) ok
      ((slot v).oracle (lift r i bg)) q
    have key : RawPrivacy.key (scope t (slot v)) (plan v) q =
        RawPrivacy.key (scope h (slot v)) (plan v) q := rfl
    have same : RawPrivacy.answer (scope t (slot v)) q = RawPrivacy.answer (scope h (slot v)) q := by
      funext w
      simp only [RawPrivacy.answer,scope,t,suffix]
    rw [key,same] at step
    refine Eq.trans ?_ step.symm
    rw [answerWith]
    cases RawPrivacy.key (scope h (slot v)) (plan v) q with
    | none => exact rest
    | some k => cases hw : (slot v).localWord k <;> simp [Slot.oracle,hw,resolve,lift]

theorem answer_eq (P : Record.Plan) (h : Suite) (law : NativeJoint.Xof h) (r i : Nat)
    (bg : Oracle) (q : Request) (vs : List Slot) :
    resolve bg (answer P h r i q vs) = q.answer (BatchSuite.install P h (layers r i bg vs)) :=
  answer_with_eq (fun _ => P) id h law r i bg q vs
    (fun j ts => BatchSuite.install P h (layers r j bg ts)) (fun _ => rfl) (fun _ _ _ => rfl)

theorem translates_with {h full : Suite} {handle : Handler} {bg : Oracle}
    (answered : ∀ q, resolve bg (handle q) = q.answer full)
    (p : Program A) (n : Nat) (room : (p.run full).1.length ≤ n) :
    (translateWith h handle p n).run bg = p.value full := by
  induction p generalizing n with
  | done => rfl
  | ask q next ih =>
    have reply := answered q
    change _ = (next (q.answer full)).value full
    rw [← reply,translateWith]
    rw [Program.run,← reply,List.length_cons] at room
    cases a : handle q with
    | inl b => rw [a,resolve] at room; exact ih b n (by omega)
    | inr z =>
      rw [a] at room
      obtain ⟨key,f⟩ := z
      cases n with
      | zero => omega
      | succ m => exact ih (f (bg key)) m (Nat.le_of_succ_le_succ room)

theorem translates (P : Record.Plan) (h : Suite) (law : NativeJoint.Xof h)
    (vs : List Slot) (bg : Oracle) (p : Program A) (n : Nat)
    (room : (p.run (BatchSuite.install P h (layers vs.length 0 bg vs))).1.length ≤ n) :
    (translate P h vs p n).run bg =
      p.value (BatchSuite.install P h (layers vs.length 0 bg vs)) :=
  translates_with (h:=h) (handle:=fun q => answer P h vs.length 0 q vs)
    (fun q => answer_eq P h law vs.length 0 bg q vs) p n room

theorem translate_eq (P : Record.Plan) (h : Suite) (vs : List Slot)
    (pre : Program B) (k : Strategy B A) (n : Nat) (bg : Oracle)
    (law : NativeJoint.Xof h) (bound : NativeIdeal.Budget (join pre k vs) n) :
    (translate P h vs (join pre k vs) n).run bg =
      observe pre k (vs.map Slot.frame) (BatchSuite.install P h (layers vs.length 0 bg vs)) := by
  rw [translates P h law _ _ _ _ (bound _ (BatchSuite.xof _ _ _ law)),Program.value,join_run]

#print axioms answer_with_eq
#print axioms answer_eq
#print axioms translates_with
#print axioms translate_eq

theorem replay (P : Record.Plan) (h : Suite) (vs : List Slot)
    (pre : Program B) (k : Strategy B A) (n : Nat) (draw : Nat → Word)
    (law : NativeJoint.Xof h) (bound : NativeIdeal.Budget (join pre k vs) n) :
    ∃ bg, run P h n pre k vs draw =
      observe pre k (vs.map Slot.frame) (BatchSuite.install P h (layers vs.length 0 bg vs)) := by
  obtain ⟨bg,eq⟩ := SimulationBackground.realized (translate P h vs (join pre k vs) n) draw
  exact ⟨bg,eq.trans (translate_eq P h vs pre k n bg law bound)⟩

/-- This count concerns protected background requests. Local hits,
    public queries and caller computation are separate. -/
theorem work (P : Record.Plan) (h : Suite) (n : Nat) (pre : Program B) (k : Strategy B A)
    (vs : List Slot) (draw : Nat → Word) :
    let q := translate P h vs (join pre k vs) n
    let stats := SimulationBackground.measure q draw
    stats.draws ≤ stats.reads ∧ stats.reads ≤ n ∧
      ∀ other, (∀ j < stats.draws, draw j = other j) →
        run P h n pre k vs draw = run P h n pre k vs other := by
  intro q stats
  obtain ⟨first,last⟩ := SimulationBackground.work q draw
  refine ⟨first,last,fun other same => ?_⟩
  exact congrArg SimulationBackground.Result.value (SimulationBackground.prefix_eq q draw other same)

#print axioms replay
#print axioms work

#print axioms capture_run
end No.SimulationBatch

import GoldRaw

/- A first BLAKE3 contact may require selecting a field. The selector
   reads SHAKE streams before this request receives any byte. Neither
   its success nor its counter is conditioned on file acceptance. -/
namespace No.GoldPreview
open Classical GoldRaw NativeCalls
open NativeWorld (Tape hashes pool xof)
open NativeJoint (Xof)
open Encoding (Bytes)
open NativeProjection (Selection)
noncomputable section

abbrev Answer := Option (GoldOrigin.Frame × Selection)

def preview (past : List Entry) (q : Request) : Program Answer :=
  if q.engine = .blake ∧ ¬ GoldRaw.Asked past (key q) then
    match GoldOrigin.resolve (ledger past [] []) q.input with
    | none => pure none
    | some origin => do
      let result ← selector origin.integer.val
      return result.map (origin,·)
  else pure none

-- The hidden journal contains the widened observer calls only.
-- Evaluating the selector does not affect that journal or expose
-- any new BLAKE3 output to the observer.
def monitor {A : Type} : Program A → List Entry → Program (List Answer × A)
  | .done x,_ => pure ([],x)
  | .ask q next,past => do
    let answer ← preview past q
    let bs ← Program.ask (wide q) fun v => pure v
    let (answers,x) ← monitor (next (bs.take q.width)) (past ++ [⟨wide q,bs⟩])
    return (answer::answers,x)

variable {A : Type} {obs : Program A} {q : Request} {past es : List Entry}
  {hash : NativeFri.Suite} {ω : Tape}

def answers (hash : NativeFri.Suite) : List Entry → List Entry → List Answer
  | _,[] => []
  | past,e::es =>
    (preview past e.query).value hash :: answers hash (past ++ [expand hash e]) es

theorem value (valid : Xof hash) (obs : Program A) (past : List Entry) :
    (monitor obs past).value hash =
      (answers hash past (obs.run hash).1,obs.value hash) := by
  induction obs generalizing past with
  | done => rfl
  | ask q next ih =>
    have eq : ((wide q).answer hash).take q.width = q.answer hash :=
      valid.coherent _ _ _ _ (Nat.le_max_right ..)
    rw [monitor,Program.value_bind,Program.value_bind]
    change (do
        let (answers,x) ← monitor (next (((wide q).answer hash).take q.width))
          (past ++ [Entry.mk (wide q) ((wide q).answer hash)])
        pure ((preview past q).value hash :: answers,x)).value hash = _
    rw [eq,Program.value_bind,ih]
    rfl

theorem at_call (hash : NativeFri.Suite) (past before : List Entry) (e : Entry) (after : List Entry) :
    (answers hash past (before ++ e::after))[before.length]? =
      some ((preview (past ++ before.map (expand hash)) e.query).value hash) := by
  induction before generalizing past with
  | nil => simp [answers]
  | cons x xs ih =>
    rw [List.cons_append,List.length_cons,answers,List.getElem?_cons_succ,ih]
    simp

theorem call_limit (hash : NativeFri.Suite) (past : List Entry) (q : Request) :
    ((preview past q).run hash).1.length ≤ NativeProjection.limit := by
  unfold preview
  split
  · split
    · exact Nat.zero_le _
    · rw [Program.run_bind]
      simp only [List.length_append]
      exact selector_count hash _
  · exact Nat.zero_le _

theorem bound (valid : Xof hash) (obs : Program A) (past : List Entry) :
    ((monitor obs past).run hash).1.length ≤
      (NativeProjection.limit+1) * (obs.run hash).1.length := by
  induction obs generalizing past with
  | done => exact Nat.zero_le _
  | ask q next ih =>
    have eq : ((wide q).answer hash).take q.width = q.answer hash :=
      valid.coherent _ _ _ _ (Nat.le_max_right ..)
    let p := past ++ [Entry.mk (wide q) ((wide q).answer hash)]
    have a := call_limit hash past q
    have b := ih (q.answer hash) p
    rw [monitor,Program.run_bind]
    simp only [Program.run_bind,Program.run,eq,List.length_append,List.length_cons,Nat.mul_succ]
    change ((preview past q).run hash).1.length + (1 +
      (((monitor (next (q.answer hash)) p).run hash).1.length + 0)) ≤ _
    omega

variable {m : GoldProtocol.Mode} {P : Record.Plan} {source : String} {fuel : Nat}
  {proof : Bytes} {v : GoldLink.View}

theorem selection (valid : Xof hash)
    (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.General hash fuel m source proof v) :
    NativeProjection.select hash (GoldOrigin.frame m v).integer.val = some v.run.late.sel := by
  have len : v.run.pin.length = 32 := by
    rw [(GoldLink.facts parsed read).1]
    exact valid.size .blake _ _
  have selected := (GoldProtocol.pinned (GoldReplay.routedGeneral parsed read)).1
  simpa only [GoldOrigin.frame,NativeMerkle.pin,dif_pos len] using selected

theorem first (valid : Correct m P ω (obs.run (hashes ω)).1)
    (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.General (hashes ω) fuel m source proof v)
    (seen : Wrappers m P source ω v (obs.run (hashes ω)).1)
    {id : GoldTyped.Request m P} (hit : id ∈ GoldZero.requests parsed read)
    {before after : List Entry} {e : Entry}
    (split : (obs.run (hashes ω)).1 = before ++ e::after)
    (new : ¬GoldRaw.Asked before (key e.query))
    (alg : e.query.engine = .blake)
    (name : key e.query ∈ GoldTyped.inputs id) :
    ((monitor obs []).value (hashes ω)).1[before.length]? =
      some (some (GoldOrigin.frame m v,v.run.late.sel)) := by
  have none : ¬GoldRaw.Asked (before.map (expand (hashes ω))) (key e.query) := by
    rintro ⟨a,mem,eq⟩
    obtain ⟨x,xm,rfl⟩ := List.mem_map.mp mem
    exact new ⟨x,xm,eq⟩
  have known := valid _ _ _ _ parsed read seen id hit _ _ _ split new alg name
  rw [value (xof ω)]
  dsimp only
  rw [split,at_call,List.nil_append,preview,if_pos ⟨alg,none⟩,known]
  simp only [Program.value_bind,Program.value_pure]
  have sel := (select_eq (hashes ω) _).trans (selection (xof ω) parsed read)
  unfold select at sel
  unfold Program.value
  rw [sel]
  rfl

def support (obs : Program A) :=
  (NativeManifest.plan obs).support ++ (NativeManifest.plan (monitor obs [])).support

def horizon (obs : Program A) :=
  max 256 (max (NativeManifest.plan obs).blocks (NativeManifest.plan (monitor obs [])).blocks)

theorem ready (obs : Program A) {Q : Nat} (budget : NativeIdeal.Budget obs Q) :
    let world := pool (support obs) (horizon obs)
    0 < world.length ∧
    (∀ ω, ((monitor obs []).value (hashes ω)).2 = obs.value (hashes ω)) ∧
    (∀ ω, ∀ e ∈ ((monitor obs []).run (hashes ω)).1,
      key e.query ∈ support obs ∧ e.query.width ≤ horizon obs * 32) ∧
    2^256 * Distance.count world (fun ω =>
      ¬∀ m P, Correct m P ω (obs.run (hashes ω)).1) ≤
        (Q*(5*Q) + 3*(Q*(Q-1)/2))*world.length := by
  refine ⟨NativeWorld.live ..,fun ω => congrArg Prod.snd (value (xof ω) obs []),?_,?_⟩
  · intro ω e mem
    obtain ⟨sound,size⟩ := ((NativeManifest.plan (monitor obs [])).covered.2 _ (xof ω)).2 e mem
    exact ⟨List.mem_append_right _ sound,Nat.le_trans size
      (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))⟩
  · exact GoldRaw.supported obs budget (Nat.le_max_left ..)
      (fun h ok e hit => List.mem_append_left _ (((NativeManifest.plan obs).covered.2 h ok).2 e hit).1)

#print axioms value
#print axioms bound
#print axioms selection
#print axioms first
#print axioms ready
end
end No.GoldPreview

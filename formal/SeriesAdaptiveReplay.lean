import SeriesAdaptiveData
import SeriesOverlay

/- A nonce belongs to one attempt, whatever the policy chooses there.
   A slot keeps the plan with its oracle layer. Earlier slots use their
   own tables, so replay across an untouched later layer only needs
   agreement on the public reads that selected those earlier actions. -/
namespace No.Series.Adaptive
set_option autoImplicit false
open Encoding (Bytes)
open NativeCalls (Program)
open NativeFri (Suite)
open NativeWorld (Tape hashes)
open BatchAdaptive (Strategy Output Prelude Transcript Event Observer compile post)
open BatchPolicy (History Frames)
open GoldWriterBatch (Act play execute)
open BatchManifest (Short)
open SingleRelease (nonces)
noncomputable section

structure Ticket (B : Type) where
  layer : Layer
  act : Act B
  simulated : Option Bytes

variable {A B : Type}

def select (w : Writer B) (v : BatchPolicy.Writer w.P) : Ticket B :=
  ⟨(w.P,v.layer),fun past => v.emit (w.assigned past) v.table,v.simulated⟩

def real (x : Tape) (p : Position B) :=
  (BatchPolicy.actual p.1.src p.1.space x p.2).map (select p.1)

def ideal (x : Tape) (p : Position B) :=
  (BatchPolicy.model p.1.src p.1.space x p.2).map (select p.1)

def Small (t : Ticket B) := ∀ h, Short [t.act h]
def Sim (t : Ticket B) := (∀ h, t.act h = t.simulated) ∧ Short [t.simulated]

theorem real_info {p : Position B} {x : Tape} {t : Ticket B} (nonce : p.2 ∈ nonces)
    (hit : t ∈ real x p) : t.layer.2.1 = p.2 ∧ Small t := by
  obtain ⟨v,h,rfl⟩ := List.mem_map.mp hit
  exact ⟨BatchPolicy.actual_nonce h,fun _ => BatchPolicy.actual_short ⟨_,nonce,h⟩ _ _⟩

theorem ideal_info {p : Position B} {x : Tape} {t : Ticket B}
    (hit : t ∈ ideal x p) : t.layer.2.1 = p.2 ∧ Sim t := by
  obtain ⟨v,h,rfl⟩ := List.mem_map.mp hit
  have fixed := BatchPolicy.model_sim h
  exact ⟨BatchPolicy.model_nonce h,fun _ => fixed.1 _ _,fixed.2⟩

variable (k : Strategy B A) (h : Suite) (first : Prelude B)

def history (past : Frames) : History B :=
  (first,((compile (k first) past).value h).1)

def produce : Frames → List (Ticket B) → Frames
  | _,[] => []
  | past,t::ts =>
    let f := t.act (history k h first past)
    f :: produce (past ++ [f]) ts

theorem length (past : Frames) (xs : List (Ticket B)) :
    (produce k h first past xs).length = xs.length := by
  induction xs generalizing past with
  | nil => rfl
  | cons t ts ih => rw [produce,List.length_cons,List.length_cons,ih]

theorem append (past : Frames) (l r : List (Ticket B)) :
    produce k h first past (l ++ r) =
      let earlier := produce k h first past l
      earlier ++ produce k h first (past ++ earlier) r := by
  induction l generalizing past with
  | nil => simp [produce]
  | cons t ts ih =>
    simp only [List.cons_append,produce,ih,List.append_assoc,List.nil_append]

theorem simulated (past : Frames) {ts : List (Ticket B)} (ok : ∀ t ∈ ts, Sim t) :
    produce k h first past ts = ts.map Ticket.simulated := by
  induction ts generalizing past with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    rw [produce,List.map_cons,head.1,ih _ tail]

theorem short (past : Frames) {ts : List (Ticket B)} (ok : ∀ t ∈ ts, Small t) :
    Short (produce k h first past ts) := by
  induction ts generalizing past with
  | nil => simp [produce,Short]
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    rw [produce]
    exact List.forall_mem_cons.mpr ⟨head _ _ List.mem_cons_self,ih _ tail⟩

theorem replay {past : Frames} {l : List (Ticket B)} {other : Suite}
    (same : NativeCalls.Agrees other
      ((compile (k first) (past ++ produce k h first past l)).run h).1) :
    produce k other first past l = produce k h first past l := by
  induction l generalizing past with
  | nil => rfl
  | cons v vs ih =>
    have read := BatchAdaptive.prefix_replay h (k first) (List.prefix_append ..) same
    have eq : history k other first past = history k h first past := by
      rw [history,history,Program.value,Program.value,read]
    rw [produce,produce,eq]
    congr 1
    apply ih
    simpa only [produce,List.append_assoc,List.cons_append,List.nil_append] using same

private def prepend (es : List Event) (out : Transcript A) : Transcript A :=
  (es ++ out.1,out.2)

-- The replay above is a proof device. A stopped client invokes no
-- policy and uses no further tapes in the actual online interpreter.
private theorem loop (p : Observer A) (es : List Event) (past : Frames) (ts : List (Ticket B))
    (seen : ∀ fs, (compile (k first) (past ++ fs)).value h =
      prepend es ((compile p fs).value h)) :
    (compile (k first) (past ++ produce k h first past ts)).value h =
      prepend es (play h first p es (ts.map Ticket.act)) := by
  induction p generalizing es past ts with
  | stop => rw [seen]; rfl
  | ask q next ih =>
    let e := Event.read ⟨q,q.answer h⟩
    have keep (fs) : (compile (k first) (past ++ fs)).value h =
        prepend (es ++ [e]) ((compile (next (q.answer h)) fs).value h) := by
      rw [seen,compile]
      change prepend es (Program.value h (_ >>= _)) = _
      rw [Program.value_bind]
      simp [prepend,e,Program.value,Program.run]
      exact ⟨rfl,rfl⟩
    rw [ih _ _ _ _ keep,play]
    simp [prepend,e,GoldWriterBatch.prepend]
  | attempt next ih =>
    cases ts with
    | nil => rw [seen]; rfl
    | cons t ts =>
      let f := t.act (first,es)
      have keep (fs) : (compile (k first) (past ++ [f] ++ fs)).value h =
          prepend (es ++ [.release f]) ((compile (next f) fs).value h) := by
        rw [List.append_assoc,List.singleton_append,seen,compile,Program.value_bind]
        simp [prepend,Program.value,Program.run]
        exact ⟨rfl,rfl⟩
      have pick : history k h first past = (first,es) := by
        have eq := seen []
        rw [List.append_nil] at eq
        rw [history,eq]
        change (first,es ++ []) = _
        rw [List.append_nil]
      have rest := ih f _ _ ts keep
      rw [List.append_assoc,List.singleton_append] at rest
      rw [produce,pick,rest,List.map_cons,play]
      simp [prepend,f,GoldWriterBatch.prepend]

def interact (pre : Program B) (x : Tape) (ts : List (Ticket B)) : Output B A :=
  execute pre k (install (hashes x) (ts.map Ticket.layer)) (ts.map Ticket.act)

theorem online (pre : Program B) (x : Tape) (ts : List (Ticket B)) :
    let h := install (hashes x) (ts.map Ticket.layer)
    let first := pre.run h
    interact k pre x ts = (first,(compile (k first) (produce k h first [] ts)).value h) := by
  intro h first
  have eq := loop k h first (k first) [] [] ts (fun _ => rfl)
  exact congrArg (first,·) eq.symm

#print axioms online
#print axioms replay
end
end No.Series.Adaptive

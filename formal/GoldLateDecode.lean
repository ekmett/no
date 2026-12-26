import GoldJournal
import GoldLateAgenda

/- A late coefficient or beta consumes one BLAKE3 stream. Derive the
   rejection chain from fresh blocks even for the quotient and rotated
   messages, whose tags are outside the legacy address parser. -/
namespace No.GoldLateDecode
open LinkedRetry GoldJournal GoldAgenda NativeRefusal FreshDraw
open NativeRaw (Blind Support)
open NativeWorld (Tape pool)
open NativeProjection (Selection)
open PrimeField (Residue)
open Encoding (Bytes)
open GoldLateAgenda (key)

variable {Ω : Type} {s : List Ω} {hashes : Ω → NativeFri.Suite}
  {p : Parameters} {sel : Selection} {fuel horizon : Nat} {msg : Bytes}
  {cache : Cache p} {keys support used : Support} {z rest : List Stage} {stage : Stage}

def challenge (fuel : Nat) (sel : Selection) (msg : Bytes) (r : Reply) :=
  (NativeFri.challenge ⟨r .blake,r .shake⟩ fuel sel.field msg).toOption

theorem read (owned : (.blake,msg) ∈ keys) (ω : Ω) :
    challenge fuel sel msg (observe hashes keys ω) =
      (NativeFri.challenge (hashes ω) fuel sel.field msg).toOption := by
  unfold challenge
  apply congrArg Except.toOption
  apply NativeFri.challenge_eq
  intro n
  simp only [observe,if_pos owned,NativeJoint.stream]

theorem fresh (raw : Words hashes sel.field msg 0 fuel s) :
    let result := fun ω => (NativeFri.challenge (hashes ω) fuel sel.field msg).toOption
    Fresh (s.filter fun ω => (result ω).isSome) (fun ω => (result ω).getD 0) (2^253) := by
  intro result
  let value := fun ω => (result ω).getD 0
  have large : 2^253 < sel.field.q := (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).1
  have cap : sel.field.q ≤ 2^254 := Nat.le_of_lt (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1
  obtain ⟨yes,no,tree,hit,fail,_⟩ := partition large cap raw value (by
    intro ω _ a h
    change NativeFri.challenge (hashes ω) fuel sel.field msg = .ok a at h
    simp [value,result,h,Except.toOption])
  change ∀ ω ∈ yes, NativeFri.challenge (hashes ω) fuel sel.field msg = .ok (value ω) at hit
  change ∀ ω ∈ no, NativeFri.challenge (hashes ω) fuel sel.field msg = .error .exhausted at fail
  obtain ⟨perm,law⟩ := tree.bound cap
  have split := perm.filter fun ω => (result ω).isSome
  have a : (yes.filter fun ω => (result ω).isSome) = yes :=
    List.filter_eq_self.mpr fun ω h => by rw [show result ω = some (value ω) from
      congrArg Except.toOption (hit ω h)]; rfl
  have b : (no.filter fun ω => (result ω).isSome) = [] :=
    List.filter_eq_nil_iff.mpr fun ω h => by simp [result,fail ω h,Except.toOption]
  rw [List.filter_append,a,b,List.append_nil] at split
  intro x
  have eq := (split.filter fun ω => @decide (value ω = x) (Classical.propDecidable _)).length_eq
  change 2^253 * Distance.count _ (fun ω => value ω = x) ≤ _
  rw [← Distance.filter_count,eq,Distance.filter_count,split.length_eq]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt large)) (law x)

def update (fuel : Nat) (sel : Selection) (msg : Bytes)
    (q : Query p (Residue sel.field) stage) (cache : Cache p) (r : Reply) :=
  match challenge fuel sel msg r with
  | none => cache
  | some a => .issued (key msg) q a :: cache

theorem decode (q : Query p (Residue sel.field) stage)
    (law : ∀ (t : List Ω) (v : Ω → Residue sel.field), Fresh t v (2^253) → q.law t v)
    (raw : Words hashes sel.field msg 0 fuel s)
    (owned : (.blake,msg) ∈ keys) (new : ∀ a ∈ cache, a.key ≠ key msg)
    (spent : z.Perm (stage::rest)) :
    Decode (observe hashes keys) keys (update fuel sel msg q cache)
      (fun r => if (challenge fuel sel msg r).isSome then rest else z) s cache z := by
  apply Decode.split fun r => (challenge fuel sel msg r).isSome
  · apply Decode.issue (key msg) q (fun r => (challenge fuel sel msg r).getD 0) owned new spent
    · simp only [Function.comp_def,read owned]
      exact law _ _ (fresh raw)
    intro a
    apply Decode.done
    intro ω mem
    obtain ⟨hit,answer⟩ := NativeRaw.member.mp mem
    have yes : (challenge fuel sel msg (observe hashes keys ω)).isSome :=
      (List.mem_filter.mp hit).2
    rw [← answer]
    cases eq : challenge fuel sel msg (observe hashes keys ω) <;> simp [eq,update] at yes ⊢
  · apply Decode.done
    intro ω mem
    have no : ¬ (challenge fuel sel msg (observe hashes keys ω)).isSome := by
      simpa using (List.mem_filter.mp mem).2
    cases eq : challenge fuel sel msg (observe hashes keys ω) <;> simp [eq,update] at no ⊢

variable {tapes : List Tape}

-- A refusal on word j only reads up to the end of that word, so the
-- same blind-prefix hypothesis applies to j+1 on the refusing branch.
private theorem blocks {j k : Nat} (allowed : (.blake,msg) ∈ support)
    (room : j+k ≤ max horizon 64)
    (base : Blind NativeWorld.hashes (pool support horizon) tapes .blake msg j) :
    Words NativeWorld.hashes sel.field msg j k tapes := by
  induction k generalizing j tapes with
  | zero => exact .endOfStream
  | succ k ih =>
    refine .read (fun ω _ => (NativeWorld.xof ω).size .blake _ _) ?_ (ih (by omega) ?_)
    · intro x
      have raw := NativeWorld.independent allowed (by omega : j < max horizon 64) base
      apply Nat.le_trans _ (raw (Encoding.little 32 x.val))
      apply Nat.mul_le_mul_left
      apply Distance.mono
      intro ω _ eq
      rw [← eq]
      let bs := NativeRaw.chunk (NativeWorld.hashes ω) .blake msg j
      have len : bs.length = 32 := by
        unfold bs
        rw [NativeWorld.word,Encoding.little_length]
      change bs = Encoding.little 32 (Fin.ofNat (2^256) (Encoding.decode bs)).val
      have lt := Encoding.decode_lt bs
      rw [len] at lt
      rw [Fin.val_ofNat,Nat.mod_eq_of_lt lt,← len,Encoding.little_decode]
    · apply base.filter (Nat.le_succ _)
      intro x y same
      have eq : (NativeWorld.hashes x).b3 msg (j*32+32) = (NativeWorld.hashes y).b3 msg (j*32+32) :=
        same .blake msg _ (.inr (by omega))
      apply Bool.eq_iff_iff.mpr
      simp [word,eq]

theorem words (prior : GoldBlind.Scoped NativeWorld.hashes (pool support horizon) tapes used)
    (allowed : (.blake,msg) ∈ support) (unseen : (.blake,msg) ∉ used)
    (limit : fuel ≤ max horizon 64) :
    Words NativeWorld.hashes sel.field msg 0 fuel tapes :=
  blocks allowed (by omega) (prior _ _ unseen)

variable {xs : List (Residue sel.field)}

theorem native_weight (prior : GoldBlind.Scoped NativeWorld.hashes (pool support horizon) tapes used)
    (allowed : (.blake,msg) ∈ support) (unseen : (.blake,msg) ∉ used)
    (limit : fuel ≤ max horizon 64)
    (new : ∀ a ∈ cache, a.key ≠ key msg) (spent : z.Perm (.weight .late::rest))
    (dom : Extraction.Domain p.late xs) (u v : Batch.Col (Residue sel.field))
    (cols : List (Batch.Col (Residue sel.field))) :
    Decode (observe NativeWorld.hashes [(.blake,msg)]) [(.blake,msg)]
      (update fuel sel msg (.weight .late xs u v cols) cache)
      (fun r => if (challenge fuel sel msg r).isSome then rest else z) tapes cache z :=
  decode _ (fun _ _ law => ⟨dom,law⟩) (words prior allowed unseen limit) (.head _) new spent

theorem native_fold (prior : GoldBlind.Scoped NativeWorld.hashes (pool support horizon) tapes used)
    (allowed : (.blake,msg) ∈ support) (unseen : (.blake,msg) ∉ used)
    (limit : fuel ≤ max horizon 64)
    (new : ∀ a ∈ cache, a.key ≠ key msg) (spent : z.Perm (.fold .late::rest))
    (v : Batch.Col (Residue sel.field)) (d : Nat)
    (room : xs.length ≤ 2*p.late) (nz : ∀ x ∈ xs, x ≠ 0)
    (sep : (Sampling.square xs).Nodup) (fit : d+3*(xs.length/6) < xs.length) :
    Decode (observe NativeWorld.hashes [(.blake,msg)]) [(.blake,msg)]
      (update fuel sel msg (.fold .late xs v d) cache)
      (fun r => if (challenge fuel sel msg r).isSome then rest else z) tapes cache z :=
  decode _ (fun _ _ law => ⟨PrimeField.checked_odd sel.passed,room,nz,sep,fit,law⟩)
    (words prior allowed unseen limit) (.head _) new spent

-- Match the issued answers to the exact weighted and fold schedules
-- certified by GoldLateAgenda.plain_sources and padded_sources.
private theorem hit {A B C : Type} {f : A → Except C B} {xs : List A} {ys : List B}
    {x : A} {y : B} (ok : xs.mapM f = .ok ys) (mem : (x,y) ∈ xs.zip ys) :
    f x = .ok y := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons u us ih =>
    rw [List.mapM_cons] at ok
    cases first : f u with
    | error => rw [first] at ok; contradiction
    | ok a =>
      rw [first] at ok
      cases tail : us.mapM f with
      | error => rw [tail] at ok; contradiction
      | ok vs =>
        rw [tail] at ok
        cases ok
        rw [List.zip_cons_cons] at mem
        rcases List.mem_cons.mp mem with same | later
        · cases same; exact first
        · exact ih tail later

theorem serialized {pin : Bytes} {t : NativeFri.Transcript sel.field}
    {msgs : List Bytes} {ws : List (Residue sel.field)} {a : Residue sel.field}
    {ω : Ω} (actual : GoldLateAgenda.Reads (hashes ω) fuel pin t msgs ws)
    (slot : (msg,a) ∈ msgs.zip ws ∨ (msg,a) ∈ (GoldLateAgenda.seeds pin t).1.zip t.betas)
    (owned : (.blake,msg) ∈ keys) (q : Query p (Residue sel.field) stage) :
    update fuel sel msg q cache (observe hashes keys ω) =
      .issued (key msg) q a :: cache := by
  have draw : NativeFri.challenge (hashes ω) fuel sel.field msg = .ok a :=
    slot.elim (hit actual.weights) (hit actual.folds)
  rw [update,read owned,draw]
  rfl

#print axioms native_weight
#print axioms native_fold
#print axioms serialized
end No.GoldLateDecode

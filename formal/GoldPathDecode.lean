import GoldJournal
import GoldEarlyAgenda

/- At first issue, a single supported stream supplies either an
   ordered path batch on either coset or one early cubic fold. -/
namespace No.GoldPathDecode
open GoldJournal GoldAgenda LinkedRetry
open NativeRaw (Support)
open Encoding (Bytes)
open GoldCubic (E)

variable {Ω F : Type} [Lean.Grind.Field F] {p : Parameters}
  {s : List Ω} {hashes : Ω → NativeFri.Suite} {keys used support : Support}
  {msg : Bytes} {cache : Cache p} {z rest : List Stage} {side : Side}
  {d horizon : Nat} {g shift : F} {pairs : List F}

def key (msg : Bytes) : Key := ⟨.blake,msg,0⟩

def paths (msg : Bytes) (d : Nat) (g shift : F) (r : Reply) :=
  LinkedDraw.reply d g shift (r .blake msg (512*4))

theorem read_paths (owned : (.blake,msg) ∈ keys) (ω : Ω) :
    paths msg d g shift (observe hashes keys ω) =
      LinkedDraw.reply d g shift ((hashes ω).b3 msg (512*4)) := by
  simp only [paths,observe,if_pos owned,NativeJoint.stream]

theorem decode (owned : (.blake,msg) ∈ keys)
    (new : ∀ a ∈ cache, Draw.key a ≠ key msg) (spent : z.Perm (.paths side::rest))
    (t : Sampling.Transcript F) (v : Batch.Col F)
    (width : d ≤ 32) (points : pairs = Coset.points (2^d) g shift) (sep : pairs.Nodup)
    (block : LinkedDraw.Block s (fun ω => (hashes ω).b3 msg (512*4))) :
    Decode (observe hashes keys) keys
      (fun r => .issued (key msg) (.paths side pairs t v) (paths msg d g shift r) :: cache)
      (fun _ => rest) s cache z := by
  apply Decode.issue (key msg) (.paths side pairs t v) (paths msg d g shift) owned new spent
  · rw [show paths msg d g shift ∘ observe hashes keys =
        (fun ω => LinkedDraw.reply d g shift ((hashes ω).b3 msg (512*4))) from
      funext (read_paths owned)]
    exact (block.paths width points sep).law side t v
  intro a
  apply Decode.done
  intro ω mem
  rw [← (NativeRaw.member.mp mem).2]
  exact ⟨rfl,rfl⟩

def beta (msg : Bytes) (r : Reply) :=
  GoldSampler.challenge (r .blake msg (8*256))

theorem read_beta (owned : (.blake,msg) ∈ keys) (ω : Ω) :
    beta msg (observe hashes keys ω) = GoldSampler.challenge ((hashes ω).b3 msg (8*256)) := by
  simp only [beta,observe,if_pos owned,NativeJoint.stream]

def update (msg : Bytes) (xs : List E) (v : Batch.Col E) (d : Nat)
    (cache : Cache p) (r : Reply) : Cache p :=
  match beta msg r with
  | none => cache
  | some a => .issued (key msg) (.fold .early xs v d) a :: cache

-- Refused streams are fully exposed. Their branches retain the
-- unused fold token and append no scalar to the typed cache.
theorem fold {xs : List E} (owned : (.blake,msg) ∈ keys)
    (new : ∀ a ∈ cache, Draw.key a ≠ key msg) (spent : z.Perm (.fold .early::rest))
    (den : p.N = Goldilocks.p^3) (v : Batch.Col E) (d : Nat)
    (room : xs.length ≤ 2*p.early) (nz : ∀ x ∈ xs, x ≠ 0)
    (unique : (Sampling.square xs).Nodup) (fit : d+3*(xs.length/6) < xs.length)
    (law : GoldSampler.Uniform s (fun ω => (hashes ω).b3 msg (8*256)) 256) :
    Decode (observe hashes keys) keys (update msg xs v d cache)
      (fun r => if (beta msg r).isSome then rest else z) s cache z := by
  apply Decode.split (fun r => (beta msg r).isSome)
  · apply Decode.issue (key msg) (.fold .early xs v d)
      (fun r => (beta msg r).getD 0) owned new spent
    · simp only [Function.comp_def,read_beta owned]
      exact law.fold den v d room nz unique fit
    intro a
    apply Decode.done
    intro ω mem
    obtain ⟨hit,answer⟩ := NativeRaw.member.mp mem
    have yes : (beta msg (observe hashes keys ω)).isSome := (List.mem_filter.mp hit).2
    rw [← answer]
    cases eq : beta msg (observe hashes keys ω) <;> simp [eq,update] at yes ⊢
  · apply Decode.done
    intro ω mem
    have no : ¬ (beta msg (observe hashes keys ω)).isSome := by
      simpa using (List.mem_filter.mp mem).2
    cases eq : beta msg (observe hashes keys ω) <;> simp [eq,update] at no ⊢

open NativeWorld (Tape pool)
variable {tapes : List Tape}

set_option exponentiation.threshold 2048 in
theorem native_paths
    (prior : GoldBlind.Scoped NativeWorld.hashes (pool support horizon) tapes used)
    (allowed : (.blake,msg) ∈ support) (unseen : (.blake,msg) ∉ used)
    (bound : 512*4 ≤ horizon*32) (owned : (.blake,msg) ∈ keys)
    (new : ∀ a ∈ cache, Draw.key a ≠ key msg) (spent : z.Perm (.paths side::rest))
    (t : Sampling.Transcript F) (v : Batch.Col F)
    (width : d ≤ 32) (points : pairs = Coset.points (2^d) g shift) (sep : pairs.Nodup) :
    Decode (observe NativeWorld.hashes keys) keys
      (fun r => .issued (key msg) (.paths side pairs t v) (paths msg d g shift r) :: cache)
      (fun _ => rest) tapes cache z :=
  decode owned new spent t v width points sep
    ⟨fun ω _ => (NativeWorld.xof ω).size .blake _ _,prior.uniform allowed unseen bound⟩

theorem native_fold {xs : List E}
    (prior : GoldBlind.Scoped NativeWorld.hashes (pool support horizon) tapes used)
    (allowed : (.blake,msg) ∈ support) (unseen : (.blake,msg) ∉ used)
    (bound : 8*256 ≤ horizon*32) (owned : (.blake,msg) ∈ keys)
    (new : ∀ a ∈ cache, Draw.key a ≠ key msg) (spent : z.Perm (.fold .early::rest))
    (den : p.N = Goldilocks.p^3) (v : Batch.Col E) (d : Nat)
    (room : xs.length ≤ 2*p.early) (nz : ∀ x ∈ xs, x ≠ 0)
    (unique : (Sampling.square xs).Nodup) (fit : d+3*(xs.length/6) < xs.length) :
    Decode (observe NativeWorld.hashes keys) keys (update msg xs v d cache)
      (fun r => if (beta msg r).isSome then rest else z) tapes cache z :=
  fold owned new spent den v d room nz unique fit (GoldSampler.native allowed bound (prior _ _ unseen))

#print axioms read_paths
#print axioms decode
#print axioms read_beta
#print axioms fold
#print axioms native_paths
#print axioms native_fold
end No.GoldPathDecode

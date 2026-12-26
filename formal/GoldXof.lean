import GoldCounts
import LinkedDraw
import NativeWorld

/- One supported XOF input on a history which has not examined this
   stream. The history can use other streams. A failed prefix takes
   the refusal branch before the verifier issues a scalar request. -/
namespace No.GoldSampler
open Classical Encoding FreshDraw
open Goldilocks (p)
open GoldCubic (E)
noncomputable section

-- Additional bytes can complete an unfinished word but cannot
-- change any complete word, or any already returned challenge.
theorem suffix (bs tail : Bytes) : results (words bs) <+: results (words (bs ++ tail)) := by
  have step (n m : Nat) (size : n*8 ≤ bs.length) (le : n ≤ m) :
      chunks n bs <+: chunks m (bs ++ tail) := by
    induction n generalizing m bs with
    | zero => simp [chunks]
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [chunks,chunks,List.take_append_of_le_length (by omega),
          List.drop_append_of_le_length (by omega),List.cons_prefix_cons]
        exact ⟨rfl,ih _ _ (by rw [List.length_drop]; omega) (by omega)⟩
  have earlier : words bs <+: words (bs ++ tail) :=
    step _ _ (Nat.div_mul_le_self ..) (Nat.div_le_div_right (by simp))
  exact (triples_prefix ..).mpr (((triples_prefix ..).mp List.prefix_rfl).trans
    (earlier.filterMap sample))

theorem extend {n : Nat} {xs : List E} {bs : Bytes} (done : challenges n bs = some xs)
    (tail : Bytes) : challenges n (bs ++ tail) = some xs := by
  unfold challenges at *
  dsimp only at *
  split at done
  · rename_i enough
    have later := suffix bs tail
    rw [if_pos (Nat.le_trans enough later.length_le)]
    obtain ⟨rest,eq⟩ := later
    rwa [← eq,List.take_append_of_le_length enough]
  · contradiction

variable {Ω : Type} {s : List Ω} {bs : Ω → Bytes} {fuel : Nat}

theorem native {support : NativeRaw.Support} {horizon : Nat} {m : Bytes}
    {history : List NativeWorld.Tape} (allowed : (.blake,m) ∈ support)
    (room : 8*fuel ≤ horizon*32)
    (blind : NativeRaw.Blind NativeWorld.hashes (NativeWorld.pool support horizon)
      history .blake m 0) :
    Uniform history (fun ω => (NativeWorld.hashes ω).b3 m (8*fuel)) fuel :=
  ⟨fun ω _ => (NativeWorld.xof ω).size .blake _ _,NativeWorld.uniform allowed room blind⟩

def history (s : List Ω) (bs : Ω → Bytes) (past : List E) (n : Nat) :=
  s.filter fun ω => decide (reached past n (bs ω))

private theorem fiber (s : List Ω) (bs : Ω → Bytes) (past : List E) (n : Nat) (a : E) :
    (history s bs past (n+1)).filter (fun ω => @decide (next past (bs ω) = a) (Classical.propDecidable _)) =
      history s bs (past ++ [a]) n := by
  rw [history,history,List.filter_filter]
  apply List.filter_congr
  intro ω _
  apply Bool.eq_iff_iff.mpr
  simp [issued,and_comm]

-- All the remaining values are fresh in order, conditional on the
-- already used answers and on success of the requested vector.
theorem Uniform.series (law : Uniform s bs fuel) (past : List E) (n : Nat) :
    Series (p^3) n (history s bs past n) (fun ω =>
      ((challenges (past.length+n) (bs ω)).getD []).drop past.length) := by
  induction n generalizing past with
  | zero =>
    intro ω _
    simp only [challenges,Nat.add_zero]
    split <;> simp
  | succ n ih =>
    let tail := fun ω =>
      ((challenges (past.length+(n+1)) (bs ω)).getD []).drop (past.length+1)
    refine ⟨next past ∘ bs,tail,?_,law.fresh_next _ _,?_⟩
    · intro ω mem
      obtain ⟨ys,got,len,_,atPos⟩ := returned (past:=past) (more:=n) (s:=s) (bs:=bs) mem
      simp only [tail,Function.comp_apply,got,Option.getD_some]
      rw [List.drop_eq_getElem_cons (by omega : past.length < ys.length)]
      rw [List.getElem?_eq_getElem (by omega : past.length < ys.length)] at atPos
      rw [Option.some.inj atPos]
    · intro a
      simp only [Function.comp_apply,fiber]
      simpa only [List.length_append,List.length_singleton,tail,
        show past.length+1+n = past.length+(n+1) by omega] using ih (past ++ [a])

theorem Uniform.vector (law : Uniform s bs fuel) (n : Nat) :
    Series (p^3) n (s.filter fun ω => (challenges n (bs ω)).isSome)
      (fun ω => (challenges n (bs ω)).getD []) := by
  simpa [history,starts] using law.series [] n

theorem Uniform.scalar (law : Uniform s bs fuel) :
    Fresh (s.filter fun ω => (challenge (bs ω)).isSome)
      (fun ω => (challenge (bs ω)).getD 0) (p^3) := by
  have head (b : Bytes) : next [] b = (challenge b).getD 0 := by
    unfold next challenge
    cases results (words b) <;> rfl
  simpa [branch,starts,one,Function.comp_def,head] using law.fresh_next [] 0

-- A refusal has no field value. Split it off before recording or
-- charging successful early requests in the chronological cache.
theorem Uniform.split (law : Uniform s bs fuel) (n : Nat) :
    ∃ good bad, s.Perm (good ++ bad) ∧
      (∀ ω ∈ good, (challenges n (bs ω)).isSome) ∧
      (∀ ω ∈ bad, challenges n (bs ω) = none) ∧
      Series (p^3) n good (fun ω => (challenges n (bs ω)).getD []) := by
  let ok := fun ω => (challenges n (bs ω)).isSome
  refine ⟨_,_,(List.filter_append_perm ok s).symm,?_,?_,law.vector n⟩
  · exact fun _ h => (List.mem_filter.mp h).2
  · intro ω h
    simpa [ok] using (List.mem_filter.mp h).2

open LinkedRetry

theorem Uniform.weight (law : Uniform s bs fuel) {params : Parameters} (den : params.N = p^3)
    (past : List E) (more : Nat) {xs : List E}
    (dom : Extraction.Domain (params.rows .early) xs) (u v : Batch.Col E) (rest : List (Batch.Col E)) :
    (Query.weight (p:=params) .early xs u v rest).law
      (branch s bs past more) (next past ∘ bs) := by
  refine ⟨dom,?_⟩
  rw [Parameters.draw,den]
  exact law.fresh_next past more

theorem Uniform.fold (law : Uniform s bs fuel) {params : Parameters} (den : params.N = p^3)
    {xs : List E} (v : Batch.Col E) (d : Nat)
    (room : xs.length ≤ 2*params.rows .early) (nz : ∀ x ∈ xs, x ≠ 0)
    (unique : (Sampling.square xs).Nodup) (fit : d+3*(xs.length/6) < xs.length) :
    (Query.fold (p:=params) .early xs v d).law
      (s.filter fun ω => (challenge (bs ω)).isSome) (fun ω => (challenge (bs ω)).getD 0) := by
  refine ⟨GoldCubic.odd,room,nz,unique,fit,?_⟩
  rw [Parameters.draw,den]
  exact law.scalar

#print axioms native
#print axioms extend
#print axioms Uniform.vector
#print axioms Uniform.split
#print axioms Uniform.weight
#print axioms Uniform.fold
end
end No.GoldSampler

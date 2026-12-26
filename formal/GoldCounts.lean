import GoldSampler
import FreshExact

/- Finite rejection counts. Every fixed successful coefficient list
   of the requested length has the same number of preimages. Words
   following the requested prefix are unrestricted. -/
namespace No.GoldSampler
open Classical Distance Encoding
open Goldilocks (p F)
open GoldCubic (E)
noncomputable section

abbrev R := 2^64-p

private def keep (i : Fin p) : Word := ⟨i.val,Nat.lt_trans i.isLt (by decide)⟩
private def skip (i : Fin R) : Word := ⟨p+i.val,by have := i.isLt; unfold R at this; omega⟩

private theorem spec (n : Nat) : ∃ xs : List (Fin n),
    xs.length = n ∧ xs.Nodup ∧ ∀ a, a ∈ xs := by
  refine ⟨List.finRange n,List.length_finRange,?_,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp [Fin.ext_iff,Nat.ne_of_lt lt]
  · intro a
    exact List.mem_iff_getElem.mpr
      ⟨a.val,by simp,by rw [List.getElem_finRange]; rfl⟩

private def all (n) := (spec n).choose

private def alphabet := (all p).map keep ++ (all R).map skip

private theorem width : alphabet.length = 2^64 := by
  simp only [alphabet,List.length_append,List.length_map,all,(spec _).choose_spec.1]
  decide

private theorem letters (w : Word) : w ∈ alphabet := by
  rw [alphabet,List.mem_append]
  by_cases ok : w.val < p
  · exact .inl (List.mem_map.mpr ⟨⟨_,ok⟩,(spec _).choose_spec.2.2 _,rfl⟩)
  · have bound : w.val - p < R := by unfold R; have := w.isLt; omega
    exact .inr (List.mem_map.mpr ⟨⟨_,bound⟩,(spec _).choose_spec.2.2 _,
      Fin.ext (show p + (w.val - p) = w.val by omega)⟩)

def source (n : Nat) := Sampling.draws alphabet n

theorem source_length (n : Nat) : (source n).length = (2^64)^n := by
  rw [source,Sampling.total,width]

theorem source_mem (ws : List Word) : ws ∈ source ws.length := by
  induction ws with
  | nil => simp [source,Sampling.draws]
  | cons x xs ih =>
    exact List.mem_flatMap.mpr ⟨x,letters x,List.mem_map.mpr ⟨xs,ih,rfl⟩⟩

private theorem kept (a : Fin p) : sample (keep a) = some (show F from a) := by
  rw [sample,dif_pos (show (keep a).val < p from a.isLt)]
  rfl

private theorem skipped (i : Fin R) : sample (skip i) = none := by
  rw [sample,dif_neg (by simp [skip])]

private theorem hit (x : F) : count (all p) (fun i => x = (show F from i)) = 1 := by
  apply Nat.le_antisymm (Distance.unique (spec p).choose_spec.2.1 (fun _ _ _ _ a b => a.symm.trans b))
  rw [← filter_count]
  exact List.length_pos_of_mem (List.mem_filter.mpr
    ⟨(spec p).choose_spec.2.2 (show Fin p from x),by simp⟩)

private theorem heads {A : Type} (as : List A) (tails : List (List Word)) (f : A → Word)
    (test : List Word → Prop) (yes : A → Prop) (k : Nat)
    (same : ∀ a, count tails (fun ws => test (f a::ws)) = if yes a then k else 0) :
    count ((as.map f).flatMap (fun w => tails.map (w::·))) test = count as yes * k := by
  induction as with
  | nil => simp [count,total]
  | cons a as ih =>
    rw [List.map_cons,List.flatMap_cons,Proximity.count_append,Proximity.count_map,
      same,ih,Distance.cons,Nat.add_mul]
    split <;> simp

private theorem all_count {A : Type} (xs : List A) : count xs (fun _ => True) = xs.length := by
  rw [← filter_count,List.filter_eq_self.mpr (by simp)]

-- Count completions of one prescribed prefix. A failed word gives
-- R choices without advancing the prefix. A completed prefix has a
-- full alphabet of choices for every remaining word.
def ways : Nat → Nat → Nat
  | n, 0 => (2^64)^n
  | 0, _+1 => 0
  | n+1, m+1 => ways n m + R * ways n (m+1)

def accepts (xs : List F) (more : Nat) (ws : List Word) :=
  xs <+: coefficients ws ∧ xs.length + more ≤ (coefficients ws).length

theorem count_accepts (n more : Nat) (xs : List F) :
    count (source n) (accepts xs more) = p^more * ways n (xs.length+more) := by
  induction n generalizing more xs with
  | zero =>
    rcases xs with _|⟨x,xs⟩ <;> cases more <;>
      simp [source,Sampling.draws,count,total,accepts,coefficients,ways,Nat.succ_add]
  | succ n ih =>
    by_cases empty : xs = [] ∧ more = 0
    · obtain ⟨rfl,rfl⟩ := empty
      rw [show accepts [] 0 = (fun _ => True) by funext; simp [accepts],
        all_count,source_length]
      simp [ways]
    change count (alphabet.flatMap (fun w => (source n).map (w::·))) _ = _
    rw [alphabet,List.flatMap_append,Proximity.count_append]
    have skipCount := heads (all R) (source n) skip (accepts xs more) (fun _ => True)
        (p^more * ways n (xs.length+more)) (by
      intro a
      have same : (fun ws => accepts xs more (skip a::ws)) = accepts xs more := by
        funext ws; simp [accepts,coefficients,skipped]
      rw [same,if_pos trivial,ih])
    rw [skipCount,all_count,show (all R).length = R from (spec R).choose_spec.1]
    cases xs with
    | nil =>
      cases more with
      | zero => simp at empty
      | succ k =>
        have takeCount := heads (all p) (source n) keep (accepts [] (k+1)) (fun _ => True)
            (p^k * ways n k) (by
          intro a
          have same : (fun ws => accepts [] (k+1) (keep a::ws)) = accepts [] k := by
            funext ws; simp [accepts,coefficients,kept]
          rw [same,ih,if_pos trivial]; simp)
        rw [takeCount,all_count,show (all p).length = p from (spec p).choose_spec.1]
        rw [List.length_nil,Nat.zero_add,ways,Nat.mul_add,Nat.pow_succ']
        ac_rfl
    | cons x xs =>
      have takeCount := heads (all p) (source n) keep (accepts (x::xs) more)
          (fun i => x = (show F from i)) (p^more * ways n (xs.length+more)) (by
        intro a
        split
        · rename_i eq
          have same : (fun ws => accepts (x::xs) more (keep a::ws)) = accepts xs more := by
            funext ws
            simp [accepts,coefficients,kept,List.cons_prefix_cons,eq,Nat.succ_add]
          rw [same,ih]
        · rename_i ne
          apply count_zero
          intro ws _
          simp [accepts,coefficients,kept,List.cons_prefix_cons,ne])
      rw [takeCount,hit,Nat.one_mul,List.length_cons,Nat.succ_add,ways,Nat.mul_add]
      ac_rfl

-- A previously returned sequence is fixed. The next 'more' triples
-- must exist but their values are unconstrained.
def reached (past : List E) (more : Nat) (bs : Bytes) :=
  past <+: results (words bs) ∧ past.length + more ≤ (results (words bs)).length

private theorem reached_iff (past : List E) (more : Nat) :
    reached past more = accepts (flatten past) (3*more) ∘ words := by
  funext bs
  simp only [reached,accepts,results,Function.comp_apply,triples_prefix,triples_length,
    flatten_length]
  apply propext; apply and_congr_right; intro _
  omega

variable {Ω : Type} {fuel : Nat} {s : List Ω} {bs : Ω → Bytes}

structure Uniform (s : List Ω) (bs : Ω → Bytes) (fuel : Nat) : Prop where
  size : ∀ ω ∈ s, (bs ω).length = 8*fuel
  fresh : FreshDraw.Fresh s bs (256^(8*fuel))

theorem Uniform.words_law (law : Uniform s bs fuel) :
    FreshDraw.Fresh s (words ∘ bs) (source fuel).length := by
  intro ws
  rw [source_length,show (2^64)^fuel = 256^(8*fuel) by rw [Nat.pow_mul]]
  refine Nat.le_trans ?_ (law.fresh (ws.flatMap fun w => little 8 w.val))
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro ω mem rfl
  simp only [Function.comp_apply,words,law.size ω mem,Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  exact (restore _ _ (law.size ω mem)).symm

theorem Uniform.count (law : Uniform s bs fuel) (past : List E) (more : Nat) :
    (2^64)^fuel * Distance.count s (reached past more ∘ bs) =
      s.length * (p^(3*more) * ways fuel (3*past.length+3*more)) := by
  have inside (ω) (mem : ω ∈ s) : (words ∘ bs) ω ∈ source fuel := by
    have len : (words (bs ω)).length = fuel := by
      rw [words,length,law.size ω mem,Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
    exact len ▸ source_mem (words (bs ω))
  have same := FreshDraw.supported law.words_law inside (accepts (flatten past) (3*more))
  rw [source_length,count_accepts,flatten_length] at same
  rw [reached_iff]
  exact same

def next (past : List E) (bs : Bytes) : E := (results (words bs))[past.length]?.getD 0

def branch (s : List Ω) (bs : Ω → Bytes) (past : List E) (more : Nat) :=
  s.filter fun ω => decide (reached past (more+1) (bs ω))

private theorem extend (past ys : List E) (a : E) :
    past ++ [a] <+: ys ↔ past <+: ys ∧ ys[past.length]? = some a := by
  induction past generalizing ys with
  | nil => cases ys <;> simp [List.cons_prefix_cons,eq_comm]
  | cons x xs ih =>
    cases ys <;> simp [List.cons_prefix_cons,ih,and_assoc]

theorem issued (past : List E) (more : Nat) (data : Bytes) (a : E) :
    reached (past ++ [a]) more data ↔
      reached past (more+1) data ∧ next past data = a := by
  unfold reached next
  rw [extend,List.length_append,List.length_singleton]
  by_cases live : past.length < (results (words data)).length
  · rw [List.getElem?_eq_getElem live]
    simp only [Option.some.injEq,Option.getD_some]
    grind
  · grind

private theorem count_next (s : List Ω) (bs : Ω → Bytes) (past : List E) (more : Nat) (a : E) :
    Distance.count (branch s bs past more) (fun ω => next past (bs ω) = a) =
      Distance.count s (reached (past ++ [a]) more ∘ bs) := by
  rw [← Distance.filter_count,← Distance.filter_count,branch,List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro ω _
  apply Bool.eq_iff_iff.mpr
  simp [issued,and_comm]

theorem Uniform.fresh_next (law : Uniform s bs fuel) (past : List E) (more : Nat) :
    FreshDraw.Fresh (branch s bs past more) (next past ∘ bs) (p^3) := by
  intro a
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2^64) (n:=fuel))
  change _ * (p^3 * Distance.count _ (fun ω => next past (bs ω) = a)) ≤ _
  rw [count_next,Nat.mul_left_comm,law.count]
  change _ ≤ _ * (s.filter fun ω => decide ((reached past (more+1) ∘ bs) ω)).length
  rw [Distance.filter_count,law.count,List.length_append,List.length_singleton,
    Nat.mul_succ 3 more,Nat.mul_succ 3 past.length,Nat.pow_add]
  rw [show 3*past.length + 3 + 3*more = 3*past.length + (3*more + 3) by omega]
  exact Nat.le_of_eq (by ac_rfl)

-- The branch conditions on success and exactly the answers already
-- used. No value of the remaining triples is inspected.
theorem returned {ω : Ω} {past : List E} {more : Nat}
    (hit : ω ∈ branch s bs past more) :
    ∃ ys, challenges (past.length + (more+1)) (bs ω) = some ys ∧
      ys.length = past.length + (more+1) ∧ ys.take past.length = past ∧
      ys[past.length]? = some (next past (bs ω)) := by
  obtain ⟨pref,len⟩ := of_decide_eq_true (List.mem_filter.mp hit).2
  have live : past.length < (results (words (bs ω))).length := by omega
  refine ⟨(results (words (bs ω))).take (past.length + (more+1)),?_,?_,?_,?_⟩
  · simp only [challenges,if_pos len]
  · rw [List.length_take,Nat.min_eq_left len]
  · rw [List.take_take,Nat.min_eq_left (by omega)]
    exact (List.prefix_iff_eq_take.mp pref).symm
  · simp [next,live,show past.length < past.length + (more+1) by omega]

theorem starts (n : Nat) (b : Bytes) :
    reached [] n b ↔ (challenges n b).isSome := by
  simp [reached,challenges]

theorem Uniform.exhausted (law : Uniform s bs fuel) (n : Nat) :
    (2^64)^fuel * Distance.count s (fun ω => challenges n (bs ω) = none) +
      s.length * (p^(3*n) * ways fuel (3*n)) = (2^64)^fuel * s.length := by
  have done := law.count [] n
  simp only [List.length_nil,Nat.mul_zero,Nat.zero_add] at done
  rw [← done,← Nat.mul_add,Nat.add_comm]
  have same : (fun ω => challenges n (bs ω) = none) = fun ω => ¬(reached [] n ∘ bs) ω := by
    funext ω; simp [starts]
  rw [same,Distance.complement]

#print axioms count_accepts
#print axioms Uniform.count
#print axioms Uniform.fresh_next
#print axioms returned
#print axioms Uniform.exhausted
end
end No.GoldSampler

import Coset
import MerkleBatch
import SingleRun

/- Arithmetic checks after batch authentication in field/fri.rs and
   field/composition.rs. The executable reader only sees the challenges,
   terminal constant and finite maps of opened cells. -/
namespace No.CheckedPaths
open Sampling Extraction Merkle.Batch

abbrev Rows (A : Type) := List (Nat × A)

def Matches {A : Type} (ids : List Nat) (rows : Rows A) (row : Nat → A) :=
  ∀ i ∈ ids, rows.lookup i = some (row i)

theorem Matches.recovered {A H : Type} {h : Digests A H} {row : Nat → A}
    {k ids rows path rest} (bound : Bound h row k ids rows path)
    (ok : recover h k ids rows path = some (Merkle.root h (segment row 0 k),rest)) :
    Matches ids ((ordered ids).zip rows) row :=
  fun _ hit => recover_lookup bound ok hit

inductive Openings (F : Type) where
  | last (terminal : F)
  | step (rows : Rows F) (beta : F) (tail : Openings F)

variable {F : Type}

def depth : Openings F → Nat
  | .last _ => 0
  | .step _ _ tail => depth tail + 1

def cell (i : Nat) : Openings F → Option F
  | .last c => some c
  | .step rows _ _ => rows.lookup i

variable [Lean.Grind.Field F]

-- An authentication premise only for the requested rows of each layer.
-- In particular there is no assumption relating parent and child values.
inductive Auth (ids : List Nat) : F → F → Transcript F → Openings F → Prop where
  | last {g s c} : Auth ids g s (.constant c) (.last c)
  | step {g s v b t p rows} :
      Matches (paired (depth p+1) ids) rows (fun i => v (s*g^i)) →
      Auth ids (g*g) (s*s) t p →
      Auth ids g s (.step v b t) (.step rows b p)

variable [DecidableEq F]

-- Check expected[i] against the next map directly, including upper-half
-- child indices. Only the final map is replaced by a single scalar.
def foldAt (g s beta : F) (m : Nat) (rows : Rows F) (p : Openings F) (i : Nat) : Bool :=
  match rows.lookup i, rows.lookup (i+m), cell i p with
  | some a, some b, some c => decide (Fri.pair beta (s*g^i) a b = c)
  | _, _, _ => false

def layers (ids : List Nat) (g s : F) : Openings F → Bool
  | .last _ => true
  | .step rows beta p =>
    let m := 2^(depth p+1)
    (ordered (ids.map (· % m))).reverse.all (foldAt g s beta m rows p) &&
      layers ids (g*g) (s*s) p

-- Use direct field powers and division in place of cached fourth
-- powers and batch inversion. Weights are in (plain, shifted, divided)
-- order for each of the five slots.
def compose (n : Nat) (u : F) (claim : Slot → F) (weights : List F)
    (x : F) (row : Air.Row F) :=
  let terms := slots.flatMap fun j =>
    let v := column (fun _ => row) j x
    [v, x^n*v, (v-claim j)/(x-u)]
  (terms.zip weights).foldl (fun acc p => acc + p.2*p.1) (Air.constraint row / (x^n-1))

def check (ids : List Nat) (g s : F) (p : Openings F) (table : Rows (Air.Row F))
    (n : Nat) (u : F) (claim : Slot → F) (weights : List F) : Bool :=
  decide (2^depth p = 2*n ∧ weights.length = 15) &&
  layers ids g s p &&
  (ordered (paired (depth p) ids)).all fun i =>
    match cell i p, table.lookup i with
    | some c, some r => decide (c = compose n u claim weights (s*g^i) r)
    | _, _ => false

variable {ids : List Nat} {g s : F} {p : Openings F} {t : Transcript F}

omit [DecidableEq F] in
theorem Auth.rate (h : Auth ids g s t p) : bound t + 1 = 2^depth p := by
  induction h with
  | last => rfl
  | step _ _ ih => rw [bound,depth,Nat.pow_succ,← ih]; omega

omit [DecidableEq F] in
theorem Auth.read (h : Auth ids g s t p) {i : Nat} (hit : i ∈ paired (depth p) ids) :
    cell i p = some (values t (s*g^i)) := by
  cases h with
  | last => rfl
  | step rows _ => exact rows i hit

-- Child width is half the parent width. Reducing to that width
-- selects either the low member of a child pair or its high member.
private theorem child {i k : Nat} (hit : i ∈ ids) :
    i % (2*2^k) ∈ paired k ids := by
  apply List.mem_flatMap.mpr
  refine ⟨i,hit,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  have small : i%(2*2^k)%2^k = i%2^k := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)
  have lt := Nat.mod_lt i (show 0 < 2*2^k by have := Nat.two_pow_pos k; omega)
  by_cases low : i%(2*2^k) < 2^k
  · exact Or.inl ((Nat.mod_eq_of_lt low).symm.trans small)
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt low),Nat.mod_eq_of_lt (by omega)] at small
    exact Or.inr (by omega)

private theorem layers_iff (h : Auth ids g s t p) :
    layers ids g s p = true ↔ ∀ i ∈ ids, Coset.indexed g s i t := by
  induction h with
  | last => simp [layers,Coset.indexed]
  | @step g s v b t p rows here tail ih =>
    let m := 2*(bound t+1)
    have size : 2^(depth p+1) = m := by rw [Nat.pow_succ',← tail.rate]
    rw [layers,Bool.and_eq_true,ih,size]
    simp only [List.all_eq_true,List.mem_reverse,mem_ordered,List.mem_map,
      forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
    have eq (i : Nat) (hit : i ∈ ids) :
        foldAt g s b m rows p (i%m) = true ↔
        Fri.pair b (s*g^(i%m)) (v (s*g^(i%m))) (v (s*g^(m+i%m))) =
          values t ((s*g^(i%m))*(s*g^(i%m))) := by
      have both : i%m ∈ paired (depth p+1) ids ∧ i%m+m ∈ paired (depth p+1) ids := by
        rw [← size]
        exact ⟨List.mem_flatMap.mpr ⟨i,hit,by simp⟩,List.mem_flatMap.mpr ⟨i,hit,by simp⟩⟩
      have next : i%m ∈ paired (depth p) ids := by
        rw [show m = 2*2^depth p by rw [← size,Nat.pow_succ']]
        exact child hit
      rw [foldAt,here _ both.1,here _ both.2,tail.read next]
      simp only [decide_eq_true_eq,Nat.add_comm (i%m) m,Coset.product_power]
      grind
    constructor
    · rintro ⟨checks,rest⟩ i hit
      exact ⟨(eq i hit).mp (checks i hit),rest i hit⟩
    · intro all
      exact ⟨fun i hit => (eq i hit).mpr (all i hit).1,fun i hit => (all i hit).2⟩

variable {n : Nat} {u : F} {claim : Slot → F} {table : Rows (Air.Row F)}
    {a : F → Air.Row F} {ws : List (Batch.Col F × F)}

omit [DecidableEq F] in
private theorem compose_eq (cols : ws.map Prod.fst = components n u a claim) (x : F) :
    compose n u claim (ws.map Prod.snd) x (a x) = Batch.sum (quotient n a) ws x := by
  have same : (ws.map Prod.fst).map (· x) = slots.flatMap fun j =>
      let v := column (fun _ => a x) j x
      [v, x^n*v, (v-claim j)/(x-u)] := by
    rw [cols,components,List.map_flatMap]
    congr 1
    funext j
    cases j <;> rfl
  unfold compose
  rw [← same]
  rw [show Air.constraint (a x) / (x^n-1) = quotient n a x from rfl]
  generalize quotient n a = base
  clear same cols
  induction ws generalizing base with
  | nil => rfl
  | cons z ws ih => exact ih (Batch.mix base z.1 z.2)

/-- A query can be repeated and maps can be in any order. Once their
    requested entries are authenticated, the arithmetic verdict is
    exactly the conjunction over the original masked indices. -/
theorem check_iff (auth : Auth ids g s t p)
    (trace : Matches (paired (depth p) ids) table (fun i => a (s*g^i)))
    (rate : bound t + 1 = 2*n) (cert : g^(2*n) = -1)
    (masked : ∀ i ∈ ids, i < 2*n)
    (cols : ws.map Prod.fst = components n u a claim) :
    check ids g s p table n u claim (ws.map Prod.snd) = true ↔
      ∀ i ∈ ids, Combined.Checked t (Batch.sum (quotient n a) ws) (s*g^i) := by
  have len : (ws.map Prod.snd).length = 15 := by
    rw [List.length_map,← List.length_map (f:=Prod.fst),cols]
    rfl
  have width := auth.rate.symm.trans rate
  have tests (i : Nat) (hit : i ∈ ids) :
      Coset.indexed g s i t ↔ accepts t (s*g^i) := by
    rw [Coset.indexed_iff (by rw [rate]; exact cert),rate,Nat.mod_eq_of_lt (masked i hit)]
  have both (i : Nat) (hit : i ∈ ids) :
      i ∈ paired (depth p) ids ∧ 2*n+i ∈ paired (depth p) ids := by
    have low := masked i hit
    constructor <;> apply List.mem_flatMap.mpr <;> exact ⟨i,hit,by
      simp [width,Nat.mod_eq_of_lt low,Nat.add_comm]⟩
  simp only [check,width,len,and_self,decide_true,Bool.true_and,Bool.and_eq_true,layers_iff auth,
    List.all_eq_true,mem_ordered]
  constructor
  · rintro ⟨folds,checks⟩ i hit
    have read (j : Nat) (hj : j ∈ paired (depth p) ids) :
        values t (s*g^j) = Batch.sum (quotient n a) ws (s*g^j) := by
      simpa only [auth.read hj,trace j hj,compose_eq cols,decide_eq_true_eq] using checks j hj
    have right := read _ (both i hit).2
    rw [Coset.paired_index cert] at right
    exact ⟨(tests i hit).mp (folds i hit),read i (both i hit).1,right⟩
  · intro all
    refine ⟨fun i hit => (tests i hit).mpr (all i hit).1,?_⟩
    intro j hj
    rw [auth.read hj,trace j hj]
    simp only [compose_eq cols,decide_eq_true_eq]
    obtain ⟨i,hit,side⟩ := List.mem_flatMap.mp hj
    simp only [width,Nat.mod_eq_of_lt (masked i hit),List.mem_cons,List.not_mem_nil,
      or_false] at side
    rcases side with rfl | rfl
    · exact (all _ hit).2.1
    · rw [Nat.add_comm i,Coset.paired_index cert]
      exact (all i hit).2.2

theorem verdict (auth : Auth ids g s t p)
    (trace : Matches (paired (depth p) ids) table (fun i => a (s*g^i)))
    (rate : bound t + 1 = 2*n) (cert : g^(2*n) = -1)
    (masked : ∀ i ∈ ids, i < 2*n)
    (cols : ws.map Prod.fst = components n u a claim) :
    check ids g s p table n u claim (ws.map Prod.snd) =
      (ids.map fun i => s*g^i).all (SingleRun.passes t (Batch.sum (quotient n a) ws)) := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff auth trace rate cert masked cols]
  simp [List.all_eq_true,SingleRun.passes]

-- A repeated draw, a collision at the second layer and unsorted maps.
-- With beta = x = 4 in round two, changing the high child only
-- affects the parent equality. Rat tests need no coset certificate.
private def exercise (high endpoint sign : Rat) :=
  let p := Openings.step [(7,7),(3,7),(1,7),(5,7)] 2
    (.step [(3,high),(1,7)] 4 (.last endpoint))
  let row := fun v => (⟨v,0,0,0,0⟩ : Air.Row Rat)
  check [3,1,3] 1 2 p [(1,row 7),(3,row 7),(5,row 7),(7,row sign)]
    2 0 (fun _ => 0) (1::List.replicate 14 0)

#guard exercise 7 7 7
#guard !exercise 8 7 7
#guard !exercise 7 8 7
#guard !exercise 7 7 8

#print axioms Matches.recovered
#print axioms check_iff
#print axioms verdict

section Queries
open FreshDraw
variable {Ω α β γ : Type} {h : List Ω}

-- Discard a bounded tag from a draw that the output and tag jointly
-- determine. Tags need not be fresh conditional on the output.
private theorem forget {read : Ω → α} {low : Ω → β} {high : Ω → γ}
    {d : Nat} {tags : List γ}
    (law : Fresh h read (tags.length*d)) (covered : ∀ ω ∈ h, high ω ∈ tags)
    (inj : ∀ i j, low i = low j → high i = high j → read i = read j) :
    Fresh h low d := by
  intro x
  let N := tags.length*d
  have one (y : γ) :
      N * Distance.count h (fun ω => low ω = x ∧ high ω = y) ≤ h.length := by
    by_cases hit : ∃ i, low i = x ∧ high i = y
    · obtain ⟨i,rfl,rfl⟩ := hit
      apply Nat.le_trans _ (law (read i))
      exact Nat.mul_le_mul_left _ (Distance.mono fun j _ b => inj j i b.1 b.2)
    · rw [Distance.count_zero (fun i _ a => hit ⟨i,a⟩),Nat.mul_zero]; omega
  have many (ys : List γ) :
      N * Distance.count h (fun ω => low ω = x ∧ high ω ∈ ys) ≤ ys.length*h.length := by
    induction ys with
    | nil => rw [Distance.count_zero (by simp)]; simp
    | cons y ys ih =>
      simp only [List.mem_cons,and_or_left,List.length_cons,Nat.succ_mul,Nat.add_comm (ys.length*_)]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Distance.union h))
      rw [Nat.mul_add]
      exact Nat.add_le_add (one y) ih
  by_cases size : 0 < tags.length
  · apply Nat.le_of_mul_le_mul_left _ size
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono (fun ω m eq =>
      And.intro eq (covered ω m)))) (many tags)
  · have empty : h = [] := by
      cases h with
      | nil => rfl
      | cons ω _ => exact False.elim (size (List.length_pos_of_mem (covered ω (by simp))))
    simp [empty,Distance.count,Distance.total]

private theorem sampled {l : Nat} {xs ys : List α} (len : ys.length = l)
    (sub : ys ⊆ xs) : ys ∈ draws xs l := by
  subst l
  induction ys with
  | nil => simp [draws]
  | cons y ys ih =>
    rw [List.length_cons,draws]
    exact List.mem_flatMap.mpr ⟨y,sub List.mem_cons_self,
      List.mem_map.mpr ⟨ys,ih (fun _ m => sub (List.mem_cons_of_mem _ m)),rfl⟩⟩

abbrev Word32 := Fin (2^32)

def picked (k : Nat) (words : List Word32) := words.map fun x => x.val &&& (2^k-1)

theorem picked_lt (k : Nat) (words : List Word32) : ∀ i ∈ picked k words, i < 2^k := by
  intro i hi
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

variable {k l : Nat} {words : Ω → List Word32}

omit [DecidableEq F] in
private theorem reconstruct (sep : (Coset.points (2^k) g s).Nodup) (xs ys : List Word32)
    (same : (picked k xs).map (fun i => s*g^i) = (picked k ys).map (fun i => s*g^i))
    (high : xs.map (fun x => x.val/2^k) = ys.map (fun x => x.val/2^k)) : xs = ys := by
  have ne (i j : Nat) (lt : i < j) (inside : j < 2^k) : s*g^i ≠ s*g^j := by
    have z := List.pairwise_iff_getElem.mp sep i j
      (by rw [Coset.length]; omega) (by rw [Coset.length]; omega) lt
    simpa only [Coset.points,List.getElem_map,List.getElem_range] using z
  induction xs generalizing ys with
  | nil => simpa using high.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at high
    | cons y ys =>
      simp only [picked,List.map_cons,List.cons.injEq] at same high
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod] at same
      have low : x.val%2^k = y.val%2^k := by
        rcases Nat.lt_trichotomy (x.val%2^k) (y.val%2^k) with lt|eq|gt
        · exact False.elim (ne _ _ lt (Nat.mod_lt _ (Nat.two_pow_pos _)) same.1)
        · exact eq
        · exact False.elim (ne _ _ gt (Nat.mod_lt _ (Nat.two_pow_pos _)) same.1.symm)
      have eq := Nat.mod_add_div x.val (2^k)
      rw [low,high.1,Nat.mod_add_div] at eq
      rw [List.cons.injEq]
      exact ⟨Fin.ext eq.symm,ih ys same.2 high.2⟩

omit [DecidableEq F] in
/-- Ideal joint randomness of the original words suffices. For each
    ordered list of sampled points the discarded high bits uniquely
    recover the words, including every repeated occurrence. -/
theorem fresh (width : k ≤ 32) (sep : (Coset.points (2^k) g s).Nodup)
    (len : ∀ ω ∈ h, (words ω).length = l) (law : Fresh h words ((2^32)^l)) :
    Fresh h (fun ω => (picked k (words ω)).map fun i => s*g^i) ((2^k)^l) := by
  have scale : 2^32 = 2^(32-k)*2^k := by rw [← Nat.pow_add,Nat.sub_add_cancel width]
  apply forget (read:=words) (high:=fun ω => (words ω).map fun x => x.val/2^k)
    (tags:=draws (List.range (2^(32-k))) l)
  · rw [Sampling.total,List.length_range,← Nat.mul_pow,← scale]
    exact law
  · intro ω m
    apply sampled (by simp [len ω m])
    intro i hit
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hit
    exact List.mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (scale ▸ x.isLt))
  · exact fun _ _ => reconstruct sep _ _

variable {out : Ω → Bool}

-- The same oracle transcript is used for every draw. Only the opened
-- rows and their presentation may vary with the sampled words.
def Observed (ids : List Nat) (g s : F) (t : Transcript F) (a : F → Air.Row F)
    (n : Nat) (u : F) (claim : Slot → F) (weights : List F) (result : Bool) :=
  ∃ p table, Auth ids g s t p ∧
    Matches (paired (depth p) ids) table (fun i => a (s*g^i)) ∧
    result = check ids g s p table n u claim weights

private theorem observed_eq (rate : bound t + 1 = 2*n) (cert : g^(2*n) = -1)
    (size : 2^k = 2*n) (cols : ws.map Prod.fst = components n u a claim)
    {xs : List Word32} {result : Bool}
    (tested : Observed (picked k xs) g s t a n u claim (ws.map Prod.snd) result) :
    result = ((picked k xs).map fun i => s*g^i).all
      (SingleRun.passes t (Batch.sum (quotient n a) ws)) := by
  obtain ⟨_,_,auth,trace,rfl⟩ := tested
  exact verdict auth trace rate cert (by rw [← size]; exact picked_lt k xs) cols

set_option exponentiation.threshold 520 in
omit [DecidableEq F] in
private theorem liftQueries (width : k ≤ 32) (sep : (Coset.points (2^k) g s).Nodup)
    (len : ∀ ω ∈ h, (words ω).length = 512) (law : Fresh h words ((2^32)^512))
    {col : Batch.Col F}
    (eq : ∀ ω ∈ h, out ω = ((picked k (words ω)).map fun i => s*g^i).all
      (SingleRun.passes t col)) :
    SingleRun.Queries (Coset.points (2^k) g s) col out h t := by
  refine ⟨fun ω => (picked k (words ω)).map fun i => s*g^i,?_,?_⟩
  · rw [Coset.length]
    exact fresh width sep len law
  intro ω m
  refine ⟨sampled (by simp [picked,len ω m]) ?_,eq ω m⟩
  intro x hit
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hit
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr (picked_lt _ _ _ hi),rfl⟩

set_option exponentiation.threshold 520 in
theorem queries (width : k ≤ 32) (sep : (Coset.points (2^k) g s).Nodup)
    (len : ∀ ω ∈ h, (words ω).length = 512) (law : Fresh h words ((2^32)^512))
    (rate : bound t + 1 = 2*n) (cert : g^(2*n) = -1)
    (size : 2^k = 2*n) (cols : ws.map Prod.fst = components n u a claim)
    (tested : ∀ ω ∈ h, Observed (picked k (words ω)) g s t a n u claim
      (ws.map Prod.snd) (out ω)) :
    SingleRun.Queries (Coset.points (2^k) g s) (Batch.sum (quotient n a) ws) out h t :=
  liftQueries width sep len law fun ω m => observed_eq rate cert size cols (tested ω m)

-- Malformed packets may reject before any values are available.
-- Keep their tapes in the denominator and require openings only for
-- accepting runs, comparing them with the ideal verdict pointwise.
set_option exponentiation.threshold 520 in
theorem dominated (width : k ≤ 32) (sep : (Coset.points (2^k) g s).Nodup)
    (len : ∀ ω ∈ h, (words ω).length = 512) (law : Fresh h words ((2^32)^512))
    (rate : bound t + 1 = 2*n) (cert : g^(2*n) = -1)
    (size : 2^k = 2*n) (cols : ws.map Prod.fst = components n u a claim)
    (tested : ∀ ω ∈ h, out ω = true → Observed (picked k (words ω)) g s t a n u claim
      (ws.map Prod.snd) true) :
    ∃ ideal, SingleRun.Queries (Coset.points (2^k) g s) (Batch.sum (quotient n a) ws) ideal h t ∧
      (∀ ω ∈ h, out ω = true → ideal ω = true) ∧
      Distance.count h (fun ω => out ω = true) ≤ Distance.count h (fun ω => ideal ω = true) := by
  let read := fun ω => (picked k (words ω)).map fun i => s*g^i
  let ideal := fun ω => (read ω).all (SingleRun.passes t (Batch.sum (quotient n a) ws))
  have sub : ∀ ω ∈ h, out ω = true → ideal ω = true :=
    fun ω m hit => (observed_eq rate cert size cols (tested ω m hit)).symm
  exact ⟨ideal,liftQueries width sep len law (fun _ _ => rfl),sub,Distance.mono sub⟩

#print axioms fresh
#print axioms queries
#print axioms dominated
end Queries
end No.CheckedPaths

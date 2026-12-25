import NumericLanes
import AffineCursor

/- Reindex a checked private probe by a numeric public rank. Keep
   the original branch and row positions throughout a reservation. -/
namespace No.DrawCursor
open AnswerSupport (Projection)
open AnswerShuffle (Key)

def rerank (p : Plan) (locate : Nat → Option Nat) : Plan :=
  ⟨fun i => ((locate i).map p.widths).getD #[],fun c => match locate c.rank with
    | some i => p.inspect {c with rank := i}
    | none => .error⟩

def transport (valid : Witness) (locate : Nat → Option Nat) : Witness :=
  fun c key => ∃ i, locate c.rank = some i ∧ valid {c with rank := i} key

private theorem inside_rerank {p : Plan} {locate : Nat → Option Nat} {c : Cursor} {i}
    (read : locate c.rank = some i) :
    Inside (rerank p locate) c ↔ Inside p {c with rank := i} := by
  simp [Inside,rerank,read]

theorem Checked.rerank {p q valid} {r : Projection} {locate : Nat → Option Nat}
    (ok : Checked p q valid)
    (route : ∀ i key, r.key? i = some key → ∃ j, locate i = some j ∧ q.key? j = some key)
    (agree : ∀ k, r.accepts k = q.accepts k) :
    Checked (DrawCursor.rerank p locate) r (transport valid locate) := by
  constructor
  · intro i key read
    obtain ⟨j,atRank,atKey⟩ := route i key read
    rw [agree,(ok.exact _ _ atKey)]
    constructor
    · rintro ⟨b,a,inside,hit⟩
      exact ⟨b,a,(inside_rerank atRank).mpr inside,j,atRank,hit⟩
    · rintro ⟨b,a,inside,x,source,hit⟩
      obtain rfl := Option.some.inj (source.symm.trans atRank)
      exact ⟨b,a,(inside_rerank atRank).mp inside,hit⟩
  · intro c key inside read
    obtain ⟨j,atRank,atKey⟩ := route _ _ read
    have verdict := ok.inspect {c with rank := j} _ ((inside_rerank atRank).mp inside) atKey
    simp only [DrawCursor.rerank,atRank]
    cases decision : p.inspect {c with rank := j} <;> rw [decision] at verdict
    · rintro i later validIndex ⟨_,eq,hit⟩
      obtain rfl := Option.some.inj (eq.symm.trans atRank)
      exact verdict i later ((inside_rerank (p:=p) (c:={c with row:=i}) atRank).mp validIndex) hit
    · rintro ⟨_,eq,hit⟩
      obtain rfl := Option.some.inj (eq.symm.trans atRank)
      exact verdict hit
    · exact ⟨j,atRank,verdict⟩
    · trivial

#print axioms Checked.rerank
end No.DrawCursor

namespace No.AffineCover.Sampler
open AnswerOrder.Axis (Point)
open AnswerSupport (Projection)
open AnswerShuffle (Key)
variable {n : Nat}

def laneRank (s : Sampler n) (i : Nat) :=
  (Numeric.select s.plan i).bind s.plan.rank

def numericRank (s : Sampler n) (j : Nat) :=
  (s.plan.select j).bind (Numeric.rank s.plan)

private theorem raw_distinct {s : Sampler n} {cs} (ok : build n cs = some s) :
    s.plan.keys.Nodup := by
  have distinct := Sampler.distinct ok
  rw [keys,List.Nodup,List.pairwise_map] at distinct
  exact distinct.imp fun ne eq => ne (congrArg tuple eq)

theorem inverse {s : Sampler n} {cs} (ok : build n cs = some s) (i j : Nat) :
    s.laneRank i = some j ↔ s.numericRank j = some i := by
  simp only [laneRank,numericRank,Option.bind_eq_some_iff,rank_iff ok,
    key_at,Numeric.rank_iff (raw_distinct ok)]
  constructor
  · rintro ⟨x,selected,read⟩
    obtain ⟨y,other,same⟩ := Option.map_eq_some_iff.mp read
    obtain rfl := tuple_injective same
    exact ⟨_,other,selected⟩
  · rintro ⟨x,other,selected⟩
    exact ⟨x,selected,by rw [other]; rfl⟩

def numeric (s : Sampler n) : Projection :=
  ⟨s.candidates.size,fun i => ((Numeric.select s.plan i).map tuple).getD [],
    s.candidates.witness⟩

theorem numeric_keys (s : Sampler n) :
    s.numeric.keys = if s.active.isEmpty then [] else (Numeric.keys s.plan).map tuple := by
  by_cases empty : s.active.isEmpty = true
  · simp [numeric,candidates,empty,Projection.index,Projection.keys]
  rw [if_neg empty]
  apply List.ext_getElem?
  intro i
  rw [← Projection.key_eq,List.getElem?_map,← Numeric.select_eq]
  have length := (Numeric.permutation s.plan).length_eq.trans s.plan.length
  by_cases inside : i < s.plan.width
  · have lt : i < (Numeric.keys s.plan).length := by rwa [length]
    simp [numeric,candidates,empty,projection,Projection.key?,inside,Numeric.select_eq,lt]
  · have outside : (Numeric.keys s.plan).length ≤ i := by omega
    simp [numeric,candidates,empty,projection,Projection.key?,inside,Numeric.select_eq,
      List.getElem?_eq_none outside]

theorem route {s : Sampler n} {cs} (ok : build n cs = some s)
    (i k) (read : s.numeric.key? i = some k) :
    ∃ j, s.laneRank i = some j ∧ s.candidates.key? j = some k := by
  rw [Projection.key_eq,numeric_keys] at read
  split at read
  · contradiction
  next active =>
    rw [List.getElem?_map] at read
    obtain ⟨point,pick,rfl⟩ := Option.map_eq_some_iff.mp read
    have mem := (Numeric.permutation s.plan).mem_iff.mp
      (List.mem_iff_getElem?.mpr ⟨i,pick⟩)
    obtain ⟨j,lane⟩ := List.mem_iff_getElem?.mp mem
    have hit : s.projection.key? j = some (tuple point) := by
      rw [key_at,s.plan.select_eq,lane]; rfl
    refine ⟨j,?_,by rwa [candidates,if_neg active]⟩
    rw [laneRank,Numeric.select_eq,pick,Option.bind_some]
    exact (rank_iff ok _ _).mpr hit

theorem numeric_perm (s : Sampler n) : s.numeric.keys.Perm s.candidates.keys := by
  rw [numeric_keys,candidates]
  split
  · simp
  · rw [keys]
    exact (Numeric.permutation s.plan).map tuple

theorem numeric_sorted (s : Sampler n) : s.numeric.keys.Pairwise (· ≤ ·) := by
  rw [numeric_keys]
  split
  · simp
  · exact Numeric.ordered _

theorem route_iff {s : Sampler n} {cs} (ok : build n cs = some s) (i k) :
    s.numeric.key? i = some k ↔ ∃ j, s.laneRank i = some j ∧ s.candidates.key? j = some k := by
  refine ⟨route ok i k,?_⟩
  rintro ⟨j,go,read⟩
  obtain ⟨point,raw,selected⟩ := Option.bind_eq_some_iff.mp ((inverse ok i j).mp go)
  rw [Projection.key_eq,numeric_keys]
  unfold candidates at read
  split at read
  · simp [Projection.key_eq] at read
  next nonempty =>
    rw [if_neg nonempty,List.getElem?_map,← Numeric.select_eq]
    rw [(Numeric.rank_iff (raw_distinct ok) _ _).mp selected]
    rwa [key_at,raw] at read

theorem admitted {s : Sampler n} {cs} (ok : build n cs = some s) :
    s.numeric.keys.filter s.numeric.accepts =
      (s.projection.keys.filter s.projection.accepts).mergeSort (fun a b => decide (a ≤ b)) := by
  rw [← supported ok]
  apply List.Perm.eq_of_sorted (le:=(· ≤ ·)) (fun _ _ _ _ => List.le_antisymm)
    (s.numeric_sorted.filter _)
  · apply (List.sorted_mergeSort (le:=fun x y : Key => decide (x ≤ y)) ?_ ?_ _).imp
    · exact fun h => of_decide_eq_true h
    · simp only [decide_eq_true_eq]
      exact fun _ _ _ => List.le_trans
    · simp only [Bool.or_eq_true,decide_eq_true_eq]
      exact List.le_total
  · exact (s.numeric_perm.filter s.numeric.accepts).trans (List.mergeSort_perm ..).symm

-- A raw rank is a rank among accepted answers for every index exactly
-- when all candidates have some admissible private completion.
theorem dense_iff {s : Sampler n} {cs} (ok : build n cs = some s) :
    (∀ i, s.numeric.key? i =
      ((s.projection.keys.filter s.projection.accepts).mergeSort (fun a b => decide (a ≤ b)))[i]?) ↔
      ∀ k ∈ s.candidates.keys, s.candidates.accepts k = true := by
  rw [← admitted ok]
  simp only [Projection.key_eq]
  constructor
  · intro equal k mem
    exact (List.filter_eq_self.mp (List.ext_getElem? equal).symm) k (s.numeric_perm.mem_iff.mpr mem)
  · intro all i
    rw [(List.filter_eq_self (p:=s.numeric.accepts)).mpr (fun k mem => all k (s.numeric_perm.mem_iff.mp mem))]

def numericCursor (s : Sampler n) := DrawCursor.rerank s.cursor s.laneRank

theorem numeric_checked {s : Sampler n} {cs} (ok : build n cs = some s) :
    DrawCursor.Checked s.numericCursor s.numeric
      (DrawCursor.transport (s.Witness cs) s.laneRank) :=
  (checked ok).rerank (route ok) (fun _ => rfl)

theorem numeric_shape {s : Sampler n} {cs} (ok : build n cs = some s) :
    DrawCursor.Positive s.numericCursor s.numeric.size := by
  intro i lt
  have known : (s.numeric.key? i).isSome = true := by simp [Projection.key?,lt]
  obtain ⟨_,got⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨j,pick,seen⟩ := route ok i _ got
  have live : j < s.candidates.size := by
    unfold Projection.key? at seen
    split at seen
    · assumption
    · contradiction
  simpa [DrawCursor.Ready,DrawCursor.Plan.extent,numericCursor,DrawCursor.rerank,pick] using
    shape s j live

theorem numeric_draw {s : Sampler n} {cs ts} (ok : build n cs = some s)
    (choices : ts ∈ AnswerShuffle.transcripts s.numeric.size) (fuel) :
    let out := DrawCursor.next s.numericCursor (DrawCursor.start s.numeric.size ts) fuel
    ∃ keys, AnswerShuffle.sample s.numeric ts = some keys ∧
      keys.Perm (s.projection.keys.filter s.projection.accepts) ∧
      DrawCursor.Live s.numericCursor out.state ∧
      DrawCursor.Observed s.numericCursor s.numeric
        (DrawCursor.transport (s.Witness cs) s.laneRank) keys out := by
  have nd := s.numeric_perm.symm.nodup (candidate_distinct ok)
  obtain ⟨keys,read,perm,valid⟩ := DrawCursor.draw (numeric_checked ok) (numeric_shape ok) nd choices fuel
  rw [admitted ok] at perm
  exact ⟨keys,read,perm.trans (List.mergeSort_perm ..),valid⟩

-- The order exposed by the integer census is numeric for computed
-- calls. The original private rank still recovers its own preimage.
theorem computed_order {s : Sampler n} {d allow rows p}
    (ok : build n [input d allow] = some s)
    (support : AnswerSupport.support d allow = some p)
    (table : AnswerSupport.computed d = some rows)
    (active : d.equations.isEmpty = false) :
    s.numeric.keys.filter s.numeric.accepts = p.keys.filter p.accepts ∧
    ∀ c k, DrawCursor.transport (s.Witness [input d allow]) s.laneRank c k →
      ∃ j e row, s.laneRank c.rank = some j ∧ s.active[c.branch]? = some e ∧
        e.rows.inspect k c.row = some row ∧ row ∈ AnswerSupport.preimages d rows k ∧
        allow row.toArray = true := by
  obtain ⟨same,issued⟩ := computed ok support table
  constructor
  · exact List.Perm.eq_of_sorted (le:=(· ≤ ·)) (fun _ _ _ _ => List.le_antisymm)
      (s.numeric_sorted.filter _) ((AnswerSupport.support_order support active).filter _)
      ((s.numeric_perm.filter s.numeric.accepts).trans same)
  · rintro c k ⟨j,route,hit⟩
    obtain ⟨e,row,rest⟩ := issued _ _ hit
    exact ⟨j,e,row,route,rest⟩

-- The two alternatives have the same squares but different offsets.
-- Both private signs occur mathematically. Require an opposite sign
-- on each lane and reject zero even though it has a mathematical row.
#guard Id.run do
  let read := fun op => SignedText.Application.parse (
    s!"p : int -> int -> type = x y => not (lt x 0) & lt x 5 & not (ne y ({op} x 1)). " ++
    s!"%query p (int_mul X X) ({op} (int_mul X X) 1).")
  let some left := read "sub" | return false
  let some right := read "int_add" | return false
  let some ls := AnswerSupport.computed left | return false
  let some rs := AnswerSupport.computed right | return false
  let a := input left (fun r => decide (r[2]?.getD 0 < 0))
  let b := input right (fun r => decide ((0 : Int) < r[2]?.getD 0))
  let some s := build 1 [b,a,b] | return false
  let q := s.numeric
  let accepted := q.keys.filter q.accepts
  unless accepted == [[1,0],[1,2],[4,3],[4,5]] && q.keys != s.candidates.keys &&
      q.key? 0 == some [0,-1] && !q.accepts [0,-1] do return false
  for key in accepted do
    let i := q.keys.idxOf key
    let some j := s.laneRank i | return false
    unless s.numericRank j == some i && s.candidates.key? j == some key do return false
    let out := DrawCursor.next s.numericCursor (DrawCursor.start q.size [i])
      (s.numericCursor.widths i).toList.sum
    let .found c := out.status | return false
    let some (_,row) := s.recover {c with rank := j} | return false
    let [x,y] := key | return false
    let (call,table,allow) := if y < x then (left,ls,a.allow) else (right,rs,b.allow)
    let preimages := AnswerSupport.preimages call table key
    unless preimages.length == 2 && preimages.contains row && allow row.toArray do return false
  return (s.laneRank q.size).isNone && (s.numericRank q.size).isNone

#print axioms computed_order
#print axioms inverse
#print axioms route_iff
#print axioms admitted
#print axioms dense_iff
#print axioms numeric_shape
#print axioms numeric_checked
#print axioms numeric_draw
end No.AffineCover.Sampler

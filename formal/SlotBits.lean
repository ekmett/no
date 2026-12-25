import BitTape
import SwapRemove

/- Feed the reader's slots to dense or sparse sampling. Repeated
   draws keep the same tape and discard only consumed history. -/
namespace No.BitTape
open AnswerShuffle (Key transcripts)

private def scan (s : Tape) (rev : List Nat) : Nat → Option (List Nat × Tape)
  | 0 => some (rev.reverse,s)
  | n+1 => do
    let (i,u) ← below (n+1) s
    scan (discard u) (i::rev) n

def draw (n : Nat) (s : Tape) := scan s [] n

theorem draw_step (n : Nat) (s) :
    draw (n+1) s = (do
      let (i,u) ← below (n+1) s
      let (ts,t) ← draw n (discard u)
      return (i::ts,t)) := by
  have aux (a rev) :
      scan a rev n = (draw n a).map (fun (ts,t) => (rev.reverse ++ ts,t)) := by
    induction n generalizing a rev with
    | zero => simp [scan,draw]
    | succ n ih =>
      cases h : below (n+1) a with
      | none => simp [draw,scan,h]
      | some pair =>
        obtain ⟨i,u⟩ := pair
        unfold draw
        rw [scan,scan,h]
        change scan (discard u) (i::rev) n =
          (scan (discard u) [i] n).map (fun (ts,t) => (rev.reverse ++ ts,t))
        rw [ih,ih (discard u) [i]]
        simp [Function.comp_def]
  cases h : below (n+1) s with
  | none => simp [draw,scan,h]
  | some pair =>
    obtain ⟨i,u⟩ := pair
    rw [draw,scan,h]
    simpa [draw,Option.map_eq_bind] using aux (discard u) [i]

-- One packet per live width. Its last chunk is the selected slot.
-- No packet may contain an earlier admissible chunk.
inductive Reads : Nat → List Nat → List Bool → List Bool → Prop where
  | nil {bits} : Reads 0 [] bits bits
  | cons {n ts bits tail i misses} : i < n+1 → Rejected (n+1) misses →
      Reads n ts bits tail →
      Reads (n+1) (i::ts) (packet (n+1) misses i ++ bits) tail

theorem Reads.valid {n ts bits tail} (h : Reads n ts bits tail) :
    ts ∈ transcripts n := by
  induction h with
  | nil => simp [transcripts]
  | cons inside _ _ ih => simp [transcripts,inside,ih]

theorem Reads.suffix {n ts bits tail} (h : Reads n ts bits tail) :
    ∃ used, bits = used ++ tail ∧ ∀ more, Reads n ts (used ++ more) more := by
  induction h with
  | nil => exact ⟨[],rfl,fun _ => .nil⟩
  | cons inside noise _ ih =>
    obtain ⟨used,rfl,rest⟩ := ih
    refine ⟨_ ++ used, List.append_assoc .. |>.symm,fun more => ?_⟩
    rw [List.append_assoc]
    exact .cons inside noise (rest more)

theorem drawn {s t : Tape} {n ts} (valid : s.Valid) (eq : draw n s = some (ts,t)) :
    t.Valid ∧ Reads n ts (stream s) (stream t) := by
  induction n generalizing s ts with
  | zero => cases eq; exact ⟨valid,.nil⟩
  | succ n ih =>
    rw [draw_step] at eq
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at eq
    obtain ⟨⟨i,u⟩,step,⟨_,_⟩,later,did⟩ := eq
    cases did
    obtain ⟨ready,inside,xs,noise,read⟩ := consumed valid step
    obtain ⟨clean,keep⟩ := discard_ok ready
    obtain ⟨endOK,got⟩ := ih clean later
    rw [read,← keep]
    exact ⟨endOK,.cons inside noise got⟩

theorem draw_iff {s : Tape} {n ts tail} (valid : s.Valid) :
    (∃ t, draw n s = some (ts,t) ∧ stream t = tail) ↔ Reads n ts (stream s) tail := by
  constructor
  · rintro ⟨_,found,rfl⟩
    exact (drawn valid found).2
  · generalize source : stream s = bits
    intro h
    induction h generalizing s with
    | nil => exact ⟨s,rfl,source⟩
    | cons inside noise _ ih =>
      obtain ⟨u,read,more⟩ := (below_iff valid).mpr ⟨inside,_,noise,source⟩
      obtain ⟨ready,kept⟩ := discard_ok (consumed valid read).1
      obtain ⟨t,later,suffix⟩ := ih ready (kept.trans more)
      exact ⟨t,by rw [draw_step,read]; simp [later],suffix⟩

theorem stable {s t : Tape} {n ts} (valid : s.Valid) (ok : draw n s = some (ts,t)) :
    ∃ used, stream s = used ++ stream t ∧
      ∀ u : Tape, u.Valid → ∀ tail, stream u = used ++ tail →
        ∃ v, draw n u = some (ts,v) ∧ stream v = tail := by
  obtain ⟨used,eq,replace⟩ := (drawn valid ok).2.suffix
  exact ⟨used,eq,fun u good tail input => (draw_iff good).mpr (by rw [input]; exact replace tail)⟩

-- The counting reference fixes the number of rejections at each
-- successive width. It does not fix which rejected codes occurred.
-- A schedule asking for an impossible rejection has multiplicity zero.
def prefixes : List Nat → List Nat → List (List Bool)
  | [],[] => [[]]
  | k::ks,i::ts =>
    (packets (ks.length+1) k i).flatMap fun head =>
      (prefixes ks ts).map (head ++ ·)
  | _,_ => []

def multiplicity : List Nat → Nat
  | [] => 1
  | k::ks => (2 ^ width (ks.length+1) - (ks.length+1))^k * multiplicity ks

def bitsUsed : List Nat → Nat
  | [] => 0
  | k::ks => (k+1) * width (ks.length+1) + bitsUsed ks

theorem uniform {ks ts} (legal : ts ∈ transcripts ks.length) :
    (prefixes ks ts).Nodup ∧ (prefixes ks ts).length = multiplicity ks ∧
      ∀ raw ∈ prefixes ks ts, raw.length = bitsUsed ks ∧
        ∀ tail, Reads ks.length ts (raw ++ tail) tail := by
  induction ks generalizing ts with
  | nil =>
    simp [transcripts] at legal
    subst ts
    exact ⟨by simp [prefixes],rfl,by simp [prefixes,bitsUsed]; exact fun _ => .nil⟩
  | cons k ks ih =>
    cases ts with
    | nil => simp [transcripts] at legal
    | cons i ts =>
      simp [transcripts] at legal
      obtain ⟨nd,count,issued⟩ := ih legal.2
      obtain ⟨different,numbered,packetOk⟩ := equally_many legal.1 k
      rw [prefixes]
      refine ⟨?_,?_,?_⟩
      · rw [List.Nodup,List.pairwise_flatMap]
        constructor
        · intro head _
          rw [List.pairwise_map]
          exact nd.imp (fun ne eq => ne (List.append_cancel_left eq))
        · apply different.imp_of_mem
          intro a b ha hb ne x hx y hy eq
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
          exact ne (List.append_inj_left eq ((packetOk _ ha).1.trans (packetOk _ hb).1.symm))
      · rw [multiplicity]
        simp [List.length_flatMap,count,List.map_const',List.sum_replicate_nat,numbered]
      · intro raw mem
        obtain ⟨head,present,rest⟩ := List.mem_flatMap.mp mem
        obtain ⟨body,kept,rfl⟩ := List.mem_map.mp rest
        obtain ⟨length,read⟩ := issued body kept
        refine ⟨by rw [bitsUsed,List.length_append,(packetOk _ present).1,length],fun tail => ?_⟩
        obtain ⟨_,_,noise,rfl⟩ := packets_iff.mp present
        rw [List.append_assoc]
        exact .cons legal.1 noise (read tail)

theorem accounted {n ts bits tail} (read : Reads n ts bits tail) :
    ∃ ks raw, ks.length = n ∧ raw ∈ prefixes ks ts ∧ bits = raw ++ tail := by
  induction read with
  | nil => exact ⟨[],[],rfl,by simp [prefixes],rfl⟩
  | @cons n ts bits tail i rejects inside noise _ ih =>
    obtain ⟨ks,raw,len,mem,rfl⟩ := ih
    refine ⟨rejects.length::ks,packet (n+1) rejects i ++ raw,by simp [len],?_,by simp⟩
    rw [prefixes,len]
    exact List.mem_flatMap.mpr ⟨_,packets_iff.mpr ⟨_,rfl,noise,rfl⟩,List.mem_map_of_mem mem⟩

-- Every complete draw has a unique consumed prefix, retry schedule,
-- result and suffix, even when one proposed prefix extends the other.
private theorem first {n i j k l a b x y}
    (left : i < n) (right : j < n)
    (ma : a ∈ packets n k i) (mb : b ∈ packets n l j)
    (data : a ++ x = b ++ y) : i = j ∧ k = l ∧ a = b ∧ x = y := by
  let s : Tape := ⟨(a ++ x).toArray,0,0,0,[]⟩
  have valid : s.Valid := by simp [Tape.Valid,s]
  have input : stream s = a ++ x := by simp [s,stream,unread]
  obtain ⟨ha,readA⟩ := (equally_many left k).2.2 a ma
  obtain ⟨hb,readB⟩ := (equally_many right l).2.2 b mb
  obtain ⟨t,A,rfl⟩ := readA s valid x input
  obtain ⟨u,B,rfl⟩ := readB s valid y (input.trans data)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (A.symm.trans B))
  obtain rfl := List.append_cancel_right data
  refine ⟨rfl,?_,rfl,rfl⟩
  by_cases h : width n = 0
  · have none {r} (mem : a ∈ packets n r i) : r = 0 := by
      obtain ⟨xs,rfl,noise,_⟩ := packets_iff.mp mem
      cases xs with
      | nil => rfl
      | cons z zs =>
        have bound := noise z (List.mem_cons_self ..)
        simp [h] at bound
        omega
    exact (none ma).trans (none mb).symm
  · exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (by omega) (ha.symm.trans hb))

theorem unique {ks js ts us a b x y}
    (left : ts ∈ transcripts ks.length) (right : us ∈ transcripts js.length)
    (same : ks.length = js.length)
    (ma : a ∈ prefixes ks ts) (mb : b ∈ prefixes js us) (data : a ++ x = b ++ y) :
    ts = us ∧ ks = js ∧ a = b ∧ x = y := by
  induction ks generalizing js ts us a b with
  | nil =>
    obtain rfl : js = [] := by simpa using same.symm
    simp [transcripts] at left right
    subst ts us
    simp [prefixes] at ma mb
    simp_all
  | cons k ks ih =>
    cases js with
    | nil => contradiction
    | cons l js =>
      cases ts with
      | nil => simp [transcripts] at left
      | cons i ts =>
      cases us with
      | nil => simp [transcripts] at right
      | cons j us =>
        have len : js.length = ks.length := by simpa using same.symm
        simp [transcripts,len] at left right
        rw [prefixes] at ma
        rw [prefixes,len] at mb
        obtain ⟨h,hm,more⟩ := List.mem_flatMap.mp ma
        obtain ⟨z,zm,rfl⟩ := List.mem_map.mp more
        obtain ⟨g,gm,more⟩ := List.mem_flatMap.mp mb
        obtain ⟨w,wm,rfl⟩ := List.mem_map.mp more
        rw [List.append_assoc,List.append_assoc] at data
        obtain ⟨rfl,rfl,rfl,tail⟩ := first left.1 right.1 hm gm data
        obtain ⟨rfl,rfl,rfl,rfl⟩ :=
          ih left.2 (by rw [len]; exact right.2) len.symm zm wm tail
        exact ⟨rfl,rfl,rfl,rfl⟩

-- The same decoded choices can drive the materialized table or
-- the sparse projection. Publishing still requires every replay.
theorem affine {a p s ts t} (ok : AffineLine.compile a = some p) (valid : Tape.Valid s)
    (result : draw (RankedRuns.size p.runs) s = some (ts,t)) (checker limit) :
    ∃ order, order.Perm (AffineLine.keys a p) ∧
      SwapRemove.draw (AffineLine.keys a p).toArray ts = some order ∧
      AffineLine.publish checker limit a p ts =
        if AffineLine.allPass checker limit a p then some order else none := by
  have choices := (drawn valid result).2.valid
  obtain ⟨keys,ordered,permutation⟩ := AffineLine.permutation ok choices
  exact ⟨keys,permutation,by rw [SwapRemove.affine,AffineLine.ordered_slots ok choices,ordered],
    by rw [AffineLine.published ok choices,ordered]⟩

-- Count the distinct bit prefixes giving any selected event on
-- permutations. For a fixed schedule all these prefixes are equally
-- long, and the multiplier is independent of the event.
def selected (ks : List Nat) (accept : List Nat → Bool) :=
  ((transcripts ks.length).filter accept).flatMap (prefixes ks)

private theorem different (n : Nat) : (transcripts n).Nodup := by
  induction n with
  | zero => simp [transcripts]
  | succ n ih =>
    rw [transcripts,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro i _
      rw [List.pairwise_map]
      exact ih.imp (by simp)
    · apply List.nodup_range.imp
      intro i j ne x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact fun h => ne (List.cons.inj h).1

theorem selected_count (ks accept) :
    (selected ks accept).Nodup ∧
    (selected ks accept).length = (transcripts ks.length).countP accept * multiplicity ks := by
  rw [selected,List.Nodup,List.pairwise_flatMap]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro ts h
    exact (uniform (List.mem_filter.mp h).1).1
  · apply ((different ks.length).filter accept).imp_of_mem
    intro ts us left right ne a ma b mb eq
    subst b
    exact ne (unique (List.mem_filter.mp left).1 (List.mem_filter.mp right).1 rfl ma mb
      (x:=[]) (y:=[]) rfl).1
  · have fixed : (((transcripts ks.length).filter accept).map (fun ts => (prefixes ks ts).length)) =
        ((transcripts ks.length).filter accept).map (fun _ => multiplicity ks) := by
      apply List.map_congr_left
      exact fun _ h => (uniform (List.mem_filter.mp h).1).2.1
    rw [List.length_flatMap,fixed,List.map_const',List.sum_replicate_nat,List.countP_eq_length_filter]

theorem publication_count {a p} {seen rest : List Key} (ok : AffineLine.compile a = some p)
    (feasible : (seen ++ rest).Perm (AffineLine.keys a p)) (c limit) {ks : List Nat}
    (size : ks.length = RankedRuns.size p.runs) :
    (selected ks fun ts => (AffineLine.publish c limit a p ts).any (seen.isPrefixOf ·)).length =
      if AffineLine.allPass c limit a p then AnswerOrder.factorial rest.length * multiplicity ks
      else 0 := by
  have count := AffineLine.publication_count ok feasible c limit
  rw [AffineLine.publishedWays,List.countP_map] at count
  rw [(selected_count ..).2,size]
  simp only [Function.comp_def] at count
  rw [count]
  split <;> simp

-- One rejection each at widths five and three. Check the no-bit
-- final draw and a finite input ending just after a rejected code.
#guard Id.run do
  let ks := [1,0,1,0,0]
  let picks := [4,3,2,1,0]
  let raw := prefixes ks picks
  return raw.length == 3 && raw.all (fun bits =>
    (draw 5 ⟨bits.toArray,0,0,0,[]⟩).map (fun (ts,t) => (ts,stream t)) == some (picks,[])) &&
    (below 3 ⟨#[true,true],0,0,0,[]⟩).isNone &&
    (selected [1,0] (fun _ => true)).isEmpty

#print axioms draw_step
#print axioms Reads.valid
#print axioms Reads.suffix
#print axioms drawn
#print axioms draw_iff
#print axioms stable
#print axioms uniform
#print axioms accounted
#print axioms unique
#print axioms affine
#print axioms selected_count
#print axioms publication_count
end No.BitTape

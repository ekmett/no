import PermutationOrdinal
import ChoiceFramed

/- Split the digit vector exactly at joint row boundaries. A successful
   build already has a legal caller, for example all first occurrences.
   The arithmetic still fixes the entire selected order. -/
namespace No.PermutationRelation.Ordinal
set_option autoImplicit false
open Record (values prepare)
open Permutation.Digits (bases bounds)

variable {α : Type} [DecidableEq α] {rs : List (Row α)} {q : Tape}
  {js : List (List Nat)} {ds post ws cells : List Nat}

def Ready (rs : List (Row α)) :=
  ∀ r ∈ rs, r.pin = none ∧ r.demand.length ≤ 256 ∧ r.supply.Perm r.demand

theorem built (hit : build rs = some q) :
    Ready rs ∧ ∃ b, ChoiceTape.build (sizes rs) 0 = some b ∧ q = tape rs b := by
  simp [build,supported,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,rows,b,h,rfl⟩ := hit
  exact ⟨fun r hr => rows r hr,b,h,rfl⟩

theorem Ready.small (ready : Ready rs) : ∀ n ∈ sizes rs, n ≤ 256 := by
  intro n mem
  obtain ⟨r,m,h⟩ := List.mem_flatMap.mp mem
  exact Nat.le_trans ((bounds r.demand).2 n h).2 (ready r m).2.1

theorem ranked (ok : Allowed rs js) :
    ChoiceTape.Within (sizes rs) (digits rs js) ∧ orders rs (digits rs js) = js := by
  induction ok with
  | nil => exact ⟨.nil,rfl⟩
  | @cons r j rs js a _ ih =>
    obtain ⟨within,back⟩ := Permutation.Digits.ranked a.1
    have len := within.length_eq.trans (bounds r.demand).1
    refine ⟨within.append ih.1,?_⟩
    rw [digits,orders,← len,List.take_left,List.drop_left,back,ih.2]

theorem unranked (ready : Ready rs) (ok : ChoiceTape.Within (sizes rs) ds) :
    Allowed rs (orders rs ds) ∧ digits rs (orders rs ds) = ds := by
  induction rs generalizing ds with
  | nil => cases ok; exact ⟨.nil,rfl⟩
  | cons r rs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ready
    obtain ⟨d,tail,rfl,hd,tl⟩ := ChoiceTape.Within.append_iff.mp
      (show ChoiceTape.Within (bases r.demand ++ sizes rs) ds from ok)
    obtain ⟨a,same⟩ := Permutation.Digits.unranked first.2.2 hd
    have len := hd.length_eq.trans (bounds r.demand).1
    obtain ⟨legal,back⟩ := ih rest tl
    rw [orders,← len,List.take_left,List.drop_left]
    exact ⟨.cons ⟨a,by simp [first.1]⟩ legal,by rw [digits,same,back]⟩

theorem limits (hit : build rs = some q) :
    q.plan.width = 256 ∧ q.plan.slots.length ≤ 4096 ∧ q.plan.gates.length ≤ 16384 ∧
      ∀ g ∈ q.plan.gates, ∀ j ∈ g.reads, j < q.plan.slots.length := by
  obtain ⟨_,b,placed,rfl⟩ := built hit
  obtain ⟨limit,rows,_⟩ := ChoiceTape.limits placed
  rw [Nat.zero_add] at limit
  refine ⟨rfl,limit,rows,?_⟩
  intro g h j hj
  simpa only [tape,Nat.zero_add] using (ChoiceTape.local_addresses placed g h j hj).2

theorem encode_iff (hit : build rs = some q) :
    (q.encode js).isSome ↔ Valid rs [] js := by
  obtain ⟨_,_,placed,rfl⟩ := built hit
  by_cases legal : Allowed rs js
  · have yes := (ChoiceTape.encodable placed).mpr (ranked legal).1
    simp [tape,Valid,guard,allowed_iff.mpr legal,legal,yes]
  · have no : ¬ allowed rs js := fun ok => legal (allowed_iff.mp ok)
    simp [tape,Valid,guard,no,legal]

theorem framed_sound (hit : build rs = some q)
    (ready : prepare (framed q post) ws = some cells)
    (ok : Record.check (framed q post) ws = true) :
    Valid rs [] (q.decode (values cells)) ∧ q.encode (q.decode (values cells)) = some ws := by
  obtain ⟨fit,b,placed,rfl⟩ := built hit
  obtain ⟨within,exactWords⟩ := ChoiceTape.readback (post:=post) placed rfl ready ok
  obtain ⟨valid,same⟩ := unranked fit within
  exact ⟨⟨valid,by simp⟩,by simp [tape,guard,allowed_iff.mpr valid,same,exactWords]⟩

theorem framed_complete (hit : build rs = some q) (small : ∀ k ∈ post, k < 2^256)
    (valid : Valid rs [] js) :
    ∃ ws cells, q.encode js = some ws ∧ prepare (framed q post) ws = some cells ∧
      Record.check (framed q post) ws = true ∧ q.decode (values cells) = js := by
  obtain ⟨_,b,placed,rfl⟩ := built hit
  obtain ⟨within,back⟩ := ranked valid.1
  obtain ⟨data,xs,enc,ready,ok,same⟩ :=
    ChoiceTape.framed_complete placed rfl small within
  exact ⟨data,xs,by simp [tape,guard,allowed_iff.mpr valid.1,enc],ready,ok,
    by simp [tape,same,back]⟩

theorem exists_orders (hit : build rs = some q) : ∃ js, Valid rs [] js := by
  obtain ⟨fit,b,placed,_⟩ := built hit
  exact ⟨_,(unranked fit (ChoiceTape.first_ok placed).1).1,by simp⟩

#print axioms ranked
#print axioms unranked
#print axioms limits
#print axioms framed_sound
#print axioms framed_complete
#print axioms exists_orders
end No.PermutationRelation.Ordinal

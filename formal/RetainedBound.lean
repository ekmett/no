import RetainedRecord
import FirstFailure

/- The payload bounds every retained input before any gate check.
   An omitted value instead takes the bound of its replayed expression.
   In particular, it need not fit the slot's honest encoding. -/
namespace No.RetainedBound
open Record RetainedRecord

def exponents (p : Plan) (c : Profile p) : FirstFailure.Widths :=
  let widths := AffineWidth.propagated p (fun i => 8 * c.bytes i)
  ((List.range p.slots.length).map widths).toArray

def bits (p : Plan) (c : Profile p) :=
  let t := exponents p c
  let gs := AffinePartition.residuals p c.allow
  (gs.map (FirstFailure.cost t)).max?.getD 0

-- A first-failure argument using true earlier gates can give a smaller
-- bound. Charge the better of these two independent estimates.
def cap (p : Plan) (c : Profile p) :=
  min ((bits p c - 1) / 253) (FirstFailure.cap .expanded p)

variable {p : Plan} {c : Profile p} {b : Encoding.Bytes} {ins xs qs : List Nat}

theorem bounded (read : reconstructWith p c b = some (ins,xs)) :
    FirstFailure.Bounded (values xs) (exponents p c) := by
  obtain ⟨ok,ready,_,fit,_⟩ := priorWith read
  have bind := (prepare_iff.mp ready).1
  have seed : AffineWidth.Sized p (fun i => 8 * c.bytes i) (values xs) := by
    constructor
    · intro i k hk
      exact ⟨bind.literal hk,ok.2.2.2.1 _ (List.mem_of_getElem? hk)⟩
    · intro i slot free
      rw [← c.safe ok] at free
      rw [Nat.min_eq_right (c.fit ok i),Nat.pow_mul]
      exact fit i (mask_index_iff.mpr ⟨slot,free⟩)
  have replay := (AffineTape.replay_iff (AffinePartition.ordered p c.allow)
      (values xs) (values xs)).mp ⟨fun _ _ => rfl,(residualWith read).1⟩
  have small := AffineWidth.propagated_bound ok.2.2.2.2 seed
  rw [← c.safe ok,← replay] at small
  intro i
  by_cases lt : i < p.slots.length
  · simpa [FirstFailure.get,exponents,lt] using small i lt
  · have off : xs[i]? = none := List.getElem?_eq_none (by rw [bind.width]; omega)
    simp [values,off,Nat.two_pow_pos]

theorem residual (read : reconstructWith p c b = some (ins,xs)) :
    ∀ g ∈ AffinePartition.residuals p c.allow, Bridge.residual (values xs) g < 2^bits p c := by
  intro g hg
  apply FirstFailure.widen (FirstFailure.cost_ok (bounded read) g)
  have hit := List.mem_map_of_mem (f:=FirstFailure.cost (exponents p c)) hg
  unfold bits
  dsimp only
  cases h : ((AffinePartition.residuals p c.allow).map (FirstFailure.cost (exponents p c))).max? with
  | none => rw [List.max?_eq_none_iff.mp h] at hit; contradiction
  | some k => exact (List.max?_eq_some_iff.mp h).2 _ hit

theorem count (read : reconstructWith p c b = some (ins,xs))
    (bad : check p ins = false)
    (sep : qs.Pairwise Nat.Coprime) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, ∃ f, Bridge.Pass p.gates (values xs) f q) :
    qs.length ≤ cap p c := by
  refine Nat.le_min.mpr ⟨?_,FirstFailure.accepted_count (m:=.expanded) (priorWith read).2.1
    bad (by intro h; contradiction) sep large passes⟩
  apply Bridge.accepted_count_of_bound (residual read) _ sep large
  · intro q h
    obtain ⟨f,pass⟩ := passes q h
    exact ⟨f,(Residual.split_pass_iff (AffinePartition.partition p c.allow)
      (residualWith read).1 pass.1).mp pass⟩
  · exact fun yes => Bool.noConfusion (bad.symm.trans ((residualWith read).2.mpr yes))

theorem cap_le_expanded (p : Plan) (c : Profile p) :
    cap p c ≤ FirstFailure.cap .expanded p :=
  Nat.min_le_right ..

-- When the cap vanishes, one full modular pass on the retained rows
-- with the prescribed reductions is equivalent to exact integer validity.
theorem exact_iff (read : reconstructWith p c b = some (ins,xs))
    (zero : cap p c = 0) {q} (large : 2^253 ≤ q) :
    Bridge.Pass (AffinePartition.residuals p c.allow) (values xs)
      (fun i => values xs i % q) q ↔ check p ins = true := by
  constructor
  · intro passed
    have full := (Residual.split_pass_iff (AffinePartition.partition p c.allow)
      (residualWith read).1 (f := fun i => values xs i % q) (q:=q) (fun _ _ _ _ => rfl)).mpr passed
    cases valid : check p ins with
    | true => rfl
    | false =>
      have impossible := count (qs:=[q]) read valid (by simp) (by simpa)
        (by simpa using (show ∃ f, Bridge.Pass p.gates (values xs) f q from ⟨_,full⟩))
      simp [zero] at impossible
  · intro yes
    exact Bridge.complete ((residualWith read).2.mp yes) (fun _ _ _ _ => rfl)

-- Honest witnesses force wire 2 to one, but an arbitrary retained byte
-- reaches 255. Its omitted successor is 256 and the retained square
-- against a supplied zero has residual 65536.
#guard Id.run do
  let p : Plan := ⟨16,[none,some 1,none,none],[.add 0 1 2,.mul 2 2 3,.le 0 1,.le 2 1]⟩
  let c := Profile.honest p
  let some (inputs,xs) := reconstructWith p c [255,0] | return false
  return !check p inputs && c.bytes 2 == 1 && (exponents p c) == #[8,1,9,8] &&
    values xs 2 == 256 && Bridge.residual (values xs) (.mul 2 2 3) == 65536 && bits p c == 18

-- The second addition is retained because the first read its destination.
-- If it holds then the square has a zero operand. Only the prefix
-- argument can use this fact when bounding the first failure.
#guard
  let p : Plan := ⟨256,[none,some 0,none,none],[.add 0 1 2,.add 1 1 0,.mul 0 0 3]⟩
  let c := Profile.full p
  bits p c == 512 && FirstFailure.bits .expanded p == 256 && cap p c == 1

-- The strict residual bound permits 253 bits at cap zero. Raising
-- the literal by one bit crosses that threshold for the same byte.
-- Both products admit x = 1. A zero target would force x to zero.
#guard
  let report := fun k : Nat =>
    let p : Plan := ⟨256,[none,some (2^k),some (2^k),some 255],[.mul 0 1 2,.le 0 3]⟩
    let c := Profile.honest p
    (widths p c,bits p c,cap p c)
  report 244 == ([1],253,0) && report 245 == ([1],254,1)

#print axioms bounded
#print axioms residual
#print axioms count
#print axioms cap_le_expanded
#print axioms exact_iff
end No.RetainedBound

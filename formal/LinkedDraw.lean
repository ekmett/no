import FreshExact
import LinkedRetry
import NativeDraw
import EarlyGeometry

/- Ordered path batches for both linked checks. The law is conditional
   on the entire history before this block. The input can be a fresh
   joint byte string or a sequence of conditionally fresh words. -/
namespace No.FreshDraw
open Classical Distance
variable {Ω α : Type} {s : List Ω} {read : Ω → List α} {n d : Nat}

-- After each response restrict to its fiber, preserving multiplicity.
def Series (d : Nat) : Nat → List Ω → (Ω → List α) → Prop
  | 0,s,read => ∀ ω ∈ s, read ω = []
  | n+1,s,read => ∃ head tail, (∀ ω ∈ s, read ω = head ω :: tail ω) ∧
      Fresh s head d ∧ ∀ a, Series d n (s.filter fun ω => decide (head ω = a)) tail

theorem Series.joint (game : Series d n s read) :
    (∀ ω ∈ s, (read ω).length = n) ∧ Fresh s read (d^n) := by
  induction n generalizing s read with
  | zero =>
    refine ⟨fun ω mem => by rw [game ω mem]; rfl,?_⟩
    intro xs
    rw [Nat.pow_zero,Nat.one_mul,← filter_count]
    exact List.length_filter_le ..
  | succ n ih =>
    obtain ⟨head,tail,eq,law,next⟩ := game
    constructor
    · intro ω mem
      rw [eq ω mem,List.length_cons,(ih (next (head ω))).1 ω (by simp [mem])]
    intro xs
    cases xs with
    | nil =>
      rw [count_zero (fun ω mem => by rw [eq ω mem]; simp),Nat.mul_zero]
      exact Nat.zero_le _
    | cons a xs =>
      let pick := fun ω => decide (head ω = a)
      have bound := (ih (next a)).2 xs
      have left : count s (fun ω => read ω = a::xs) ≤
          count (s.filter pick) (fun ω => tail ω = xs) := by
        rw [← filter_count (s.filter pick),List.filter_filter]
        apply Nat.le_trans (m:=count s (fun ω => head ω = a ∧ tail ω = xs))
        · apply mono
          intro ω mem hit
          exact List.cons.inj ((eq ω mem).symm.trans hit)
        rw [← filter_count]
        apply Nat.le_of_eq
        congr 1
        apply List.filter_congr
        intro ω _
        by_cases h : tail ω = xs <;> simp [pick,h]
      rw [Nat.pow_succ',Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ left) bound))
      rw [filter_count]
      exact law a

#print axioms Series.joint
end No.FreshDraw

namespace No.LinkedDraw
open FreshDraw NativeDraw CheckedPaths LinkedRetry
open Encoding (Bytes)
variable {Ω F : Type} [Lean.Grind.Field F] {s : List Ω} {pairs : List F}
  {d : Nat} {g z : F} {read : Ω → List F} {stream : Ω → Bytes}

def starts (d : Nat) (g z : F) (ws : List Word32) :=
  (picked d ws).map fun i => z*g^i

-- These are the starts before sorting or coalescing equal indices.
structure Paths (s : List Ω) (pairs : List F) (read : Ω → List F) : Prop where
  positive : 0 < pairs.length
  support : ∀ ω ∈ s, read ω ∈ Sampling.draws pairs 512
  fresh : Fresh s read (pairs.length^512)

theorem Paths.law {p : Parameters} (game : Paths s pairs read)
    (i : Side) (f : Sampling.Transcript F) (v : Batch.Col F) :
    (Query.paths (p:=p) i pairs f v).law s read :=
  ⟨game.positive,game.fresh⟩

set_option exponentiation.threshold 520 in
omit [Lean.Grind.Field F] in
theorem Paths.exact (game : Paths s pairs read) (P : List F → Prop) :
    pairs.length^512 * Distance.count s (P ∘ read) =
      s.length * Distance.count (Sampling.draws pairs 512) P := by
  rw [← Sampling.total]
  exact FreshDraw.supported (by rw [Sampling.total]; exact game.fresh) game.support P

set_option exponentiation.threshold 520 in
omit [Lean.Grind.Field F] in
theorem Paths.all (game : Paths s pairs read) (ok : F → Bool) :
    pairs.length^512 * Distance.count s (fun ω => (read ω).all ok = true) =
      s.length * (pairs.filter ok).length^512 := by
  have eq := game.exact (fun xs => xs.all ok = true)
  rw [← Sampling.draw_count ok]
  rw [← Distance.filter_count (Sampling.draws pairs 512)] at eq
  apply eq.trans
  congr 2
  apply List.filter_congr
  intro xs _
  cases h : xs.all ok <;> simp

set_option exponentiation.threshold 520 in
theorem joint {ws : Ω → List Word32} (width : d ≤ 32)
    (points : pairs = Coset.points (2^d) g z) (sep : pairs.Nodup)
    (len : ∀ ω ∈ s, (ws ω).length = 512) (law : Fresh s ws ((2^32)^512)) :
    Paths s pairs (fun ω => starts d g z (ws ω)) := by
  subst pairs
  refine ⟨by rw [Coset.length]; exact Nat.two_pow_pos _,?_,?_⟩
  · intro ω mem
    apply sampled (by simp [starts,picked,len ω mem])
    intro x hit
    obtain ⟨i,atIndex,rfl⟩ := List.mem_map.mp hit
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (picked_lt d _ i atIndex),rfl⟩
  · rw [Coset.length]
    exact CheckedPaths.fresh width sep len law

theorem words {ws : Ω → List Word32} (width : d ≤ 32)
    (points : pairs = Coset.points (2^d) g z) (sep : pairs.Nodup)
    (law : Series (2^32) 512 s ws) :
    Paths s pairs (fun ω => starts d g z (ws ω)) :=
  joint width points sep law.joint.1 law.joint.2

def indices (d : Nat) (bs : Bytes) := picked d (decodeWords bs)
def reply (d : Nat) (g z : F) (bs : Bytes) :=
  (indices d bs).map fun i => z*g^i

theorem indices_eq {bs : Bytes} {ws : List Word32}
    (ok : BatchBytes.exactRead (BatchBytes.many NativeFri.words 512) bs = some ws) :
    indices d bs = picked d ws := by simp [indices,decodeWords,ok]

structure Block (s : List Ω) (stream : Ω → Bytes) : Prop where
  size : ∀ ω ∈ s, (stream ω).length = 512*4
  raw : Fresh s stream (256^(512*4))

set_option exponentiation.threshold 2048 in
theorem Block.words (block : Block s stream) :
    Fresh s (fun ω => decodeWords (stream ω)) ((2^32)^512) := by
  have scale : 256^(512*4) = (2^32)^512 := by rw [Nat.mul_comm,Nat.pow_mul]
  rw [← scale]
  intro xs
  apply Nat.le_trans _ (block.raw (xs.flatMap fun x => Encoding.little 4 x.val))
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro ω mem rfl
  exact (decoded (block.size ω mem)).2.symm

set_option exponentiation.threshold 520 in
theorem Block.paths (block : Block s stream) (width : d ≤ 32)
    (points : pairs = Coset.points (2^d) g z) (sep : pairs.Nodup) :
    Paths s pairs (fun ω => reply d g z (stream ω)) :=
  joint width points sep (fun ω h => (decoded (block.size ω h)).1) block.words

theorem Block.early (block : Block s stream)
    (e : Air.Encoding F Goldilocks.p) (w : Nat) (room : w < 2^30) :
    Paths s (EarlyGeometry.pairs e w) (fun ω =>
      reply (EarlyGeometry.depth w + 1) (EarlyGeometry.outer e w) (EarlyGeometry.shift e)
        (stream ω)) := by
  have fit := (EarlyGeometry.fits w).mpr room
  apply block.paths (by omega)
  · rw [EarlyGeometry.pairs,Nat.pow_succ']
  · exact (List.pairwise_append.mp (EarlyGeometry.domain e w fit).distinct).1

open LinkedTrial in
theorem Block.late {E : Experiment Unit} {n : Nat} {sel : NativeProjection.Selection}
    {g z : FieldOf sel} (block : Block s stream) (L : Late E n sel)
    (width : L.depth ≤ 32) (points : L.pairs = Coset.points (2*n) g z) :
    Paths s L.pairs (fun ω => reply L.depth g z (stream ω)) := by
  apply block.paths width
  · rw [← L.radix,L.arity,points]
  · exact (List.pairwise_append.mp L.dom.distinct).1

#print axioms Paths.law
#print axioms Paths.exact
#print axioms Paths.all
#print axioms joint
#print axioms words
#print axioms indices_eq
#print axioms Block.words
#print axioms Block.paths
#print axioms Block.early
#print axioms Block.late
end No.LinkedDraw

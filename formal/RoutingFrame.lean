import RoutingImage
import ModuleFrameRound
import PlanLayout

/- Close a projected caller in the public frame. The shared constants
   precede the block and the single total precedes the source words. -/
namespace No.Routing
set_option autoImplicit false
open Core Record Compare

private theorem prefix_cells {n : Nat} (small : n ≤ 256) :
    ∃ pre, Binds (prefixSlots n) [] pre ∧ (∀ x ∈ pre, FitsWord x) ∧
      ∀ tail, Pins n (values (pre ++ tail)) := by
  cases n with
  | zero =>
    refine ⟨[0,1],.constant (.constant .nil),by simp [FitsWord],fun tail => ?_⟩
    constructor <;> simp [values]
  | succ d =>
    have fit : FitsWord (2^d) := Nat.pow_lt_pow_right (by decide) (by omega)
    refine ⟨[0,1,2^d],.constant (.constant (.constant .nil)),?_,fun tail => ?_⟩
    · simp [fit]; constructor <;> unfold FitsWord <;> decide
    constructor <;> simp [values]

private theorem frame_block {n : Nat} {b : Block} {e : Evidence} {source text : String}
    (decoded : TextRecord.decodePlan text = some (b.plan source n))
    (small : n ≤ 256)
    (built : Produces n 1 (prefixSlots n).length b (some e) Footprint.zero) :
    ∃ words cells, b.project e = some words ∧
      prepare (b.plan source n) words = some cells ∧
      Record.check (b.plan source n) words = true ∧ b.term (values cells) = e := by
  obtain ⟨o,project,price,xs,bind,fit,place⟩ := built
  obtain ⟨weight,count⟩ := price.zero
  obtain ⟨pre,leading,short,pinned⟩ := prefix_cells small
  let sourceData := publicData source
  let cells := pre ++ (xs ++ 0 :: sourceData)
  let words := o.cells ++ [0]
  have bound : Binds (b.plan source n).slots words cells := by
    exact PermutationTape.bind_append (x:=[]) leading (PermutationTape.bind_append bind
      (.variableSlot (PermutationTape.public_bind sourceData)))
  have range : InRange (b.plan source n) cells := by
    refine ⟨List.forall_mem_append.mpr ⟨short,List.forall_mem_append.mpr ⟨fit,?_⟩⟩,?_⟩
    · exact List.forall_mem_cons.mpr ⟨by change 0 < 2^256; decide,fun x mem =>
        Nat.lt_trans (ModuleFrame.public_bound source x mem) (by change 2^249 < 2^256; decide)⟩
    rw [bound.width]
    exact TextRecord.decoded_scope decoded
  have pins : Pins n (values cells) := pinned _
  have stored : Stores (values cells) pre.length (xs ++ [0]) := by
    have result := PermutationTape.stored pre (xs ++ [0]) sourceData
    rw [List.append_assoc pre,List.append_assoc xs] at result
    exact result
  rw [stores_append,leading.width,bind.width] at stored
  obtain ⟨gates,w,c,term⟩ := place _ pins stored.1 pins.unit
  have total : values cells ((prefixSlots n).length+b.slots.length) = 0 := stored.2.1
  refine ⟨words,cells,by simp [Block.project,project,words,weight,count],
    prepare_iff.mpr ⟨bound,range⟩,check_iff.mpr ⟨_,bound,range,?_⟩,term _ rfl⟩
  apply (independent _).mpr
  exact ⟨gates,by simp [Accept,Gate.holds,w,c,weight,count,total,pins.lo]⟩

theorem Produces.frame {globals : Core.Ctx} {a : Core.Ty} {source text : String}
    {r : Rule (outer globals) a} {e : Core.Evidence}
    (decoded : TextRecord.decodePlan text = some ((assemble r r.bits).plan source r.bits))
    (small : r.bits ≤ 256)
    (built : Produces r.bits 1 (prefixSlots r.bits).length (assemble r r.bits) (some e)
      Footprint.zero) :
    ∃ words cells, (assemble r r.bits).project e = some words ∧
      Record.prepare ((assemble r r.bits).plan source r.bits) words = some cells ∧
      Record.check ((assemble r r.bits).plan source r.bits) words = true ∧
      (assemble r r.bits).term (Record.values cells) = e :=
  frame_block decoded small built

#print axioms Produces.frame
end No.Routing

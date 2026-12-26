import ModuleFrameRound

/- A relative plan retains the exact input bytes and the choice of
   ordinary or literate syntax. Only the suffix of the path matters. -/
namespace No.LFRelative
set_option autoImplicit false
open Record (Slots)

def frameData (source path : String) : List Nat :=
  let ws := Compare.publicData source
  ws ++ [ws.length, if path.endsWith ".lno" then 4 else 3]

def frame (source path : String) : Slots := (frameData source path).map some

theorem frame_eq (source path : String) :
    frame source path = Compare.publicWords source ++
      [some (Compare.publicWords source).length,some (if path.endsWith ".lno" then 4 else 3)] := by
  simp [frame,frameData,Compare.publicWords]

theorem frame_length (source path : String) :
    (frame source path).length = (source.utf8ByteSize+30)/31 + 2 := by
  simp [frame,frameData,ModuleFrame.public_length]

theorem frame_bound {source : String} (size : source.utf8ByteSize ≤ 262144) (path : String) :
    ∀ w ∈ frameData source path, w < 2^256 := by
  rw [frameData]
  refine List.forall_mem_append.mpr ⟨fun x h => Nat.lt_trans (ModuleFrame.public_bound _ _ h)
    (by decide),?_⟩
  simp only [List.forall_mem_cons,ModuleFrame.public_length,List.not_mem_nil,
    false_implies,forall_const,and_true]
  split <;> omega

namespace SourceFrame

def recover (slots : Slots) : Option (String × Bool) := do
  let some tag :: some n :: rest := slots.reverse | failure
  guard (n ≤ rest.length ∧ (tag = 3 ∨ tag = 4))
  return (← ModuleFrame.readWords (rest.take n).reverse,tag == 4)

theorem roundtrip (front : Slots) (source path : String) :
    recover (front ++ frame source path) = some (source,path.endsWith ".lno") := by
  have take (ws : Slots) : (ws.reverse ++ front.reverse).take ws.length = ws.reverse := by
    simp
  cases h : path.endsWith ".lno" <;>
    simp [recover,frame_eq,h,guard,take,ModuleFrame.words_roundtrip]

theorem injective {xs ys : Slots} {source path other file : String}
    (eq : xs ++ frame source path = ys ++ frame other file) :
    source = other ∧ path.endsWith ".lno" = file.endsWith ".lno" := by
  have recovered := roundtrip xs source path
  rw [eq,roundtrip] at recovered
  exact Prod.mk.inj (Option.some.inj recovered.symm)

-- Legacy single-file plans end with a packed public word (at least
-- 256), module snapshots end with 1 and limb-lowered plans with 2.
theorem marker {slots : Slots} {result} (read : recover slots = some result) :
    ∃ t, slots.getLast? = some (some t) ∧ (t = 3 ∨ t = 4) := by
  unfold recover at read
  split at read <;> try contradiction
  rename_i tag n rest eq
  obtain ⟨_,valid,_⟩ := Option.bind_eq_some_iff.mp read
  simp [guard] at valid
  exact ⟨tag,by rw [← List.head?_reverse,eq]; rfl,by omega⟩

theorem foreign {slots : Slots} {t : Nat} (last : slots.getLast? = some (some t))
    (other : t ≠ 3 ∧ t ≠ 4) : recover slots = none := by
  cases read : recover slots with
  | none => rfl
  | some x =>
    obtain ⟨v,tag,allowed⟩ := marker read
    cases Option.some.inj (Option.some.inj (tag.symm.trans last))
    exact (allowed.elim other.1 other.2).elim

#guard
  let raw := "Ω\x00\n> local : station\n"
  let packed := [none,some 17] ++ frame raw "example.lno"
  recover packed == some (raw,true) &&
    recover (frame raw "example.no") == some (raw,false) &&
    (recover (packed ++ [some 1])).isNone

#print axioms marker
#print axioms foreign
#print axioms frame_eq
#print axioms frame_length
#print axioms frame_bound
#print axioms roundtrip
#print axioms injective
end SourceFrame
end No.LFRelative

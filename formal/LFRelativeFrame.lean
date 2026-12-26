import ModuleFrameRound

/- A relative plan retains the exact input bytes and the choice of
   ordinary or literate syntax. Only the suffix of the path matters. -/
namespace No.LFRelative
set_option autoImplicit false
open Record (Slots)

-- Use 3/4 for the direct relative layout and 5/6 for ground trees.
namespace Tagged
variable (base : Nat)

def frameData (source path : String) : List Nat :=
  let ws := Compare.publicData source
  ws ++ [ws.length, if path.endsWith ".lno" then (base+1) else base]

def frame (source path : String) : Slots := (frameData base source path).map some

theorem frame_eq (source path : String) :
    frame base source path = Compare.publicWords source ++
      [some (Compare.publicWords source).length,some (if path.endsWith ".lno" then (base+1) else base)] := by
  simp [frame,frameData,Compare.publicWords]

theorem frame_length (source path : String) :
    (frame base source path).length = (source.utf8ByteSize+30)/31 + 2 := by
  simp [frame,frameData,ModuleFrame.public_length]

theorem frame_bound (small : base + 1 < 2^256) {source : String}
    (size : source.utf8ByteSize ≤ 262144) (path : String) :
    ∀ w ∈ frameData base source path, w < 2^256 := by
  rw [frameData]
  refine List.forall_mem_append.mpr ⟨fun x h => Nat.lt_trans (ModuleFrame.public_bound _ _ h)
    (by decide),?_⟩
  simp only [List.forall_mem_cons,ModuleFrame.public_length,List.not_mem_nil,
    false_implies,forall_const,and_true]
  split <;> omega

def recover (slots : Slots) : Option (String × Bool) := do
  let some tag :: some n :: rest := slots.reverse | failure
  guard (n ≤ rest.length ∧ (tag = base ∨ tag = base + 1))
  return (← ModuleFrame.readWords (rest.take n).reverse,tag == base + 1)

theorem roundtrip (front : Slots) (source path : String) :
    recover base (front ++ frame base source path) = some (source,path.endsWith ".lno") := by
  have take (ws : Slots) : (ws.reverse ++ front.reverse).take ws.length = ws.reverse := by
    simp
  cases h : path.endsWith ".lno" <;>
    simp [recover,frame_eq,h,guard,take,ModuleFrame.words_roundtrip]

theorem injective {xs ys : Slots} {source path other file : String}
    (eq : xs ++ frame base source path = ys ++ frame base other file) :
    source = other ∧ path.endsWith ".lno" = file.endsWith ".lno" := by
  have recovered := roundtrip base xs source path
  rw [eq,roundtrip] at recovered
  exact Prod.mk.inj (Option.some.inj recovered.symm)

-- Legacy single-file plans end with a packed public word (at least
-- 256), module snapshots end with 1 and limb-lowered plans with 2.
theorem marker {slots : Slots} {result} (read : recover base slots = some result) :
    ∃ t, slots.getLast? = some (some t) ∧ (t = base ∨ t = base + 1) := by
  unfold recover at read
  split at read <;> try contradiction
  rename_i tag n rest eq
  obtain ⟨_,valid,_⟩ := Option.bind_eq_some_iff.mp read
  simp [guard] at valid
  exact ⟨tag,by rw [← List.head?_reverse,eq]; rfl,by omega⟩

theorem foreign {slots : Slots} {t : Nat} (last : slots.getLast? = some (some t))
    (other : t ≠ base ∧ t ≠ base + 1) : recover base slots = none := by
  cases read : recover base slots with
  | none => rfl
  | some x =>
    obtain ⟨v,tag,allowed⟩ := marker base read
    cases Option.some.inj (Option.some.inj (tag.symm.trans last))
    exact (allowed.elim other.1 other.2).elim

end Tagged

abbrev frameData := Tagged.frameData 3
abbrev frame := Tagged.frame 3

theorem frame_eq (source path : String) :
    frame source path = Compare.publicWords source ++
      [some (Compare.publicWords source).length,some (if path.endsWith ".lno" then 4 else 3)] :=
  Tagged.frame_eq 3 source path

theorem frame_length (source path : String) :
    (frame source path).length = (source.utf8ByteSize+30)/31 + 2 :=
  Tagged.frame_length 3 source path

theorem frame_bound {source : String} (size : source.utf8ByteSize ≤ 262144) (path : String) :
    ∀ w ∈ frameData source path, w < 2^256 :=
  Tagged.frame_bound 3 (by decide) size path

namespace SourceFrame

abbrev recover := Tagged.recover 3

theorem roundtrip (front : Slots) (source path : String) :
    recover (front ++ frame source path) = some (source,path.endsWith ".lno") :=
  Tagged.roundtrip 3 front source path

theorem injective {xs ys : Slots} {source path other file : String}
    (eq : xs ++ frame source path = ys ++ frame other file) :
    source = other ∧ path.endsWith ".lno" = file.endsWith ".lno" :=
  Tagged.injective 3 eq

theorem marker {slots : Slots} {result} (read : recover slots = some result) :
    ∃ t, slots.getLast? = some (some t) ∧ (t = 3 ∨ t = 4) :=
  Tagged.marker 3 read

theorem foreign {slots : Slots} {t : Nat} (last : slots.getLast? = some (some t))
    (other : t ≠ 3 ∧ t ≠ 4) : recover slots = none :=
  Tagged.foreign 3 last other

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

namespace Ground
abbrev frameData := Tagged.frameData 5
abbrev frame := Tagged.frame 5

theorem frame_eq (source path : String) :
    frame source path = Compare.publicWords source ++
      [some (Compare.publicWords source).length,some (if path.endsWith ".lno" then 6 else 5)] :=
  Tagged.frame_eq 5 source path

theorem frame_length (source path : String) :
    (frame source path).length = (source.utf8ByteSize+30)/31 + 2 :=
  Tagged.frame_length 5 source path

theorem frame_bound {source : String} (size : source.utf8ByteSize ≤ 262144) (path : String) :
    ∀ w ∈ frameData source path, w < 2^256 :=
  Tagged.frame_bound 5 (by decide) size path

namespace SourceFrame

abbrev recover := Tagged.recover 5

theorem roundtrip (front : Slots) (source path : String) :
    recover (front ++ frame source path) = some (source,path.endsWith ".lno") :=
  Tagged.roundtrip 5 front source path

theorem injective {xs ys : Slots} {source path other file : String}
    (eq : xs ++ frame source path = ys ++ frame other file) :
    source = other ∧ path.endsWith ".lno" = file.endsWith ".lno" :=
  Tagged.injective 5 eq

theorem marker {slots : Slots} {result} (read : recover slots = some result) :
    ∃ t, slots.getLast? = some (some t) ∧ (t = 5 ∨ t = 6) :=
  Tagged.marker 5 read

theorem foreign {slots : Slots} {t : Nat} (last : slots.getLast? = some (some t))
    (other : t ≠ 5 ∧ t ≠ 6) : recover slots = none :=
  Tagged.foreign 5 last other

#guard
  let raw := "Ω\x00\n> local : station\n"
  let packed := [none,some 17] ++ frame raw "example.lno"
  recover packed == some (raw,true) &&
    recover (frame raw "example.no") == some (raw,false) &&
    (recover ([some 1] ++ LFRelative.frame raw "example.lno")).isNone &&
    (LFRelative.SourceFrame.recover packed).isNone

#print axioms marker
#print axioms foreign
#print axioms frame_eq
#print axioms frame_length
#print axioms frame_bound
#print axioms roundtrip
#print axioms injective
end SourceFrame
end Ground
end No.LFRelative

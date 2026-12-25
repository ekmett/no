import RecordBytes
import Ascii

/- The canonical file printed by no-replay --boundary. The CLI supplies
   the final LF, including for a record with no transmitted words. -/
namespace No.Boundary
open Record

def render (data : List Nat) : String :=
  String.mk ("$boundary".data ++
    (data.flatMap fun n => ' ' :: (toString n).data) ++ ['\n'])

private theorem tokens {data : List Nat} (small : ∀ n ∈ data, n < 10^160) :
    (data.map toString).mapM TextRecord.number = some data ∧
    ∀ s ∈ data.map toString, ∀ c ∈ s.data, c.isDigit = true := by
  induction data with
  | nil => exact ⟨rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨size,rest⟩ := List.forall_mem_cons.mp small
    obtain ⟨token,digit⟩ := RecordLimbs.printed size
    obtain ⟨read,valid⟩ := ih rest
    exact ⟨by simp [List.mapM_cons,token,read],List.forall_mem_cons.mpr ⟨digit,valid⟩⟩

private theorem spelling {data : List Nat} (small : ∀ n ∈ data, n < 10^160) :
    compactFields (render data) = some (data.map toString) ∧
    (data.map toString).mapM TextRecord.number = some data ∧
    ∀ c ∈ (render data).data, c.toNat < 128 := by
  obtain ⟨read,valid⟩ := tokens small
  have separated : ∀ s ∈ data.map toString, ∀ c ∈ s.data, c ≠ ' ' ∧ c ≠ '\n' := by
    intro s mem c hit
    have digit := valid s mem c hit
    constructor <;> rintro rfl <;> contradiction
  refine ⟨(compactFields_eq separated).mpr ⟨_,.inr rfl,by simp [render,List.flatMap_map]⟩,read,?_⟩
  intro c mem
  rw [render] at mem
  rcases List.mem_append.mp mem with body | lf
  · rcases List.mem_append.mp body with header | words
    · exact (show ∀ c ∈ "$boundary".data, c.toNat < 128 by decide) c header
    · obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp words
      rcases List.mem_cons.mp inside with rfl | hit
      · decide
      · have digit := valid _ (List.mem_map_of_mem hx) c hit
        simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq,UInt32.le_iff_toNat_le] at digit
        have hi : c.toNat ≤ 57 := digit.2
        omega
  · obtain rfl := List.mem_singleton.mp lf
    decide

-- Start with the checked variable record. Packing, decimal emission,
-- splitting, parsing and slot replay recover all original cells.
theorem emitted {source p full xs} (parsed : TextRecord.decodePlan source = some p)
    (ready : prepare p full = some xs) (checked : check p full = true) :
    let text := render (pack p xs)
    String.fromUTF8? text.toUTF8 = some text ∧
    record p text = some full ∧
    RecordLimbs.compactBytes source text.toUTF8 = some (Encoding.cells (p.width/16) xs) := by
  obtain ⟨fields,nums,ascii⟩ := spelling (RecordLimbs.packed_bound parsed ready)
  have utf := Ascii.roundtrip ascii
  have got : record p (render (pack p xs)) = some full := by
    simp [record,fields,nums,guard,roundtrip ready checked]
  exact ⟨utf,got,RecordLimbs.compactBytes_iff.mpr
    ⟨_,_,_,_,parsed,utf,Option.isSome_iff_exists.mpr ⟨_,fields⟩,got,ready,checked,rfl⟩⟩

#print axioms emitted
end No.Boundary

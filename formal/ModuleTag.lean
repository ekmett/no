import Applications
import PublicExtend
import ModuleFrameRound

namespace No.ModuleTag
open Record (Plan Binds prepare values)

-- n counts packed public words. Neither fixed slot consumes assignment data.
def tag (p : Plan) (n : Nat) := PublicExtend.plan p [.lit n,.lit 1]

def Valid (p : Plan) (n : Nat) :=
  PublicExtend.Scoped p ∧ n < 2^p.width ∧ 1 < 2^p.width

instance (p : Plan) (n : Nat) : Decidable (Valid p n) := by
  unfold Valid
  infer_instance

theorem slots (p : Plan) (n : Nat) :
    (tag p n).slots = p.slots ++ [some n,some 1] := rfl

theorem gates (p : Plan) (n : Nat) : (tag p n).gates = p.gates := by
  rw [tag,PublicExtend.plan_cons]
  change (PublicExtend.one _ _).gates = _
  simp [PublicExtend.one_gates,PublicExtend.Op.gates]

private theorem extend {s ws xs} (b : Binds s ws xs) (n : Nat) :
    Binds (s ++ [some n,some 1]) ws (xs ++ [n,1]) := by
  induction b with
  | nil => exact .constant (.constant .nil)
  | constant _ ih => exact .constant ih
  | variableSlot _ ih => exact .variableSlot ih

variable {p : Plan} {n : Nat} {words xs : List Nat}

private theorem before (ok : Valid p n) (ready : prepare (tag p n) words = some xs) :
    prepare p words = some (xs.take p.slots.length) := by
  obtain ⟨b,fit,_⟩ := Record.prepare_iff.mp ready
  rw [slots] at b
  have count : words.length = p.slots.count none := by simpa using Compare.count b
  have start := Compare.take_binding b
  rw [← count,List.take_length] at start
  exact Record.prepare_iff.mpr ⟨start,fun _ h => fit _ (List.mem_of_mem_take h),by
    rw [start.width]; exact ok.1⟩

theorem prepared (ok : Valid p n) (ready : prepare p words = some xs) :
    prepare (tag p n) words = some (xs ++ [n,1]) := by
  obtain ⟨b,fit,room⟩ := Record.prepare_iff.mp ready
  refine Record.prepare_iff.mpr ⟨extend b n,?_,?_⟩
  · change ∀ x ∈ xs ++ [n,1], x < 2^p.width
    exact List.forall_mem_append.mpr ⟨fit,by simp [ok.2]⟩
  · rw [gates,List.length_append]
    exact fun g hg i hi => Nat.lt_of_lt_of_le (room g hg i hi) (Nat.le_add_right ..)

theorem prepare_eq (ok : Valid p n) :
    prepare (tag p n) words = (prepare p words).map (· ++ [n,1]) := by
  cases ready : prepare p words with
  | none =>
    cases tagged : prepare (tag p n) words with
    | none => rfl
    | some xs =>
      have impossible := before ok tagged
      rw [ready] at impossible
      contradiction
  | some xs => exact prepared ok ready

theorem checked (ok : Valid p n) :
    Record.check (tag p n) words = true ↔ Record.check p words = true := by
  unfold Record.check
  rw [prepare_eq ok,gates]
  cases ready : prepare p words with
  | none => rfl
  | some xs =>
    simp only [Option.map_some,List.all_eq_true,Record.test_iff]
    have room := (Record.prepare_iff.mp ready).2.2
    exact forall_congr' fun g => forall_congr' fun hg => congr_gate g fun i hi => by
      simp only [values,List.getElem?_toArray,List.getElem?_append_left (room g hg i hi)]

private theorem empty (s : String) (h : s.utf8ByteSize = 0) : s = "" := by
  have eq : s.toUTF8 = "".toUTF8 := by
    apply ByteArray.ext
    suffices h : s.toUTF8.data = #[] by rw [h]; rfl
    apply Array.eq_empty_of_size_eq_zero
    change s.toUTF8.size = 0
    rw [String.size_toUTF8,h]
  have good := Utf8.roundtrip s
  rw [eq,Utf8.roundtrip] at good
  exact (Option.some.inj good).symm

-- Even a literate file must have at least one byte to supply its target.
open EventText (readSegment)

private theorem segmentEmpty : readSegment false false false [] =
    some ⟨{},∅,[],[],none⟩ := by
  unfold readSegment
  dsimp only
  rw [Std.Range.forIn_eq_forIn_range']
  rfl

private theorem emptyHeader : EventText.header "" = none := by
  change Option.map Prod.fst (do
    let result ← (do
      let r ← readSegment false false false []
      let some (name,goal) := r.target | failure
      return ((r.state.header name goal,r.marks,r.defs),r.names,r.state.budget))
    return result.1) = none
  rw [segmentEmpty]
  rfl

theorem target_last {source path} (t : Applications.Target source path) :
    ∃ x, t.program.tape.slots.getLast? = some (some x) ∧ 256 ≤ x := by
  have nonempty : source.utf8ByteSize ≠ 0 := by
    intro h
    obtain ⟨code,_,size,parsed⟩ := Applications.header_code t.parsed
    rw [empty code (size.trans h),emptyHeader] at parsed
    contradiction
  obtain ⟨x,endWord,bound⟩ := ModuleFrame.public_last source nonempty
  obtain ⟨front,layout⟩ := t.program.bound
  exact ⟨x,by simp [layout,List.getLast?_append,Compare.publicWords,endWord],bound⟩

theorem separated (p : Plan) (n : Nat) {source path} (t : Applications.Target source path) :
    (tag p n).slots ≠ t.program.tape.slots := by
  intro eq
  obtain ⟨x,last,bound⟩ := target_last t
  rw [← eq,slots] at last
  simp [List.getLast?_append] at last
  omega

#print axioms prepare_eq
#print axioms checked
#print axioms separated

end No.ModuleTag

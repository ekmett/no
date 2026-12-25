import AnswerDecimal
import DecimalText
import SlotBits

/- Recover argument boundaries, visible numbers and implicit markers
   from emitted text. Count prefixes of entire answer lines. -/
namespace No.AnswerKey
open AnswerSupport (argument)

-- Separators, sign and implicitness are visible without knowing
-- the magnitude width. Strip punctuation to recover the number.
private theorem marks (z : Int) (b : Bool) :
    let cs := (argument b z).data
    ' ' ∉ cs ∧ ('{' ∈ cs ↔ b = true) ∧ ('-' ∈ cs ↔ z < 0) ∧
      DecimalText.decimalValue (cs.filter Char.isDigit) = z.natAbs := by
  obtain ⟨outside,kept,value⟩ := DecimalText.punctuation z.natAbs
  cases b <;> by_cases neg : z < 0 <;>
    simp [argument,neg,List.filter_append,kept,value,outside ' ' (by decide),
      outside '{' (by decide),outside '-' (by decide)]

theorem argument_eq (b c : Bool) (x y : Int) :
    argument b x = argument c y ↔ b = c ∧ x = y := by
  refine ⟨fun eq => ?_,by rintro ⟨rfl,rfl⟩; rfl⟩
  obtain ⟨_,tag,sign,value⟩ := marks x b
  obtain ⟨_,kind,negative,digits⟩ := marks y c
  rw [eq] at tag sign value
  have same := sign.symm.trans negative
  have mag := value.symm.trans digits
  exact ⟨Bool.eq_iff_iff.mpr (tag.symm.trans kind),by omega⟩

open DecimalText (separated spaced_unique)

private def columns (flags : Nat → Bool) (xs : List Int) :=
  xs.mapIdx fun i => argument (flags i)

private theorem spaces (flags xs) : ∀ x ∈ columns flags xs, ' ' ∉ x.data := by
  induction xs generalizing flags with
  | nil => simp [columns]
  | cons x xs ih =>
    rw [columns,List.mapIdx_cons]
    exact List.forall_mem_cons.mpr ⟨(marks x _).1,ih (fun i => flags (i+1))⟩

private theorem columns_eq (xs ys : List Int) (f g) :
    columns f xs = columns g ys ↔ xs = ys ∧ ∀ i < xs.length, f i = g i := by
  induction xs generalizing ys f g with
  | nil => cases ys <;> simp [columns]
  | cons x xs ih =>
    cases ys with
    | nil => simp [columns]
    | cons y ys =>
      have step : (∀ i < xs.length + 1, f i = g i) ↔
          f 0 = g 0 ∧ ∀ i < xs.length, f (i+1) = g (i+1) := by
        constructor
        · intro h
          exact ⟨h _ (by omega),fun i hi => h _ (by omega)⟩
        · rintro ⟨start,next⟩ (_|i) bound
          · exact start
          · exact next i (by omega)
      rw [columns,columns,List.mapIdx_cons,List.mapIdx_cons,List.cons.injEq,argument_eq,
        ← columns,← columns,ih,List.cons.injEq,List.length_cons,step]
      simp [and_assoc,and_comm,and_left_comm]

private theorem line_eq (head f g xs ys) :
    String.intercalate " " (head :: columns f xs) =
      String.intercalate " " (head :: columns g ys) ↔
      xs = ys ∧ ∀ i < xs.length, f i = g i := by
  rw [← columns_eq]
  refine ⟨fun eq => ?_,congrArg (fun fields => String.intercalate " " (head::fields))⟩
  have raw := congrArg String.data eq
  rw [separated,separated] at raw
  exact spaced_unique (spaces f _) (spaces g _) (List.append_cancel_left raw)

theorem displayed {xs ys : List Cell} (vx : Valid xs) (vy : Valid ys)
    (head : String) (f g) :
    writeKey head f (encode xs) = writeKey head g (encode ys) ↔
      xs.map Cell.value = ys.map Cell.value ∧ ∀ i < xs.length, f i = g i := by
  rw [write_eq vx,write_eq vy]
  simpa using line_eq head f g (xs.map Cell.value) (ys.map Cell.value)

theorem display_injective {sorts xs ys} (left : Typed sorts xs) (right : Typed sorts ys)
    (head hidden) :
    writeKey head hidden (encode xs) = writeKey head hidden (encode ys) ↔
      encode xs = encode ys := by
  rw [displayed left.1 right.1,injective left.1 right.1,left.2,right.2]
  simp

open AnswerSupport (render)
open AnswerShuffle (Key)

theorem render_eq (q : SignedText.Query) (xs ys : Key) :
    render q xs = render q ys ↔ xs = ys := by
  have fields (vs : List Int) : columns (fun _ => false) vs = vs.map (argument false) := by
    apply List.ext_getElem?
    intro i
    simp [columns,List.getElem?_mapIdx]
  rw [render,render,← fields,← fields,line_eq]
  simp

theorem prefix_eq (q : SignedText.Query) (xs ys : List Key) :
    (xs.map (render q)).isPrefixOf (ys.map (render q)) = xs.isPrefixOf ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have eq : (render q x == render q y) = (x == y) := by
        rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,render_eq]
      rw [List.map_cons,List.map_cons,List.isPrefixOf,List.isPrefixOf,eq,ih]

-- Compare prefixes as lists of complete lines. Each feasible output
-- prefix has the same factor from the discarded bit chunks.
theorem printed_count {a p} {seen rest : List Key} (ok : AffineLine.compile a = some p)
    (feasible : (seen ++ rest).Perm (AffineLine.keys a p)) (c limit) {ks : List Nat}
    (size : ks.length = RankedRuns.size p.runs) :
    (BitTape.selected ks fun ts => (AffineLine.publish c limit a p ts).any fun issued =>
      (seen.map (render a.query)).isPrefixOf (issued.map (render a.query))).length =
      if AffineLine.allPass c limit a p then AnswerOrder.factorial rest.length * BitTape.multiplicity ks
      else 0 := by
  simp only [prefix_eq]
  exact BitTape.publication_count ok feasible c limit size

#print axioms render_eq
#print axioms prefix_eq
#print axioms printed_count
#print axioms argument_eq
#print axioms displayed
#print axioms display_injective
end No.AnswerKey

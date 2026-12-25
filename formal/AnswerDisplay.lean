import AnswerDecimal
import DecimalText
import SlotBits

/- Recover argument boundaries, visible numbers and implicit markers
   from emitted text. Count prefixes of entire answer lines. -/
namespace No.AnswerKey
open AnswerSupport (argument)

-- The LF reader supplies the types and the census supplies coverage.
-- Binary-key order then fixes the same initial deck as numeric sorting.
def signature (a : AffineCover.Dense.Alternative) :=
  AnswerSupport.select a.mask (a.query.args.toList.map (fun x => !x.natural))

theorem sorted_table {a p} (ok : AffineLine.compile a = some p) {rows : List (List Cell)}
    (typed : ∀ y ∈ rows, Typed (signature a) y)
    (sorted : (rows.map encode).Pairwise (fun x y => cmp x y = .lt))
    (support : ∀ k, k ∈ rows.map (·.map Cell.value) ↔ ∃ vs, SignedText.Statement a.query vs ∧
      AnswerSupport.select a.mask vs.toList = k) (ts) :
    SwapRemove.draw (rows.map (·.map Cell.value)).toArray ts = AffineLine.order a p ts :=
  SwapRemove.sorted_table ok ((ordered typed).mp sorted) support ts

-- Only multi-limb arguments enter the long division loop.
private def text : Limbs32 → String
  | [] => "0"
  | [x] => toString x.toNat
  | xs => decimal xs

private theorem text_eq (xs : Limbs32) : text xs = toString (magnitude xs) := by
  match xs with
  | [] => rfl
  | [x] => simp [text,magnitude,Limbs.value]
  | _::_::_ => exact decimal_eq _

def Frame.spell (hidden : Bool) (f : Frame) : String :=
  let body := if f.tag = .negative then "-" ++ text f.limbs else text f.limbs
  if hidden then "{" ++ body ++ "}"
  else if f.tag = .negative then "(" ++ body ++ ")"
  else body

theorem spell_eq {x : Cell} (valid : x.Valid) (hidden : Bool) :
    Frame.spell hidden x.frame = AnswerSupport.argument hidden x.value := by
  have value : magnitude x.frame.limbs = x.digits.magnitude := (Digits.exact valid.1).2
  have sign : x.tag = .negative ↔ x.value < 0 := by
    have pos := valid.2
    unfold Cell.value
    split <;> simp_all
  have abs : x.value.natAbs = x.digits.magnitude := by
    unfold Cell.value
    split <;> simp
  rw [Frame.spell,text_eq,value,AnswerSupport.argument,abs]
  simp only [Cell.frame,sign]
  cases hidden <;> by_cases neg : x.value < 0 <;> simp [neg,String.append_assoc]
  all_goals rw [← String.append_assoc]; rfl

-- The output builder visits the source spine in order. Implicit
-- fields keep braces even when the contained integer is negative.
def writeKey (head : String) (hidden : Nat → Bool) (parts : List Part) :=
  String.intercalate " " (head :: (arguments parts).mapIdx (fun i => Frame.spell (hidden i)))

theorem write_eq {xs : List Cell} (valid : Valid xs) (head : String) (hidden : Nat → Bool) :
    writeKey head hidden (encode xs) =
      String.intercalate " " (head :: (xs.map Cell.value).mapIdx (fun i => AnswerSupport.argument (hidden i))) := by
  rw [writeKey,arguments_eq]
  congr 2
  induction xs generalizing hidden with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp valid
    simp only [List.map_cons,List.mapIdx_cons,spell_eq ok,ih rest (fun i => hidden (i+1))]

theorem explicit {xs : List Cell} (valid : Valid xs) (q : SignedText.Query) :
    writeKey q.name (fun _ => false) (encode xs) =
      AnswerSupport.render q (xs.map Cell.value) := by
  have fields (xs : List Int) : xs.mapIdx (fun _ => AnswerSupport.argument false) =
      xs.map (AnswerSupport.argument false) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.mapIdx_cons,ih]; rfl
  rw [write_eq valid,fields]
  rfl

#guard Id.run do
  let n : Cell := ⟨.negative,.pooled ([1] ++ List.replicate 18 0 ++ [1])⟩
  let x : Cell := ⟨.nonnegative,.inline [10000000001,0,0,0]⟩
  let z : Cell := ⟨.nat,.inline [0,0,0,0]⟩
  let mag := toString ((2:Nat)^608+1)
  return writeKey "p" (· == 0) (encode [n,z,x,n]) ==
    "p {-" ++ mag ++ "} 0 10000000001 (-" ++ mag ++ ")"

#print axioms sorted_table
#print axioms spell_eq
#print axioms write_eq
#print axioms explicit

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
theorem printed_count {a p} {seen rest : List Key} (ok : AffineLine.Ranked a p)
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

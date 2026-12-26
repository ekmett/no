import SupportBody
import MaskedAD

/- A direct masked opening reads only the retained payload and three
   reserve columns. The zero extension below is internal to the proof.
   No lane coordinates occur in the committed input or the request. -/
namespace No.GoldOpening
open RetainedRecord PaddingMask Encoding
open PublicMatrix (Witness coins)
open WireOpening (Reply linear)
variable {P : Record.Plan} {c : Profile P} {h : Nat} {header b : Bytes}
  {x : Witness (.retained P c) h}

def size (P : Record.Plan) (c : Profile P) (h : Nat) :=
  (widths P c).sum + 3*h*64

def unused (P : Record.Plan) (c : Profile P) (h : Nat) :=
  ((SupportOpening.live (.retained P c)).length + 3*h)*64

def read (P : Record.Plan) (c : Profile P) (h : Nat) (header b : Bytes) :=
  SupportBody.read P c h header (b ++ List.replicate (unused P c h) 0)

theorem exact_length :
    (read P c h header b).isSome ↔ Valid P ∧ b.length = size P c h := by
  rw [read,SupportBody.exact_length,List.length_append,List.length_replicate,
    SupportBody.size,SupportOpening.draws,size,unused]
  exact and_congr_right fun _ => by omega

theorem length (hit : read P c h header b = some x) : b.length = size P c h :=
  (exact_length.mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)).2

theorem retained (hit : read P c h header b = some x) :
    reconstructWith P c (b.take (widths P c).sum) = some (x.record.inputs,x.record.words) := by
  have len := length hit
  have eq := SupportBody.reconstruct hit
  rw [List.take_append_of_le_length (by rw [len,size]; omega)] at eq
  exact eq

variable {F : Type} [Lean.Grind.Field F] {q : Nat} {s : Schedule F}

def request (P : Record.Plan) (c : Profile P) (h : Nat) (s : Schedule F)
    (cast : Nat → F) (u : F) (j : Column) :=
  (MaskedAD.request P c h s cast u j).take (size P c h)

theorem shape (P : Record.Plan) (c : Profile P) (count : s.reserve.length = h)
    (cast : Nat → F) (u : F) (j : Column) :
    (request P c h s cast u j).length = size P c h ∧
      MaskedAD.request P c h s cast u j =
        request P c h s cast u j ++ List.replicate (unused P c h) 0 := by
  let head := RetainedOpening.request P c.allow c.bytes cast s.n s.active u (MaskedAD.slot j)
  let cols := MaskedAD.columns (MaskedAD.reserve cast s.n u s.reserve)
    (List.replicate (h*64) 0) j
  have len : (head ++ cols).length = size P c h := by
    cases j <;> simp only [head,cols,List.length_append,MaskedAD.columns,MaskedAD.head_length,
      MaskedAD.reserve_length,List.length_replicate,count,size] <;> omega
  rw [request,MaskedAD.request,← List.append_assoc,← len,List.take_left]
  exact ⟨rfl,rfl⟩

theorem reply [DecidableEq F] (hit : read P c h header b = some x)
    (e : Air.Encoding F q) (valid : s.Valid) (count : s.reserve.length = h)
    {u : F} (away : u^s.n ≠ 1) (j : Column) :
    linear e.cast (request P c h s e.cast u j) b =
      (MaskedWire.respond s x.record e.cast (coins x s e.cast count) u).get (MaskedAD.slot j) := by
  obtain ⟨len,eq⟩ := shape P c count e.cast u j
  have atColumn := MaskedAD.reply hit e valid count away j
  rw [eq,SupportDot.linear_append _ _ _ _ _ (len.trans (length hit).symm),
    MaskedAD.linear_zero,Lean.Grind.Semiring.add_zero] at atColumn
  exact atColumn

open Record Compare

def pack (P : Plan) (xs : List Nat) (reserve : Bytes) : Bytes :=
  let ring := compile P
  let profile := CompareWidths.profile P
  encodeFor ring profile.allow profile.bytes (values xs) ++ reserve

-- Arbitrary reserve bytes work, including zeros. Only the honest
-- direction uses the bounds inferred from accepted comparisons.
theorem honest {inputs : List Nat} {reserve : Bytes} (ok : Valid P) (yes : check P inputs = true)
    (header : Bytes) (len : reserve.length = 3*h*64) :
    ∃ full xs x, expand P inputs = some full ∧ prepare (compile P) full = some xs ∧
      read (compile P) (CompareWidths.profile P) h header (pack P xs reserve) = some x ∧
      x.record.inputs = full ∧ x.record.words = xs := by
  obtain ⟨ys,bind,range,_⟩ := check_iff.mp yes
  have ready : prepare P inputs = some ys := prepare_iff.mpr ⟨bind,range⟩
  have pos : 0 < P.width := Nat.lt_of_lt_of_le (by decide) ok.1
  let scratch := witness (values ys) P.gates
  let full := inputs ++ scratch
  have pass : check (compile P) full = true := (compile_iff ready pos _).mpr ⟨yes,rfl⟩
  obtain ⟨xs,bound,fit,_⟩ := check_iff.mp pass
  have prepared : prepare (compile P) full = some xs := prepare_iff.mpr ⟨bound,fit⟩
  let profile := CompareWidths.profile P
  let bs := encodeFor (compile P) profile.allow profile.bytes (values xs)
  have sizeOk : (pack P xs reserve).length = size (compile P) profile h := by
    rw [pack,List.length_append,len,encode_size]; rfl
  obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp
    ((exact_length (header:=header)).mpr ⟨ok.compile,sizeOk⟩)
  refine ⟨full,xs,x,expand_iff.mpr ⟨ys,ready,pos,yes,rfl⟩,prepared,hit,?_⟩
  have prefix_eq : (pack P xs reserve).take (widths (compile P) profile).sum = bs := by
    rw [← encode_size profile (values xs)]
    exact List.take_left
  have eq := retained hit
  rw [prefix_eq] at eq
  exact Prod.mk.inj (Option.some.inj (eq.symm.trans (CompareWidths.roundtrip ok prepared pass)))

-- In particular the reserve interpreted by every later field is the
-- same three 64-byte-per-entry columns fixed by the early input.
theorem canonical (hit : read P c h header b = some x) :
    header = x.header ∧ b = encodeFor P c.allow c.bytes (values x.record.words) ++
      MaskedAD.samples x .x ++ MaskedAD.samples x .y ++ MaskedAD.samples x .z := by
  obtain ⟨_,head,_,eq⟩ := SupportBody.read_iff.mp hit
  rw [MaskedAD.split] at eq
  simp only [← List.append_assoc] at eq
  have width := length hit
  refine ⟨head,(List.append_inj eq ?_).1.symm⟩
  simp only [List.length_append,encode_size,MaskedAD.samples_length,width,size]
  omega

-- The 256-bit triangle needs ten arithmetic bytes. Reserve growth
-- does not alter the public cap on the arithmetic payload.
#guard
  let P := Lowering.compile (Triangle.program 256)
  let r := compile P
  let c := CompareWidths.profile P
  size r c 1025 == 196810 && 255 * size r c 1025 < 2^28 &&
    RetainedBound.cap r c == 0 && RetainedBound.bits r c == 18

#print axioms exact_length
#print axioms retained
#print axioms canonical
#print axioms shape
#print axioms reply
#print axioms honest
end No.GoldOpening

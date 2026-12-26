import GoldOpening
import ReserveFactor

/- The prior carries one 64-byte value per data column. The late
   schedule still uses all its roots. Only the distinguished reserve
   position contributes to the early request. -/
namespace No.ScalarOpening
open PaddingMask RetainedRecord WireOpening Encoding
open PublicMatrix (Witness)
variable {P : Record.Plan} {c : Profile P} {header bs : Bytes}
  {x : Witness (.retained P c) 1} {F : Type} [Lean.Grind.Field F] {q : Nat}

def key (x : Witness (.retained P c) 1) (cast : Nat → F) (j : Column) :=
  cast (x.reserve j 0).val

def request (P : Record.Plan) (c : Profile P) (s : Schedule F)
    (b : F) (cast : Nat → F) (u : F) (j : Column) :=
  let head := RetainedOpening.request P c.allow c.bytes cast s.n s.active u (MaskedAD.slot j)
  let mask := block cast 64 (Wiring.weight s.n u b)
  head ++ MaskedAD.columns mask (List.replicate 64 0) j

theorem length (P : Record.Plan) (c : Profile P) (s : Schedule F)
    (b : F) (cast : Nat → F) (u : F) (j : Column) :
    (request P c s b cast u j).length = GoldOpening.size P c 1 := by
  cases j <;> simp only [request,MaskedAD.columns,List.length_append,List.length_replicate,
    block_length,MaskedAD.head_length,GoldOpening.size] <;> omega

set_option exponentiation.threshold 512 in
private theorem sample (x : Witness (.retained P c) 1) (e : Air.Encoding F q)
    (j : Column) (w : F) :
    linear e.cast (block e.cast 64 w) (MaskedAD.samples x j) = w * key x e.cast j := by
  let v := (x.reserve j 0).val
  have same : MaskedAD.samples x j = little 64 v := by
    simp [MaskedAD.samples,List.ofFn_succ,v]
  have eq := block_eval e w (little 64 v) [] []
  have fit : v < 256^64 := (x.reserve j 0).isLt
  rw [same]
  simpa only [little_length,List.append_nil,roundtrip fit,linear,Lean.Grind.Semiring.add_zero]
    using eq

theorem reply [DecidableEq F] (hit : GoldOpening.read P c 1 header bs = some x)
    (e : Air.Encoding F q) {s : Schedule F} (valid : s.Valid) {b u : F}
    (root : b ∈ s.reserve) (away : u^s.n ≠ 1) (j : Column) :
    linear e.cast (request P c s b e.cast u j) bs =
      (MaskedWire.respond s x.record e.cast (ScalarReserve.seed s b (key x e.cast)) u).get
        (MaskedAD.slot j) := by
  have cert := (GoldOpening.exact_length.mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)).1
  have eq := Rows.direct_retained (x.record.read cert) e s.n s.active u
  change Rows.direct e.cast (.retained P c) s.n s.active u x.record.block = _ at eq
  have only (k : Column) : Opening.interpolate s.n
      (s.noise (ScalarReserve.seed s b (key x e.cast)) k) s.roots u =
        Wiring.weight s.n u b * key x e.cast k :=
    ScalarReserve.seed_eq s valid b root _ _ _ away
  rw [(GoldOpening.canonical hit).2,MaskedWire.respond,eq]
  cases j <;>
    simp (disch := simp only [MaskedAD.head_length,encode_size,block_length,List.length_append,
        List.length_replicate,MaskedAD.samples_length,Nat.one_mul]) only
      [request,MaskedAD.columns,List.append_assoc,SupportDot.linear_append,MaskedAD.linear_zero,
        sample,Reply.get,RetainedOpening.direct,MaskedAD.slot,only] <;> grind

#print axioms length
#print axioms reply
end No.ScalarOpening

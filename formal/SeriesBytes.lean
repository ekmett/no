import SeriesData

/- Each source has its own padded tape length. Expose the nonces
   in row order without discarding repeated draws or refusals. -/
namespace No.Series
set_option autoImplicit false
set_option exponentiation.threshold 520
open Encoding (Bytes)
open NativeFri (Suite)
open SingleRelease (nonces)
open GoldWriterBatch (byteTapes release seeds issue)
open BatchHybrid (product)
open LateMask (Close)
noncomputable section

def streams (rs : List Row) (h : Suite) :=
  product (rs.map fun r => (byteTapes r.P).map (release r.src h r.words))

def seeded (ps : List Position) (h : Suite) :=
  product (ps.map fun p => (seeds p.1.supply p.2).map (issue p.1.src h p.1.assigned))

theorem streams_positive (rs : List Row) (h : Suite) : 0 < (streams rs h).length := by
  apply BatchHybrid.positive_map
  intro r _
  rw [List.length_map]
  exact GoldWriterBatch.byte_pos _

theorem seeded_positive (ps : List Position) (h : Suite) : 0 < (seeded ps h).length := by
  apply BatchHybrid.positive_map
  intro p _
  rw [List.length_map,GoldWriterBatch.seeds_length]
  exact GoldWriterBatch.count_pos _

private theorem product_cons {A : Type} (xs : List A) (rest : List (List A)) :
    (product (xs::rest)).length = xs.length * (product rest).length := by
  simp only [product,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]

theorem streams_length (rs : List Row) (h k : Suite) :
    (streams rs h).length = (streams rs k).length := by
  induction rs with
  | nil => simp only [streams,List.map_nil]
  | cons r rs ih =>
    unfold streams at *
    simp only [List.map_cons,product_cons,List.length_map,ih]

theorem seeded_count (ps : List Position) (h : Suite) :
    (seeded ps h).length = (ps.map fun p => GoldWriterBatch.count p.1.supply).foldr (· * ·) 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold seeded at *
    rw [List.map_cons,product_cons,List.length_map,GoldWriterBatch.seeds_length,ih,
      List.map_cons,List.foldr_cons]

theorem seeded_length (rs : List Row) (bs : List Bytes) (size : bs.length = rs.length) (h : Suite) :
    (seeded (rs.zip bs) h).length =
      (rs.map fun x => GoldWriterBatch.count x.supply).foldr (· * ·) 1 := by
  rw [seeded_count]
  have eq : (rs.zip bs).map Prod.fst = rs := List.map_fst_zip (by omega)
  have lifted := congrArg (List.map fun x : Row => GoldWriterBatch.count x.supply) eq
  rw [List.map_map] at lifted
  exact congrArg (List.foldr (· * ·) 1) lifted


theorem streams_nil (h : Suite) : streams [] h = [[]] := by
  simp only [streams,List.map_nil,product]

theorem streams_cons (r : Row) (rs : List Row) (h : Suite) :
    streams (r::rs) h = (byteTapes r.P).flatMap fun t =>
      (streams rs h).map (release r.src h r.words t :: ·) := by
  simp only [streams,List.map_cons,product,List.flatMap_map]

-- Pull the independent nonce draws out of a product of row-specific
-- populations. A repeated nonce still has its own position.
theorem nonce_product {I A X : Type} (rs : List I) (draws : List A) (f : I × A → List X) :
    (product (rs.map fun r => draws.flatMap fun b => f (r,b))).Perm
      ((Sampling.draws draws rs.length).flatMap fun bs => product ((rs.zip bs).map f)) := by
  induction rs with
  | nil => simp [product,Sampling.draws]
  | cons r rs ih =>
    simp only [List.map_cons,product,List.length_cons,Sampling.draws,List.flatMap_assoc,
      List.flatMap_map,List.zip_cons_cons]
    apply GoldView.Script.groups
    intro b _
    let rest := Sampling.draws draws rs.length
    let next := fun bs => product ((rs.zip bs).map f)
    apply List.Perm.trans (l₂ := (f (r,b)).flatMap fun a => (rest.flatMap next).map (a :: ·))
    · exact GoldView.Script.groups _ _ _ (fun a _ => ih.map (a :: ·))
    have flip := (MaskedView.swap (f (r,b)) rest
      (fun a bs => (next bs).map (a :: ·))).flatMap_right id
    simpa only [List.flatMap_assoc,List.flatMap_map,id_eq,List.map_flatMap,rest,next] using flip

private theorem independent {I A : Type} (rs : List I) (f g : I → List A) {q : Nat}
    (live : ∀ i ∈ rs, 0 < (f i).length ∧ 0 < (g i).length)
    (single : ∀ i ∈ rs, Close 1 q (f i) (g i)) :
    Close 1 (rs.length*q) (product (rs.map f)) (product (rs.map g)) := by
  have law := BatchHybrid.hybrid rs f g id (q:=q) live (by
    intro before i after eq l _ r _
    exact (single i (eq ▸ List.mem_append_right _ List.mem_cons_self)).map
      (fun a => l ++ a::r))
  simpa only [List.map_id] using law

-- GoldWriterBatch.action already splits a full tape with
-- GoldWriterHeader.tape and averages its by_nonce bound. Apply it
-- once per row, then permute the seed population without loss.
theorem bytes (rs : List Row) (h : Suite) :
    Close 1 (rs.length * (3*2^256)) (streams rs h)
      ((BatchNonce.draws rs.length).flatMap fun bs => seeded (rs.zip bs) h) := by
  let f := fun p : Position =>
    (seeds p.1.supply p.2).map (issue p.1.src h p.1.assigned)
  apply FrameView.permute _ (nonce_product rs nonces f)
  simp only [f,← List.map_flatMap]
  apply independent
  · intro r _
    rw [List.length_map,List.length_map]
    exact ⟨GoldWriterBatch.byte_pos _,GoldWriterBatch.population_pos _⟩
  · intro r _
    exact GoldWriterBatch.action r.src r.supply h r.assigned r.words r.valid r.original

#print axioms streams_positive
#print axioms seeded_positive
#print axioms streams_length
#print axioms seeded_count
#print axioms seeded_length
#print axioms streams_nil
#print axioms streams_cons
#print axioms nonce_product
#print axioms bytes
end
end No.Series

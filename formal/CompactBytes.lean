import ByteRound
import SupportBytes

/- Two separate claims about a fixed compact vector. The full rule
   checks the whole physical body and requires zero padding. The
   prefix rule checks the arithmetic payload alone. -/
namespace No.CompactBytes
open WireSumcheck RetainedRecord Encoding ByteCheck
variable {F : Type} [Lean.Grind.Field F] {q h : Nat} {P : Record.Plan} {c : Profile P}

def support (F : Type) [Lean.Grind.Field F] (P : Record.Plan) (c : Profile P) : Vector F :=
  fun i => if i < (widths P c).sum then 1 else 0

private theorem extract (e : Air.Encoding F q) {v : Vector F} (n : Nat)
    (clean : ∀ i < n, constraint e.cast (v i) 1 = 0) :
    ∃ bs : Bytes, bs.length = n ∧ ∀ i < n, v i = SupportDot.bytes e.cast bs i := by
  have byte (i : Fin n) : ∃ b : UInt8, v i.val = e.cast b.toNat := by
    obtain ⟨j,h,eq⟩ := (roots e 256 true _).mp (clean _ i.isLt)
    exact ⟨j.toUInt8,eq.trans (congrArg e.cast (Nat.mod_eq_of_lt h.1).symm)⟩
  let word (i : Fin n) := (byte i).choose
  refine ⟨List.ofFn word,by simp,?_⟩
  intro i hi
  simpa [SupportDot.bytes,hi,word] using (byte ⟨i,hi⟩).choose_spec

/-- Field-level existence only. This does not identify which integer
    representatives an external commitment might have used. -/
theorem decode (e : Air.Encoding F q) (ok : Valid P) (header : Bytes)
    {v : Vector F} (clean : ∀ i < 2^SupportDot.depth P c h,
      ByteRound.residual e.cast v (SupportDot.support F P c h) i = 0) :
    ∃ bs x, SupportBody.read P c h header bs = some x ∧
      ∀ i < 2^SupportDot.depth P c h, v i = SupportDot.bytes e.cast bs i := by
  obtain ⟨bs,len,same⟩ := extract e (v:=v) (SupportBody.size P c h) (by
    intro i hi
    simpa only [ByteRound.residual,SupportDot.support,if_pos hi] using
      clean i (Nat.lt_of_lt_of_le hi (SupportDot.fits P c h)))
  obtain ⟨x,read⟩ := Option.isSome_iff_exists.mp
    ((SupportBody.exact_length (header:=header)).mpr ⟨ok,len⟩)
  refine ⟨bs,x,read,?_⟩
  intro i hi
  by_cases live : i < SupportBody.size P c h
  · exact same i live
  have off : constraint e.cast (v i) 0 = 0 := by
    simpa only [ByteRound.residual,SupportDot.support,if_neg live] using clean i hi
  obtain ⟨j,legal,eq⟩ := (roots e 256 false _).mp off
  rw [eq,legal.2 rfl,WireOpening.zero_cast e,SupportDot.bytes,List.getElem?_eq_none (by omega)]
  rfl

private theorem room (P : Record.Plan) (c : Profile P) (h : Nat) :
    (widths P c).sum ≤ 2^SupportDot.depth P c h :=
  Nat.le_trans (Nat.le_add_right ..) (SupportDot.fits P c h)

private theorem prefix_clean (cast : Nat → F) {v : Vector F}
    (clean : ∀ i < 2^SupportDot.depth P c h,
      ByteRound.prefixGate cast (v i) (support F P c i) = 0) :
    ∀ i < (widths P c).sum, constraint cast (v i) 1 = 0 := by
  intro i hi
  have eq := clean i (Nat.lt_of_lt_of_le hi (room P c h))
  rw [ByteRound.prefixGate,support,if_pos hi] at eq
  grind

/-- The suffix may be any field elements. Only the retained prefix
    is interpreted as bytes, and reconstruction does not check the gates. -/
theorem payload (e : Air.Encoding F q) (ok : Valid P) {v : Vector F}
    (clean : ∀ i < 2^SupportDot.depth P c h,
      ByteRound.prefixGate e.cast (v i) (support F P c i) = 0) :
    ∃ bs ins xs, reconstructWith P c bs = some (ins,xs) ∧
      ∀ i < bs.length, v i = SupportDot.bytes e.cast bs i := by
  obtain ⟨bs,len,same⟩ := extract e _ (prefix_clean e.cast clean)
  obtain ⟨⟨ins,xs⟩,read⟩ := Option.isSome_iff_exists.mp (exact_sizeWith.mpr ⟨ok,len⟩)
  exact ⟨bs,ins,xs,read,len.symm ▸ same⟩

-- A candidate fixed from the integers alone. Exactness below rules
-- out truncation and makes this the same byte list in every field.
def pack (n : Nat) (w : Nat → Nat) : Bytes := (List.range n).map fun i => (w i).toUInt8

def Exact (w : Nat → Nat) (bs : Bytes) := ∀ i (hi : i < bs.length), w i = bs[i].toNat

private theorem identify (e : Air.Encoding F q) (large : 256 ≤ q)
    {n : Nat} {w : Nat → Nat} {v : Vector F} {bs : Bytes}
    (bound : ∀ i < n, w i < q) (link : ∀ i < n, v i = e.cast (w i))
    (size : bs.length = n) (same : ∀ i < n, v i = SupportDot.bytes e.cast bs i) :
    pack n w = bs ∧ Exact w bs := by
  subst n
  have exactWord : Exact w bs := by
    intro i hi
    have eq := (link i hi).symm.trans (same i hi)
    rw [SupportDot.bytes,List.getElem?_eq_getElem hi] at eq
    change e.cast (w i) = e.cast bs[i].toNat at eq
    rwa [e.eq,Nat.mod_eq_of_lt (bound i hi),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (UInt8.toNat_lt _) large)] at eq
  refine ⟨List.ext_getElem (by simp [pack]) ?_,exactWord⟩
  intro i hi hj
  simp only [pack,List.getElem_map,List.getElem_range,exactWord i hj]
  exact UInt8.ofNat_toNat

open PrimeField

/-- Bind every representative, including padding. The selector may
    change the field but cannot change the decoded body. -/
theorem prior_decode (ok : Valid P) (header : Bytes) (w : Nat → Nat)
    (bound : ∀ i < 2^SupportDot.depth P c h, w i ≤ 2^253)
    (sel : NativeProjection.Selection) (v : Vector (Residue sel.field))
    (link : ∀ i < 2^SupportDot.depth P c h, v i = (encoding sel.field).cast (w i))
    (clean : ∀ i < 2^SupportDot.depth P c h,
      ByteRound.residual (encoding sel.field).cast v (SupportDot.support _ P c h) i = 0) :
    let bs := pack (SupportBody.size P c h) w
    ∃ x, SupportBody.read P c h header bs = some x ∧ Exact w bs ∧
      (∀ i < 2^SupportDot.depth P c h, v i = SupportDot.bytes (encoding sel.field).cast bs i) ∧
      ∀ i < 2^SupportDot.depth P c h, bs.length ≤ i → w i = 0 := by
  obtain ⟨bs,x,read,same⟩ := decode (encoding sel.field) ok header clean
  have size := (SupportBody.exact_length.mp (Option.isSome_iff_exists.mpr ⟨x,read⟩)).2
  have room := SupportDot.fits P c h
  have large := lower sel
  have small (i) (hi : i < 2^SupportDot.depth P c h) := Nat.lt_of_le_of_lt (bound i hi) large
  obtain ⟨eq,exactWord⟩ := identify (encoding sel.field) (by omega)
    (fun i hi => small i (Nat.lt_of_lt_of_le hi room))
    (fun i hi => link i (Nat.lt_of_lt_of_le hi room)) size
    (fun i hi => same i (Nat.lt_of_lt_of_le hi room))
  dsimp only
  rw [eq]
  refine ⟨x,read,exactWord,same,?_⟩
  intro i hi off
  have zero := (link i hi).symm.trans (same i hi)
  rw [SupportDot.bytes,List.getElem?_eq_none off] at zero
  change (encoding sel.field).cast (w i) = 0 at zero
  rwa [← WireOpening.zero_cast (encoding sel.field),(encoding sel.field).eq,
    Nat.mod_eq_of_lt (small i hi),Nat.zero_mod] at zero

/-- The arithmetic payload alone must be fixed and bounded before the
    draw. The suffix is arbitrary and need not encode bytes at all. -/
theorem prior_payload (ok : Valid P) (w : Nat → Nat)
    (bound : ∀ i < (widths P c).sum, w i ≤ 2^253)
    (sel : NativeProjection.Selection) (v : Vector (Residue sel.field))
    (link : ∀ i < (widths P c).sum, v i = (encoding sel.field).cast (w i))
    (clean : ∀ i < 2^SupportDot.depth P c h,
      ByteRound.prefixGate (encoding sel.field).cast (v i) (support _ P c i) = 0) :
    let bs := pack (widths P c).sum w
    ∃ ins xs, reconstructWith P c bs = some (ins,xs) ∧ Exact w bs ∧
      ∀ i < bs.length, v i = SupportDot.bytes (encoding sel.field).cast bs i := by
  obtain ⟨bs,ins,xs,read,same⟩ := payload (encoding sel.field) ok clean
  have size := (exact_sizeWith.mp (Option.isSome_iff_exists.mpr ⟨_,read⟩)).2
  have large := lower sel
  obtain ⟨eq,exactWord⟩ := identify (encoding sel.field) (by omega)
    (fun i hi => Nat.lt_of_le_of_lt (bound i hi) large) link size (size ▸ same)
  dsimp only
  rw [eq]
  exact ⟨ins,xs,read,exactWord,same⟩

#print axioms decode
#print axioms payload
#print axioms prior_decode
#print axioms prior_payload
end No.CompactBytes

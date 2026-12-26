import ByteRound
import SupportImage

/- Validating a fixed table of integers, before assuming it can be
   represented by a byte frame. Every in-domain cell participates,
   including all public padding and unused lane cells. -/
namespace No.ByteImage
open ByteCheck WireSumcheck PublicMatrix SupportImage PrimeField
variable {F : Type} [Lean.Grind.Field F] {q : Nat} {p : Rows} {h : Nat}

def table {n : Nat} {A : Type} (cast : A → F) (v : Fin n → A) : Vector F :=
  fun i => if t : i < n then cast (v ⟨i,t⟩) else 0

def mask (p : Rows) (h : Nat) : Vector F := fun i => selector (active p h i)

def Vanishes (p : Rows) (h : Nat) (cast : Nat → F) (v : Vector F) :=
  ∀ i < count p h, ByteRound.residual cast v (mask p h) i = 0

theorem pointwise {A : Type} (cast : Nat → F) (repr : A → F)
    (v : Fin (count p h) → A) :
    Vanishes p h cast (table repr v) ↔
    ∀ i, constraint cast (repr (v i)) (selector (active p h i.val)) = 0 := by
  constructor
  · intro ok i
    simpa only [ByteRound.residual,mask,table,dif_pos i.isLt] using ok i.val i.isLt
  · intro ok i hi
    simpa only [ByteRound.residual,mask,table,dif_pos hi] using ok ⟨i,hi⟩

-- This truncation is only used with a proof that it preserves all
-- representatives. In particular a 256 can never be accepted as 0.
def recoverFrame (p : Rows) (h : Nat) (header : Encoding.Bytes)
    (v : Fin (count p h) → Nat) : Frame p h :=
  ⟨header, fun i => (v i).toUInt8⟩

theorem matrix_eq {A : Type} (repr : A → F) (e : Air.Encoding F q)
    {v : Fin (count p h) → A} {m : Frame p h}
    (same : ∀ i, repr (v i) = e.cast (m.body i).toNat) :
    table repr v = matrix e.cast m := by
  funext i
  unfold table matrix Frame.read
  split
  · exact same _
  · exact (WireOpening.zero_cast e).symm

variable {P : Record.Plan} {c : RetainedRecord.Profile P} {header : Encoding.Bytes}

theorem bytes_iff (ok : RetainedRecord.Valid P) (c : RetainedRecord.Profile P)
    (h : Nat) (header : Encoding.Bytes) (v : Fin (count (.retained P c) h) → Nat) :
    (∀ i, Legal 256 (active (.retained P c) h i.val) (v i)) ↔
    ∃ b x, SupportBody.read P c h header b = some x ∧
      ∀ i, v i = ((frame x).body i).toNat := by
  constructor
  · intro pass
    let m := recoverFrame (.retained P c) h header v
    have same (i) : v i = (m.body i).toNat := (Nat.mod_eq_of_lt (pass i).1).symm
    have zero : Zeros m := by
      intro i off
      exact UInt8.toNat_inj.mp ((same i).symm.trans ((pass i).2 off))
    obtain ⟨b,x,read,eq⟩ := (SupportImage.image_iff (m:=m) (header:=header) ok).mp ⟨rfl,zero⟩
    exact ⟨b,x,read,by rw [eq]; exact same⟩
  · rintro ⟨b,x,read,same⟩ i
    have zero := ((SupportImage.image_iff (m:=frame x) (header:=header) ok).mpr
      ⟨b,x,read,rfl⟩).2
    rw [same]
    exact ⟨UInt8.toNat_lt _,fun off => by rw [zero i off]; rfl⟩

theorem image_iff (ok : RetainedRecord.Valid P) (c : RetainedRecord.Profile P)
    (h : Nat) (header : Encoding.Bytes) (e : Air.Encoding F q) (large : 256 ≤ q)
    {v : Fin (count (.retained P c) h) → Nat} (bound : ∀ i, v i < q) :
    Vanishes (.retained P c) h e.cast (table e.cast v) ↔
    ∃ b x, SupportBody.read P c h header b = some x ∧
      ∀ i, v i = ((frame x).body i).toNat := by
  rw [pointwise,← bytes_iff ok]
  exact forall_congr' fun i => natural e large _ (bound i)

/-- Fix the integers and their bound independently of the selected
    field. The resulting byte matrix agrees at every address. -/
theorem native_image (ok : RetainedRecord.Valid P) (c : RetainedRecord.Profile P)
    (h : Nat) (header : Encoding.Bytes) {v : Fin (count (.retained P c) h) → Nat}
    (bound : ∀ i, v i ≤ 2^253) (sel : NativeProjection.Selection) :
    let cast := (encoding sel.field).cast
    Vanishes (.retained P c) h cast (table cast v) ↔
    ∃ b x, SupportBody.read P c h header b = some x ∧
      (∀ i, v i = ((frame x).body i).toNat) ∧ table cast v = matrix cast (frame x) := by
  have large := lower sel
  dsimp only
  rw [image_iff ok c h header _ (by omega) (fun i => Nat.lt_of_le_of_lt (bound i) large)]
  constructor
  · rintro ⟨b,x,read,same⟩
    exact ⟨b,x,read,same,matrix_eq _ (encoding sel.field) (fun i => congrArg _ (same i))⟩
  · rintro ⟨b,x,read,same,_⟩; exact ⟨b,x,read,same⟩

theorem native_signed_image (ok : RetainedRecord.Valid P) (c : RetainedRecord.Profile P)
    (h : Nat) (header : Encoding.Bytes) {v : Fin (count (.retained P c) h) → Int}
    (bound : ∀ i, (v i).natAbs + 255 ≤ 2^253) (sel : NativeProjection.Selection) :
    let cast := (encoding sel.field).cast
    Vanishes (.retained P c) h cast (table (signed cast) v) ↔
    ∃ b x, SupportBody.read P c h header b = some x ∧
      (∀ i, v i = (((frame x).body i).toNat : Int)) ∧
      table (signed cast) v = matrix cast (frame x) := by
  dsimp only
  rw [pointwise]
  simp only [native_signed sel _ (bound _)]
  have image := bytes_iff ok c h header (fun i => (v i).toNat)
  constructor
  · intro pass
    obtain ⟨b,x,read,same⟩ := image.mp (fun i => (pass i).2)
    refine ⟨b,x,read,?_,matrix_eq _ (encoding sel.field) ?_⟩
    · intro i
      have := (pass i).1
      have := same i
      omega
    · intro i
      rw [signed,if_neg (Int.not_lt.mpr (pass i).1),same i]
  · rintro ⟨b,x,read,same,_⟩
    have back (i) : (v i).toNat = ((frame x).body i).toNat := by simp [same i]
    exact fun i => ⟨by rw [same i]; omega, image.mpr ⟨b,x,read,back⟩ i⟩

-- Neither the prior frame nor the extracted compact body depends on
-- which field gave the exact representative equalities.
theorem recovered {b : Encoding.Bytes} {x : Witness (.retained P c) h}
    (read : SupportBody.read P c h header b = some x)
    {v : Fin (count (.retained P c) h) → Nat}
    (same : ∀ i, v i = ((frame x).body i).toNat) :
    let m := recoverFrame (.retained P c) h header v
    frame x = m ∧ pull m = b := by
  let m := recoverFrame (.retained P c) h header v
  have body : (frame x).body = m.body := by
    funext i
    change _ = UInt8.ofNat (v i)
    rw [same,UInt8.ofNat_toNat]
  have head : (frame x).header = m.header := (SupportBody.read_iff.mp read).2.1.symm
  have eq : frame x = m := congr (congrArg (@Frame.mk (.retained P c) h) head) body
  exact ⟨eq,(congrArg pull eq).symm.trans (pull_frame read)⟩

#print axioms matrix_eq
#print axioms recovered
#print axioms bytes_iff
#print axioms image_iff
#print axioms native_image
#print axioms native_signed_image
end No.ByteImage

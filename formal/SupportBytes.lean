import SupportBody

/- The committed vector consists of the physical body in its original
   order, padded on the right. The header has no byte coordinates. -/
namespace No.SupportDot
open RetainedRecord Encoding WireOpening

def depth (P : Record.Plan) (c : Profile P) (h : Nat) :=
  let n := SupportBody.size P c h
  if n ≤ 1 then 0 else (n-1).log2 + 1

theorem fits (P : Record.Plan) (c : Profile P) (h : Nat) :
    SupportBody.size P c h ≤ 2^depth P c h := by
  unfold depth
  dsimp only
  split
  · assumption
  · have := @Nat.lt_log2_self (SupportBody.size P c h-1)
    omega

theorem minimal {P : Record.Plan} {c : Profile P} {h d : Nat}
    (cap : SupportBody.size P c h ≤ 2^d) : depth P c h ≤ d := by
  unfold depth
  dsimp only
  split
  · exact Nat.zero_le _
  · exact (Nat.log2_lt (by omega)).mpr (by omega)

variable {F : Type} [Lean.Grind.Field F]

def support (F : Type) [Lean.Grind.Field F] (P : Record.Plan) (c : Profile P) (h : Nat) :
    WireSumcheck.Vector F :=
  fun i => if i < SupportBody.size P c h then 1 else 0

def bytes (cast : Nat → F) (bs : Bytes) : WireSumcheck.Vector F :=
  fun i => (bs[i]?.map fun b => cast b.toNat).getD 0

theorem bytes_padding {b : Bytes} {i : Nat} (cast : Nat → F) (off : b.length ≤ i) :
    bytes cast b i = 0 := by
  simp [bytes,List.getElem?_eq_none off]

theorem linear_append (cast : Nat → F) (xs ys : List F) (bs tail : Bytes)
    (len : xs.length = bs.length) :
    linear cast (xs ++ ys) (bs ++ tail) = linear cast xs bs + linear cast ys tail := by
  induction xs generalizing bs with
  | nil => cases bs <;> simp_all [linear] <;> grind
  | cons a xs ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      rw [List.cons_append,List.cons_append,linear,linear,ih bs (Nat.succ.inj len)]
      grind

#print axioms fits
#print axioms minimal
#print axioms linear_append
end No.SupportDot

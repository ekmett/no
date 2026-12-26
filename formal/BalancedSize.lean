import BalancedSum
import CompareText

/- Reassociating an addition row changes the order of its internal
   addresses. Count every occurrence, including aliases and repeats.
   This also accounts for the decimal byte length of each address. -/
namespace No.BalancedSum
set_option autoImplicit false
open PermutationTape (chain partials)

private theorem chain_reads (t aux x : Nat) (xs : List Nat) :
    ((chain t aux x xs).flatMap Gate.reads).Perm
      ((x::xs) ++ List.range' aux (xs.length-1) ++ List.range' aux (xs.length-1) ++ [t]) := by
  induction xs generalizing aux x with
  | nil => simp [chain,Gate.reads]
  | cons y ys ih =>
    cases ys with
    | nil => simp [chain,Gate.reads]
    | cons z zs =>
      apply List.perm_iff_count.mpr
      intro a
      have step := List.perm_iff_count.mp (ih (aux+1) aux) a
      simp only [chain,List.flatMap_cons,Gate.reads,List.length_cons,Nat.succ_sub_one,
        List.range'_succ,List.count_append,List.count_cons,List.count_nil] at step ⊢
      omega

private theorem append (x y : String) :
    (x ++ y).utf8ByteSize = x.utf8ByteSize + y.utf8ByteSize := by
  change String.utf8ByteSize.go (x.data ++ y.data) =
    String.utf8ByteSize.go x.data + String.utf8ByteSize.go y.data
  induction x.data with
  | nil => simp [String.utf8ByteSize.go]
  | cons c cs ih => simp [String.utf8ByteSize.go,ih]; omega

-- Binary and ternary instructions use two bytes of punctuation and
-- opcode per address. The newline is charged separately for each gate.
private def bytes (i : Nat) := (toString i).utf8ByteSize + 2

private theorem gate (g : Gate) :
    (Compare.renderGate g).utf8ByteSize = (g.reads.map bytes).sum := by
  cases g <;> simp only [Compare.renderGate,Gate.reads,bytes,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,append]
  all_goals
    simp only [show (toString " ").utf8ByteSize = 1 from rfl,
      show (toString "add ").utf8ByteSize = 4 from rfl,
      show (toString "mul ").utf8ByteSize = 4 from rfl,
      show (toString "eq ").utf8ByteSize = 3 from rfl,
      show (toString "ne ").utf8ByteSize = 3 from rfl,
      show (toString "lt ").utf8ByteSize = 3 from rfl,
      show (toString "le ").utf8ByteSize = 3 from rfl]
    omega

private theorem lines (header : String) (xs : List String) :
    (String.intercalate "\n" (header :: xs)).utf8ByteSize =
      header.utf8ByteSize + xs.length + (xs.map String.utf8ByteSize).sum := by
  induction xs generalizing header with
  | nil => rfl
  | cons x xs ih =>
    change (String.intercalate "\n" ((header ++ "\n" ++ x)::xs)).utf8ByteSize = _
    rw [ih,append,append]
    simp only [List.length_cons,List.map_cons,List.sum_cons,show "\n".utf8ByteSize = 1 from rfl]
    omega

private theorem total (gs : List Gate) :
    ((gs.map Compare.renderGate).map String.utf8ByteSize).sum =
      ((gs.flatMap Gate.reads).map bytes).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
      List.sum_append_nat,ih,gate]

theorem render_size {xs ys : List Gate}
    (count : xs.length = ys.length) (same : (xs.flatMap Gate.reads).Perm (ys.flatMap Gate.reads))
    (w : Nat) (slots : Record.Slots) :
    (Compare.render ⟨w,slots,xs⟩).utf8ByteSize = (Compare.render ⟨w,slots,ys⟩).utf8ByteSize := by
  simp only [Compare.render,append,List.cons_append,lines,List.map_append,List.sum_append_nat,
    List.length_append,List.length_map,count,total,(same.map bytes).sum_nat]

-- For nonempty rows each input occurs once and each intermediate
-- address occurs twice, once as an output and once as an operand.
theorem same_reads (t aux x : Nat) (xs : List Nat) :
    ((equation t aux (x::xs)).flatMap Gate.reads).Perm
      ((chain t aux x xs).flatMap Gate.reads) := by
  have reads := reads_perm t aux (x::xs) (by simp)
  rw [List.length_cons,Nat.succ_sub_succ_eq_sub] at reads
  exact reads.trans (chain_reads t aux x xs).symm

-- Place a row between any two existing gate lists. Its replacement
-- preserves the encoded plan length even at decimal digit boundaries.
theorem row_size (t aux x : Nat) (xs : List Nat) (pre post : List Gate)
    (w : Nat) (slots : Record.Slots) :
    (Compare.render ⟨w,slots,pre ++ equation t aux (x::xs) ++ post⟩).utf8ByteSize =
    (Compare.render ⟨w,slots,pre ++ chain t aux x xs ++ post⟩).utf8ByteSize := by
  apply render_size
  · simp [equation_length,PermutationTape.chain_length]
  · simp only [List.flatMap_append]
    exact ((same_reads t aux x xs).append_left _).append_right _

-- The empty equation and the first three nonempty rows keep their
-- exact encoding. Four inputs split into two two-input children.
#guard Id.run do
  unless equation 3 10 [] == [.add 3 3 3] && (sums []).isEmpty do return false
  for xs in [[],[5],[5,7]] do
    unless equation 3 10 (4::xs) == chain 3 10 4 xs &&
      sums (4::xs) == partials 4 xs do return false
  return equation 3 10 [4,5,7,9] == [.add 4 5 10,.add 7 9 11,.add 10 11 3] &&
    sums [4,5,7,9] == [9,16]

#print axioms render_size
#print axioms same_reads
#print axioms row_size
end No.BalancedSum

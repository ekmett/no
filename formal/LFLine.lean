import LFSyntax

/- An LF answer occupies one physical line beginning with its goal
   name. The final newline closes exactly one layout statement. -/
namespace No.LFSyntax.Layout
set_option autoImplicit false

private theorem split_line {cs : List Char} (no : '\n' ∉ cs) :
    lines (cs ++ ['\n']) = [cs,[]] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons,not_or] at no
    unfold lines at *
    rw [List.cons_append,List.foldr_cons,ih no.2,if_neg (Ne.symm no.1)]
    rfl

theorem singleLine {c : Char} {cs : List Char} (lower : c.isLower)
    (no : '\n' ∉ c::cs) : pieces ((c::cs) ++ ['\n']) =
      [.line (c::cs),.stop] := by
  have blank : space c = false := by
    simp [space,Char.isWhitespace]
    repeat' constructor
    all_goals try rintro rfl; contradiction
    have low : 97 ≤ c.toNat := UInt32.le_iff_toNat_le.mp
      (of_decide_eq_true (Bool.and_eq_true_iff.mp lower).1)
    omega
  have sharp : c ≠ '#' := by rintro rfl; contradiction
  have percent : c ≠ '%' := by rintro rfl; contradiction
  rw [pieces,split_line no,List.foldlM_cons]
  simp [step,blank,sharp,start,Ne.symm percent,finish]

theorem assignment {name : String} (goal : constantName name) (tail : List Char)
    (clean : '\n' ∉ name.data ++ tail) :
    pieces (name.data ++ tail ++ ['\n']) = [.line (name.data ++ tail),.stop] := by
  have lower := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp goal).1).2
  cases name with
  | mk cs =>
    cases cs with
    | nil => contradiction
    | cons c cs => exact singleLine (c:=c) lower clean

#print axioms singleLine
#print axioms assignment
end No.LFSyntax.Layout

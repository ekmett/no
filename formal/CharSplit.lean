import Std

/- Scan to the first character of a separator, measuring positions in UTF-8 bytes. -/
namespace No.CharSplit
abbrev width := String.utf8ByteSize.go
def pos (xs : List Char) : String.Pos := ⟨width xs⟩

theorem append (xs ys : List Char) : width (xs ++ ys) = width xs + width ys := by
  induction xs with
  | nil => simp [width,String.utf8ByteSize.go]
  | cons c cs ih =>
    unfold width at *
    rw [List.cons_append,String.utf8ByteSize.go,String.utf8ByteSize.go,ih]
    omega

theorem head (c : Char) (cs : List Char) : width (c::cs) = c.utf8Size + width cs := by
  rw [width,String.utf8ByteSize.go]
  omega

private theorem step (xs : List Char) (c : Char) : pos (xs ++ [c]) = pos xs + c := by
  simp [pos,append,head,String.Pos.addChar_eq,show width [] = 0 from rfl]

private theorem skip {xs ys : List Char} {i j : String.Pos}
    (eq : j.byteIdx = i.byteIdx + width xs) (stop : String.Pos) :
    String.extract.go₁ (xs ++ ys) i j stop = String.extract.go₂ ys j stop ∧
    String.utf8GetAux (xs ++ ys) i j = String.utf8GetAux ys j j := by
  induction xs generalizing i with
  | nil =>
    have same : i = j := String.Pos.ext eq.symm
    subst i
    cases ys <;> simp [String.extract.go₁,String.extract.go₂]
  | cons c cs ih =>
    rw [head] at eq
    have := c.utf8Size_pos
    have ne : i ≠ j := by intro e; subst i; omega
    rw [List.cons_append,String.extract.go₁,String.utf8GetAux,if_neg ne,if_neg ne]
    apply ih
    rw [String.Pos.addChar_eq]
    simp only
    omega

private theorem collect {xs ys : List Char} {i j : String.Pos}
    (eq : j.byteIdx = i.byteIdx + width xs) :
    String.extract.go₂ (xs ++ ys) i j = xs := by
  induction xs generalizing i with
  | nil =>
    have same : i = j := String.Pos.ext eq.symm
    subst i
    cases ys <;> simp [String.extract.go₂]
  | cons c cs ih =>
    rw [head] at eq
    have := c.utf8Size_pos
    have ne : i ≠ j := by intro e; subst i; omega
    rw [List.cons_append,String.extract.go₂,if_neg ne]
    congr 1
    apply ih
    rw [String.Pos.addChar_eq]
    simp only
    omega

theorem extract (pre xs rest : List Char) :
    (String.mk (pre ++ (xs ++ rest))).extract (pos pre) (pos (pre ++ xs)) = String.mk xs := by
  rw [String.extract]
  split
  · rename_i short
    simp only [pos,append] at short
    cases xs with
    | nil => rfl
    | cons x xs => rw [head] at short; have := x.utf8Size_pos; omega
  · rw [(skip (xs := pre) (by simp [pos]) _).1,collect (by simp [pos,append])]

theorem reads (pre : List Char) (x : Char) (xs : List Char) :
    let s := String.mk (pre ++ x::xs)
    s.atEnd (pos pre) = false ∧ s.get (pos pre) = x ∧
      s.next (pos pre) = pos (pre ++ [x]) := by
  have eq : (String.mk (pre ++ x::xs)).get (pos pre) = x := by
    change String.utf8GetAux _ 0 _ = _
    rw [(skip (xs := pre) (by simp [pos]) 0).2,String.utf8GetAux,if_pos rfl]
  refine ⟨?_,eq,by simp only [String.next,eq,step]⟩
  simp only [String.atEnd,String.utf8ByteSize,pos,decide_eq_false_iff_not]
  change ¬width (pre ++ x::xs) ≤ width pre
  rw [append,head]
  have := x.utf8Size_pos
  omega

theorem scan (sep : Char) (tail : List Char) (s : String) (pre xs rest : List Char)
    (b : String.Pos) (acc : List String) (eq : s = String.mk (pre ++ (xs ++ rest))) (clean : sep ∉ xs) :
    s.splitOnAux (String.mk (sep::tail)) b (pos pre) 0 acc =
      s.splitOnAux (String.mk (sep::tail)) b (pos (pre ++ xs)) 0 acc := by
  induction xs generalizing pre with
  | nil => simp
  | cons x xs ih =>
    have ne : sep ≠ x := fun eq => clean (List.mem_cons.mpr (.inl eq))
    have ok : sep ∉ xs := fun mem => clean (List.mem_cons_of_mem _ mem)
    obtain ⟨more,get,next⟩ := reads pre x (xs ++ rest)
    subst s
    rw [List.cons_append,String.splitOnAux,more,if_neg (by decide),get,
      show (String.mk (sep::tail)).get 0 = sep from rfl,if_neg (by simpa using Ne.symm ne),
      show pos pre - 0 = pos pre from rfl,next]
    simpa using ih (pre ++ [x]) (by simp) ok

def join (sep : Char) : List String → List Char
  | [] => []
  | [x] => x.data
  | x::y::xs => x.data ++ sep :: join sep (y::xs)

private theorem done (sep : Char) : (String.mk [sep]).atEnd ((String.mk [sep]).next 0) = true := by
  have h : (String.mk [sep]).get 0 = sep := rfl
  simp [String.atEnd,String.next,h,String.Pos.addChar_eq,String.utf8ByteSize,
    String.utf8ByteSize.go]

private theorem split_aux (sep : Char) (x : String) (xs : List String) (pre : List Char) (acc : List String)
    (clean : ∀ y ∈ x::xs, sep ∉ y.data) :
    (String.mk (pre ++ join sep (x::xs))).splitOnAux (String.mk [sep]) (pos pre) (pos pre) 0 acc =
      acc.reverse ++ x::xs := by
  induction xs generalizing x pre acc with
  | nil =>
    rw [join]
    have skip := scan sep [] (String.mk (pre ++ x.data)) pre x.data [] (pos pre) acc (by simp)
      (clean x (by simp))
    rw [skip,String.splitOnAux,if_pos (show (String.mk (pre ++ x.data)).atEnd (pos (pre ++ x.data)) = true from decide_eq_true
      (Nat.le_refl _))]
    have last := extract pre x.data []
    simp only [List.append_nil] at last
    rw [last,List.reverse_cons]
  | cons y ys ih =>
    obtain ⟨here,tail⟩ := List.forall_mem_cons.mp clean
    rw [join,scan sep [] _ pre x.data (sep::join sep (y::ys)) (pos pre) acc rfl here]
    obtain ⟨more,get,next⟩ := reads (pre ++ x.data) sep (join sep (y::ys))
    rw [← List.append_assoc,String.splitOnAux,more,if_neg (by decide),get,
      if_pos (by exact beq_self_eq_true sep : (sep == (String.mk [sep]).get 0) = true),next,if_pos (done sep)]
    have back : pos (pre ++ x.data ++ [sep]) - (String.mk [sep]).next 0 = pos (pre ++ x.data) := by
      rw [step,String.Pos.addChar_eq,String.Pos.sub_eq]
      rw [String.next,show (String.mk [sep]).get 0 = sep from rfl,String.Pos.addChar_eq]
      apply String.Pos.ext
      simp
    rw [back,List.append_assoc,extract]
    simpa [List.append_assoc] using ih y (pre ++ x.data ++ [sep]) (x::acc) tail

theorem split_join (sep : Char) {xs : List String} (ne : xs ≠ [])
    (clean : ∀ x ∈ xs, sep ∉ x.data) : (String.mk (join sep xs)).splitOn (String.mk [sep]) = xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [String.splitOn,if_neg (by simp [String.ext_iff])]
    exact split_aux sep x xs [] [] clean

theorem intercalate (sep : Char) (xs : List String) :
    String.intercalate (String.mk [sep]) xs = String.mk (join sep xs) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih =>
      change String.intercalate (String.mk [sep]) ((x ++ String.mk [sep] ++ y)::ys) = _
      rw [ih]
      cases ys <;> simp [join]

theorem split_intercalate (sep : Char) {xs : List String} (ne : xs ≠ [])
    (clean : ∀ x ∈ xs, sep ∉ x.data) :
    (String.intercalate (String.mk [sep]) xs).splitOn (String.mk [sep]) = xs := by
  rw [intercalate]
  exact split_join sep ne clean

theorem previous (pre : List Char) (c : Char) (i stop : String.Pos)
    (endAt : stop.byteIdx = i.byteIdx + width pre + c.utf8Size) :
    String.utf8PrevAux (pre ++ [c]) i stop = ⟨i.byteIdx + width pre⟩ := by
  have := c.utf8Size_pos
  induction pre generalizing i with
  | nil =>
    have zero : width [] = 0 := rfl
    have h : stop ≤ i+c := by
      rw [String.Pos.addChar_eq]
      change stop.byteIdx ≤ i.byteIdx + c.utf8Size
      omega
    rw [List.nil_append,String.utf8PrevAux,if_pos h,zero,Nat.add_zero]
  | cons a as ih =>
    rw [head] at endAt
    have h : ¬stop ≤ i+a := by
      rw [String.Pos.addChar_eq]
      change ¬stop.byteIdx ≤ i.byteIdx + a.utf8Size
      omega
    rw [List.cons_append,String.utf8PrevAux,if_neg h,ih (i+a)
      (by rw [String.Pos.addChar_eq]; simp; omega),head,String.Pos.addChar_eq]
    simp only [Nat.add_assoc]

#print axioms split_join
#print axioms intercalate
#print axioms split_intercalate
#print axioms previous
end No.CharSplit

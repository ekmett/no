import Sudoku
import Core

/- The inference rules of examples/list-sudoku.no. Lowercase and uppercase
   names below stand for ordinary Lean parameters, not logic variables.
   The layout constructors follow exactly the displayed list patterns. -/
namespace No.Board
open No.Sudoku

abbrev Row := List Nat
abbrev Matrix := List Row

inductive Column : Matrix → Matrix → Prop where
  | nil : Column [[],[],[],[],[],[],[],[],[]] []
  | cons : Column [as',bs,cs,ds,es,fs,gs,hs,is'] rest →
      Column [a::as',b::bs,c::cs,d::ds,e::es,f::fs,g::gs,h::hs,i::is']
        ([a,b,c,d,e,f,g,h,i]::rest)

inductive Band : Row → Row → Row → Matrix → Prop where
  | nil : Band [] [] [] []
  | cons : Band a' b' c' rest →
      Band (a::b::c::a') (d::e::f::b') (g::h::i::c') ([a,b,c,d,e,f,g,h,i]::rest)

inductive Boxes : Nat → Matrix → Matrix → Prop where
  | three : Band a b c [p,q,r] → Band d e f [s,t,u] → Band g h i [v,w,x] →
      Boxes 3 [a,b,c,d,e,f,g,h,i] [p,q,r,s,t,u,v,w,x]

inductive Each (p : Row → Prop) : Matrix → Prop where
  | nil : Each p []
  | cons : p x → Each p xs → Each p (x::xs)

-- These are the 18 bounds and 36 pairwise inequalities of Perm9. All
-- are checked as closed arithmetic evidence in the LF object model.
def Perm9 (xs : Row) :=
  xs.length = 9 ∧
  (∀ x ∈ xs, Core.Decides (.lt 0 x) ∧ Core.Decides (.lt x 10)) ∧
  xs.Pairwise (fun x y => Core.Decides (.ne x y))

inductive Permutation : Nat → Row → Prop where
  | nine : Perm9 [a,b,c,d,e,f,g,h,i] → Permutation 9 [a,b,c,d,e,f,g,h,i]

inductive Puzzle : Matrix → Prop where
  | board : Column rows cols → Boxes 3 rows blocks →
    Each (Permutation 9) rows → Each (Permutation 9) cols →
    Each (Permutation 9) blocks → Puzzle rows

theorem column_unique {xs a b} (h : Column xs a) (k : Column xs b) : a = b := by
  induction h generalizing b with
  | nil => cases k; rfl
  | cons _ ih => cases k with | cons other => rw [ih other]

theorem band_unique {a b c x y} (h : Band a b c x) (k : Band a b c y) : x = y := by
  induction h generalizing y with
  | nil => cases k; rfl
  | cons _ ih => cases k with | cons other => rw [ih other]

theorem boxes_unique {rows x y} (h : Boxes 3 rows x) (k : Boxes 3 rows y) : x = y := by
  cases h with
  | three p q r =>
    cases k with
    | three l m n =>
      have := band_unique p l
      have := band_unique q m
      have := band_unique r n
      simp_all

theorem fixed {xs : Row} (size : xs.length = 9) :
    ∃ a b c d e f g h i, xs = [a,b,c,d,e,f,g,h,i] := by
  rcases xs with _ | ⟨_,xs⟩
  · simp at size
  rcases xs with _ | ⟨_,xs⟩
  · simp at size
  rcases xs with _ | ⟨_,xs⟩
  · simp at size
  rcases xs with _ | ⟨_,xs⟩
  · simp at size
  rcases xs with _ | ⟨_,xs⟩
  · simp at size
  rcases xs with _ | ⟨_,xs⟩
  · simp at size
  rcases xs with _ | ⟨_,xs⟩
  · simp at size
  rcases xs with _ | ⟨_,xs⟩
  · simp at size
  rcases xs with _ | ⟨_,xs⟩
  · simp at size
  cases xs <;> simp_all

theorem perm9_of_perm {xs : Row} (h : xs.Perm (List.range' 1 9)) :
    Permutation 9 xs := by
  have size : xs.length = 9 := by simpa using h.length_eq
  have facts : Perm9 xs := by
    refine ⟨size, ?_, ?_⟩
    · intro x hx
      obtain ⟨lo,hi⟩ := List.mem_range'_1.mp (h.mem_iff.mp hx)
      exact ⟨.ltYes (by omega),.ltYes (by omega)⟩
    · have sep := h.nodup_iff.mpr (List.nodup_range' 1)
      exact sep.imp fun diff => .neYes diff
  obtain ⟨a,b,c,d,e,f,g,i,j,shape⟩ := fixed size
  rw [shape] at facts ⊢
  exact .nine facts

def rows (v : Grid) := (List.range 9).map (fun i => line 9 (v i))
def cols (v : Grid) := (List.range 9).map (fun j => line 9 (fun i => v i j))
def blocks (v : Grid) := (List.range 3).flatMap fun r =>
  (List.range 3).map (box 3 v r)

theorem transpose (v : Grid) : Column (rows v) (cols v) :=
  .cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons .nil))))))))

theorem boxes (v : Grid) : Boxes 3 (rows v) (blocks v) :=
  .three (.cons (.cons (.cons .nil))) (.cons (.cons (.cons .nil))) (.cons (.cons (.cons .nil)))

theorem each {p : Row → Prop} {rs} (facts : ∀ r ∈ rs, p r) : Each p rs := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    exact .cons (facts r (by simp)) (ih fun x hx => facts x (by simp [hx]))

theorem derive {clues v} (h : Solution 9 3 clues v) : Puzzle (rows v) := by
  obtain ⟨hrows,hcols,hboxes,_⟩ := h
  refine .board (transpose v) (boxes v) (each ?_) (each ?_) (each ?_)
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    exact perm9_of_perm (hrows i (List.mem_range.mp hi))
  · intro r hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    exact perm9_of_perm (hcols j (List.mem_range.mp hj))
  · intro r hr
    obtain ⟨i,hi,inner⟩ := List.mem_flatMap.mp hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp inner
    exact perm9_of_perm (hboxes i (List.mem_range.mp hi) j (List.mem_range.mp hj))

private theorem equal_size {xs ys : Row} (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys)
    (len : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    have hit := sub a (by simp)
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    refine (List.Perm.cons a (ih tail (ys:=ys.erase a) ?_ ?_)).trans
      (List.perm_cons_erase hit).symm
    · intro x hx
      have ne : x ≠ a := by intro eq; subst x; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub x (by simp [hx]))
    · rw [List.length_erase_of_mem hit, ← len]
      simp

theorem Permutation.valid {ys} (h : Permutation 9 ys) : Perm9 ys := by
  cases h with | nine proof => exact proof

theorem perm_of_perm9 {xs : Row} (h : Permutation 9 xs) :
    xs.Perm (List.range' 1 9) := by
  obtain ⟨size,limits,sep⟩ := h.valid
  have nd : xs.Nodup := sep.imp (fun d => d.sound (fun _ => False))
  apply equal_size nd _ (by simpa using size)
  intro x hx
  obtain ⟨lo, hi⟩ := limits x hx
  exact List.mem_range'_1.mpr ⟨lo.sound (fun _ => False), hi.sound (fun _ => False)⟩

theorem Each.member {p : Row → Prop} {rs} (all : Each p rs) {x} (hx : x ∈ rs) : p x := by
  induction all with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp hx with rfl | rest
    · exact h
    · exact ih rest

def matchesClues (clues v : Grid) :=
  ∀ i < 9, ∀ j < 9, clues i j ≠ 0 → v i j = clues i j

theorem solution_of_board {v clues} (h : Puzzle (rows v)) (given : matchesClues clues v) :
    Solution 9 3 clues v := by
  cases h with
  | board col box a b c =>
    rw [column_unique col (transpose v)] at b
    rw [boxes_unique box (boxes v)] at c
    refine ⟨?_,?_,?_,given⟩
    · intro i hi
      exact perm_of_perm9 (a.member (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
    · intro j hj
      exact perm_of_perm9 (b.member (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))
    · intro i hi j hj
      have hit : Sudoku.box 3 v i j ∈ blocks v := List.mem_flatMap.mpr
        ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
      exact perm_of_perm9 (c.member hit)

theorem check_board_iff {v clues} :
    check 9 3 clues v = true ↔ Puzzle (rows v) ∧ matchesClues clues v := by
  rw [check_iff]
  exact ⟨fun h => ⟨derive h,h.2.2.2⟩,fun h => solution_of_board h.1 h.2⟩

-- Check the round-trip so a ragged or oversized matrix cannot be
-- accepted by padding or truncating it to a fixed-size grid.
def decode (xs : Matrix) : Grid :=
  fun i j => ((xs[i]?.getD [])[j]?).getD 0

theorem roundtrip {xs : Matrix} (h : Puzzle xs) : rows (decode xs) = xs := by
  have size : xs.length = 9 := by
    cases h with
    | board _ b _ _ _ => cases b; rfl
  have all : Each (Permutation 9) xs := by cases h; assumption
  apply List.ext_getElem (by simp [rows,size])
  intro i _ hi
  obtain ⟨width,_,_⟩ := (all.member (List.getElem_mem hi)).valid
  simp only [rows,List.getElem_map,List.getElem_range]
  apply List.ext_getElem (by simp [line,width])
  intro j _ hj
  simp only [line,List.getElem_map,List.getElem_range,decode,
    List.getElem?_eq_getElem hi,Option.getD_some,List.getElem?_eq_getElem hj]

def checkMatrix (clues : Grid) (xs : Matrix) :=
  decide (rows (decode xs) = xs) && check 9 3 clues (decode xs)

theorem checkMatrix_iff {clues xs} :
    checkMatrix clues xs = true ↔ Puzzle xs ∧ matchesClues clues (decode xs) := by
  simp only [checkMatrix,Bool.and_eq_true,decide_eq_true_eq,check_board_iff]
  constructor
  · rintro ⟨eq,puzzle,given⟩
    exact ⟨eq ▸ puzzle,given⟩
  · rintro ⟨puzzle,given⟩
    exact ⟨roundtrip puzzle,by rw [roundtrip puzzle]; exact puzzle,given⟩

#print axioms roundtrip
#print axioms checkMatrix_iff
#print axioms perm_of_perm9
#print axioms solution_of_board
#print axioms check_board_iff
#print axioms derive
#print axioms column_unique
#print axioms boxes_unique
#print axioms perm9_of_perm
#print axioms transpose
#print axioms boxes
end No.Board

import Normalized

/- Restore the LF fields hidden by the STLC interpretation. A typing
   pair contributes one object. A self-evaluation adds two shared facts.
   A directed evaluation joins two adjacent pairs by the same facts. -/
namespace No.Stlc.Hoas.Contextual
open No.Core No.Coverage
open No.Coverage.Schedule (Plan Schema)
open No.Kernel (Grade)

inductive Segment where
  | bind (g : Grade) (a : Tp)
  | value (g : Grade) (a : Tp)
  | step (a : Tp)

-- Innermost block first. In a directed pair y is nearer than x.
abbrev Path := List Segment

def grades : Path → Grades
  | [] => []
  | .bind g _ :: rest | .value g _ :: rest => g :: grades rest
  | .step _ :: rest => .many :: .many :: grades rest

def types : Path → Context
  | [] => []
  | .bind _ a :: rest | .value _ a :: rest => a :: types rest
  | .step a :: rest => a :: a :: types rest

def targetsFrom : Nat → Path → List (Option Nat)
  | _, [] => []
  | n, .bind .. :: rest => none :: targetsFrom (n+1) rest
  | n, .value .. :: rest => some n :: targetsFrom (n+1) rest
  | n, .step .. :: rest => none :: some n :: targetsFrom (n+2) rest

abbrev targets := targetsFrom 0

def allowed (p : Plan) (roles : List String) : Segment → Bool
  | .bind g a => OpenBlocks.admits p roles .typing g a
  | .value g a => OpenBlocks.localAt p roles g a
  | .step a => OpenBlocks.edgeAt p roles a

-- The n-th field of a physical context names level n. The initial
-- parameters of a schema are specialized and occupy no LF levels.
def fields (p : Plan) (roles : List String) (n : Nat) : Segment → List (Grade × P)
  | .bind g a => OpenBlocks.typingFields roles g (.var n) (quoteTp roles a)
  | .value g a => OpenBlocks.selfFields roles (p.relation.getD 0) g (.var n)
      (quoteTp roles a) (.var (n+1)) (.var (n+2))
  | .step a => OpenBlocks.edgeFields roles (p.relation.getD 0) (.var n) (.var (n+2))
      (quoteTp roles a) (.var (n+1)) (.var (n+3)) (.var (n+4))

def telescope (p : Plan) (roles : List String) : Path → List (Grade × P)
  | [] => []
  | s::rest =>
    let before := telescope p roles rest
    before ++ fields p roles before.length s

def accepted (p : Plan) (roles : List String) (bs : Path) :=
  bs.all (allowed p roles) &&
    OpenBlocks.allowsAt p roles (grades bs) (types bs) (targets bs)

variable {p : Plan} {roles : List String} {bs : Path}

-- Every segment is the whole local telescope of an admitted block.
-- All occurrences of an erased parameter share a single closed type.
theorem installed (ok : accepted p roles bs) {b : Segment} (member : b ∈ bs) (n : Nat) :
    ∃ (block : Schema) (σ : Sub), block ∈ p.world ∧
      (∀ i, i < block.parameters → ∃ a, σ i = quoteTp roles a) ∧
      (∀ i, σ (block.parameters+i) = .var (n+i)) ∧
      OpenBlocks.instantiate block σ = fields p roles n b := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 b member
  let args := fun i => P.var (n+i)
  cases b with
  | bind => exact OpenBlocks.realized h args
  | value =>
    rw [allowed,OpenBlocks.localAt,Option.any_eq_true] at h
    obtain ⟨id,hit,yes⟩ := h
    rw [fields,hit]
    exact OpenBlocks.realized yes args
  | step =>
    rw [allowed,OpenBlocks.edgeAt,Option.any_eq_true] at h
    obtain ⟨id,hit,yes⟩ := h
    rw [fields,hit]
    exact OpenBlocks.realized yes args

def physical (p : Plan) (roles : List String) (bs : Path) :=
  ((telescope p roles bs).map Prod.fst).reverse

-- Projection removes only complete pairs of shared local facts.
-- Retain the physical index of each object and each typing field.
private def pair (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | i+2 => f i + 2

private def skip (f : Nat → Nat) (i : Nat) := f i + 2

def address : Path → Nat → Nat
  | [] => id
  | .bind .. :: rest => pair (address rest)
  | .value .. :: rest => skip (pair (address rest))
  | .step .. :: rest => skip (pair (pair (address rest)))

inductive Projects : Grades → Grades → (Nat → Nat) → Prop where
  | empty : Projects [] [] id
  | pair {g} : Projects xs ys f → Projects (g :: .zero :: xs) (g :: .zero :: ys) (Contextual.pair f)
  | facts : Projects xs ys f → Projects (.many :: .many :: xs) ys (skip f)

theorem projects (p : Plan) (roles) (bs) :
    Projects (physical p roles bs) (layout (grades bs)) (address bs) := by
  induction bs with
  | nil => exact .empty
  | cons s bs ih =>
    simp only [physical] at ih ⊢
    cases s <;> simp [telescope,fields,OpenBlocks.typingFields,OpenBlocks.selfFields,
      OpenBlocks.edgeFields,OpenBlocks.judgments,grades,layout,List.reverse_append,address] at ih ⊢
    · exact .pair ih
    · exact .facts (.pair ih)
    · exact .facts (.pair (.pair ih))

theorem Projects.bits {xs ys f} (h : Projects xs ys f) :
    (Levels.keys xs).length = (Levels.keys ys).length := by
  induction h with
  | empty => rfl
  | pair _ ih => simp [Levels.keys]; split <;> simp [ih]
  | facts _ ih => simpa [Levels.keys] using ih

-- Corresponding lexical slots read the very same position of the
-- linear bit vector, even across several inserted local assumptions.
theorem Projects.slot {xs ys f} (h : Projects xs ys f) {i : Nat} {g}
    (hit : ys[i]? = some g) :
    xs[f i]? = some g ∧ (xs.take (f i)).countP Quantitative.linear =
      (ys.take i).countP Quantitative.linear := by
  induction h generalizing i with
  | empty => simp at hit
  | pair _ ih =>
    match i with
    | 0 => exact ⟨hit,rfl⟩
    | 1 => exact ⟨hit,rfl⟩
    | n+2 =>
      obtain ⟨pos,eq⟩ := ih (i:=n) hit
      exact ⟨pos,by simp [Contextual.pair,List.countP_cons,eq]⟩
  | facts _ ih =>
    obtain ⟨pos,eq⟩ := ih hit
    exact ⟨pos,by simp [skip,eq,Quantitative.linear]⟩

#print axioms installed
#print axioms projects
#print axioms Projects.slot
end No.Stlc.Hoas.Contextual

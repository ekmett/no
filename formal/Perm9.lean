import Board
import Quantitative

/- Instantiate the left-associated arithmetic type of Perm9. Its
   conjunctions occur in source order, bounds first, then pairs. -/
namespace No.Board
open No.Core No.Core.Ty

def bounds : Row → List Ty
  | [] => []
  | x :: xs => lt 0 x :: lt x 10 :: bounds xs

def inequalities : Row → List Ty
  | [] => []
  | x :: xs => xs.map (ne x) ++ inequalities xs

def conjunction : List Ty → Ty
  | [] => lt 0 1
  | x :: xs => xs.foldl both x

def permType (xs : Row) := conjunction (bounds xs ++ inequalities xs)

theorem bounds_iff (xs : Row) :
    (∀ t ∈ bounds xs, Decides t) ↔
    ∀ x ∈ xs, Decides (lt 0 x) ∧ Decides (lt x 10) := by
  induction xs with
  | nil => simp [bounds]
  | cons x xs ih => simp [bounds,ih,and_assoc]

theorem inequalities_iff (xs : Row) :
    (∀ t ∈ inequalities xs, Decides t) ↔
    xs.Pairwise (fun x y => Decides (ne x y)) := by
  induction xs with
  | nil => simp [inequalities]
  | cons x xs ih =>
    simp only [inequalities,List.forall_mem_append,List.pairwise_cons,ih]
    simp

private theorem fold_iff (ts : List Ty) (t : Ty) :
    Decides (ts.foldl both t) ↔ Decides t ∧ ∀ x ∈ ts, Decides x := by
  induction ts generalizing t with
  | nil => simp
  | cons a xs ih =>
    have pair : Decides (both t a) ↔ Decides t ∧ Decides a :=
      ⟨fun h => by cases h; exact ⟨by assumption,by assumption⟩,fun ⟨l,r⟩ => .pair l r⟩
    rw [List.foldl_cons,ih,pair,List.forall_mem_cons,and_assoc]

theorem conjunction_iff (ts : List Ty) :
    Decides (conjunction ts) ↔ ∀ t ∈ ts, Decides t := by
  cases ts with
  | nil => exact ⟨by simp,fun _ => .ltYes (by decide)⟩
  | cons t ts => rw [conjunction,fold_iff,List.forall_mem_cons]

theorem permType_iff (xs : Row) :
    Perm9 xs ↔ xs.length = 9 ∧ Quantitative.closed (permType xs) .decide = true := by
  have iff : Quantitative.closed (permType xs) .decide = true ↔ Decides (permType xs) := by
    simp [Quantitative.closed,Quantitative.verify,Quantitative.flow,Usage.run,
      check,(arithmetic_iff _).1]
  rw [iff,permType,conjunction_iff,List.forall_mem_append,bounds_iff,inequalities_iff]
  rfl

theorem row_certificate (xs : Row) :
    Permutation 9 xs ↔ xs.length = 9 ∧ Quantitative.closed (permType xs) .decide = true := by
  rw [← permType_iff]
  refine ⟨fun h => h.valid,fun h => ?_⟩
  obtain ⟨a,b,c,d,e,f,g,i,j,rfl⟩ := fixed h.1
  exact .nine h

theorem group_certificates {v} (h : Puzzle (rows v)) :
    ∀ xs ∈ rows v ++ cols v ++ blocks v,
      xs.length = 9 ∧ Quantitative.closed (permType xs) .decide = true := by
  cases h with
  | board col box a b c =>
    rw [column_unique col (transpose v)] at b
    rw [boxes_unique box (boxes v)] at c
    simp only [List.forall_mem_append,← row_certificate]
    exact ⟨⟨fun _ hx => a.member hx, fun _ hx => b.member hx⟩,fun _ hx => c.member hx⟩

#print axioms group_certificates
#print axioms row_certificate
#print axioms permType_iff
#print axioms bounds_iff
#print axioms inequalities_iff
#print axioms conjunction_iff
end No.Board

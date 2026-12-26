import Replay

/- Share comparison evidence at the first use of an unordered pair of
   source addresses. The two directed weak orders and disequality describe
   every conjunction of le, lt and ne. Neither operand values nor a solver
   substitution participate in the public grouping. -/
namespace No.Compare

private inductive Fact where
  | order (x y : Nat)
  | apart (x y : Nat)
  deriving DecidableEq, Hashable

private abbrev Pool := Std.HashSet Fact
private abbrev Seen := Std.HashSet (Nat × Nat)

private def facts : Gate → List Fact
  | .le x y => [.order x y]
  | .lt x y => [.order x y, .apart x y]
  | .ne x y => [.apart x y]
  | _ => []

private def pool (gs : List Gate) : Pool := Std.HashSet.ofList (gs.flatMap facts)

private def Fact.holds (v : Values) : Fact → Prop
  | .order x y => v x ≤ v y
  | .apart x y => v x ≠ v y

private theorem pooled {gs v} (ok : Accept gs v) : ∀ f ∈ pool gs, Fact.holds v f := by
  intro f mem
  obtain ⟨g,hg,used⟩ := List.mem_flatMap.mp (List.contains_iff.mp (Std.HashSet.mem_ofList.mp mem))
  have pass := ok g hg
  cases g <;> simp [facts] at used
  all_goals simp [Gate.holds] at pass
  all_goals first | subst f; exact pass | rcases used with rfl | rfl <;> simp [Fact.holds] <;> omega

private def Demands (p : Pool) (v : Values) (x y : Nat) :=
  (Fact.order x y ∈ p → v x ≤ v y) ∧ (Fact.order y x ∈ p → v y ≤ v x) ∧
  (Fact.apart x y ∈ p ∨ Fact.apart y x ∈ p → v x ≠ v y)

-- Opposing orders force equality. In the inconsistent case retain
-- opposing strict and weak requirements on the actual endpoints.
private def basisFor (p : Pool) (x y : Nat) : List Gate :=
  let different := decide (Fact.apart x y ∈ p ∨ Fact.apart y x ∈ p)
  if Fact.order x y ∈ p then
    if Fact.order y x ∈ p then
      if different then (if x = y then [.lt x y] else [.lt x y, .le y x]) else [.eq x y]
    else if different then [.lt x y] else [.le x y]
  else if Fact.order y x ∈ p then
    if different then [.lt y x] else [.le y x]
  else if different then [.ne x y] else []

private theorem basisFor_iff (p v x y) : Accept (basisFor p x y) v ↔ Demands p v x y := by
  by_cases h : Fact.order x y ∈ p <;> by_cases k : Fact.order y x ∈ p <;>
    by_cases d : Fact.apart x y ∈ p ∨ Fact.apart y x ∈ p <;>
      simp [basisFor,Demands,h,k,d,Accept,Gate.holds] <;>
        first | omega | split <;> simp_all <;> omega

private def endpoints : Gate → Option (Nat × Nat)
  | .lt x y | .le x y | .ne x y => some (x,y)
  | _ => none

private def key (x y : Nat) := (min x y,max x y)

private theorem pair_same {x y a b} (eq : key x y = key a b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp [key] at eq
  omega

private def required (p : Pool) (s : Seen) (v : Values) (g : Gate) :=
  match endpoints g with
  | none => g.holds v
  | some (x,y) => key x y ∉ s → Demands p v x y

private theorem recorded {p v x y} (ok : Demands p v x y) (s : Seen) (g : Gate) :
    required p (s.insert (key x y)) v g ↔ required p s v g := by
  unfold required
  split
  · rfl
  · rename_i a b _
    by_cases same : key x y = key a b
    · have got : Demands p v a b := by
        rcases pair_same same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ok
        · exact ⟨ok.2.1,ok.1,fun h => Ne.symm (ok.2.2 h.symm)⟩
      simp [got]
    · simp [Std.HashSet.mem_insert,same]

-- Append to an array in source order. Only the comparison positions
-- are grouped. Repeated arithmetic definitions and equations survive.
private def sweep (p : Pool) : List Gate → Seen → Array Gate → Array Gate
  | [],_,out => out
  | g::gs,s,out =>
    match endpoints g with
    | none => sweep p gs s (out.push g)
    | some (x,y) =>
      if key x y ∈ s then sweep p gs s out
      else sweep p gs (s.insert (key x y)) (out ++ (basisFor p x y).toArray)

private theorem sweep_iff (p gs s out v) :
    Accept (sweep p gs s out).toList v ↔
      Accept out.toList v ∧ ∀ g ∈ gs, required p s v g := by
  induction gs generalizing s out with
  | nil => simp [sweep]
  | cons g gs ih =>
    rw [sweep,List.forall_mem_cons]
    split
    · rename_i h
      rw [ih,Array.toList_push,independent,and_assoc]
      simp [Accept,required,h]
    · rename_i x y h
      simp only [required,h]
      split
      · rename_i seen
        simp [seen,ih,required]
      · rename_i fresh
        rw [ih,Array.toList_append,List.toList_toArray,independent,basisFor_iff]
        simp only [fresh,not_false_eq_true,true_implies,and_assoc]
        exact and_congr_right fun _ => and_congr_right fun ok =>
          forall_congr' fun b => forall_congr' fun _ => recorded ok s b

def basis (gs : List Gate) := (sweep (pool gs) gs ∅ #[]).toList

theorem basis_iff (gs : List Gate) (v : Values) : Accept (basis gs) v ↔ Accept gs v := by
  rw [basis,sweep_iff]
  constructor
  · rintro ⟨_,ok⟩ g mem
    have pass := ok g mem
    have seen : ∀ f ∈ facts g, f ∈ pool gs := by
      intro f known
      exact Std.HashSet.mem_ofList.mpr (List.contains_iff.mpr (List.mem_flatMap.mpr ⟨_,mem,known⟩))
    cases g <;> simp [required,endpoints,facts,Demands,Gate.holds] at pass seen ⊢
    · exact pass
    · exact pass
    · exact pass
    · exact pass.2.2 (.inl seen)
    · have le := pass.1 seen.1
      have ne := pass.2.2 (.inl seen.2)
      omega
    · exact pass.1 seen
  · intro ok
    refine ⟨by simp [Accept],?_⟩
    intro g mem
    unfold required
    split
    · exact ok g mem
    · intro _
      exact ⟨pooled ok _,pooled ok _,fun h => h.elim (pooled ok _) (fun k => Ne.symm (pooled ok _ k))⟩

private theorem basisFor_reads {g x y} (addr : endpoints g = some (x,y)) (p : Pool) :
    ∀ op ∈ basisFor p x y, ∀ i ∈ op.reads, i ∈ g.reads := by
  have r : g.reads = [x,y] := by
    cases g <;> simp [endpoints] at addr <;> simp [Gate.reads,addr]
  rw [r]
  unfold basisFor
  dsimp only
  split <;> repeat' first | split | simp [Gate.reads]

theorem basis_reads {gs : List Gate} {P : Nat → Prop} (ok : ∀ g ∈ gs, ∀ i ∈ g.reads, P i) :
    ∀ op ∈ basis gs, ∀ i ∈ op.reads, P i := by
  suffices all : ∀ p s out, (∀ g ∈ out, ∀ i ∈ g.reads, P i) →
      ∀ op ∈ sweep p gs s out, ∀ i ∈ op.reads, P i by
    simpa [basis] using all (pool gs) ∅ #[] (by simp)
  induction gs with
  | nil => exact fun _ _ _ good => good
  | cons g gs ih =>
    intro p s out good
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    rw [sweep]
    split
    · apply ih rest
      intro op mem
      rcases Array.mem_push.mp mem with prior | rfl
      · exact good _ prior
      · exact first
    · rename_i x y addr
      split
      · exact ih rest _ _ _ good
      · apply ih rest
        intro op mem
        rcases Array.mem_append.mp mem with prior | added
        · exact good _ prior
        · intro i read
          exact first i (basisFor_reads addr p op (by simpa using added) i read)

-- A consistency check on a repeated definition remains in its
-- original order. This pass cannot mistake it for an auxiliary test.
def fixed (g : Gate) := (endpoints g).isNone

-- With no comparisons, the sweep preserves all gates in their
-- original order, including repeated equations and destinations.
theorem basis_fixed {gs : List Gate} (all : ∀ g ∈ gs, fixed g) : basis gs = gs := by
  suffices same : ∀ p s out, (sweep p gs s out).toList = out.toList ++ gs by
    simpa [basis] using same (pool gs) ∅ #[]
  induction gs with
  | nil => simp [sweep]
  | cons g gs ih =>
    intro p s out
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp all
    have absent : endpoints g = none := by simpa [fixed] using head
    simp [sweep,absent,ih tail]

#print axioms basis_fixed

theorem basis_keeps (gs : List Gate) : (gs.filter fixed).Sublist (basis gs) := by
  suffices keep : ∀ p s (out : Array Gate),
      (out.toList ++ gs.filter fixed).Sublist (sweep p gs s out).toList by
    simpa [basis] using keep (pool gs) ∅ #[]
  induction gs with
  | nil => simp [sweep]
  | cons g gs ih =>
    intro p s out
    rw [sweep]
    split
    · rename_i none
      simpa [fixed,none] using ih p s (out.push g)
    · rename_i x y hit
      rw [List.filter_cons_of_neg (show ¬ fixed g by simp [fixed,hit])]
      split
      · exact ih _ _ _
      · refine List.Sublist.trans ?_ (ih _ _ _)
        rw [Array.toList_append]
        exact (List.sublist_append_left _ _).append_right _

#guard basis [.le 7 2,.mul 1 2 3,.ne 2 7,.mul 1 2 3] = [.lt 7 2,.mul 1 2 3,.mul 1 2 3]
#guard basis [.le 7 2,.le 2 7] = [.eq 7 2]
#guard basis [.lt 2 2] = [.lt 2 2]

#print axioms basis_keeps
#print axioms basis_iff
#print axioms basis_reads
end No.Compare

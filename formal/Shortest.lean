import FreshFrontier

/- Breadth first search for a nonempty word. The first frontier holds
   the seed, but the seen set only records positive-length arrivals.
   Thus returning to the seed remains a genuine candidate. -/
namespace No.Shortest
set_option autoImplicit false
variable {σ : Type}

structure Graph (σ : Type) where
  labels : List Nat
  move : σ → Nat → σ
  alive : σ → Bool
  start : σ
  goal : σ

def Graph.Accepts (g : Graph σ) (js : List Nat) :=
  js ≠ [] ∧ js ⊆ g.labels ∧ js.foldl g.move g.start = g.goal

def Graph.Viable (g : Graph σ) :=
  ∀ xs ys, g.Accepts (xs ++ ys) → g.alive (xs.foldl g.move g.start) = true

structure Result where
  word : Option (List Nat)
  expanded : Nat
  deriving Repr

private abbrev Node (σ : Type) := σ × List Nat

-- Reverse words share their tails. This traversal respects both the
-- order of discovery and the order of the public alphabet.
private def children (g : Graph σ) (front : List (Node σ)) : List (Node σ) :=
  front.flatMap fun p => g.labels.filterMap fun j =>
    let x := g.move p.1 j
    if g.alive x then some (x,j::p.2) else none

variable [BEq σ]

-- Ordered list specification.
private noncomputable def visit (g : Graph σ) : Nat → List σ → List (Node σ) → Nat → Result
  | 0,_,_,used => ⟨none,used⟩
  | fuel+1,seen,front,used =>
    let fresh := FreshFrontier.collect seen (children g front)
    match fresh.find? (fun p => p.1 == g.goal) with
    | some p => ⟨some p.2.reverse,used+front.length⟩
    | none =>
      visit g fuel (fresh.map Prod.fst ++ seen) fresh (used+front.length)

-- The executable keeps one membership table. No table iteration
-- chooses a witness, and exhaustion returns immediately.
private def drive [Hashable σ] (g : Graph σ) :
    Nat → Std.HashSet σ → List (Node σ) → Nat → Result
  | 0,_,_,used => ⟨none,used⟩
  | fuel+1,known,front,used =>
    if front.isEmpty then ⟨none,used⟩ else
    let (next,fresh) := FreshFrontier.collectWith known (children g front)
    match fresh.find? (fun p => p.1 == g.goal) with
    | some p => ⟨some p.2.reverse,used+front.length⟩
    | none => drive g fuel next fresh (used+front.length)

def search [Hashable σ] (g : Graph σ) (fuel : Nat) : Result :=
  drive g fuel {} [(g.start,[])] 0

variable [LawfulBEq σ] {g : Graph σ} {seen : List σ} {front : List (Node σ)} {d : Nat}

private abbrev layer (g : Graph σ) (seen : List σ) (front : List (Node σ)) :=
  FreshFrontier.collect seen (children g front)

private def Reached (g : Graph σ) (d : Nat) (p : Node σ) :=
  p.2.length = d ∧ p.2.reverse ⊆ g.labels ∧ p.2.reverse.foldl g.move g.start = p.1

omit [LawfulBEq σ] in
private theorem child {p : Node σ} (hit : p ∈ layer g seen front) :
    ∃ q ∈ front, ∃ j ∈ g.labels, g.alive (g.move q.1 j) = true ∧ p = (g.move q.1 j,j::q.2) := by
  have mem := FreshFrontier.sub _ _ hit
  obtain ⟨q,hq,edge⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,hj,found⟩ := List.mem_filterMap.mp edge
  dsimp only at found
  split at found
  · exact ⟨q,hq,j,hj,by assumption,(Option.some.inj found).symm⟩
  · contradiction

omit [LawfulBEq σ] in
private theorem step {p : Node σ} (hit : p ∈ layer g seen front)
    (atDepth : ∀ q ∈ front, Reached g d q) : Reached g (d+1) p := by
  obtain ⟨q,hq,j,hj,_,rfl⟩ := child hit
  obtain ⟨len,ok,eq⟩ := atDepth q hq
  simpa [Reached,List.append_subset,List.foldl_append,len,eq] using And.intro ok hj

private theorem discover {x : σ} {j : Nat} (pos : x ∈ front.map Prod.fst) (letter : j ∈ g.labels)
    (alive : g.alive (g.move x j) = true) :
    g.move x j ∈ (layer g seen front).map Prod.fst ++ seen := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp pos
  rw [List.mem_append,or_comm]
  apply FreshFrontier.covers
  refine List.mem_map.mpr ⟨(_,j::p.2),List.mem_flatMap.mpr
    ⟨p,hp,List.mem_filterMap.mpr ⟨j,letter,?_⟩⟩,rfl⟩
  simp [alive]

-- Every reached state can still be expanded, or all of its admissible
-- successors have already been discovered. The seed starts expandable.
private structure Stage (g : Graph σ) (d : Nat) (seen : List σ) (front : List (Node σ)) : Prop where
  atDepth : ∀ q ∈ front, Reached g d q
  miss : g.goal ∉ seen
  closed : ∀ x ∈ g.start :: seen, ∀ j ∈ g.labels, g.alive (g.move x j) = true →
    g.move x j ∈ seen ∨ x ∈ front.map Prod.fst
  prefixes : g.Viable → ∀ xs ys, g.Accepts (xs ++ ys) → xs ≠ [] → xs.length ≤ d →
    xs.foldl g.move g.start ∈ seen

omit [BEq σ] [LawfulBEq σ] in
private theorem initial (g : Graph σ) : Stage g 0 [] [(g.start,[])] where
  atDepth := by simp [Reached]
  miss := by simp
  closed := by simp
  prefixes := by simp

omit [BEq σ] [LawfulBEq σ] in
private theorem Stage.minimal (s : Stage g d seen front) (viable : g.Viable)
    {js : List Nat} (ok : g.Accepts js) : d < js.length := by
  apply Nat.lt_of_not_ge
  intro len
  have hit := s.prefixes viable js [] (by simpa using ok) ok.1 len
  exact s.miss (ok.2.2 ▸ hit)

private theorem Stage.advance (s : Stage g d seen front)
    (miss : (layer g seen front).find? (fun p => p.1 == g.goal) = none) :
    Stage g (d+1) ((layer g seen front).map Prod.fst ++ seen) (layer g seen front) := by
  refine ⟨fun _ hit => step hit s.atDepth,?_,?_,?_⟩
  · intro hit
    rcases List.mem_append.mp hit with fresh|old
    · obtain ⟨q,mem,eq⟩ := List.mem_map.mp fresh
      exact List.find?_eq_none.mp miss q mem (beq_iff_eq.mpr eq)
    · exact s.miss old
  · intro x hx j hj live
    by_cases active : x ∈ (layer g seen front).map Prod.fst
    · exact .inr active
    have old : x ∈ g.start :: seen := by simpa [active] using hx
    left
    rcases s.closed x old j hj live with prior|pending
    · exact List.mem_append_right _ prior
    · exact discover pending hj live
  · intro viable xs ys ok nonempty len
    obtain ⟨us,eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_getLast nonempty)
    generalize xs.getLast nonempty = j at eq
    subst xs
    have live := viable _ _ ok
    have letter : j ∈ g.labels := ok.2.1 (by simp)
    have known : us.foldl g.move g.start ∈ g.start :: seen := by
      by_cases seed : us = []
      · simp [seed]
      have before : g.Accepts (us ++ (j::ys)) := by simpa [List.append_assoc] using ok
      exact List.mem_cons_of_mem _ (s.prefixes viable us _ before seed (by simpa using len))
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at live ⊢
    rcases s.closed _ known _ letter live with prior|pending
    · exact List.mem_append_right _ prior
    · exact discover pending letter live

-- The certificate describes a first hit, or exhaustion through the
-- supplied horizon. Only the latter and minimality depend on pruning.
private def Correct (g : Graph σ) (limit : Nat) : Option (List Nat) → Prop
  | none => g.Viable → ∀ ys, g.Accepts ys → limit < ys.length
  | some js => g.Accepts js ∧ js.length ≤ limit ∧
      (g.Viable → ∀ ys, g.Accepts ys → js.length ≤ ys.length)

private theorem checked (s : Stage g d seen front) (fuel used : Nat) :
    Correct g (d+fuel) (visit g fuel seen front used).word := by
  induction fuel generalizing d seen front used with
  | zero => exact fun viable _ hit => s.minimal viable hit
  | succ fuel ih =>
    rw [visit]
    split
    · rename_i p found
      obtain ⟨len,allowed,atState⟩ := step (List.mem_of_find?_eq_some found) s.atDepth
      have goal : p.1 = g.goal := by
        have eq := List.find?_some found
        exact beq_iff_eq.mp eq
      have count : p.2.reverse.length = d+1 := by rwa [List.length_reverse]
      refine ⟨⟨List.length_pos_iff.mp (by omega),allowed,atState.trans goal⟩,by omega,?_⟩
      intro viable ys hit
      have early := s.minimal viable hit
      omega
    · rename_i miss
      rw [show d+(fuel+1) = d+1+fuel by omega]
      exact ih (s.advance miss) _

omit [LawfulBEq σ] in
private theorem empty (g : Graph σ) (fuel used : Nat) :
    visit g fuel seen [] used = ⟨none,used⟩ := by
  induction fuel with
  | zero => rfl
  | succ n ih => simp [visit,children,FreshFrontier.collect_empty,ih]

private theorem same [Hashable σ] {known : Std.HashSet σ}
    (agree : ∀ x, x ∈ known ↔ x ∈ seen) (g : Graph σ) (fuel used : Nat) :
    drive g fuel known front used = visit g fuel seen front used := by
  induction fuel generalizing front used known seen with
  | zero => rfl
  | succ n ih =>
    cases front with
    | nil => rw [empty,drive]; rfl
    | cons p ps =>
      obtain ⟨same,table⟩ := FreshFrontier.collectWith_eq agree (children g (p::ps))
      rw [visit,drive]
      simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,same]
      split
      · rfl
      · exact ih table _

-- A positive state enters the frontier at most once. Every expansion
-- tries all labels, including those subsequently pruned as infeasible
-- or already known. The pool is a proof parameter and is never built.
private theorem effort {pool : List σ}
    (inside : ∀ x, ∀ j ∈ g.labels, g.alive (g.move x j) = true → g.move x j ∈ pool)
    (nd : seen.Nodup) (sub : seen ⊆ pool) (fuel used : Nat) :
    (visit g fuel seen front used).expanded + seen.length ≤
      used + pool.length + front.length := by
  induction fuel generalizing seen front used with
  | zero =>
    rw [visit]
    have := FreshFrontier.shorter nd sub
    dsimp only
    omega
  | succ fuel ih =>
    rw [visit]
    split
    · have := FreshFrontier.shorter nd sub
      dsimp only; omega
    · have next : (layer g seen front).map Prod.fst ++ seen ⊆ pool := by
        apply List.append_subset.mpr
        refine ⟨?_,sub⟩
        intro x hx
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
        obtain ⟨p,_,j,mem,alive,rfl⟩ := child hq
        exact inside p.1 j mem alive
      have unique : ((layer g seen front).map Prod.fst ++ seen).Nodup := FreshFrontier.extend nd
      have bound := ih (front := layer g seen front) unique next (used+front.length)
      rw [List.length_append,List.length_map] at bound
      unfold layer at *
      omega

private theorem search_eq [Hashable σ] (g : Graph σ) (fuel : Nat) :
    search g fuel = visit g fuel [] [(g.start,[])] 0 :=
  same (seen:=[]) (by simp) g fuel 0

-- Hashing chooses no tie breaks. Even the returned expansion count
-- is independent of how the state space is hashed.
theorem hash_independent (h₁ h₂ : Hashable σ) (g : Graph σ) (fuel : Nat) :
    @search σ _ h₁ g fuel = @search σ _ h₂ g fuel := by
  exact (@search_eq σ _ _ h₁ g fuel).trans (@search_eq σ _ _ h₂ g fuel).symm

variable [Hashable σ]
variable {fuel : Nat} {js ys : List Nat}

private theorem correct (g : Graph σ) (fuel : Nat) :
    Correct g fuel (search g fuel).word := by
  rw [search_eq]
  simpa only [Nat.zero_add] using checked (initial g) fuel 0

theorem sound (hit : (search g fuel).word = some js) :
    g.Accepts js ∧ js.length ≤ fuel := by
  have ok := correct g fuel
  rw [hit,Correct] at ok
  exact ⟨ok.1,ok.2.1⟩

theorem optimal (viable : g.Viable) (hit : (search g fuel).word = some js)
    (other : g.Accepts ys) : js.length ≤ ys.length := by
  have ok := correct g fuel
  rw [hit,Correct] at ok
  exact ok.2.2 viable _ other

theorem complete (viable : g.Viable) (ok : g.Accepts js) (size : js.length ≤ fuel) :
    (search g fuel).word ≠ none := by
  intro miss
  have result := correct g fuel
  rw [miss,Correct] at result
  exact Nat.not_lt_of_ge size (result viable js ok)

-- Only live successors enter the seen set. The seed is charged separately.
theorem work_moves {pool : List σ}
    (inside : ∀ x, ∀ j ∈ g.labels, g.alive (g.move x j) = true → g.move x j ∈ pool)
    (fuel : Nat) : (search g fuel).expanded ≤ pool.length + 1 := by
  rw [search_eq]
  simpa using effort (front := [(g.start,[])]) inside List.nodup_nil
    (List.nil_subset _) fuel 0

theorem work {pool : List σ} (inside : ∀ x, g.alive x = true → x ∈ pool)
    (fuel : Nat) : (search g fuel).expanded ≤ pool.length + 1 :=
  work_moves (g:=g) (fun _ _ _ => inside _) fuel

#print axioms hash_independent
#print axioms sound
#print axioms optimal
#print axioms complete
#print axioms work_moves
#print axioms work
end No.Shortest

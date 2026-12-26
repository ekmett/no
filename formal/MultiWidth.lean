import SyncPath
import ObservationHorizon

namespace No.SyncPath
open ObservationHorizon (falling falling_le)
set_option autoImplicit false

private def term (d k w : Nat) := w^(d-k) * falling w k

private theorem upper {ws : List Nat} {a d k : Nat} (pos : 1 ≤ d) (out : k ≤ d)
    (bound : ∀ w ∈ ws, w ≤ a) :
    (ws.map (term d k)).sum ≤ ws.sum * a^(d-1) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨here,later⟩ := List.forall_mem_cons.mp bound
    rw [List.map_cons,List.sum_cons,List.sum_cons,Nat.add_mul]
    refine Nat.add_le_add ?_ (ih later)
    unfold term
    refine Nat.le_trans (Nat.mul_le_mul_left _ (falling_le w k)) ?_
    rw [← Nat.pow_add,Nat.sub_add_cancel out,show w^d = w*w^(d-1) by
      simpa [Nat.sub_add_cancel pos] using (show w^((d-1)+1) = w*w^(d-1) by rw [Nat.pow_succ'])]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left here _)

private theorem part_le {xs : List Nat} {x : Nat} (mem : x ∈ xs) : x ≤ xs.sum := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
  rw [List.sum_append_nat,List.sum_cons]
  omega

-- A sort of full width leaves room only for empty sorts. Every selected
-- domain then has the full width, including repeated selections.
private theorem full_sum {ws : List Nat} {d k : Nat} (pos : 1 ≤ d) (out : k ≤ d)
    (full : ws.sum ∈ ws) :
    (ws.map (term d k)).sum = term d k ws.sum ∧ ∀ w ∈ ws, 0 < w → w = ws.sum := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem full
  have eqn := congrArg List.sum eq
  rw [List.sum_append_nat,List.sum_cons] at eqn
  have left : l.sum = 0 := by omega
  have right : r.sum = 0 := by omega
  have empty {as : List Nat} (zero : as.sum = 0) :
      (as.map (term d k)).sum = 0 ∧ ∀ w ∈ as, w ≤ 0 := by
    have small (w : Nat) (mem : w ∈ as) : w ≤ 0 := Nat.le_trans (part_le mem) (Nat.le_of_eq zero)
    exact ⟨Nat.eq_zero_of_le_zero (by simpa [zero] using upper pos out small),small⟩
  obtain ⟨a,al⟩ := empty left
  obtain ⟨b,br⟩ := empty right
  constructor
  · conv => lhs; rw [eq]
    simp [List.sum_append_nat,a,b]
  intro w mem hw
  rw [eq,List.mem_append,List.mem_cons] at mem
  rcases mem with mem|eq'|mem
  · exact False.elim (Nat.not_le_of_gt hw (al w mem))
  · exact eq'
  · exact False.elim (Nat.not_le_of_gt hw (br w mem))

-- The shape dichotomy records either a single positive sort or a
-- proper split. In the latter case every width is at most n-1.
-- The pair bound uses the one selected domain as a summand.
private structure Budget (n h p e m d k : Nat) : Prop where
  fit : capacity n h p e m ≤ 4096
  many : 2 ≤ p
  lanes : d ≤ p
  states : d ≤ n
  out : k ≤ d
  labels : 1 ≤ m
  edges : m ≤ e
  high : h ≤ n^d
  shape : (e = n*m ∧ h = term d k n) ∨
    (e ≤ (n-1)*m ∧ h ≤ n*(n-1)^(d-1))
  pair : d = 2 → m = 1 → e*(e-1) ≤ h

namespace Budget
variable {n h p e m d k : Nat} (b : Budget n h p e m d k)
include b

-- At fixed lower bounds for lanes, layers and labels the capacity
-- inequality is linear in the two remaining counts.
private theorem cost (q t r : Nat) (lanes : q ≤ p) (layers : t ≤ h) (labels : r ≤ m) :
    q*((t+2)*(n+1)+t*e+2*t) + t*r*(1+q*(n-2)) + 2 ≤ 4096 := by
  refine Nat.le_trans ?_ b.fit
  unfold capacity
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul lanes ?_)
    (Nat.mul_le_mul (Nat.mul_le_mul layers labels) ?_)) _
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right layers _))
      (Nat.mul_le_mul_right _ layers)) (Nat.mul_le_mul_left _ layers)
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lanes) _

private theorem lower (a q : Nat) (limit : d ≤ q) (tooSmall : a^q < h)
    (positive : 0 < a := by decide) : a < n := by
  apply Nat.lt_of_not_ge
  intro small
  exact Nat.not_lt_of_ge (Nat.le_trans b.high
    (Nat.le_trans (Nat.pow_le_pow_left small d) (Nat.pow_le_pow_right positive limit))) tooSmall

private theorem maxEdges (r : Nat) (few : m ≤ r) : e ≤ n*r := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left n few)
  rcases b.shape with ⟨eq,_⟩ | ⟨le,_⟩
  · exact Nat.le_of_eq eq
  exact Nat.le_trans le (Nat.mul_le_mul_right _ (Nat.sub_le ..))

private theorem minimumStates (long : 28 ≤ h) : 4 ≤ n := by
  by_cases small : n ≤ 3
  · exact b.lower 3 3 (Nat.le_trans b.states small) (by omega)
  omega

private theorem sixBits (long : 28 ≤ h) : e ≤ 64 := by
  by_cases more : 3 ≤ p
  · have := b.cost 3 28 1 more long b.labels
    omega
  have := b.cost 2 28 1 b.many long b.labels
  have := b.lower 5 2 (by have := b.lanes; omega) (by omega)
  omega

private theorem fiveBits (long : 38 ≤ h) : e ≤ 32 := by
  by_cases more : 3 ≤ p
  · have := b.cost 3 38 1 more long b.labels
    omega
  have := b.lower 6 2 (by have := b.lanes; omega) (by omega)
  by_cases two : 2 ≤ m
  · have := b.cost 2 38 2 b.many long two
    omega
  have := b.cost 2 38 1 b.many long b.labels
  have := b.maxEdges 1 (by omega)
  omega

-- When there are two lanes a proper split has height at most n(n-1).
-- The only remaining candidates in the budget have a full-width sort.
private theorem fullPair (a r : Nat) (size : n = a) (labels : m = r) (two : d ≤ 2)
    (large : a*(a-1) < h ∨ (a-1)*r < e) (pos : 2 ≤ a := by decide) : e = a*r := by
  subst a r
  rcases b.shape with ⟨eq,_⟩ | ⟨le,small⟩
  · exact eq
  have := Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by omega : 0 < n-1)
    (by omega : d-1 ≤ 1))
  rw [Nat.pow_one] at this
  omega

private theorem fourBits (long : 46 ≤ h) : e ≤ 16 := by
  have nn := b.minimumStates (by omega)
  by_cases more : 3 ≤ p
  · by_cases three : 3 ≤ m
    · have := b.cost 3 46 3 more long three
      omega
    have := b.cost 3 46 1 more long b.labels
    have := b.maxEdges 2 (by omega)
    omega
  have two : d ≤ 2 := by have := b.lanes; omega
  have := b.lower 6 2 two (by omega)
  by_cases many : 4 ≤ m
  · have := b.cost 2 46 4 b.many long many
    omega
  apply Nat.le_of_not_gt
  intro large
  by_cases three : 3 ≤ m
  · have := b.cost 2 46 3 b.many long three
    have := b.fullPair 7 3 (by omega) (by omega) two (by omega)
    omega
  by_cases pair : 2 ≤ m
  · have := b.cost 2 46 2 b.many long pair
    have := b.maxEdges 2 (by omega)
    have := b.fullPair 9 2 (by omega) (by omega) two (by omega)
    omega
  have := b.cost 2 46 1 b.many long b.labels
  have := b.maxEdges 1 (by omega)
  omega

private theorem threeBits (long : 59 ≤ h) : e ≤ 8 := by
  have nn := b.minimumStates (by omega)
  by_cases more : 3 ≤ p
  · by_cases three : 3 ≤ m
    · have := b.cost 3 59 3 more long three
      omega
    by_cases two : 2 ≤ m
    · have := b.cost 3 59 2 more long two
      have := b.maxEdges 2 (by omega)
      by_cases small : n ≤ 4 <;> omega
    have := b.cost 3 59 1 more long b.labels
    have := b.maxEdges 1 (by omega)
    omega
  have two : d ≤ 2 := by have := b.lanes; omega
  have := b.lower 7 2 two (by omega)
  by_cases many : 3 ≤ m
  · have := b.cost 2 59 3 b.many long many
    omega
  apply Nat.le_of_not_gt
  intro large
  by_cases pair : 2 ≤ m
  · have := b.cost 2 59 2 b.many long pair
    have := b.fullPair 8 2 (by omega) (by omega) two (by omega)
    omega
  -- A single label with at least nine edges contributes at least 9·8.
  have := b.cost 2 59 1 b.many long b.labels
  have := b.maxEdges 1 (by omega)
  have dim : d = 2 := by
    by_cases small : d ≤ 1
    · have := b.lower 11 1 small (by omega)
      omega
    omega
  have := Nat.le_trans (Nat.mul_le_mul (show 9 ≤ e by omega) (show 8 ≤ e-1 by omega))
    (b.pair dim (by have := b.labels; omega))
  have := b.cost 2 72 1 b.many (by omega) b.labels
  omega

-- For a five-state sort with three coordinates the next possible
-- height after 60 is 100, beyond the admissible range.
private theorem gap (dim : d ≤ 3) (size : n = 5) (one : m = 1) (large : 5 ≤ e)
    (long : 79 ≤ h) : 100 ≤ h := by
  subst n m
  rcases b.shape with ⟨_,eq⟩ | ⟨le,_⟩
  · have three : d = 3 := by
      by_cases small : d ≤ 2
      · have := b.lower 5 2 small (by omega)
        omega
      omega
    have out := b.out
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rw [three] at eq <;> subst h <;>
      first | decide | exact False.elim (by revert long; decide)
  omega

private theorem twoBits (long : 79 ≤ h) : e ≤ 4 ∧ m ≤ 3 := by
  have nn := b.minimumStates (by omega)
  by_cases more : 4 ≤ p
  · have := b.cost 4 79 1 more long b.labels
    have := b.edges
    omega
  have dim : d ≤ 3 := by have := b.lanes; omega
  have := b.lower 4 3 dim (by omega)
  by_cases three : 3 ≤ p
  · by_cases pair : 2 ≤ m
    · have := b.cost 3 79 2 three long pair
      have := b.edges
      omega
    refine ⟨Nat.le_of_not_gt ?_,by omega⟩
    intro large
    have := b.cost 3 79 1 three long b.labels
    have := b.gap dim (by omega) (by have := b.labels; omega) large long
    have := b.cost 3 100 1 three this b.labels
    omega
  have two : d ≤ 2 := by have := b.lanes; omega
  have := b.lower 8 2 two (by omega)
  have := b.cost 2 79 1 b.many long b.labels
  by_cases pair : 2 ≤ m
  · have := b.cost 2 79 2 b.many long pair
    omega
  refine ⟨Nat.le_of_not_gt ?_,by omega⟩
  intro large
  have := b.fullPair 9 1 (by omega) (by have := b.labels; omega) two (by omega)
  omega

private theorem short : h ≤ 119 := by
  apply Nat.le_of_not_gt
  intro long
  have := b.minimumStates (by omega)
  have := b.edges
  have := b.labels
  by_cases four : 4 ≤ p
  · have := b.cost 4 120 1 four long b.labels
    omega
  have := b.lower 4 3 (by have := b.lanes; omega) (by omega)
  by_cases more : 3 ≤ p
  · have := b.cost 3 120 1 more long b.labels
    omega
  have := b.lower 10 2 (by have := b.lanes; omega) (by omega)
  have := b.cost 2 120 1 b.many long b.labels
  omega

private theorem width (live : 0 < h) :
    ∃ D : Nat, 1 ≤ D ∧ m+1 ≤ 2^D ∧ e ≤ 2^D ∧ 1+(h+1)*D+D+7+D+1 ≤ 253 := by
  have := b.edges
  by_cases tiny : h ≤ 17
  · have := b.cost 2 1 1 b.many live b.labels
    exact ⟨12,by decide,by omega,by omega,by omega⟩
  by_cases small : h ≤ 27
  · have := b.cost 2 18 1 b.many (by omega) b.labels
    exact ⟨8,by decide,by omega,by omega,by omega⟩
  have := b.minimumStates (by omega)
  have count : m ≤ 31 := by
    apply Nat.le_of_not_gt
    intro many
    have := b.cost 2 28 32 b.many (by omega) many
    omega
  by_cases medium : h ≤ 37
  · exact ⟨6,by decide,by omega,b.sixBits (by omega),by omega⟩
  by_cases mid : h ≤ 45
  · exact ⟨5,by decide,by omega,b.fiveBits (by omega),by omega⟩
  by_cases long : h ≤ 58
  · have count : m ≤ 15 := by
      apply Nat.le_of_not_gt
      intro many
      have := b.cost 2 46 16 b.many (by omega) many
      omega
    exact ⟨4,by decide,by omega,b.fourBits (by omega),by omega⟩
  by_cases high : h ≤ 78
  · have count : m ≤ 7 := by
      apply Nat.le_of_not_gt
      intro many
      have := b.cost 2 59 8 b.many (by omega) many
      omega
    exact ⟨3,by decide,by omega,b.threeBits (by omega),by omega⟩
  obtain ⟨edges,labels⟩ := b.twoBits (by omega)
  exact ⟨2,by decide,by omega,edges,by have := b.short; omega⟩

end Budget

private theorem sum_bounds {ds : List Nat} {w : Nat} (ok : ∀ x ∈ ds, 1 ≤ x ∧ x ≤ w) :
    ds.length ≤ ds.sum ∧ ds.sum ≤ w*ds.length := by
  induction ds with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨⟨low,high⟩,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨a,b⟩ := ih rest
    rw [List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

/-- The allocated multi-lane form admits a common depth for source,
    destination and label sums, even for actions on proper subsets.
    Each entry in ds is the width of one selected action's domain. -/
theorem multi_width {ws ds : List Nat} {d k p h : Nat}
    (pos : 1 ≤ d) (lanes : d ≤ p) (states : d ≤ ws.sum) (out : k ≤ d)
    (height : h = (ws.map fun w => w^(d-k) * falling w k).sum)
    (live : 0 < h) (pp : 2 ≤ p) (someDom : ds ≠ [])
    (domains : ∀ w ∈ ds, w ∈ ws ∧ 0 < w)
    (fit : capacity ws.sum h p ds.sum ds.length ≤ 4096) :
    ∃ D : Nat, 1 ≤ D ∧ ds.length + 1 ≤ 2^D ∧ ds.sum ≤ 2^D ∧
      1+(h+1)*D+D+7+D+1 ≤ 253 := by
  change h = (ws.map (term d k)).sum at height
  have total (w : Nat) (mem : w ∈ ws) : w ≤ ws.sum := part_le mem
  have edges := (sum_bounds (ds := ds) (w := ws.sum) (fun w mem =>
    ⟨(domains w mem).2,part_le (domains w mem).1⟩)).1
  refine Budget.width (n:=ws.sum) (d:=d) (k:=k)
    ⟨fit,pp,lanes,states,out,List.length_pos_iff.mpr someDom,edges,?_,?_,?_⟩ live
  · rw [height]
    refine Nat.le_trans (upper pos out total) ?_
    exact Nat.le_of_eq (by rw [← Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel pos])
  · rw [height]
    by_cases full : ws.sum ∈ ws
    · obtain ⟨same,unique⟩ := full_sum pos out full
      left
      refine ⟨?_,same⟩
      have eq : ds = List.replicate ds.length ws.sum :=
        (List.eq_replicate_iff.mpr ⟨rfl,fun w mem => unique w (domains w mem).1 (domains w mem).2⟩)
      conv => lhs; rw [eq]
      rw [List.sum_replicate_nat,Nat.mul_comm]
    right
    have less (w : Nat) (mem : w ∈ ws) : w ≤ ws.sum - 1 := by
      have := total w mem
      have ne : w ≠ ws.sum := fun eq => full (eq ▸ mem)
      omega
    exact ⟨(sum_bounds (ds := ds) (w := ws.sum-1) (fun w mem =>
      ⟨(domains w mem).2,less _ (domains w mem).1⟩)).2,upper pos out less⟩
  · rintro rfl one
    obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp one
    have mem := List.mem_map_of_mem (f := term 2 k) (domains w List.mem_cons_self).1
    rw [height,List.sum_cons,List.sum_nil,Nat.add_zero]
    refine Nat.le_trans ?_ (part_le mem)
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [term,falling,Nat.pow_succ] <;>
      exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

#print axioms multi_width
end No.SyncPath

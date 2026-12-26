import LimbEmit
import BalancedWidth
import LimbWidth

/- Arithmetic safety of the private auxiliary cells and static shape of
   one emitted gate. No satisfying assignment is needed for either. -/
namespace No.LimbEmit
set_option autoImplicit false
open LimbDigits (digit addr base)
open LimbColumns (terms carry limit)
open LimbWidth (Written)

variable {m n i x y z k : Nat} {mul : Bool} {g : Gate}

private theorem words_fit {x y : Nat → Nat} (size : 1 ≤ m ∧ m ≤ 5)
    (hx : ∀ j < m, x j < base) (hy : ∀ j < m, y j < base) (hk : k < m) :
    ∀ v ∈ words m mul x y k, v < 2^240 := by
  have total := LimbColumns.total_bound size.1 size.2 hx hy mul k hk
  have sum : (values mul x y k).sum < 2^240 := by
    unfold values
    rw [List.sum_append_nat]
    split
    · subst k
      simpa [carry] using total
    · simpa using total
  unfold words
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨?_,?_⟩,?_⟩
  · split
    · intro v hv
      obtain ⟨l,r,h⟩ := List.mem_iff_append.mp hv
      rw [h,List.sum_append_nat,List.sum_cons] at total
      omega
    · simp
  · unfold sumWords
    split
    · simp
    · exact List.forall_mem_append.mpr
        ⟨fun v h => Nat.lt_of_le_of_lt (BalancedSum.sums_bound _ _ h) sum,by simpa⟩
  · unfold tailWords
    split
    · simp
    have cap : limit m mul < 2^120 := by
      have le := Nat.mul_le_mul_right base size.2
      have : 5 * base < 2^120 := by decide
      cases mul <;> simp [limit] <;> omega
    have le := LimbColumns.carry_bound size.1 hx hy mul (k+1) hk
    have scaled := Nat.mul_le_mul_left base (Nat.le_trans le (Nat.le_of_lt cap))
    have : base * 2^120 < 2^240 := by decide
    simp
    omega

private theorem payload_fit {x y : Nat → Nat} {r : Nat} (size : 1 ≤ m ∧ m ≤ 5)
    (hx : ∀ j < m, x j < base) (hy : ∀ j < m, y j < base) (hk : k+r ≤ m) :
    ∀ v ∈ payload m mul x y r k, v < 2^240 := by
  induction r generalizing k with
  | zero => simp [payload]
  | succ r ih =>
    rw [payload]
    exact List.forall_mem_append.mpr ⟨words_fit size hx hy (by omega),ih (by omega)⟩

theorem fits {w : Values} (size : 1 ≤ m ∧ m ≤ 5) (ring : Compare.Ring g) :
    ∀ x ∈ aux m w g, x < 2^240 := by
  cases g with
  | add | mul =>
    exact payload_fit size (fun _ _ => LimbDigits.digit_small ..)
      (fun _ _ => LimbDigits.digit_small ..) (by omega)
  | eq => simp [aux]
  | _ => contradiction

#print axioms fits

-- The bank starts after the six constants. Each wire occupies m
-- consecutive addresses below the beginning of all arithmetic scratch.
private theorem bank {a : Nat} (h : a < n) (hk : k < m) :
    6 ≤ addr m a k ∧ addr m a k < 6+n*m := by
  have le := Nat.mul_le_mul_right m h
  rw [Nat.succ_mul] at le
  unfold addr
  omega

private theorem sum_inside {xs : List Nat} (args : ∀ v ∈ xs, v < i) :
    ∀ op ∈ sumGates i xs, ∀ j ∈ op.reads, j < i+(xs.length-1) := by
  unfold sumGates
  split
  · simp
  intro op mem j hit
  apply (BalancedSum.inside (lo:=0) _ _ _ op mem j hit).2
  · unfold root
    split <;> omega
  · omega
  · intro v hv
    have := args v hv
    omega

private theorem root_range :
    let xs := inputs m x y mul k i
    let p := i + productCount mul k
    i ≤ root p xs ∧ root p xs < p + (xs.length-1) := by
  by_cases first : k = 0
  · subst k
    cases mul <;> simp [root,inputs,productCount,List.headD] <;> omega
  simp only [root,inputs_length,productCount]
  cases mul <;> simp [first] <;> omega

private theorem column_inside (start : 6+n*m ≤ i) (hx : x < n) (hy : y < n)
    (hz : z < n) (hk : k < m) :
    ∀ op ∈ column m x y z mul k i, ∀ j ∈ op.reads, j < i+columnCost m mul k := by
  let p := i + productCount mul k
  let xs := inputs m x y mul k i
  let t := p+(xs.length-1)
  have room : i+columnCost m mul k = t + if k+1 = m then 0 else 3 := by
    simp only [columnCost,t,p,xs,inputs_length,Nat.add_assoc]
  rw [room]
  have args (v) (hv : v ∈ xs) : v < p := by
    have a := bank hx hk
    have b := bank hy hk
    unfold xs inputs at hv
    unfold p productCount
    rcases List.mem_append.mp hv with h|h
    · cases mul
      · simp at h
        omega
      · simp at h ⊢
        omega
    · split at h
      · contradiction
      · simp at h
        omega
  have rootBound : i ≤ root p xs ∧ root p xs < t := root_range
  have a := bank hz hk
  intro op mem j hit
  simp only [column,List.mem_append] at mem
  rcases mem with (prod | plus) | tail
  · cases mul with
    | false => contradiction
    | true =>
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp prod
      have bu := List.mem_range.mp hu
      have bx := bank hx (by omega : u < m)
      have by' := bank hy (by omega : k-u < m)
      simp [Gate.reads] at hit
      unfold t p productCount
      simp
      omega
  · exact Nat.lt_of_lt_of_le (sum_inside args op plus j hit) (Nat.le_add_right ..)
  · change op ∈ finish m z mul k (root p xs) t at tail
    unfold finish at tail
    split at tail
    · simp at tail
      subst op
      simp [Gate.reads] at hit
      omega
    · simp at tail
      rename_i h
      simp [h]
      have : (if mul then 5 else 1) ≤ 5 := by split <;> decide
      rcases tail with rfl|rfl|rfl <;> simp [Gate.reads] at hit <;> omega

private theorem rows_inside {r : Nat} (start : 6+n*m ≤ i) (hx : x < n) (hy : y < n)
    (hz : z < n) (hk : k+r ≤ m) :
    ∀ op ∈ rows m x y z mul r k i, ∀ j ∈ op.reads, j < i+cells m mul r k := by
  induction r generalizing k i with
  | zero => simp [rows]
  | succ r ih =>
    rw [rows,cells,← Nat.add_assoc]
    refine List.forall_mem_append.mpr ⟨?_,ih (by omega) (by omega)⟩
    intro op mem j hit
    exact Nat.lt_of_lt_of_le (column_inside start hx hy hz (by omega) _ mem _ hit)
      (Nat.le_add_right ..)

theorem inside (ring : Compare.Ring g)
    (start : 6+n*m ≤ i) (scope : ∀ j ∈ g.reads, j < n) :
    ∀ op ∈ emit m i g, ∀ j ∈ op.reads, j < i+cost m g := by
  cases g with
  | eq x y =>
    simp [Gate.reads] at scope
    intro op mem j hit
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    have a := bank scope.1 (List.mem_range.mp hk)
    have b := bank scope.2 (List.mem_range.mp hk)
    simp [Gate.reads] at hit
    omega
  | add x y z =>
    simp [Gate.reads] at scope
    exact rows_inside start scope.1 scope.2.1 scope.2.2 (by omega)
  | mul x y z =>
    simp [Gate.reads] at scope
    rw [emit,cost]
    refine List.forall_mem_append.mpr
      ⟨?_,rows_inside start scope.1 scope.2.1 scope.2.2 (by omega)⟩
    intro op mem j hit
    obtain ⟨a,ha,found⟩ := List.mem_flatMap.mp mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp found
    have ha' := List.mem_range.mp ha
    have low := bank scope.1 (List.mem_range.mp ha)
    obtain ⟨u,hu,h⟩ := List.mem_range'.mp hb
    have high := bank scope.2.1 (by omega : b < m)
    simp [Gate.reads] at hit
    omega
  | _ => contradiction

#print axioms inside

-- A factor is a scale constant, a digit, or a locally protected carry.
-- Every arithmetic output is a local scratch cell or a constant other
-- than the scale. The final equality has no directed output.
def Source (d x : Nat) := x = 2 ∨ (6 ≤ x ∧ x < d)

def Sink (i j z : Nat) := (z < 6 ∧ z ≠ 2) ∨ (i ≤ z ∧ z < j)

def Factor (d i j : Nat) (gs : List Gate) (x : Nat) :=
  Source d x ∨ (i ≤ x ∧ x < j ∧ ¬Written gs x ∧
    ∃ c k, Gate.add x c k ∈ gs ∧ k < 6)

def Permits (src dst : Nat → Prop) : Gate → Prop
  | .eq .. => True
  | .add _ _ z => dst z
  | .mul x y z => src x ∧ src y ∧ dst z
  | _ => False

variable {d j t : Nat} {gs hs : List Gate} {src dst : Nat → Prop}

private theorem extend {src' dst' : Nat → Prop} (factor : ∀ x, src x → src' x)
    (result : ∀ z, dst z → dst' z) (h : Permits src dst g) : Permits src' dst' g := by
  cases g with
  | eq => trivial
  | add => exact result _ h
  | mul => exact ⟨factor _ h.1,factor _ h.2.1,result _ h.2.2⟩
  | _ => contradiction

private theorem output (h : ∀ g ∈ gs, Permits src dst g) (hit : Written gs z) : dst z := by
  obtain ⟨x,y,add|mul⟩ := hit
  · exact h _ add
  · exact (h _ mul).2.2

theorem written_append : Written (gs ++ hs) z ↔ Written gs z ∨ Written hs z := by
  simp only [Written,List.mem_append]
  grind

structure Block (d i j : Nat) (gs : List Gate) : Prop where
  start : 6 ≤ i
  stop : i ≤ j
  safe : ∀ g ∈ gs, Permits (Factor d i j gs) (Sink i j) g

theorem Block.ring (b : Block d i j gs) : ∀ g ∈ gs, Compare.Ring g := by
  intro g hit
  have h := b.safe _ hit
  cases g <;> first | trivial | contradiction

theorem Block.writes (b : Block d i j gs) (h : Written gs z) : Sink i j z :=
  output b.safe h

theorem Block.append (a : Block d i t gs) (b : Block d t j hs) :
    Block d i j (gs++hs) := by
  have first := a.start
  have left := a.stop
  have right := b.stop
  refine ⟨first,Nat.le_trans left right, List.forall_mem_append.mpr ⟨?_,?_⟩⟩
  · intro g mem
    refine extend ?_ (by unfold Sink; intros; omega) (a.safe g mem)
    rintro x (old|⟨lo,hi,read,c,k,add,cap⟩)
    · exact .inl old
    refine .inr ⟨lo,by omega,?_,c,k,List.mem_append_left _ add,cap⟩
    intro h
    have := b.writes ((written_append.mp h).resolve_left read)
    unfold Sink at this
    omega
  · intro g mem
    refine extend ?_ (by unfold Sink; intros; omega) (b.safe g mem)
    rintro x (old|⟨lo,hi,read,c,k,add,cap⟩)
    · exact .inl old
    refine .inr ⟨by omega,hi,?_,c,k,List.mem_append_right _ add,cap⟩
    intro h
    have := a.writes ((written_append.mp h).resolve_right read)
    unfold Sink at this
    omega

-- All sum nodes write freshly allocated cells. Even the last add of
-- a nonterminal column writes only a product or sum in the same block.
private theorem sum_safe (xs : List Nat) (src : Nat → Prop)
    (h : ∀ v, i ≤ v → v < i+(xs.length-1) → dst v) :
    ∀ g ∈ sumGates i xs, Permits src dst g := by
  unfold sumGates
  split
  · simp
  intro g mem
  have simple := BalancedSum.shape _ _ _ g mem
  cases g with
  | eq => trivial
  | add =>
    have := BalancedSum.destination mem
    unfold root at this
    split at this <;> exact h _ (by omega) (by omega)
  | _ => contradiction

private theorem column_safe (start : 6+n*m ≤ i) (hx : x < n) (hy : y < n) (hk : k < m) :
    Block (6+n*m) i (i+columnCost m mul k) (column m x y z mul k i) := by
  let p := i + productCount mul k
  let xs := inputs m x y mul k i
  let t := p+(xs.length-1)
  let endAt := t + if k+1 = m then 0 else 3
  let carryAt (a : Nat) := Source (6+n*m) a ∨ a = t ∧ k+1 ≠ m
  let result (a : Nat) := Sink i endAt a ∧ a ≠ t
  have room : i+columnCost m mul k = endAt := by
    simp only [columnCost,endAt,t,p,xs,inputs_length,Nat.add_assoc]
  have rootOK : i ≤ root p xs ∧ root p xs < t := root_range
  have before : i ≤ p := Nat.le_add_right ..
  have later : p ≤ t := Nat.le_add_right ..
  have last : t ≤ endAt := Nat.le_add_right ..
  have localCell (v) (lo : i ≤ v) (hi : v < t) : result v :=
    ⟨.inr ⟨lo,by omega⟩,by omega⟩
  have safe : ∀ g ∈ column m x y z mul k i, Permits carryAt result g := by
    simp only [column]
    refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨?_,?_⟩,?_⟩
    · cases mul with
      | false => simp
      | true =>
        intro g mem
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
        have := List.mem_range.mp hu
        exact ⟨.inl (.inr (bank hx (by omega))),.inl (.inr (bank hy (by omega))),
          localCell _ (by omega) (Nat.lt_of_lt_of_le (by simp [p,productCount];omega) later)⟩
    · exact sum_safe xs carryAt (fun a lo hi => localCell a (by omega) hi)
    · change ∀ g ∈ finish m z mul k (root p xs) t, Permits carryAt result g
      unfold finish
      split
      · simp [Permits]
      · rename_i ne
        have room' : endAt = t+3 := by simp [endAt,ne]
        simp only [List.forall_mem_cons,Permits]
        refine ⟨?_,⟨.inl (.inl rfl),.inr ⟨rfl,ne⟩,?_⟩,localCell _ rootOK.1 rootOK.2,by simp⟩
        · unfold result Sink
          split <;> omega
        · unfold result Sink
          omega
  rw [room]
  refine ⟨by omega,by omega,?_⟩
  intro g mem
  refine extend ?_ (fun _ h => h.1) (safe _ mem)
  rintro a (old|⟨rfl,ne⟩)
  · exact .inl old
  refine .inr ⟨by omega,by simp [endAt,ne],fun h => (output safe h).2 rfl,t+1,
    (if mul then 5 else 1),List.mem_append_right _ ?_,by split <;> decide⟩
  change _ ∈ finish m z mul k (root p xs) t
  simp [finish,ne]

private theorem rows_safe {r : Nat} (start : 6+n*m ≤ i) (hx : x < n) (hy : y < n)
    (hk : k+r ≤ m) : Block (6+n*m) i (i+cells m mul r k) (rows m x y z mul r k i) := by
  induction r generalizing k i with
  | zero => exact ⟨by omega,Nat.le_add_right ..,by simp [rows]⟩
  | succ r ih =>
    rw [rows,cells,← Nat.add_assoc]
    exact (column_safe start hx hy (by omega)).append (ih (by omega) (by omega))

theorem block (ring : Compare.Ring g) (start : 6+n*m ≤ i)
    (scope : ∀ j ∈ g.reads, j < n) :
    Block (6+n*m) i (i+cost m g) (emit m i g) := by
  cases g with
  | eq =>
    refine ⟨by omega,Nat.le_add_right ..,?_⟩
    intro g mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    trivial
  | add =>
    simp [Gate.reads] at scope
    exact rows_safe start scope.1 scope.2.1 (by omega)
  | mul x y z =>
    simp [Gate.reads] at scope
    have first : Block (6+n*m) i i (high m x y) := by
      refine ⟨by omega,Nat.le_refl _,?_⟩
      intro op mem
      obtain ⟨a,ha,found⟩ := List.mem_flatMap.mp mem
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp found
      have ha' := List.mem_range.mp ha
      obtain ⟨u,hu,h⟩ := List.mem_range'.mp hb
      exact ⟨.inl (.inr (bank scope.1 ha')),.inl (.inr (bank scope.2.1 (by omega))),
        .inl (by decide)⟩
    rw [emit,cost]
    exact first.append (rows_safe start scope.1 scope.2.1 (by omega))
  | _ => contradiction

#print axioms Block.append
#print axioms block
end No.LimbEmit

import IndexedAdmission
import FactorFlow
import RingEnvelope

/- A sufficient native bound using only the pinned destinations of
   the ordinary indexed application's own arithmetic gates. -/
namespace No.IndexedAdmission
set_option autoImplicit false
open Record FlowBound

def Narrow (p : Plan) : Prop :=
  ∀ g ∈ p.gates, match g with
    | .mul _ _ z => ∀ k, p.slots[z]? = some (some k) → k < 2^120
    | .add _ _ z => ∀ k, p.slots[z]? = some (some k) → k < 2^248
    | _ => True

variable {p : Plan} {i j k n : Nat} {ss ts : Slots} {gs hs : List Gate}

private def capacity (p : Plan) (i : Nat) :=
  max (8 * HonestWidths.bytes p i) (FirstFailure.bitlen (p.slots[i]?.join.getD 0))

private theorem bytes (p : Plan) (i : Nat) : honest p i ≤ capacity p i := by
  apply Nat.le_trans _ (Nat.le_max_left ..)
  simp only [HonestWidths.bytes,HonestWidths.get_caps,honest]
  omega

private theorem literal {w : Nat} (slot : p.slots[i]? = some (some k)) (small : k < 2^(8*w)) :
    capacity p i ≤ 8*w := by
  have len : FirstFailure.bitlen k ≤ 8*w := by
    unfold FirstFailure.bitlen
    split
    · exact Nat.zero_le _
    next h => exact (Nat.log2_lt h).mpr small
  have bound := Nat.le_trans (honest_literal slot) len
  simp only [capacity,HonestWidths.bytes,HonestWidths.get_caps,slot,Option.join_some,
    Option.getD_some,honest] at *
  omega

private theorem variable_slot (slot : free p i) : capacity p i = 8 * HonestWidths.bytes p i := by
  unfold free at slot
  simp [capacity,slot,FirstFailure.bitlen]

structure Slice (p : Plan) (i : Nat) (ss : Slots) (gs : List Gate) : Prop where
  slot : ∀ j k, ss[j]? = some k → p.slots[i+j]? = some k
  gates : gs ⊆ p.gates

theorem Slice.split (h : Slice p i (ss ++ ts) (gs ++ hs)) :
    Slice p i ss gs ∧ Slice p (i+ss.length) ts hs := by
  constructor
  · refine ⟨fun j k hit => h.slot j k ?_,fun _ mem => h.gates (List.mem_append_left _ mem)⟩
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
  refine ⟨?_,fun _ mem => h.gates (List.mem_append_right _ mem)⟩
  intro j k hit
  rw [Nat.add_assoc]
  apply h.slot
  rwa [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]

private def Paid (p : Plan) (f : Nat → Nat) (gs : List Gate) :=
  ∀ g ∈ gs, Affordable f g ∧ Writes p f g

def Covers (p : Plan) (i : Nat) (ss : Slots) (gs : List Gate) :=
  ∃ f : Nat → Nat, (∀ j, i ≤ j → j < i+ss.length → capacity p j ≤ f j ∧ f j ≤ 248) ∧
    ∀ r, (∀ j, i ≤ j → j < i+ss.length → r j = f j) → Paid p r gs

private theorem locally {f : Nat → Nat}
    (inside : PermutationTape.Inside i (i+ss.length) gs)
    (cap : ∀ j, i ≤ j → j < i+ss.length → capacity p j ≤ f j)
    (small : ∀ j, i ≤ j → j < i+ss.length → f j ≤ 248)
    (ok : Paid p f gs) : Covers p i ss gs := by
  refine ⟨f,fun j l r => ⟨cap j l r,small j l r⟩,?_⟩
  intro r agrees g hit
  have same : ∀ j ∈ g.reads, r j = f j := fun j mem =>
    agrees j (inside _ hit j mem).1 (inside _ hit j mem).2
  have h := ok g hit
  cases g <;> simp [Gate.reads] at same <;> simp_all [Affordable,Writes]

theorem Covers.append (l : Covers p i ss gs) (r : Covers p (i+ss.length) ts hs) :
    Covers p i (ss ++ ts) (gs ++ hs) := by
  obtain ⟨f,lf,lg⟩ := l
  obtain ⟨g,rf,rg⟩ := r
  refine ⟨fun j => if j < i+ss.length then f j else g j,?_,?_⟩
  · intro j lo hi
    rw [List.length_append] at hi
    dsimp only
    split
    · exact lf j lo (by omega)
    · exact rf j (by omega) (by omega)
  intro u same
  simp only [List.length_append] at same
  exact List.forall_mem_append.mpr ⟨lg u fun j lo hi => (same j lo (by omega)).trans (if_pos hi),
    rg u fun j lo hi => (same j (by omega) (by omega)).trans (if_neg (by omega))⟩

private theorem choice {ns : List Nat} {b : ChoiceTape.Block} {ws xs : List Nat}
    (emitted : ChoiceTape.build ns i = some b) (h : Slice p i b.slots b.gates)
    (narrow : Narrow p) (bind : Binds p.slots ws xs) (valid : Accept p.gates (values xs)) :
    Covers p i b.slots b.gates := by
  have fact (j k : Nat) (le : i ≤ j) (row : Gate.add (j+1) (j+2) j ∈ b.gates)
      (slot : b.slots[j-i]? = some (some k)) :
      p.slots[j]? = some (some k) ∧ k < 2^248 := by
    have pin := h.slot _ _ slot
    rw [Nat.add_sub_of_le le] at pin
    exact ⟨pin,narrow _ (h.gates row) k pin⟩
  refine locally (f:=fun _ => 248) (ChoiceTape.local_addresses emitted) ?_ (fun _ _ _ => Nat.le_refl _) ?_
  · intro j lo hi
    obtain ⟨k,m,_,_,before,row,slot,atJ⟩ := (ChoiceTape.row_shape emitted).2 (j-i) (by omega)
    obtain ⟨pin,small⟩ := fact _ _ before row slot
    have target := literal (w:=31) pin small
    have held := valid _ (h.gates row)
    simp only [Gate.holds,bind.literal pin] at held
    have cap : honest p k ≤ 248 := Nat.le_trans (bytes p k) target
    have lt : j-i < b.slots.length := by omega
    have atSlot := h.slot (j-i) _ (List.getElem?_eq_getElem lt)
    rw [Nat.add_sub_of_le lo] at atSlot
    simp only [Nat.sub_add_cancel lo] at atJ
    cases eq : b.slots[j-i] with
    | some v =>
      rw [eq] at atSlot
      apply literal (w:=31) atSlot
      have same := bind.literal atSlot
      have := bind.literal pin
      rcases atJ with rfl|rfl|rfl <;> omega
    | none =>
      rw [eq] at atSlot
      rw [variable_slot atSlot]
      have bound : honest p j ≤ 248 := by
        rcases atJ with rfl|rfl|rfl
        · exact cap
        · exact Nat.le_trans ((honest_closed p).addL _ _ _ (h.gates row) atSlot) cap
        · exact Nat.le_trans ((honest_closed p).addR _ _ _ (h.gates row) atSlot) cap
      simp only [HonestWidths.bytes,HonestWidths.get_caps,honest] at *
      omega
  intro g hit
  obtain ⟨j,m,_,_,rfl,le,slot⟩ := (ChoiceTape.row_shape emitted).1 g hit
  obtain ⟨pin,_⟩ := fact _ _ le hit slot
  simp [Affordable,Writes,free,pin]

-- Factor inputs need at most fifteen whole bytes. Allow seven more
-- bits for rounding a partial sum, then one per addition. The final
-- destination is the literal mask and never a replay definition.
private def step (base j : Nat) := if j < base then 120 else 128 + (j-base)

private theorem chain {base addr x : Nat} {xs : List Nat}
    (dest : ¬free p addr) (low : base ≤ j) (room : j+(xs.length-1) ≤ base+120)
    (head : x < j) (seed : honest p x ≤ 120+(j-base))
    (tail : ∀ y ∈ xs, y < base ∧ honest p y ≤ 120)
    (h : Slice p j (List.replicate (xs.length-1) none) (PermutationTape.chain addr j x xs))
    (cost : step base addr ≤ 252) :
    (∀ z, j ≤ z → z < j+(xs.length-1) → capacity p z ≤ step base z) ∧
      Paid p (step base) (PermutationTape.chain addr j x xs) := by
  induction xs generalizing j x with
  | nil =>
    simp only [List.length_nil] at room ⊢
    refine ⟨by omega,?_⟩
    simp [Paid,PermutationTape.chain,Affordable,Writes]
    unfold step at cost ⊢; split <;> omega
  | cons y ys ih =>
    obtain ⟨⟨ly,sy⟩,other⟩ := List.forall_mem_cons.mp tail
    cases ys with
    | nil =>
      simp only [List.length_cons,List.length_nil] at room ⊢
      refine ⟨by omega,?_⟩
      simp [Paid,PermutationTape.chain,Affordable,Writes,dest]
      unfold step at cost ⊢; rw [if_pos ly]; split <;> omega
    | cons u us =>
      simp only [List.length_cons] at room ⊢
      have here : free p j := by
        have pin := h.slot 0 none (by simp)
        simpa using pin
      have gate : Gate.add x y j ∈ p.gates := h.gates (by simp [PermutationTape.chain])
      have high : honest p j ≤ 121+(j-base) := by
        have := (honest_closed p).add _ _ _ gate here
        omega
      have sub : Slice p (j+1) (List.replicate ((u::us).length-1) none)
          (PermutationTape.chain addr (j+1) j (u::us)) := by
        constructor
        · intro t k hit
          rw [Nat.add_assoc,Nat.add_comm 1]
          exact h.slot _ _ (by simpa [List.replicate_succ] using hit)
        exact fun _ mem => h.gates (by rw [PermutationTape.chain]; exact List.mem_cons_of_mem _ mem)
      obtain ⟨inside,paid⟩ := ih (j:=j+1) (x:=j) (by omega) (by simp; omega)
        (by omega) (by omega) other sub
      constructor
      · intro z l r
        by_cases eq : z = j
        · subst z
          rw [variable_slot here,step,if_neg (Nat.not_lt.mpr low)]
          simp only [HonestWidths.bytes,HonestWidths.get_caps,honest] at *
          omega
        apply inside z (by omega)
        simp; omega
      rw [PermutationTape.chain,Paid,List.forall_mem_cons]
      refine ⟨?_,paid⟩
      simp only [Affordable,Writes,step,if_pos ly,if_neg (Nat.not_lt.mpr low)]
      split <;> omega

private theorem sums (shape : PermutationTape.Sums i n j ss gs)
    (small : n ≤ 120) (h : Slice p j ss gs)
    (inputs : ∀ x, i < x → x < i+1+2*n → capacity p x ≤ 120)
    (low : i+1+2*n ≤ j) (room : j+ss.length ≤ i+1+2*n+120) :
    (∀ z, j ≤ z → z < j+ss.length → capacity p z ≤ step (i+1+2*n) z) ∧
      Paid p (step (i+1+2*n)) gs := by
  induction shape with
  | done => simp [Paid]; intro z lo hi; omega
  | @group j k x xs ss gs pin inside rest ih =>
    let base := i+1+2*n
    simp only [List.length_cons,List.length_append,List.length_replicate] at room ⊢
    have fixed : p.slots[j]? = some (some k) := by simpa using h.slot 0 _ rfl
    have cap : capacity p j ≤ 120 :=
      literal (w:=15) fixed (Nat.lt_of_lt_of_le pin (Nat.pow_le_pow_right (by decide) small))
    have divided : Slice p (j+1) (List.replicate (xs.length-1) none ++ ss)
        (PermutationTape.chain j (j+1) x xs ++ gs) := by
      refine ⟨?_,h.gates⟩
      intro t c hit
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact h.slot (t+1) c hit
    obtain ⟨first,more⟩ := divided.split
    rw [List.length_replicate] at more
    have sized (y) (mem : y ∈ x::xs) : y < base ∧ honest p y ≤ 120 := by
      obtain ⟨a,b⟩ := inside _ mem
      exact ⟨b,Nat.le_trans (bytes _ _) (inputs _ a b)⟩
    obtain ⟨⟨head,init⟩,others⟩ := List.forall_mem_cons.mp sized
    have notFree : ¬free p j := by simp [free,fixed]
    obtain ⟨limits,paid⟩ := chain (base:=base) notFree (by omega) (by omega)
      (by omega) (by omega) others first (by unfold step; split <;> omega)
    obtain ⟨after,tail⟩ := ih more (by omega) (by omega)
    refine ⟨?_,List.forall_mem_append.mpr ⟨paid,tail⟩⟩
    intro z l r
    by_cases eq : z = j
    · subst z
      unfold step; split <;> omega
    by_cases splitAt : z < j+1+(xs.length-1)
    · exact limits _ (by omega) splitAt
    exact after _ (by omega) (by omega)

theorem permutation {α : Type} [DecidableEq α] {b : PermutationTape.Block}
    {supply demand : List α}
    (emitted : PermutationTape.build supply demand i = some b)
    (h : Slice p i b.slots b.gates) (narrow : demand.length ≤ 120 ∨ Narrow p) : Covers p i b.slots b.gates := by
  rcases PermutationTape.shape emitted with ⟨ss,gg⟩|⟨ss,gs,pos,slots,gates,shape,room⟩
  · rw [ss,gg]
    exact ⟨capacity p,by simp; intros; omega,fun _ _ _ mem => nomatch mem⟩
  let n := demand.length
  let base := i+1+2*n
  have pin : p.slots[i]? = some (some (2^(n-1))) := by
    simpa using h.slot 0 _ (by rw [slots]; rfl : b.slots[0]? = some (some (2^(n-1))))
  have row (k : Nat) (hk : k < n) :
      Gate.mul (i+1+2*k) (i+1+2*k+1) i ∈ p.gates := by
    apply h.gates
    rw [gates]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)
  have bound : 2^(n-1) < 2^120 := by
    rcases narrow with limit | small
    · exact Nat.pow_lt_pow_right (by decide) (show demand.length - 1 < 120 by omega)
    exact small _ (row 0 pos) _ pin
  have small : n ≤ 120 := by
    by_cases ok : n ≤ 120
    · exact ok
    exact False.elim (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega)) bound)
  have freeAt (j : Nat) (lt : j < 2*n) : free p (i+1+j) := by
    rw [free,Nat.add_assoc,Nat.add_comm 1]
    apply h.slot
    rw [slots,List.getElem?_cons_succ,List.getElem?_append_left (by simp; exact lt)]
    simp [lt,n]
  have input (j) (l : i < j) (r : j < base) : capacity p j ≤ 120 := by
    let k := (j-(i+1))/2
    have lt : k < n := by omega
    have L := freeAt (2*k) (by omega)
    have R : free p (i+1+2*k+1) := by
      rw [Nat.add_assoc]; exact freeAt _ (by omega)
    obtain ⟨x,y⟩ := factor_bytes (row k lt) L R pin (Nat.two_pow_pos _) bound
    rw [← variable_slot L] at x
    rw [← variable_slot R] at y
    rcases (show j = i+1+2*k ∨ j = i+1+2*k+1 by omega) with e|e
    · exact e.symm ▸ x
    · exact e.symm ▸ y
  have parts := h
  rw [slots,gates,← List.cons_append] at parts
  have tail := parts.split.2
  simp only [List.length_cons,List.length_replicate] at tail
  rw [Nat.add_comm _ 1,← Nat.add_assoc] at tail
  obtain ⟨caps,paid⟩ := sums shape small tail input (Nat.le_refl _) (by omega)
  refine locally (f:=step base) (PermutationTape.local_addresses emitted) ?_ ?_ ?_
  · intro j lo hi
    rw [slots,List.length_cons,List.length_append,List.length_replicate] at hi
    unfold step
    split
    · next lt =>
      rcases Nat.eq_or_lt_of_le lo with rfl|inside
      · exact literal (w:=15) pin bound
      exact input j inside lt
    next later =>
      have done := caps j (by omega) (by omega)
      change capacity p j ≤ step base j at done
      rwa [step,if_neg later] at done
  · intro z _ hi
    rw [slots,List.length_cons,List.length_append,List.length_replicate] at hi
    unfold step base n
    split <;> omega
  rw [gates,Paid,List.forall_mem_append]
  refine ⟨?_,paid⟩
  intro g mem
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  have := List.mem_range.mp hk
  simp [Affordable,Writes,free,pin,step,base,n,show i+1+2*k < base by omega,
    show i+1+2*k+1 < base by omega,show i < base by omega]

private theorem cover {ws xs term draft} (placed : PlanTree.Placement i ss gs term draft)
    (h : Slice p i ss gs) (small : Narrow p)
    (binding : Binds p.slots ws xs) (valid : Accept p.gates (values xs)) :
    Covers p i ss gs := by
  induction placed with
  | leaf _ heads ports =>
    obtain ⟨l,r⟩ := h.split
    exact (choice heads l small binding valid).append (permutation ports r (.inr small))
  | both _ _ left right =>
    obtain ⟨l,r⟩ := h.split
    exact (left l).append (right r)
  | bind _ _ ih => exact ih h

theorem Covers.literals {ks : List Nat} (h : Slice p i (ks.map some) [])
    (small : ∀ k ∈ ks, k < 2^248) : Covers p i (ks.map some) [] := by
  refine ⟨fun _ => 248,?_,fun _ _ _ mem => nomatch mem⟩
  intro j lo hi
  rw [List.length_map] at hi
  have lt : j-i < ks.length := by omega
  have pin := h.slot (j-i) _ (by simp [List.getElem?_eq_getElem lt] :
    (ks.map some)[j-i]? = some (some ks[j-i]))
  rw [Nat.add_sub_of_le lo] at pin
  exact ⟨literal (w:=31) pin (small _ (List.getElem_mem lt)),Nat.le_refl _⟩

-- Additional comparisons read only the covered slots and do not
-- introduce any new replay definitions.
theorem Covers.ends {more : List Gate} (gates : p.gates = gs ++ more)
    (insideMore : ∀ g ∈ more, ∀ j ∈ g.reads, j < ss.length)
    (compare : ∀ g ∈ more, (∃ x y, g = .eq x y) ∨ ∃ k, g = .add k k k)
    (cover : Covers p 0 ss gs) : GoldTrial.cap p = 0 := by
  obtain ⟨f,inside,valid⟩ := cover
  let bound := fun j => if j < ss.length then f j else capacity p j
  have size (j : Nat) : capacity p j ≤ bound j := by
    unfold bound
    split
    · exact (inside j (Nat.zero_le _) (by omega)).1
    exact Nat.le_refl _
  apply envelope_residual bound
  · intro j _
    exact Nat.le_trans (Nat.le_max_left ..) (size j)
  · intro j k pin
    have h := size j
    simp only [capacity,pin,Option.join_some,Option.getD_some,Nat.max_le] at h
    exact h.2
  rw [gates]
  intro g hg
  rcases List.mem_append.mp hg with old | extra
  · have h := valid bound (by intro j _ hi; exact if_pos (by omega)) g old
    exact ⟨h.1,.inl h.2⟩
  have small (j) (atJ : j ∈ g.reads) : bound j ≤ 248 := by
    have lt := insideMore g extra j atJ
    rw [show bound j = f j from if_pos lt]
    exact (inside _ (Nat.zero_le _) (by omega)).2
  rcases compare g extra with ⟨x,y,rfl⟩ | ⟨k,rfl⟩
  · have left := small x (by simp [Gate.reads])
    have right := small y (by simp [Gate.reads])
    exact ⟨⟨by omega,by omega⟩,.inl trivial⟩
  · have low := small k (by simp [Gate.reads])
    exact ⟨⟨by omega,by omega,by omega⟩,.inr ⟨_,rfl⟩⟩

variable {path src : String} {t : Applications.Target src path} {q : PlanTree.Program t.header}

theorem zero (mixed : t.program = .mixed q) (small : Narrow t.program.tape) :
    GoldTrial.cap t.program.tape = 0 := by
  have made := t.origin
  rw [mixed,Applications.Starts] at made
  obtain ⟨_,shape,_⟩ := made
  obtain ⟨_,_,_,checked,_,_⟩ := t.first_ok mixed
  obtain ⟨_,bind,_,pass⟩ := check_iff.mp checked
  have slots : t.program.tape.slots = q.tree.slots ++ Compare.publicWords src := by rw [mixed]; rfl
  have gates : t.program.tape.gates = q.tree.gates := by rw [mixed]; rfl
  have here : Slice t.program.tape 0 q.tree.slots q.tree.gates := by
    constructor
    · intro j k hit
      rwa [slots,Nat.zero_add,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
    · rw [gates]
      exact List.Subset.refl _
  exact (cover shape here small bind pass).ends (more:=[]) (by simpa using gates)
    (by simp) (by simp)

theorem padded (built : Applications.target src path = some t) (mixed : t.program = .mixed q)
    (small : Narrow t.program.tape) (hash : NativeFri.Suite) :
    Prepared path src hash .padded :=
  prepared built mixed hash (.inr (.inl (zero mixed small)))

#print axioms permutation
#print axioms Covers.ends
#print axioms zero
#print axioms padded
end No.IndexedAdmission

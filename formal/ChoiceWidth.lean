import FlowAdmission
import ChoiceFrame
import MarginalBound

/- The selector bank propagates the pinned unit down every sum tree.
   A direct comparison can constrain an address but cannot provide
   an affine definition for one. -/
namespace No.ChoiceRelation
set_option autoImplicit false
open FlowBound
open UnitFlow (Row cost emit)

variable {ns : List Nat} {ts : List Observation} {p : Tape} {i aux : Nat}
    {cs : List Clause} {b : Marginal.Block} {h : Nat → Nat} {f : Nat → Prop}

theorem simple (hit : build ns ts = some p) : Simple p.plan.gates := by
  obtain ⟨_,_,_,pass,rfl⟩ := built hit
  simp only [Simple,tape,List.forall_mem_append]
  refine ⟨⟨UnitFlow.emit_shape _ _ _ _,?_⟩,Marginal.shape pass⟩
  intro g mem
  obtain ⟨_,_,direct⟩ := List.mem_filterMap.mp mem
  rcases direct_no_sum direct with ⟨_,_,rfl⟩|⟨_,rfl⟩ <;> trivial

private theorem down (closed : Closed (emit 0 0 aux (rows i ns)) h f)
    (one : h 0 ≤ 1)
    (selectors : ∀ x, i ≤ x → x < i+ns.sum → f x)
    (sums : ∀ x, aux ≤ x → x < aux+cost (rows i ns) → f x) :
    Span h i (i+ns.sum) 1 ∧ Span h aux (aux+cost (rows i ns)) 1 := by
  induction ns generalizing i aux with
  | nil => simp [Span,cost,rows]; grind
  | cons n ns ih =>
    have count : cost (rows i (n::ns)) = n-2 + cost (rows (i+n) ns) := by
      simp [rows,cost]
    rw [count] at sums ⊢
    rw [List.sum_cons] at selectors ⊢
    rw [rows,emit] at closed
    rw [show (List.range' i n).map (0+·) = List.range' i n by simp] at closed
    simp only [List.length_range',Nat.zero_add] at closed
    have child := closed.mono (List.subset_append_right ..)
    obtain ⟨front,scratch⟩ := BalancedSum.down (closed.mono (List.subset_append_left ..)) one
      (fun j l u => sums _ l (by simp only [List.length_range'] at u; omega))
      (fun j m => selectors _ (List.mem_range'_1.mp m).1
        (by have := (List.mem_range'_1.mp m).2; omega))
    obtain ⟨later,tail⟩ := ih child
      (fun j l u => selectors _ (by omega) (by omega))
      (fun j l u => sums _ (by omega) (by omega))
    constructor
    · intro j l u
      by_cases q : j < i+n
      · exact front _ (List.mem_range'_1.mpr ⟨l,q⟩)
      exact later _ (by omega) (by omega)
    intro j l u
    by_cases q : j < aux+(n-2)
    · exact scratch _ l (by simpa)
    exact tail _ (by omega) (by omega)

private theorem selector {r : Row} (mem : r ∈ rows i ns) :
    r.2.length ≤ ns.sum ∧ ∀ x ∈ r.2, i ≤ x := by
  induction ns generalizing i with
  | nil => contradiction
  | cons n ns ih =>
    rw [rows,List.mem_cons] at mem
    rw [List.sum_cons]
    rcases mem with rfl | more
    · exact ⟨by simp,fun _ hit => (List.mem_range'_1.mp hit).1⟩
    obtain ⟨bound,low⟩ := ih more
    exact ⟨by omega,fun x hx => Nat.le_trans (Nat.le_add_right ..) (low x hx)⟩

theorem bank_degree (ok : WellFormed ns ts) (room : ns.sum ≤ 4095) :
    ∀ group ∈ banks (clauses ns ts), ∀ a ∈ group, a.length ≤ 2^12 := by
  have bound {e : Endpoint} (valid : e.Fits ns) (k : Nat) :
      (e.buckets (starts 1 ns).toArray k).length ≤ 2^12 := by
    obtain ⟨_,_,cap⟩ := location valid 0
    simp only [Endpoint.buckets,Grouped.lookup,List.length_map]
    apply Nat.le_trans (List.length_filter_le ..)
    rw [List.length_zipIdx]
    omega
  intro group mem
  obtain ⟨c,inside,_,rfl⟩ := bank_iff.mp mem
  obtain ⟨t,ht,clause⟩ := List.mem_flatMap.mp inside
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp clause
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨bound (ok.2 t ht).1 k,bound (ok.2 t ht).2 k⟩

private theorem price_rows (small : ns.sum ≤ 4095)
    (placed : Marginal.build (banks cs) (offset ns) = some b)
    (degree : ∀ bs ∈ banks cs, ∀ a ∈ bs, a.length ≤ 2^12)
    (one : h 0 ≤ 1) (room : ∀ j, 0 < j → j < offset ns + b.slots.length → f j)
    (closed : Closed (emit 0 0 (1+ns.sum) (rows 1 ns) ++ cs.filterMap direct ++ b.gates) h f) :
    Span h 0 (offset ns + b.slots.length) 13 ∧
    ∀ r, Origin (emit 0 0 (1+ns.sum) (rows 1 ns) ++ cs.filterMap direct ++ b.gates) h r
      0 (offset ns + b.slots.length) →
      Driven (emit 0 0 (1+ns.sum) (rows 1 ns) ++ cs.filterMap direct ++ b.gates) r 32 := by
  have base := (closed.mono (List.subset_append_left ..)).mono (List.subset_append_left ..)
  obtain ⟨wires,partialSums⟩ := down base one
    (fun j l u => room _ l (by unfold offset; omega))
    (fun j l u => room _ (by omega) (by unfold offset; omega))
  have first : Span h 0 (offset ns) 1 := by
    intro j _ u
    by_cases zero : j = 0
    · exact zero.symm ▸ one
    by_cases wire : j < 1+ns.sum
    · exact wires _ (by omega) wire
    exact partialSums _ (by omega) u
  have endRows := Marginal.honest placed first (closed.mono (List.subset_append_right ..))
    (fun j l u => room j (by unfold offset at l; omega) u) degree
  constructor
  · intro j l u
    by_cases early : j < offset ns
    · have := first _ l early; omega
    exact endRows _ (by omega) u
  intro r origin
  let rs := rows 1 ns
  let gates := emit 0 0 (1+ns.sum) rs
  have whereAt (x y z : Nat) (add : Gate.add x y z ∈ gates) :
      z = 0 ∨ 1+ns.sum ≤ z ∧ z < offset ns := by
    have := UnitFlow.target (limit:=1) (fun row mem => by
      rw [(row_range _ _ row mem).1]; decide) add
    unfold offset rs at *
    omega
  have noDirect (x y z : Nat) (add : Gate.add x y z ∈ cs.filterMap direct) (diff : x ≠ z) :
      False := by
    obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp add
    rcases direct_no_sum hit with ⟨_,_,eq⟩ | ⟨_,eq⟩ <;> cases eq
    exact diff rfl
  have initial : Origin gates h r 0 (offset ns) := by
    intro j lo hi
    rcases origin j lo (by omega) with seed|⟨x,y,step,nx,ny,cap⟩
    · exact .inl seed
    refine .inr ⟨x,y,?_,nx,ny,cap⟩
    rcases List.mem_append.mp step with pre|later
    · exact (List.mem_append.mp pre).resolve_right (fun hit => noDirect _ _ _ hit nx)
    have := (Marginal.destination placed x y j later).1
    omega
  have drive : Driven gates r 20 := by
    apply UnitFlow.emit_driven (h:=h) (R:=8) (d:=12)
    · intro row mem
      exact Nat.le_trans (selector mem).1 (by omega)
    · intro row mem
      rw [(row_range _ _ row mem).1]; omega
    · intro j _ hi
      have := first j (Nat.zero_le _) hi
      omega
    · intro row mem x hx
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
      rw [Nat.zero_add]
      have l := (selector mem).2 k hk
      have high := (row_range 1 ns row mem).2 k hk
      have hi : k < offset ns := Nat.lt_of_lt_of_le high (Nat.le_add_right ..)
      rcases initial k (Nat.zero_le _) hi with seed|⟨_,_,add,_⟩
      · have := first _ (Nat.zero_le _) hi; omega
      have := whereAt _ _ _ add
      omega
    exact fun j _ => initial j (Nat.zero_le _)
  have span : Span r 0 (offset ns) 20 := by
    intro j lo hi
    rcases initial j lo hi with seed|⟨x,y,add,nx,ny,cap⟩
    · have := first j lo hi; omega
    exact Nat.le_trans cap (drive x y j add nx ny)
  have tail : Origin b.gates h r (offset ns) (offset ns+b.slots.length) := by
    intro j lo hi
    rcases origin j (Nat.zero_le _) hi with seed|⟨x,y,step,nx,ny,cap⟩
    · exact .inl seed
    refine .inr ⟨x,y,?_,nx,ny,cap⟩
    rcases List.mem_append.mp step with pre|later
    · have gate := (List.mem_append.mp pre).resolve_right (fun hit => noDirect _ _ _ hit nx)
      have := whereAt _ _ _ gate
      unfold offset at *
      omega
    exact later
  have finish := Marginal.driven placed span
    (fun j l u => Nat.add_le_add_right (endRows j l u) 7) tail degree
  intro x y z step nx ny
  rcases List.mem_append.mp step with pre|later
  · have gate := (List.mem_append.mp pre).resolve_right (fun hit => noDirect _ _ _ hit nx)
    exact Nat.le_trans (drive x y z gate nx ny) (by decide)
  exact finish x y z later nx ny

-- There is exactly one literal before the optional public suffix.
theorem slot_shape (hit : build ns ts = some p) :
    p.plan.slots = some 1 :: List.replicate (p.plan.slots.length-1) none := by
  obtain ⟨_,_,_,pass,rfl⟩ := built hit
  simp only [tape]
  rw [Marginal.slots pass]
  simp [front,List.replicate_append_replicate]

variable {out : Record.Plan} {tail : Record.Slots}

theorem bit_bound (hit : build ns ts = some p)
    (layout : out.slots = p.plan.slots ++ tail) (gates : out.gates = p.plan.gates) :
    RetainedBound.bits (Compare.compile out) (CompareWidths.profile out) ≤ 33 := by
  have kind : Simple out.gates := by rw [gates]; exact simple hit
  have inside : p.plan.slots.length ≤ out.slots.length := by simp [layout]
  have used : ∀ g ∈ out.gates, ∀ k ∈ g.reads, k < p.plan.slots.length := by
    rw [gates]; exact (limits hit).2.2
  have lit : honest out 0 ≤ 1 := by
    apply honest_pin (k:=1) _ (by decide)
    rw [layout,slot_shape hit]
    rfl
  have space : ∀ k, 0 < k → k < p.plan.slots.length → free out k := by
    intro k lo hi
    rw [free,layout,List.getElem?_append_left hi,slot_shape hit]
    cases k with
    | zero => contradiction
    | succ j =>
      rw [List.getElem?_cons_succ,List.getElem?_replicate,if_pos (by omega)]
  have pins : ∀ j k, j < p.plan.slots.length → out.slots[j]? = some (some k) → k ≤ 1 := by
    rintro (_|j) k hi here
    · rw [layout,slot_shape hit] at here
      cases here; exact Nat.le_refl _
    have missing := space _ (by omega) hi
    rw [free,here] at missing
    cases missing
  have small := (preflight_iff.mp (room_preflight (built hit).1 (built hit).2.1)).2.2.2.1
  obtain ⟨valid,_,b,pass,rfl⟩ := built hit
  have closed := honest_closed out
  rw [gates] at closed
  have len : (tape ns ts (clauses ns ts) b).plan.slots.length = offset ns + b.slots.length := by
    rw [tape,List.length_append,front_length]
  rw [len] at inside used pins space
  obtain ⟨span,drive⟩ := price_rows small pass (bank_degree valid small) lit space closed
  exact retained_bits (depth:=12) kind used inside pins span (by rw [gates]; exact drive)

theorem admission (hit : build ns ts = some p)
    (layout : out.slots = p.plan.slots ++ tail) (gates : out.gates = p.plan.gates)
    (wide : out.width = 256) (decoded : TextRecord.decodePlan (Compare.render out) = some out) :
    Compare.supported out ∧ ProtectedSetup.Limits out ∧ GoldTrial.cap out = 0 := by
  have kind : Simple out.gates := by rw [gates]; exact simple hit
  have support := FlowBound.supported kind decoded
  exact ⟨support,FlowBound.limits support wide,zero_cap
    (Nat.le_trans (bit_bound hit layout gates) (by decide))⟩

#print axioms simple
#print axioms slot_shape
#print axioms bit_bound
#print axioms admission
end No.ChoiceRelation

import FieldAllocation
import ExactAllocation
import ForwardSweep

/- A valid destination permutation changes logical addresses while
   preserving the observed rows. Compare both passes in one field
   and their final scratch, including failure to pair all weights. -/
namespace No.Relabel
open Record Boundary ResidualSweep

variable {F : Type} [Lean.Grind.Field F]

theorem accepted_unique {p data xs ys} (a : accepted p data xs) (b : accepted p data ys) :
    xs = ys := by
  obtain ⟨left,x,h,_⟩ := a
  obtain ⟨right,y,k,_⟩ := b
  obtain rfl := Option.some.inj (x.symm.trans y)
  exact Option.some.inj (h.symm.trans k)

theorem accepted_rows {p q r s data xs ys} (ok : valid p q r s = true)
    (a : accepted p data xs) (b : accepted q data ys) (cast : Nat → F) :
    q.gates.filterMap (Air.lower (cast ∘ values ys)) =
      p.gates.filterMap (Air.lower (cast ∘ values xs)) ∧
    (residuals q).filterMap (Air.lower (cast ∘ values ys)) =
      (residuals p).filterMap (Air.lower (cast ∘ values xs)) := by
  obtain ⟨zs,h,_,rows⟩ := transport ok a
  obtain rfl := accepted_unique h b
  exact rows cast

private theorem attach_iff (es : List Event) (ws : List F) :
    (attach es ws).isSome ↔ (es.filterMap Event.seed).length = ws.length := by
  induction es generalizing ws with
  | nil => cases ws <;> simp [attach]
  | cons e es ih =>
    cases h : e.seed <;> cases ws <;> simp [attach,h,ih]

theorem active_rows {p q r s data xs ys} (ok : valid p q r s = true)
    (a : accepted p data xs) (b : accepted q data ys) (mode : Mode) (cast : Nat → F) :
    (ForwardSweep.active mode q).map (Wiring.gather (cast ∘ values ys)) =
      (ForwardSweep.active mode p).map (Wiring.gather (cast ∘ values xs)) := by
  obtain ⟨full,rest⟩ := accepted_rows ok a b cast
  unfold ForwardSweep.active
  rw [Wiring.layout_agrees,Wiring.layout_agrees]
  cases mode
  · exact full
  · exact rest

-- An expanded pass consumes one weight at each event. A residual
-- pass skips the weights of exactly the omitted affine definitions.
theorem pair_iff (mode : Mode) (p : Plan) (j : Extraction.Slot) (ws : List F) :
    (FusedSweep.pair mode (timeline p.slots.toArray j p.gates ∅ []) ws).isSome ↔
      (ForwardSweep.active mode p).length = ws.length := by
  cases mode with
  | expanded =>
    have count := congrArg List.length (full_columns p.slots.toArray j p.gates ∅ [])
    simp only [List.length_map] at count
    simp [FusedSweep.pair,count,ForwardSweep.active,ForwardSweep.chosen]
  | residual =>
    simp [FusedSweep.pair,attach_iff,seeds,ForwardSweep.active,ForwardSweep.chosen,
      residuals,remaining]

theorem direct_rows (mode : Mode) (p : Plan) (j : Extraction.Slot) (v : Nat → F) (ws : List F) :
    FusedSweep.direct mode p j v ws =
      (((ForwardSweep.active mode p).map (Wiring.gather v)).zip ws).foldr
        (fun t acc => acc + t.2 * Extraction.column (fun _ => t.1) j 0) 0 := by
  dsimp only [FusedSweep.direct,ForwardSweep.active]
  rw [List.zip_map_left,List.zip_map_left,List.foldr_map,List.foldr_map]
  cases mode <;> cases j <;> rfl

variable [DecidableEq F] {prime : Nat}

def reverseRun (mode : Mode) (e : Air.Encoding F prime) (p : Plan)
    (c : SlotSweep.Colors) (xs ys : List Nat) (j : Extraction.Slot) (ws : List F) :
    Option (SlotSweep.State F) :=
  let u := e.cast ∘ values xs
  let v := e.cast ∘ values ys
  let events := timeline p.slots.toArray j p.gates ∅ []
  (FusedSweep.pair mode events ws).map
    (SlotSweep.physical c (.fused mode v (FusedSweep.record u v)) p.slots.length)

-- The old assignment determines the corrections. On valid weights
-- only the new assignment contributes to the final direct observation.
theorem reverse_result {p c left right xs ys}
    (safe : SlotSweep.check p c = true)
    (old : accepted p left xs) (new : accepted p right ys)
    (mode : Mode) (e : Air.Encoding F prime) (j : Extraction.Slot) (ws : List F) :
    reverseRun mode e p c xs ys j ws =
      if (ForwardSweep.active mode p).length = ws.length then
        some ⟨FusedSweep.direct mode p j (e.cast ∘ values ys) ws,Array.replicate c.peak 0⟩
      else none := by
  obtain ⟨_,_,ready₀,valid₀⟩ := old
  obtain ⟨_,_,ready₁,valid₁⟩ := new
  dsimp only [reverseRun]
  have count := pair_iff mode p j ws
  cases paired : FusedSweep.pair mode (timeline p.slots.toArray j p.gates ∅ []) ws with
  | none =>
    rw [paired] at count
    exact (if_neg (fun h => Bool.false_ne_true (count.mpr h))).symm
  | some ts =>
    rw [if_pos (count.mp (by simp [paired]))]
    obtain ⟨clear,result⟩ := SlotSweep.fused_value mode e safe ready₀ ready₁ valid₀ valid₁ paired
    rw [← clear,← result]
    rfl

-- No alignment of temporary addresses or product notes is needed.
-- A common column order fixes the value, and equal peaks identify the
-- arrays when both reverse sweeps have retired their last adjoints.
theorem reverse {p q r s c d left right xs ys us vs}
    (ok : valid p q r s = true)
    (safe : SlotSweep.check p c = true) (safe' : SlotSweep.check q d = true)
    (peaks : c.peak = d.peak)
    (old : accepted p left xs) (new : accepted p right ys)
    (old' : accepted q left us) (new' : accepted q right vs)
    (mode : Mode) (e : Air.Encoding F prime) (j : Extraction.Slot) (ws : List F) :
    reverseRun mode e p c xs ys j ws = reverseRun mode e q d us vs j ws := by
  have rows := active_rows ok new new' mode e.cast
  have count : (ForwardSweep.active mode q).length = (ForwardSweep.active mode p).length := by
    simpa using congrArg List.length rows
  rw [reverse_result safe old new,reverse_result safe' old' new',
    direct_rows,direct_rows,rows,count,peaks]


private theorem scope {p data xs} (a : accepted p data xs) :
    ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length := by
  obtain ⟨_,_,ready,_⟩ := a
  obtain ⟨bound,_,scope⟩ := prepare_iff.mp ready
  rwa [bound.width] at scope

private theorem mapped_reads (f : Nat → Nat) (gs : List Gate) :
    (((gs.map (gate f)).filter (fun g => (Wiring.layout g).isSome)).flatMap Gate.reads) =
      (((gs.filter (fun g => (Wiring.layout g).isSome)).flatMap Gate.reads).map f) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [Wiring.layout,gate,Gate.reads] at ih ⊢ <;> exact ih

private theorem mapped_log {f n} (ok : FreeList.Renaming n f) (ids prior : List Nat) :
    (ids.map f).foldl ForwardSweep.remember (prior.map f) =
      (ids.foldl ForwardSweep.remember prior).map f := by
  induction ids generalizing prior with
  | nil => rfl
  | cons i ids ih =>
    have same : ForwardSweep.remember (prior.map f) (f i) = (ForwardSweep.remember prior i).map f := by
      simp only [ForwardSweep.remember,ok.mem]
      split <;> rfl
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,same,ih]

theorem miss_order {p q r s} (ok : valid p q r s = true) (m : Mode) :
    ForwardSweep.missOrder m q = (ForwardSweep.missOrder m p).map (index r) := by
  have chosen : ForwardSweep.chosen m q = (ForwardSweep.chosen m p).map (gate (index r)) := by
    cases m
    · exact (valid_iff.mp ok).1.2.2.1
    · exact (valid_iff.mp ok).1.2.2.2.1
  rw [ForwardSweep.missOrder,ForwardSweep.missOrder,chosen,mapped_reads]
  exact mapped_log (FieldAllocation.wire_map ok) _ []

-- The pins belong to different statements. Each is checked against
-- its own expanded assignment, while both row folds use the same cast.
omit [DecidableEq F] in
theorem forward {p q r s data xs ys} {A H K : Type}
    (ok : valid p q r s = true) (a : accepted p data xs) (b : accepted q data ys)
    (m : Mode) (cast : Nat → F) (emit : A → Air.Row F → A) (init : A)
    (left : ForwardSweep.Digest H) (right : ForwardSweep.Digest K)
    (pin : left.matchesPin (xs.foldl left.absorb left.initial) = true)
    (other : right.matchesPin (ys.foldl right.absorb right.initial) = true) :
    ForwardSweep.checkedFold m q (ExactAllocation.allocate q) (FieldAllocation.allocate q)
        data cast emit init right =
      (ForwardSweep.checkedFold m p (ExactAllocation.allocate p) (FieldAllocation.allocate p)
        data cast emit init left).map (fun (log,out) => (log.map (index r),out)) := by
  have good := ExactAllocation.checked_scope (scope a)
  have moved := ExactAllocation.checked_scope (scope b)
  rw [ForwardSweep.checkedFold_eq _ _ _ _ moved (FieldAllocation.checked_scope (scope b)),
    ForwardSweep.checkedFold_eq _ _ _ _ good (FieldAllocation.checked_scope (scope a)),
    (ExactSweep.replay_iff good).mpr a,(ExactSweep.replay_iff moved).mpr b]
  simp [guard,pin,other,active_rows ok a b,miss_order ok]

theorem reverse_allocated {p q r s left right xs ys us vs}
    (ok : valid p q r s = true)
    (old : accepted p left xs) (new : accepted p right ys)
    (old' : accepted q left us) (new' : accepted q right vs)
    (mode : Mode) (e : Air.Encoding F prime) (j : Extraction.Slot) (ws : List F) :
    reverseRun mode e p (FieldAllocation.allocate p) xs ys j ws =
      reverseRun mode e q (FieldAllocation.allocate q) us vs j ws :=
  reverse ok (FieldAllocation.checked_scope (scope old)) (FieldAllocation.checked_scope (scope old'))
    (FieldAllocation.transport ok).1.symm old new old' new' mode e j ws

#print axioms miss_order
#print axioms forward
#print axioms reverse_allocated
#print axioms active_rows
#print axioms reverse_result
#print axioms reverse
end No.Relabel

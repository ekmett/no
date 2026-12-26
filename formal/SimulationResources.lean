import SimulationSetup

/- Count ideal draws on one release. The public prefix already fixes
   the suite and nonce. The optional suffix contains uniform field
   elements in the selected alphabets, counted separately from the
   256-bit words. Only the laws below enumerate populations. -/
namespace No.SimulationResources
set_option autoImplicit false
open NativeCalls (Program Entry)
open ProtectedPrefix (Prefix field outside)
open ProtectedOracle (parents)
open OrdinaryPrivacy (Setup)
open SaltedBatch (Word Schedule)
open SimulationRelease (Action)
open SimulationStep (Budget trees table reductions words sites nativeCount earlyCount)
open SingleRelease (Observation)

variable {P : Record.Plan} {p : Prefix} {A B : Type} {d : Setup p P}

-- Read lengths from the supplied blocks. A completed action took no
-- suffix, even though the continuation on refusal can still query the
-- background. A late abort inside send has already taken both blocks.
def meter (xs : List Word) : Action d A → Action d (Budget × A)
  | .done x => .done (⟨xs.length,0,0,0⟩,x)
  | .draw s send => .draw s fun salt t =>
    (⟨xs.length,salt.length,t.native.val.length + t.keys.length + t.reserve.length,
      t.early.length⟩,send salt t)

theorem meter_eq (xs : List Word) (a : Action d A) : (meter xs a).map Prod.snd = a := by
  cases a <;> rfl

def draws : Action d A → Bool
  | .done _ => false
  | .draw .. => true

def charge (P : Record.Plan) (selected : Bool) : Budget :=
  if selected then ⟨sites P,sites P,nativeCount P,earlyCount P⟩ else ⟨sites P,0,0,0⟩

-- Preserve order and multiplicities. All supported inputs to a given
-- continuation have the same counts, including on late refusal.
theorem meter_law {xs : List Word} (labels : xs ∈ words P) (a : Action d A) :
    (meter xs a).law = a.law.map (charge P (draws a),·) := by
  have n := SimulationStep.word_count d.plan.limits labels
  cases a with
  | done => simp [meter,Action.law,charge,draws,n]
  | draw s send =>
    simp only [meter,Action.law,List.map_flatMap,List.map_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro salt hs
    apply List.map_congr_left
    intro t ht
    obtain ⟨a,b,c⟩ := SimulationStep.full d.plan.limits s.2.property salt t hs ht
    simp only [Function.comp_apply,draws,charge,if_true,n,a,b,c]

#print axioms meter_eq
#print axioms meter_law

-- The selector takes the actual five roots. No second selector runs
-- inside the meter. These equations only identify its branch.
def selected (p : Prefix) (P : Record.Plan) (xs : List Word) : Bool :=
  let rs := (reductions (parents p) (table P xs) P).map Prod.fst
  (SimulationSetup.chosen p P rs).isSome

private theorem draws_request {n : Nat} (observe : ProtectedPrivacy.Observer A n)
    (xs : List Word) :
    draws (SimulationDemand.requests d observe xs) = selected p P xs := by
  simp only [SimulationDemand.requests,SimulationDemand.branch,selected,SimulationSetup.chosen,
    Option.bind_eq_bind]
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i h
    rw [h,Option.bind_some]
    split <;> rename_i hit <;> simp only [draws] <;> rw [hit] <;> rfl

variable (d : Setup p P) (budget : Nat) (before : Program B)
    (after : List Entry × B → RawPrivacy.Observer A)

theorem release_selected (w : SimulationRelease.World) :
    draws (SimulationRelease.run d budget before after w) = selected p P w.1 := by
  simp only [SimulationRelease.run,SimulationRelease.raw,SimulationRelease.prepare,
    SimulationRelease.start,selected,SimulationSetup.chosen,Option.bind_eq_bind]
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i h
    rw [h,Option.bind_some]
    split <;> rename_i hit <;> simp only [Action.map,draws] <;> rw [hit] <;> rfl

theorem release_law (w : SimulationRelease.World) (labels : w.1 ∈ words P) :
    let a := SimulationRelease.run d budget before after w
    (meter w.1 a).law = a.law.map (charge P (selected p P w.1),·) := by
  intro a
  rw [meter_law labels,release_selected]

#print axioms release_selected
#print axioms release_law

section Fields
open Encoding (Bytes decode)
open ProtectedSetup (Limits Chosen script)
open GoldPaddedTape (scan loop)
open SimulationTape (Tape)
open ProverBytes (Draw)

-- A failed scan has no suffix in the original interface. Retain its
-- partial acceptance count and charge even an incomplete final word.
private structure Scan (q : Nat) where
  result : Option (List (Fin q) × Bytes)
  accepted : Nat
  bytes : Nat

variable {q : Nat}

private def walk (s : Draw q) (k : Nat) (bs : Bytes) (acc : List (Fin q))
    (spent : Nat) : Scan q :=
  match k with
  | 0 => ⟨some (acc.reverse,bs),acc.length,spent⟩
  | i+1 =>
    let chunk := bs.take s.width
    if _h : 0 < s.width ∧ chunk.length = s.width then
      let more := bs.drop s.width
      match s.sample (decode chunk) with
      | none => walk s (i+1) more acc (spent+s.width)
      | some x => walk s i more (x::acc) (spent+s.width)
    else ⟨none,acc.length,spent+chunk.length⟩
termination_by bs.length
decreasing_by all_goals
  have len : (bs.take s.width).length = s.width := _h.2
  rw [List.length_take] at len
  simp only [List.length_drop]
  omega

private theorem walk_ok (s : Draw q) (pos : 0 < s.width) (k : Nat) (bs : Bytes)
    (acc : List (Fin q)) (spent : Nat) (paid : s.width*acc.length ≤ spent) :
    let a := walk s k bs acc spent
    a.result = loop s k bs acc ∧ a.accepted ≤ acc.length+k ∧
      s.width*a.accepted ≤ a.bytes ∧
      a.bytes + (a.result.map (·.2.length)).getD 0 = spent+bs.length ∧
      (a.result.isSome ↔ a.accepted = acc.length+k) := by
  cases k with
  | zero => simp [walk,loop,paid]
  | succ k =>
    rw [walk,loop]
    dsimp only
    split
    · rename_i good
      have len := good.2
      rw [List.length_take] at len
      cases s.sample (decode (bs.take s.width)) with
      | none =>
        have ih := walk_ok s pos (k+1) (bs.drop s.width) acc (spent+s.width) (by omega)
        simp only [List.length_drop] at ih
        exact ⟨ih.1,ih.2.1,ih.2.2.1,ih.2.2.2.1.trans (by omega),ih.2.2.2.2⟩
      | some x =>
        have ih := walk_ok s pos k (bs.drop s.width) (x::acc) (spent+s.width)
          (by rw [List.length_cons,Nat.mul_succ]; omega)
        simp only [List.length_drop,List.length_cons] at ih
        exact ⟨ih.1,Nat.le_trans ih.2.1 (by omega),ih.2.2.1,ih.2.2.2.1.trans (by omega),
          by rw [show acc.length+(k+1) = acc.length+1+k by omega]; exact ih.2.2.2.2⟩
    · simp only [List.length_take] at *
      simp only [Option.map_none,Option.getD_none]
      exact ⟨trivial,by omega,by omega,by omega,by simp⟩
termination_by bs.length
decreasing_by all_goals simp only [List.length_drop,List.length_take] at *; omega

structure FieldCost where
  native : Nat
  early : Nat
  bytes : Nat

instance : Zero FieldCost := ⟨⟨0,0,0⟩⟩

def FieldWithin (P : Record.Plan) (c : FieldCost) :=
  c.native ≤ nativeCount P ∧ c.early ≤ earlyCount P ∧
  32*c.native + 8*c.early ≤ c.bytes

theorem field_zero (P : Record.Plan) : FieldWithin P 0 :=
  ⟨Nat.zero_le _,Nat.zero_le _,Nat.le_refl _⟩

variable {sel : NativeProjection.Selection} {u : LinkedComplete.Field sel}
  (lim : Limits P) (ok : Chosen P sel u) (bs : Bytes)

private def stages (s : Draw q) (n m : Nat) (bs : Bytes)
    (unpack : List (Fin q) → List Goldilocks.F → Option A) : Option A × FieldCost :=
  let a := walk s n bs [] 0
  match a.result with
  | none => (none,⟨a.accepted,0,a.bytes⟩)
  | some (xs,tail) =>
    let b := walk ProverBytes.gold m tail [] 0
    ((do let (ys,_) ← b.result
         unpack xs ys),
      ⟨a.accepted,b.accepted,a.bytes+b.bytes⟩)

private theorem stages_eq (s : Draw q) (n m : Nat) (bs : Bytes)
    (unpack : List (Fin q) → List Goldilocks.F → Option A) (pos : 0 < s.width) :
    (stages s n m bs unpack).1 = ((scan s n bs).bind fun z => do
      let (ys,_) ← scan ProverBytes.gold m z.2
      unpack z.1 ys) := by
  dsimp only [stages]
  rw [(walk_ok s pos n bs [] 0 (by simp)).1]
  unfold scan
  cases loop s n bs [] with
  | none => rfl
  | some pair =>
    obtain ⟨xs,tail⟩ := pair
    dsimp only [Option.bind_some]
    rw [(walk_ok ProverBytes.gold (by decide) m tail [] 0 (by simp)).1]

def fields : Option (Tape (script lim ok)) × FieldCost :=
  stages (ProtectedBytes.native sel) (nativeCount P) (earlyCount P) bs
    (SimulationFields.unpack lim ok)

theorem fields_eq : (fields lim ok bs).1 = SimulationFields.run lim ok bs :=
  stages_eq (ProtectedBytes.native sel) (nativeCount P) (earlyCount P) bs
    (SimulationFields.unpack lim ok) (by decide : 0 < 32)

-- A returned tape has both complete field blocks. Refusal consumes the
-- whole supplied suffix and identifies which scan ran short.
def FieldOutcome (P : Record.Plan) (size : Nat) (success : Bool) (c : FieldCost) :=
  if success then c.native = nativeCount P ∧ c.early = earlyCount P
  else c.bytes = size ∧
    ((c.native < nativeCount P ∧ c.early = 0) ∨
      (c.native = nativeCount P ∧ c.early < earlyCount P))

private theorem stages_bound (s : Draw q) (bs : Bytes)
    (unpack : List (Fin q) → List Goldilocks.F → Option A) (width : s.width = 32)
    (total : ∀ xs ys, xs.length = nativeCount P → (unpack xs ys).isSome) :
    let a := stages s (nativeCount P) (earlyCount P) bs unpack
    FieldWithin P a.2 ∧ a.2.bytes ≤ bs.length ∧ FieldOutcome P bs.length a.1.isSome a.2 := by
  have pos : 0 < s.width := by omega
  obtain ⟨eq,n,paid,size,full⟩ := walk_ok s pos (nativeCount P) bs [] 0 (by simp)
  simp only [List.length_nil,Nat.zero_add] at n size full
  rw [width] at paid
  dsimp only [stages]
  cases hit : (walk s (nativeCount P) bs [] 0).result with
  | none =>
    rw [hit] at size full
    simp at size full
    exact ⟨⟨n,Nat.zero_le _,by simpa using paid⟩,Nat.le_of_eq size,
      size,.inl ⟨Nat.lt_of_le_of_ne n full,rfl⟩⟩
  | some pair =>
    obtain ⟨xs,tail⟩ := pair
    rw [hit] at size full
    simp at size full
    have len : xs.length = nativeCount P := GoldPaddedTape.scan_ok (eq.symm.trans hit)
    obtain ⟨_,e,scale,more,last⟩ := walk_ok ProverBytes.gold (by decide) (earlyCount P) tail [] 0
      (by simp)
    simp only [List.length_nil,Nat.zero_add] at e more last
    refine ⟨⟨n,e,Nat.add_le_add paid scale⟩,?_,?_⟩
    · dsimp only
      omega
    dsimp only
    cases next : (walk ProverBytes.gold (earlyCount P) tail [] 0).result with
    | none =>
      rw [next] at more last
      simp at more last
      exact ⟨by dsimp; omega,.inr ⟨full,Nat.lt_of_le_of_ne e last⟩⟩
    | some pair =>
      obtain ⟨ys,rest⟩ := pair
      rw [next] at last
      simp at last
      simp only [Option.bind_eq_bind,Option.bind_some,FieldOutcome,total xs ys len,if_true]
      exact ⟨full,last⟩

private theorem fields_ok :
    let r := fields lim ok bs
    FieldWithin P r.2 ∧ r.2.bytes ≤ bs.length ∧ FieldOutcome P bs.length r.1.isSome r.2 := by
  apply stages_bound (ProtectedBytes.native sel) bs (SimulationFields.unpack lim ok) rfl
  intro xs ys len
  have enough : (xs.take (2*ProtectedPrefix.rows P)).length = 2*ProtectedPrefix.rows P := by
    rw [List.length_take,len]
    unfold nativeCount SimulationStep.L
    omega
  simp [SimulationFields.unpack,enough]

theorem fields_bound : FieldWithin P (fields lim ok bs).2 := (fields_ok lim ok bs).1

theorem fields_read : (fields lim ok bs).2.bytes ≤ bs.length := (fields_ok lim ok bs).2.1

theorem fields_outcome :
    let r := fields lim ok bs
    FieldOutcome P bs.length r.1.isSome r.2 := (fields_ok lim ok bs).2.2

#print axioms field_zero
#print axioms fields_outcome
#print axioms fields_eq
#print axioms fields_bound
#print axioms fields_read
end Fields

-- The background table in SimulationRelease is a parameter. Its
-- on-demand counterpart samples fresh words for the actual queries,
-- including queries reached by the observer of a refusal.
structure Usage where
  tapes : Budget
  fresh : Nat
  reads : Nat

def symbols (b : Budget) := b.labels + b.salts + b.native + b.early

def allowance (P : Record.Plan) := 2*sites P + nativeCount P + earlyCount P

private theorem charge_le (P : Record.Plan) (chosen : Bool) :
    symbols (charge P chosen) ≤ allowance P := by
  cases chosen <;> simp [charge,symbols,allowance] <;> omega

theorem ceiling (lim : ProtectedSetup.Limits P) : allowance P ≤ 17727491 := by
  obtain ⟨a,b,c⟩ := SimulationStep.limits lim
  unfold allowance
  omega

theorem release_bound (w : SimulationRelease.World) (labels : w.1 ∈ words P)
    {b : Budget} {v : Observation B A}
    (hit : (b,v) ∈ (meter w.1 (SimulationRelease.run d budget before after w)).law) :
    b = charge P (selected p P w.1) ∧ symbols b ≤ allowance P := by
  rw [release_law d budget before after w labels] at hit
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hit
  obtain ⟨rfl,_⟩ := Prod.mk.inj eq
  exact ⟨rfl,charge_le ..⟩

def demand (w : SimulationDemand.World) : Action d (Usage × Observation B A) :=
  let first := before.run p.hash
  let observe := RawPrivacy.compile p P (after first) budget
  let a := SimulationDemand.requests d observe w.1
  (meter w.1 a).map fun (tapes,q) =>
    let report := SimulationBackground.measure q w.2
    (⟨tapes,report.draws,report.reads⟩,first,report.value)

theorem demand_eq (w : SimulationDemand.World) :
    (demand d budget before after w).map Prod.snd =
      SimulationDemand.run d budget before after w := by
  dsimp only [demand,SimulationDemand.run,SimulationDemand.prepare]
  cases SimulationDemand.requests d (RawPrivacy.compile p P (after (before.run p.hash)) budget)
    w.fst <;> rfl

theorem demand_bound (w : SimulationDemand.World) (labels : w.1 ∈ words P)
    {u : Usage} {v : Observation B A}
    (hit : (u,v) ∈ (demand d budget before after w).law) :
    u.tapes = charge P (selected p P w.1) ∧ u.fresh ≤ u.reads ∧ u.reads ≤ budget ∧
      symbols u.tapes + u.fresh ≤ allowance P + budget := by
  unfold demand at hit
  dsimp only at hit
  rw [Action.map_law,meter_law labels,draws_request,List.map_map] at hit
  obtain ⟨q,_,eq⟩ := List.mem_map.mp hit
  obtain ⟨rfl,_⟩ := Prod.mk.inj eq
  obtain ⟨a,b⟩ := SimulationBackground.work q w.2
  exact ⟨rfl,a,b,Nat.add_le_add (charge_le ..) (Nat.le_trans a b)⟩

#print axioms ceiling
#print axioms release_bound
#print axioms demand_eq
#print axioms demand_bound
end No.SimulationResources

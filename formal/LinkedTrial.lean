import MaskedSound

/- One ideal linked trial. A fixed early oracle is part of the chosen
   experiment. Both checks concern the same reply and the same actual
   acceptance event. Their internal tapes need not be independent. -/
namespace No.LinkedTrial
open Classical PrimeField FreshDraw SingleRun
open NativeProjection (Selection)
open PaddingMask (Schedule)
open Extraction (lost)

abbrev FieldOf (s : Selection) := Residue s.field
abbrev Claim (s : Selection) := Extraction.Slot → FieldOf s
abbrev Message (s : Selection) := Claim s × WireOpening.Reply (FieldOf s)

-- Auxiliary oracles are fixed before the outside point. The message
-- includes every claimed value needed to form the combined columns.
structure Experiment (Ω : Type) where
  rows : Rows
  h : Nat
  exclusions : Nat
  width : Nat
  Aux : Selection → Type
  Reply : Selection → Type
  ready : ∀ sel, Schedule (FieldOf sel) → Aux sel → Prop
  away : ∀ sel, Aux sel → FieldOf sel → FieldOf sel → Prop
  columns : ∀ sel, Nat → Schedule (FieldOf sel) → Aux sel →
    (FieldOf sel → Air.Row (FieldOf sel)) → FieldOf sel → Reply sel → List (Batch.Col (FieldOf sel))
  length : ∀ sel n s v t u msg, (columns sel n s v t u msg).length = width
  evidence : ∀ sel, Schedule (FieldOf sel) → Aux sel → FieldOf sel → Reply sel → Prop
  early : ∀ sel, Schedule (FieldOf sel) → Aux sel → FieldOf sel → Reply sel →
    List Ω → (Ω → Bool) → Prop

variable {Ω : Type} {E : Experiment Ω} {n D K A C : Nat}
  {s : List Ω} {out : Ω → Bool} {sel : Selection} {b : Prices}

def EarlyRate (E : Experiment Ω) (D K : Nat) :=
  ∀ sel sched v u msg s out, E.early sel sched v u msg s out → ¬ E.evidence sel sched v u msg →
    D * Distance.count s (fun ω => out ω = true) ≤ K*s.length

-- The entire extension table and mask precede the outside-point draw.
structure Late (E : Experiment Ω) (n : Nat) (sel : Selection) where
  sched : Schedule (FieldOf sel)
  aux : E.Aux sel
  ready : E.ready sel sched aux
  size : sched.n = n
  valid : sched.Valid
  reserve : sched.reserve.length = E.h
  order : sched.active.map sched.selectors = MaskedWire.selectors E.rows
  pairs : List (FieldOf sel)
  arity : pairs.length = 2*n
  dom : Extraction.Domain n (Combined.domain pairs)
  depth : Nat
  radix : pairs.length = 2^depth
  mask : Batch.Col (FieldOf sel)
  table : FieldOf sel → Air.Row (FieldOf sel)

variable (L : Late E n sel)

def Eligible (u : FieldOf sel) :=
  u ≠ 0 ∧ u^n ≠ 1 ∧ ∀ x ∈ Combined.domain L.pairs, E.away sel L.aux u x

def Columns (u : FieldOf sel) (msg : E.Reply sel) :=
  E.columns sel n L.sched L.aux L.table u msg

def Joint (u : FieldOf sel) :=
  Eligible L u ∧ ∃ msg, E.evidence sel L.sched L.aux u msg ∧
    MaskedMix.HeavyFor L.mask n L.pairs (Columns L u msg)

def Frequent (E : Experiment Ω) (q : Nat) :=
  ∃ (sel : Selection) (n : Nat) (L : Late E n sel) (us : List (FieldOf sel)),
    sel.field.q = q ∧ us.Nodup ∧ n ≤ us.length ∧ ∀ u ∈ us, Joint L u

def Scarce (E : Experiment Ω) (C : Nat) :=
  ∀ qs : List Nat, qs.Nodup → (∀ q ∈ qs, Frequent E q) → qs.length ≤ C

def LateCheck (u : FieldOf sel) (msg : E.Reply sel) (s : List Ω) (out : Ω → Bool) :=
  ∃ pathOK : Ω → Bool, (∀ ω ∈ s, out ω = true → pathOK ω = true) ∧
    Weights sel.field.q (fun h ws => Folds sel.field.q
      (Queries L.pairs (Batch.sum L.mask ws) pathOK) L.depth L.pairs h)
      (Columns L u msg) s

-- A free partition can distinguish any completed late FRI histories.
-- The early auxiliary columns and composition mask can differ on each
-- leaf. Each leaf must supply its own conditional early sampling law.
def Checks (u : FieldOf sel) (out : Ω → Bool) (s : List Ω) (msg : E.Reply sel) :=
  Reject s out ∨
    (LateCheck L u msg s out ∧
      Reveal (fun _ => ()) (fun h _ => Reject h out ∨ E.early sel L.sched L.aux u msg h out) s)

-- Fix the claims and the three replies before either set of draws.
-- The prover may use fresh randomness to choose that message.
def After (out : Ω → Bool) (s : List Ω) (u : FieldOf sel) :=
  Reject s out ∨ (Eligible L u ∧ ∃ read : Ω → E.Reply sel, Reveal read (Checks L u out) s)

def Selected (E : Experiment Ω) (n : Nat) (out : Ω → Bool) (sel : Selection) (s : List Ω) :=
  Reject s out ∨ ∃ (L : Late E n sel) (read : Ω → FieldOf sel),
    Fresh s read (sel.field.q-1-E.exclusions*n) ∧ Reveal read (After L out) s

-- Failed primality tests consume an attempt. The first success ends
-- selection, including when a subsequent check refuses the proof.
def Run (E : Experiment Ω) (n : Nat) (out : Ω → Bool) (index : Nat) :
    Nat → List Ω → Prop
  | 0,s => Reject s out
  | fuel+1,s =>
    ∃ read : Ω → Word × Word,
      Fresh s (fun ω => (CandidateMask.unpack (read ω).1).1) (2^124) ∧
      Reveal read (fun h pair =>
        match hit : PrimeCheck.test (CandidateMask.key pair.1.val) pair.2.val with
        | none => Run E n out (index+1) fuel h
        | some w => Selected E n out ⟨index,CandidateMask.key pair.1.val,pair.2.val,w,hit⟩ h) s

private theorem stop {k} (reject : Reject s out) : Covered b out s k :=
  .stop fun ω h => by rw [reject ω h]; decide

private theorem charge {k} (paid : Charge b.N s (fun ω => out ω = true) k) :
    Covered b out s k := by
  rw [← Nat.add_zero k]
  apply Account.fresh paid
  apply Account.stop
  intro ω h
  exact @of_decide_eq_true _ (@instDecidableNot _ (Classical.propDecidable _)) (List.mem_filter.mp h).2

private theorem raise {k j} {pass : Ω → Bool}
    (tree : Covered b pass s k) (le : k ≤ j)
    (sub : ∀ ω ∈ s, out ω = true → pass ω = true) : Covered b out s j := by
  apply charge
  exact ⟨k,b.N,b.positive,by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ le,
    Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono sub)) (Account.mixed tree)⟩

theorem joint_count (ordinary : ¬Frequent E sel.field.q) (us : List (FieldOf sel))
    (distinct : us.Nodup) (all : ∀ u ∈ us, Joint L u) : us.length ≤ n-1 := by
  exact Nat.le_of_not_gt fun many => ordinary ⟨sel,n,L,us,rfl,distinct,by omega,all⟩

def Valid (E : Experiment Ω) (b : Prices) (n q : Nat) :=
  0 < q-1-E.exclusions*n ∧ b.N*(n-1) ≤ b.point*(q-1-E.exclusions*n) ∧ b.N ≤ b.field*q

def lateCost (b : Prices) (n width : Nat) :=
  width*((lost n+1)*b.field) + (2*n*b.field+b.paths)

set_option exponentiation.threshold 520 in
private theorem late {u : FieldOf sel} {msg : E.Reply sel}
    (valid : Valid E b n sel.field.q) (game : LateCheck L u msg s out)
    (light : ¬ MaskedMix.HeavyFor L.mask n L.pairs (Columns L u msg)) :
    Covered b out s (lateCost b n E.width) := by
  obtain ⟨pathOK,sub,game⟩ := game
  refine raise ?_ (Nat.le_refl _) sub
  have pos : 0 < sel.field.q := by have := valid.1; omega
  have room := Extraction.room n L.dom.size
  rw [← L.dom.length] at room
  have len : (Columns L u msg).length = E.width := E.length ..
  unfold lateCost
  rw [← len,← L.arity]
  apply weights L.mask L.dom.distinct room pos valid.2.2 game
  intro h ws next cols reg
  apply folds L.radix (checked_odd sel.passed) pos valid.2.2 next
  intro tapes f paths rate clean
  rw [L.arity] at rate
  let ok := passes f (Batch.sum L.mask ws)
  obtain ⟨read,law,hits⟩ := paths
  have few : 2^134 * ((Sampling.draws L.pairs 512).filter (fun v => v.all ok)).length ≤
      L.pairs.length^512 := Nat.le_of_not_gt fun many =>
    light ⟨ws,f,ok,cols,rate,reg,clean,fun _ _ hit => of_decide_eq_true hit,many⟩
  have mass := paths_le ok (by rw [L.radix]; exact Nat.two_pow_pos _) few law
  apply charge
  refine ⟨1,2^134,Nat.two_pow_pos _,by simpa using b.last,?_⟩
  rw [Nat.one_mul]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono
    fun ω h yes => ⟨(hits ω h).1,(hits ω h).2.symm.trans yes⟩)) mass

private theorem split {α : Type} {read : Ω → α} {next : List Ω → α → Prop} {k : Nat}
    (tree : Reveal read next s)
    (finish : ∀ h a, next h a → Covered b out h k) : Covered b out s k := by
  induction tree with
  | split all _ _ l r => exact .split all l r
  | answer _ h => exact finish _ _ h

-- At this history at least one check is light. Charge either the late
-- check once on this claim or the early check on disjoint refinements.
private theorem point {e : Nat} (valid : Valid E b n sel.field.q)
    (rate : EarlyRate E D K) (pos : 0 < D) (scale : b.N*K ≤ e*D)
    (u : FieldOf sel) (game : After L out s u) (thin : ¬Joint L u) :
    Covered b out s (max e (lateCost b n E.width)) := by
  rcases game with reject | ⟨eligible,_,claims⟩
  · exact stop reject
  apply split claims
  rintro h msg (reject | ⟨lateGame,later⟩)
  · exact stop reject
  by_cases ok : E.evidence sel L.sched L.aux u msg
  · have light := fun yes => thin ⟨eligible,msg,ok,yes⟩
    exact raise (late L valid lateGame light) (Nat.le_max_right ..) (fun _ _ h => h)
  apply split later
  rintro tapes _ (reject | earlyGame)
  · exact stop reject
  apply charge
  exact ⟨K,D,pos,Nat.le_trans scale (Nat.mul_le_mul_right _ (Nat.le_max_left ..)),
    rate _ _ _ _ _ _ _ earlyGame ok⟩

private theorem selected {e : Nat} (valid : Valid E b n sel.field.q)
    (rate : EarlyRate E D K) (pos : 0 < D) (scale : b.N*K ≤ e*D)
    (game : Selected E n out sel s) (ordinary : ¬Frequent E sel.field.q) :
    Covered b out s (b.point + max e (lateCost b n E.width)) := by
  rcases game with reject | ⟨l,read,law,tree⟩
  · exact stop reject
  exact branch tree (Joint l)
    ⟨n-1,sel.field.q-1-E.exclusions*n,valid.1,valid.2.1,rare law (joint_count l ordinary)⟩
    fun _ u h light => point l valid rate pos scale u h light

theorem account {e index : Nat} (scarce : Scarce E C)
    (rate : EarlyRate E D K) (pos : 0 < D) (scale : b.N*K ≤ e*D)
    (price : b.N*C ≤ b.prime*2^124) (valid : ∀ q, 2^253 ≤ q → Valid E b n q)
    (game : Run E n out index A s) :
    Covered b out s (A*b.prime + (b.point + max e (lateCost b n E.width))) := by
  induction A generalizing s index with
  | zero => exact stop game
  | succ A ih =>
    obtain ⟨read,law,tree⟩ := game
    have cost := rare (bad:=Frequent E) (fresh_modulus law) scarce
    rw [Nat.succ_mul,Nat.add_comm (A*b.prime),Nat.add_assoc]
    apply branch tree (fun pair => Frequent E (candidate pair.1))
      ⟨C,2^124,Nat.two_pow_pos _,price,cost⟩
    intro h pair step ordinary
    split at step
    · exact ih step
    · have large := (PrimeCheck.range (CandidateMask.valid pair.1.val)).1
      rename_i w hit
      let chosen : Selection := ⟨index,CandidateMask.key pair.1.val,pair.2.val,w,hit⟩
      have lower : 2^253 ≤ chosen.field.q := Nat.le_of_lt large
      have one := selected (sel:=chosen) (valid chosen.field.q lower) rate pos scale step ordinary
      exact raise one (Nat.le_add_left _ _) (fun _ _ pass => pass)

-- With U = 2^253−1−e*n use the common denominator 2^253 * U * D.
-- D and K are the early trial denominator and numerator.
def outsideSize (n : Nat) (exclusions : Nat := 5) := 2^253 - 1 - exclusions*n

def standard {exclusions : Nat} (C : Nat) (pos : 0 < D) (room : 0 < outsideSize n exclusions) : Prices :=
  let u := outsideSize n exclusions
  { N := 2^253*(u*D)
    prime := 2^129*(u*D)*C
    point := 2^253*(n-1)*D
    field := u*D
    paths := 2^119*(u*D)
    positive := Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos room pos)
    last := by rw [Nat.mul_right_comm]; exact Nat.le_refl _ }

def cost (A C n D K : Nat) (width : Nat := 16) (exclusions : Nat := 5) :=
  let u := outsideSize n exclusions
  A*(2^129*(u*D)*C) + (2^253*(n-1)*D +
    max (2^253*u*K) (width*((lost n+1)*(u*D)) + (2*n*(u*D)+2^119*(u*D))))

theorem sound (scarce : Scarce E C) (rate : EarlyRate E D K)
    (pos : 0 < D) (room : 0 < outsideSize n E.exclusions) (game : Run E n out 0 A s) :
    2^253*(outsideSize n E.exclusions*D) * Distance.count s (fun ω => out ω = true) ≤
      cost A C n D K E.width E.exclusions * s.length := by
  let b := standard C pos room
  let u := outsideSize n E.exclusions
  have price : b.N*C ≤ b.prime*2^124 := by
    change 2^253*(u*D)*C ≤ 2^129*(u*D)*C*2^124
    rw [Nat.mul_right_comm (2^129*(u*D)),Nat.mul_right_comm (2^129)]
    exact Nat.le_refl _
  have scale : b.N*K ≤ (2^253*u*K)*D := by
    change 2^253*(u*D)*K ≤ _
    exact Nat.le_of_eq (by ac_rfl)
  have valid : ∀ q, 2^253 ≤ q → Valid E b n q := by
    intro q large
    have le : u ≤ q-1-E.exclusions*n := by unfold u outsideSize; omega
    refine ⟨Nat.lt_of_lt_of_le room le,?_,?_⟩
    · change 2^253*(u*D)*(n-1) ≤ 2^253*(n-1)*D*(q-1-E.exclusions*n)
      apply Nat.le_trans _ (Nat.mul_le_mul_left _ le)
      exact Nat.le_of_eq (by ac_rfl)
    · change 2^253*(u*D) ≤ (u*D)*q
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ large
  exact Account.mixed (account scarce rate pos scale price valid game)

#print axioms account
#print axioms sound
end No.LinkedTrial

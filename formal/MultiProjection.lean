import FirstFailure
import PriorFixation
import Retry

/- Prospective repetition of the integer projection alone. One pin and
   its entire prepared assignment are fixed before any labelled query.
   No trace challenges, hash framing or commitment scheme are modelled. -/
namespace No.MultiProjection
open Classical Record FreshDraw Distance
open ResidualSweep (Mode)
open PriorFixation (Pin)

structure Ticket (p : Plan) where
  pin : Pin
  inputs : List Nat
  words : List Nat
  ready : prepare p inputs = some words

-- Distinct addresses even if two answers yield the very same modulus.
structure Address where
  pin : Pin
  slot : Nat
  counter : Nat

abbrev Replies (Ω : Type) := Address → Ω → Word × Word

variable {Ω : Type} {read : Replies Ω} {s : List Ω} {p : Plan} {m : Mode}
  {t : Ticket p} {k A : Nat}

/-- On the branch where a new pin is fixed, the next masked index
    has mass at most 1/2^124 even after any test of earlier answers.
    The ideal table includes potential draws after a slot terminates. -/
def FreshSlots (read : Replies Ω) (pin : Pin) (k A : Nat) (s : List Ω) :=
  ∀ i < k, ∀ j < A, ∀ keep : Ω → Bool,
    (∀ ω ∈ s, ∀ v ∈ s, (∀ l c, c < A → l < i ∨ (l = i ∧ c < j) →
      read ⟨pin,l,c⟩ ω = read ⟨pin,l,c⟩ v) → keep ω = keep v) →
    Fresh (s.filter keep) (fun ω =>
      (CandidateMask.unpack (read ⟨pin,i,j⟩ ω).1).1) (2^124)

def stream (read : Replies Ω) (pin : Pin) (A i : Nat) (ω : Ω) :=
  (List.range A).map fun j => Retry.decode (read ⟨pin,i,j⟩ ω)

def selected (read : Replies Ω) (pin : Pin) (A i : Nat) (ω : Ω) :=
  (Candidates.select (stream read pin A i ω)).map Candidates.Selection.q

def Holds (m : Mode) (t : Ticket p) (q : Nat) :=
  ∃ f, Bridge.Pass (ForwardSweep.chosen m p) (values t.words) f q

-- Exhaustion in any required slot rejects. Later columns may vary
-- across slots but must reduce the same integer values on every read.
def Survives (m : Mode) (t : Ticket p) (read : Replies Ω) (A k : Nat) (ω : Ω) :=
  ∀ i < k, ∃ q, selected read t.pin A i ω = some q ∧ Holds m t q

private theorem first {pin : Pin} {i q : Nat} {ω : Ω}
    (ok : selected read pin A i ω = some q) :
    Candidates.Certified q ∧ ∃ j < A, candidate (read ⟨pin,i,j⟩ ω).1 = q := by
  obtain ⟨c,win,rfl⟩ := Option.map_eq_some_iff.mp ok
  refine ⟨⟨_,c,win,rfl⟩,?_⟩
  obtain ⟨before,x,a,after,eq,_,_,hit,_⟩ := Candidates.first win
  have mem : (x,a) ∈ stream read pin A i ω := by rw [eq]; simp
  obtain ⟨j,lt,same⟩ := List.mem_map.mp mem
  refine ⟨j,List.mem_range.mp lt,?_⟩
  rw [hit]
  exact congrArg PrimeCheck.modulus (congrArg Prod.fst same)

private def Hit (m : Mode) (t : Ticket p) (word : Word) :=
  Candidates.Certified (candidate word) ∧ Holds m t (candidate word)

private theorem rare_draw (wrong : check p t.inputs = false)
    (exactDefs : FirstFailure.Exact m p (values t.words))
    (word : Ω → Word) (law : Fresh s (fun ω => (CandidateMask.unpack (word ω)).1) (2^124)) :
    2^124 * count s (fun ω => Hit m t (word ω)) ≤ FirstFailure.cap m p * s.length := by
  apply rare (bad:=fun q => Candidates.Certified q ∧ Holds m t q) (fresh_modulus law)
  intro qs sep pass
  obtain ⟨coprime,large⟩ := Candidates.bounds sep (fun q h => (pass q h).1)
  exact FirstFailure.accepted_count t.ready wrong exactDefs coprime large (fun q h => (pass q h).2)

private theorem any_draw (wrong : check p t.inputs = false)
    (exactDefs : FirstFailure.Exact m p (values t.words))
    (i : Nat) (law : ∀ j < A, Fresh s (fun ω =>
      (CandidateMask.unpack (read ⟨t.pin,i,j⟩ ω).1).1) (2^124)) :
    2^124 * count s (fun ω => ∃ j < A, Hit m t (read ⟨t.pin,i,j⟩ ω).1) ≤
      (A * FirstFailure.cap m p) * s.length := by
  induction A with
  | zero => rw [count_zero (by simp),Nat.mul_zero]; exact Nat.zero_le _
  | succ A ih =>
    have prior := ih (fun j h => law j (by omega))
    have next := rare_draw wrong exactDefs (fun ω => (read ⟨t.pin,i,A⟩ ω).1)
      (law A (by omega))
    rw [Nat.succ_mul A,Nat.add_mul]
    apply Nat.le_trans _ (Nat.add_le_add prior next)
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (Distance.union s)
    apply Distance.mono
    rintro ω _ ⟨j,lt,hit⟩
    by_cases last : j = A
    · exact .inr (last ▸ hit)
    · exact .inl ⟨j,by omega,hit⟩

private theorem stable (i : Nat) {ω v : Ω}
    (same : ∀ l c, c < A → l < i → read ⟨t.pin,l,c⟩ ω = read ⟨t.pin,l,c⟩ v) :
    Survives m t read A i ω = Survives m t read A i v := by
  have eq (l) (lt : l < i) : selected read t.pin A l ω = selected read t.pin A l v := by
    have streams : stream read t.pin A l ω = stream read t.pin A l v := by
      apply List.map_congr_left
      intro c hc
      rw [same l c (List.mem_range.mp hc) lt]
    rw [selected,selected,streams]
  apply propext
  constructor
  · intro ok l lt; rw [← eq l lt]; exact ok l lt
  · intro ok l lt; rw [eq l lt]; exact ok l lt

-- Charge the last label only on tapes that passed every earlier label.
private theorem step (wrong : check p t.inputs = false)
    (exactDefs : FirstFailure.Exact m p (values t.words))
    (law : FreshSlots read t.pin (k+1) A s) :
    2^124 * count s (Survives m t read A (k+1)) ≤
      (A * FirstFailure.cap m p) * count s (Survives m t read A k) := by
  let keep := fun ω => decide (Survives m t read A k ω)
  have rate := any_draw (s:=s.filter keep) (read:=read) (A:=A) wrong exactDefs k
    (fun j lt => law k (by omega) j lt keep (by
      intro ω _ v _ same
      unfold keep
      rw [stable (m:=m) (t:=t) k (v:=v) (ω:=ω) (read:=read)
        (fun l c hc hl => same l c hc (.inl hl))]))
  rw [← filter_count s (Survives m t read A k)]
  apply Nat.le_trans _ rate
  apply Nat.mul_le_mul_left
  rw [← filter_count,← filter_count,List.filter_filter]
  apply Sampling.stricter
  intro ω _ pass
  have all := of_decide_eq_true pass
  have earlier : Survives m t read A k ω := fun i hi => all i (by omega)
  obtain ⟨q,selectedQ,valid⟩ := all k (by omega)
  obtain ⟨cert,j,lt,eq⟩ := first selectedQ
  simp only [Bool.and_eq_true,keep,decide_eq_true_eq]
  exact ⟨⟨j,lt,by rw [Hit,eq]; exact ⟨cert,valid⟩⟩,earlier⟩

/-- The projection term for k prescribed slots, including repeated
    answers. The k=0 case is the empty conjunction used by induction. -/
theorem single (wrong : check p t.inputs = false)
    (exactDefs : FirstFailure.Exact m p (values t.words))
    (law : FreshSlots read t.pin k A s) :
    (2^124)^k * count s (Survives m t read A k) ≤
      (A * FirstFailure.cap m p)^k * s.length := by
  induction k with
  | zero =>
    have total := complement s (Survives m t read A 0)
    rw [Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
    omega
  | succ k ih =>
    have prev := ih fun i hi => law i (by omega)
    rw [Nat.pow_succ _ k,Nat.pow_succ (A*FirstFailure.cap m p) k,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (step wrong exactDefs law))
    rw [Nat.mul_left_comm,Nat.mul_comm ((A*FirstFailure.cap m p)^k),Nat.mul_assoc (A*FirstFailure.cap m p)]
    exact Nat.mul_le_mul_left _ prev

-- Zero fuel rejects even if the record and all draws would be valid.
theorem exhausted (m : Mode) (t : Ticket p) (read : Replies Ω) (k : Nat) (ω : Ω) :
    ¬Survives m t read 0 (k+1) ω := by
  intro all
  obtain ⟨_,chosen,_⟩ := all 0 (Nat.succ_pos k)
  contradiction

-- This variant rejects repeated selected moduli. Its selector never
-- redraws on a duplicate. It also rejects if one slot exhausted its cap.
def Distinct (read : Replies Ω) (pin : Pin) (A k : Nat) (ω : Ω) :=
  ∃ qs : List Nat, qs.Nodup ∧
    (List.range k).map (fun i => selected read pin A i ω) = qs.map some

theorem distinct (wrong : check p t.inputs = false)
    (exactDefs : FirstFailure.Exact m p (values t.words))
    (many : FirstFailure.cap m p < k) (ω : Ω) :
    ¬(Distinct read t.pin A k ω ∧ Survives m t read A k ω) := by
  rintro ⟨⟨qs,unique,eq⟩,pass⟩
  have len : k = qs.length := by simpa using congrArg List.length eq
  have valid : ∀ q ∈ qs, Candidates.Certified q ∧ Holds m t q := by
    intro q mem
    have hit : some q ∈ qs.map some := List.mem_map.mpr ⟨q,mem,rfl⟩
    rw [← eq] at hit
    obtain ⟨i,lt,found⟩ := List.mem_map.mp hit
    obtain ⟨_,chosen,ok⟩ := pass i (List.mem_range.mp lt)
    obtain rfl := Option.some.inj (chosen.symm.trans found)
    exact ⟨(first found).1,ok⟩
  obtain ⟨sep,large⟩ := Candidates.bounds unique (fun q h => (valid q h).1)
  have few := FirstFailure.accepted_count t.ready wrong exactDefs sep large
    (fun q h => (valid q h).2)
  omega

-- Only the first use of a pin inserts a ticket. It fixes the entire
-- record and all labels before revealing anything under that pin.
-- Branches can adapt to previous results subject to FreshSlots at
-- each new insertion. Stopping never removes discarded trials.
inductive Campaign (read : Replies Ω) (A k : Nat) (result : Ω → List (Ticket p)) :
    List Ω → List (Ticket p) → Nat → Prop where
  | stop {s h T} (done : ∀ ω ∈ s, result ω = h) : Campaign read A k result s h T
  | split {s l r h T} (all : s.Perm (l ++ r)) (left : Campaign read A k result l h T)
      (right : Campaign read A k result r h T) : Campaign read A k result s h T
  | repeatPin {s h T} {t : Ticket p} (known : t ∈ h) (next : Campaign read A k result s h T) :
      Campaign read A k result s h T
  | start {s h T} (t : Ticket p) (unused : t.pin ∉ h.map Ticket.pin)
      (law : FreshSlots read t.pin k A s)
      (next : Campaign read A k result s (t::h) T) : Campaign read A k result s h (T+1)

variable {result : Ω → List (Ticket p)} {T : Nat}

theorem budget (campaign : Campaign read A k result s [] T) {ω} (mem : ω ∈ s) :
    (result ω).length ≤ T ∧ ((result ω).map Ticket.pin).Nodup := by
  suffices ∀ h, (h.map (Ticket.pin (p:=p))).Nodup → Campaign read A k result s h T →
      (result ω).length ≤ h.length + T ∧ ((result ω).map Ticket.pin).Nodup from
    by simpa using this [] (by simp) campaign
  clear campaign
  intro h unique run
  induction run with
  | stop done => rw [done ω mem]; exact ⟨Nat.le_add_right ..,unique⟩
  | split all _ _ l r =>
    exact (List.mem_append.mp (all.mem_iff.mp mem)).elim (fun a => l a unique) (fun a => r a unique)
  | repeatPin _ _ ih => exact ih mem unique
  | start t unused _ _ ih =>
    obtain ⟨width,once⟩ := ih mem (List.nodup_cons.mpr ⟨unused,unique⟩)
    exact ⟨by rw [List.length_cons] at width; omega,once⟩

def Win (m : Mode) (read : Replies Ω) (A k : Nat) (t : Ticket p) (ω : Ω) :=
  check p t.inputs = false ∧ FirstFailure.Exact m p (values t.words) ∧ Survives m t read A k ω

private theorem one (m : Mode) (law : FreshSlots read t.pin k A s) :
    (2^124)^k * count s (Win m read A k t) ≤ (A * FirstFailure.cap m p)^k * s.length := by
  by_cases hit : ∃ ω ∈ s, Win m read A k t ω
  · obtain ⟨_,_,wrong,omitted,_⟩ := hit
    apply Nat.le_trans _ (single wrong omitted law)
    exact Nat.mul_le_mul_left _ (Distance.mono fun _ _ ok => ok.2.2)
  · rw [count_zero (fun ω mem ok => hit ⟨ω,mem,ok⟩),Nat.mul_zero]
    exact Nat.zero_le _

-- Union over first-use tickets. Each attempt keeps the same record
-- across all slots. A success may be chosen after all trials.
theorem attempts (m : Mode) (campaign : Campaign read A k result s [] T) :
    (2^124)^k * count s (fun ω => ∃ t ∈ result ω, Win m read A k t ω) ≤
      T * (A * FirstFailure.cap m p)^k * s.length := by
  let later := fun h : List (Ticket p) => fun ω =>
    ∃ t ∈ result ω, t ∉ h ∧ Win m read A k t ω
  suffices ∀ h, Campaign read A k result s h T →
      (2^124)^k * count s (later h) ≤ T * (A * FirstFailure.cap m p)^k * s.length from
    by simpa [later] using this [] campaign
  clear campaign
  intro h run
  induction run with
  | stop done =>
    rw [count_zero (by
      rintro ω mem ⟨t,hit,new,_⟩
      exact new (done ω mem ▸ hit)),Nat.mul_zero]
    exact Nat.zero_le _
  | @split s l r h T all _ _ left right =>
    have same : count s (later h) = count (l ++ r) (later h) := by
      rw [← filter_count,← filter_count]
      exact (all.filter _).length_eq
    rw [same,Proximity.count_append,all.length_eq,List.length_append,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add left right
  | repeatPin _ _ ih => exact ih
  | @start s h T t _ law _ ih =>
    rw [Nat.succ_mul T,Nat.add_mul]
    apply Nat.le_trans _ (Nat.add_le_add ih (one m law))
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (Distance.union s)
    apply Distance.mono
    rintro ω _ ⟨w,mem,new,hit⟩
    by_cases same : w = t
    · exact .inr (same ▸ hit)
    · exact .inl ⟨w,mem,by simp [same,new],hit⟩

#print axioms single
#print axioms exhausted
#print axioms distinct
#print axioms budget
#print axioms attempts
end No.MultiProjection

import RangeWitness

/- Work timeouts, literal pauses and height yields park the same way.
   In a round that loses the witness, at least one of the two allowances
   must grow. The other need not grow, even beside a divergent sibling. -/
namespace No.RangeBound.Height
set_option autoImplicit false
open DyadicExposure Exposure BitTape FrontierCut
open FrontierCut.Retry (Meter)
open Witness (Goal Probe Resident touches remaining left)

structure Schedule where
  initial : Nat
  maximum : Nat
  rounds : Nat
  bounded : initial ≤ maximum
  growth : maximum ≤ initial * 2^rounds

def ordinary : Schedule := ⟨5,256,6,by decide,by decide⟩

variable {α : Type} {g : Goal α} {h : Schedule}

def limit (g : Goal α) (h : Schedule) :=
  2 * ((g.rounds + h.rounds + 1) * 2^g.depth)

structure State (α : Type) extends toWitness : Witness.State α where
  height : Nat
  grow : Bool

inductive Delay where
  | work (grant : Nat)
  | height (forkArity remainingDepth : Nat)
  | literal (attempt : Nat)

inductive Reply (α : Type) where
  | terminal (bonus : Bool) (meter : Meter) (e : Observation α)
  | park (bonus : Bool) (meter : Meter) (e : Observation α) (why : Delay)
  | refuse

variable {s : State α} {bonus : Bool} {m : Meter} {e : Observation α}
  {why : Delay} {fuel k n r : Nat} {probe : State α → Reply α}

def start (g : Goal α) (h : Schedule) (fuel : Nat) : State α :=
  ⟨Witness.start g fuel,h.initial,false⟩

def finish (s : State α) (m : Meter) (e : Observation α) (bonus : Bool) : State α :=
  ⟨Witness.finish s.toWitness m e bonus,s.height,s.grow⟩

def nextHeight (h : Schedule) (s : State α) :=
  if s.grow then min h.maximum (2*s.height) else s.height

def restart (h : Schedule) (s : State α) (next : Nat) : State α :=
  ⟨Witness.restart s.toWitness next,nextHeight h s,false⟩

def offer (g : Goal α) (s : State α) : Delay → Nat
  | .work q => min g.host (2*q)
  | .height _ _ => s.clock.quantum
  | .literal _ => min g.host (2*s.clock.quantum)

def raised : Delay → Bool
  | .work _ | .literal _ => false
  | .height _ _ => true

-- An expired grant doubles that grant. Exhausting the shared literal
-- quota doubles the round quantum, regardless of any local boost.
-- A depth yield leaves the quantum in place and sets a growth bit.
def park (g : Goal α) (s : State α) (m : Meter) (e : Observation α)
    (bonus : Bool) (why : Delay) : State α :=
  let next := max (s.clock.retry.getD 0) (offer g s why)
  ⟨⟨⟨⟨s.watch.persistent,Witness.activeAfter s.toWitness e bonus⟩,s.done,
    ⟨s.clock.quantum,some next⟩,s.budget - Retry.charge s.budget m⟩,!bonus⟩,
    s.height,s.grow || raised why⟩

-- A bonus does not debit the active frontier when parked. It can have
-- a smaller grant than the round quantum. Only ordinary work parks
-- meeting the witness must demonstrate a genuinely insufficient grant.
def Justified (g : Goal α) (h : Schedule) (s : State α) (bonus : Bool)
    (m : Meter) (e : Observation α) : Delay → Prop
  | .work q => m.left = 0 ∧ (bonus = false → s.clock.quantum ≤ q ∧
      (touches g e → Retry.Expired s.budget q g.cost m))
  | .height arity rest => bonus = false ∧ 1 < arity ∧ 0 < m.left ∧
      s.height < h.maximum - rest
  | .literal attempt => 0 < g.first ∧ attempt = s.clock.quantum / g.first + 1 ∧
      (touches g e → attempt * g.first ≤ g.cost)

def Legal (g : Goal α) (h : Schedule) (s : State α) : Reply α → Prop
  | .terminal bonus m e => Probe g s.toWitness m e bonus ∧
      (∀ a, e.answer = some a → g.checked a) ∧ (touches g e → e.answer = some g.value) ∧
      0 < m.left
  | .park bonus m e why => Probe g s.toWitness m e bonus ∧ Justified g h s bonus m e why
  | .refuse => False

inductive Run (g : Goal α) (h : Schedule) (fuel : Nat) (probe : State α → Reply α) :
    State α → Nat → Nat → Prop where
  | start : Run g h fuel probe (start g h fuel) 0 0
  | reject {s n r bonus m e} (prior : Run g h fuel probe s n r)
      (reply : probe s = .terminal bonus m e) (ok : Legal g h s (.terminal bonus m e))
      (miss : e.answer = none) :
      Run g h fuel probe (finish s m e bonus) (n+1) r
  | pause {s n r bonus m e why} (prior : Run g h fuel probe s n r)
      (reply : probe s = .park bonus m e why) (ok : Legal g h s (.park bonus m e why)) :
      Run g h fuel probe (park g s m e bonus why) (n+1) r
  | retry {s n r next} (prior : Run g h fuel probe s n r)
      (empty : s.watch.active = []) (saved : s.clock.retry = some next) :
      Run g h fuel probe (restart h s next) n (r+1)

-- The split of the remaining restart allowance is existential: either
-- coordinate may have advanced faster than its guaranteed doubling.
private def Fits (g : Goal α) (h : Schedule) (work height k : Nat) :=
  ∃ w d, w + d = k ∧ g.cost ≤ work * 2^w ∧ h.maximum ≤ height * 2^d

private theorem Fits.mono {w d w' d' : Nat} (ok : Fits g h w d k)
    (work : w ≤ w') (height : d ≤ d') : Fits g h w' d' k := by
  obtain ⟨i,j,total,x,y⟩ := ok
  exact ⟨i,j,total,Nat.le_trans x (Nat.mul_le_mul_right _ work),Nat.le_trans y (Nat.mul_le_mul_right _ height)⟩

private theorem double {goal cap x q n : Nat} (room : goal ≤ cap)
    (fits : goal ≤ x * 2^n) (advance : x ≤ q) (short : q < goal) :
    0 < n ∧ goal ≤ min cap (2*q) * 2^(n-1) := by
  cases n with
  | zero => simp at fits; omega
  | succ n =>
    refine ⟨Nat.succ_pos _,?_⟩
    rw [Nat.succ_sub_one]
    rcases Nat.le_total cap (2*q) with full|more
    · rw [Nat.min_eq_left full]
      exact Nat.le_trans room (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    rw [Nat.min_eq_right more,Nat.mul_assoc,Nat.mul_left_comm,← Nat.pow_succ']
    exact Nat.le_trans fits (Nat.mul_le_mul_right _ advance)

private structure Safe (g : Goal α) (h : Schedule) (s : State α) (k : Nat) : Prop where
  retained : Resident g s.watch.persistent
  bounded : s.height ≤ h.maximum
  room : Fits g h s.clock.quantum s.height k
  next : Resident g s.watch.active ∨ (0 < k ∧ ∃ q, s.clock.retry = some q ∧
    Fits g h q (nextHeight h s) (k-1))

private theorem Safe.reject (safe : Safe g h s k) (ok : Legal g h s (.terminal bonus m e))
    (miss : e.answer = none) : Safe g h (finish s m e bonus) k := by
  have skip : ¬ touches g e := by
    intro hit
    have := ok.2.2.1 hit
    simp [miss] at this
  refine ⟨safe.retained.outside ok.1.size skip,safe.bounded,safe.room,?_⟩
  rcases safe.next with live|again
  · exact .inl (live.outside ok.1.size skip)
  exact .inr again

private theorem nextHeight.bounds (bounded : s.height ≤ h.maximum) :
    s.height ≤ nextHeight h s ∧ nextHeight h s ≤ h.maximum := by
  unfold nextHeight
  split <;> omega

private theorem nextHeight.monotone (bounded : s.height ≤ h.maximum) :
    nextHeight h s ≤ nextHeight h (park g s m e bonus why) := by
  simp only [nextHeight,park]
  cases s.grow <;> simp
  split <;> omega

-- Only losing the witness from the active frontier needs a proof of
-- growth. A previous improvement survives every later park in the round.
private theorem Safe.pause (safe : Safe g h s k) (funded : g.cost ≤ s.budget)
    (ok : Legal g h s (.park bonus m e why)) : Safe g h (park g s m e bonus why) k := by
  refine ⟨safe.retained,safe.bounded,safe.room,?_⟩
  rcases safe.next with live|⟨pos,q,saved,ready⟩
  · cases bonus with
    | true => exact .inl live
    | false =>
      by_cases hit : touches g e
      · refine .inr ?_
        obtain ⟨w,d,total,time,height⟩ := safe.room
        have bound := safe.bounded
        have growWork (q : Nat) (large : s.clock.quantum ≤ q) (short : q < g.cost)
            (offered : offer g s why = min g.host (2*q)) :
            0 < k ∧ ∃ next, (park g s m e false why).clock.retry = some next ∧
              Fits g h next (nextHeight h (park g s m e false why)) (k-1) := by
          have ⟨pos,next⟩ := double g.room time large short
          refine ⟨by omega,_,rfl,w-1,d,by omega,Nat.le_trans next
            (Nat.mul_le_mul_right _ ?_),?_⟩
          · rw [←offered]; exact Nat.le_max_right ..
          exact Nat.le_trans height (Nat.mul_le_mul_right _ (nextHeight.bounds
            (s:=park g s m e false why) bound).1)
        cases why with
        | work grant =>
          have ⟨large,expired⟩ := ok.2.2 rfl
          exact growWork grant large (Retry.timed funded (expired hit)) rfl
        | literal attempt =>
          obtain ⟨first,eq,need⟩ := ok.2
          apply growWork s.clock.quantum (Nat.le_refl _) _ rfl
          exact Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul first).mp (by omega)) (need hit)
        | height arity rest =>
          obtain ⟨_,_,_,short⟩ := ok.2
          have ⟨pos,next⟩ := double (Nat.le_refl h.maximum) height
            (Nat.le_refl s.height) (by omega)
          exact ⟨by omega,_,rfl,w,d-1,by omega,Nat.le_trans time
            (Nat.mul_le_mul_right _ (Nat.le_max_right ..)),by simpa [nextHeight,park,raised] using next⟩
      exact .inl (live.outside ok.1.size hit)
  · refine .inr ⟨pos,_,rfl,ready.mono ?_ (nextHeight.monotone safe.bounded)⟩
    simp [saved, Nat.le_max_left]

private theorem Safe.more (safe : Safe g h s k) :
    0 < left g s.toWitness k := by
  unfold left
  rcases safe.next with live|⟨pos,_⟩
  · have := live.positive
    omega
  have := Nat.mul_pos pos (Nat.two_pow_pos g.depth)
  omega

private theorem Safe.retry (safe : Safe g h s k) (empty : s.watch.active = [])
    {next : Nat} (saved : s.clock.retry = some next) :
    0 < k ∧ Safe g h (restart h s next) (k-1) := by
  rcases safe.next with live|⟨pos,q,eq,fit⟩
  · have := live.positive
    simp [empty,remaining,visits] at this
  rw [saved] at eq
  cases eq
  exact ⟨pos,safe.retained,(nextHeight.bounds safe.bounded).2,fit,.inl safe.retained⟩

private theorem enough (safe : Safe g h s k)
    (paid : left g s.toWitness k * g.perProbe ≤ s.budget) :
    g.perProbe ≤ s.budget :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ safe.more) paid

private theorem invariant (funded : limit g h * g.perProbe ≤ fuel)
    (run : Run g h fuel probe s n r) :
    ∃ k, Safe g h s k ∧ k+r = g.rounds+h.rounds ∧ n + left g s.toWitness k ≤ limit g h ∧
      left g s.toWitness k * g.perProbe ≤ s.budget := by
  induction run with
  | start =>
    have bound : left g (start g h fuel).toWitness (g.rounds+h.rounds) ≤ limit g h := by
      rw [left,limit,Nat.succ_mul (g.rounds+h.rounds)]
      have := Witness.maximum g.depth (start g h fuel).watch.active
      rw [show (start g h fuel).credit = false from rfl]
      simp; omega
    exact ⟨g.rounds+h.rounds,⟨Witness.initial_live g,h.bounded,⟨g.rounds,h.rounds,rfl,
      g.growth,h.growth⟩,.inl (Witness.initial_live g)⟩,rfl,by simpa using bound,
      Nat.le_trans (Nat.mul_le_mul_right _ bound) funded⟩
  | @reject _ _ _ _ _ e _ _ ok miss ih =>
    obtain ⟨k,safe,round,used,paid⟩ := ih
    exact ⟨k,safe.reject ok miss,round,Witness.spend ok.1 rfl (.inl rfl) rfl used paid⟩
  | pause _ _ ok ih =>
    obtain ⟨k,safe,round,used,paid⟩ := ih
    exact ⟨k,safe.pause (Nat.le_trans g.cap (enough safe paid)) ok,round,
      Witness.spend ok.1 rfl (.inr rfl) rfl used paid⟩
  | @retry s n r next _ empty saved ih =>
    obtain ⟨k,safe,round,used,paid⟩ := ih
    obtain ⟨pos,again⟩ := safe.retry empty saved
    have le : left g (restart h s next).toWitness (k-1) ≤ left g s.toWitness k := by
      have bound := Witness.maximum g.depth (restart h s next).watch.active
      have shift := Nat.succ_mul (k-1) (2^g.depth)
      rw [Nat.succ_eq_add_one,Nat.sub_add_cancel pos] at shift
      unfold left
      rw [show (restart h s next).credit = false from rfl]
      simp; omega
    exact ⟨k-1,again,by omega,by omega,Nat.le_trans (Nat.mul_le_mul_right _ le) paid⟩

theorem progress (funded : limit g h * g.perProbe ≤ fuel)
    (run : Run g h fuel probe s n r) :
    Resident g s.watch.persistent ∧ n < limit g h ∧ r ≤ g.rounds+h.rounds ∧
    g.perProbe ≤ s.budget ∧
    (s.watch.active = [] → ∃ next, s.clock.retry = some next) ∧
    (r = g.rounds+h.rounds → Resident g s.watch.active) := by
  obtain ⟨k,safe,round,used,paid⟩ := invariant funded run
  have pos := safe.more
  refine ⟨safe.retained,by omega,by omega,enough safe paid,?_,?_⟩
  · intro empty
    rcases safe.next with live|⟨_,q,saved,_⟩
    · have := live.positive
      simp [empty,remaining,visits] at this
    exact ⟨q,saved⟩
  · intro last
    rcases safe.next with live|⟨positive,_⟩
    · exact live
    omega

-- No park consumes the selected interval permanently. Even without
-- sufficient funding, refusal at a prefix cannot mean exhaustion.
theorem retained (run : Run g h fuel probe s n r) :
    Resident g s.watch.persistent ∧ ∀ prior ∈ s.done, prior.answer = none := by
  induction run with
  | start => exact ⟨Witness.initial_live g,by simp [start,Witness.start,Retry.initial]⟩
  | @reject _ _ _ _ _ e _ _ ok miss ih =>
    have skip : ¬ touches g e := by
      intro hit
      have := ok.2.2.1 hit
      simp [miss] at this
    refine ⟨ih.1.outside ok.1.size skip,?_⟩
    simp only [finish,Witness.finish,Retry.finish,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨ih.2,miss⟩
  | pause _ _ _ ih | retry _ _ _ ih => exact ih

-- The reserve is not spent. Each probe, bonus or ordinary, consumes
-- at least one actual step, and a restart does not charge the caller.
theorem accounting (funded : limit g h * g.perProbe ≤ fuel)
    (run : Run g h fuel probe s n r) :
    n + s.budget ≤ fuel ∧ fuel ≤ n * g.perProbe + s.budget := by
  have step {v : State α} {i j : Nat} {meter : Meter}
      (before : Run g h fuel probe v i j)
      (paid : Retry.Paid v.budget g.perProbe meter)
      (bounds : i + v.budget ≤ fuel ∧ fuel ≤ i*g.perProbe + v.budget) :
      i+1 + (v.budget - Retry.charge v.budget meter) ≤ fuel ∧
        fuel ≤ (i+1)*g.perProbe + (v.budget - Retry.charge v.budget meter) := by
    have room := (progress funded before).2.2.2.1
    have upper := paid.limited
    have lower : 1 ≤ Retry.charge v.budget meter := Nat.le_max_left ..
    rw [Nat.succ_mul]
    omega
  induction run with
  | start => simp [start,Witness.start,Retry.initial]
  | reject p _ ok _ ih => exact step p ok.1.paid ih
  | pause p _ ok ih => exact step p ok.1.paid ih
  | retry _ _ _ ih => exact ih

-- The caller supplies the correspondence of the recorded split, height,
-- meter and interval with one attempt at the unchanged maximum grammar.
-- No assumption is made about an answer on a disjoint divergent branch.
def Responsive (g : Goal α) (h : Schedule) (fuel : Nat) (probe : State α → Reply α) :=
  ∀ s n r, Run g h fuel probe s n r → s.watch.active ≠ [] →
    g.perProbe ≤ s.budget → Legal g h s (probe s)

theorem refusal (run : Run g h fuel probe s n r) (active : s.watch.active ≠ [])
    (stop : s.budget < g.perProbe ∨ probe s = .refuse) :
    0 < remaining g.depth s.watch.persistent ∧
      (fuel < limit g h * g.perProbe ∨ ¬ Responsive g h fuel probe) := by
  refine ⟨(retained run).1.positive,?_⟩
  rcases Nat.lt_or_ge fuel (limit g h * g.perProbe) with short|funded
  · exact .inl short
  right
  intro responsive
  have paid := (progress funded run).2.2.2.1
  have ok := responsive s n r run active paid
  rw [stop.resolve_left (Nat.not_lt.mpr paid)] at ok
  exact ok

theorem first_answer (funded : limit g h * g.perProbe ≤ fuel)
    (responds : Responsive g h fuel probe) :
    ∃ s n r bonus m e a, Run g h fuel probe s n r ∧ n+1 ≤ limit g h ∧ r ≤ g.rounds+h.rounds ∧
      probe s = .terminal bonus m e ∧ e.answer = some a ∧ g.checked a ∧
      Retry.charge s.budget m ≤ s.budget ∧ ∀ prior ∈ s.done, prior.answer = none := by
  suffices go : ∀ j s n r, Run g h fuel probe s n r →
      limit g h + (g.rounds+h.rounds) ≤ n + r + j →
      ∃ s n r bonus m e a, Run g h fuel probe s n r ∧ n+1 ≤ limit g h ∧ r ≤ g.rounds+h.rounds ∧
        probe s = .terminal bonus m e ∧ e.answer = some a ∧ g.checked a ∧
        Retry.charge s.budget m ≤ s.budget ∧ ∀ prior ∈ s.done, prior.answer = none from
    go (limit g h + (g.rounds+h.rounds)) _ _ _ .start (by omega)
  intro j
  induction j with
  | zero =>
    intro s n r run bound
    obtain ⟨_,_,_,_⟩ := progress funded run
    omega
  | succ j ih =>
    intro s n r run bound
    obtain ⟨_,lt,le,paid,again,_⟩ := progress funded run
    by_cases empty : s.watch.active = []
    · obtain ⟨next,saved⟩ := again empty
      exact ih _ _ _ (.retry run empty saved) (by omega)
    have reply := responds s n r run empty paid
    cases out : probe s with
    | refuse => rw [out] at reply; contradiction
    | park bonus m e why =>
      rw [out] at reply
      exact ih _ _ _ (.pause run out reply) (by omega)
    | terminal bonus m e =>
      rw [out] at reply
      cases hit : e.answer with
      | none => exact ih _ _ _ (.reject run out reply hit) (by omega)
      | some a =>
        exact ⟨s,n,r,bonus,m,e,a,run,lt,le,out,hit,reply.2.1 _ hit,
          Nat.le_trans reply.1.paid.limited paid,(retained run).2⟩

theorem ordinary_first (funded : 2 * ((g.rounds+6+1) * 2^g.depth) * g.perProbe ≤ fuel)
    (responds : Responsive g ordinary fuel probe) :
    ∃ s n r bonus m e a, Run g ordinary fuel probe s n r ∧
      n+1 ≤ 2 * ((g.rounds+6+1) * 2^g.depth) ∧ r ≤ g.rounds+6 ∧
      probe s = .terminal bonus m e ∧ e.answer = some a ∧ g.checked a ∧
      Retry.charge s.budget m ≤ s.budget ∧ ∀ prior ∈ s.done, prior.answer = none :=
  first_answer (g:=g) (h:=ordinary) funded responds

#print axioms progress
#print axioms retained
#print axioms accounting
#print axioms refusal
#print axioms first_answer
#print axioms ordinary_first
end No.RangeBound.Height

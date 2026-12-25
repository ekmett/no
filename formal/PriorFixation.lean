import WireOpening
import FreshDraw

/- Classical finite tapes for the disclosed integer opening. All reads,
   including the verifier's, belong to the same history. Only the digest
   oracle needs a conditional sampling law for this result. Real hash
   security and correspondence with the Rust calls remain external. -/
namespace No.PriorFixation
open Classical Encoding FreshDraw

abbrev Pin := { bs : Bytes // bs.length = 32 }
abbrev Counter := Fin (256^4)

def projection (pin : Pin) (i : Counter) : Bytes :=
  "No/projection/254/v1".toUTF8.data.toList ++ (pin.val ++ little 4 i.val)

theorem distinct {pin pin' : Pin} {i j : Counter}
    (eq : projection pin i = projection pin' j) : pin = pin' ∧ i = j := by
  obtain ⟨pins,ctrs⟩ := List.append_inj (List.append_inj_right eq rfl)
    (pin.property.trans pin'.property.symm)
  have same := congrArg decode ctrs
  rw [roundtrip i.isLt,roundtrip j.isLt] at same
  exact ⟨Subtype.ext pins,Fin.ext same⟩

theorem separate {p : Record.Plan} (r : WireOpening.Bounded p) (pin : Pin) (i : Counter) :
    r.bytes ≠ projection pin i := by
  intro eq
  have tags := congrArg (fun bs : Bytes => bs[3]?) eq
  change some (105 : UInt8) = some (112 : UInt8) at tags
  contradiction

-- The oracle addresses distinguish BLAKE3 and SHAKE256. Digest inputs
-- include arbitrary byte strings, even ones that never decode. The
-- projection domain includes *all* u32 counters, in any query order.
inductive Query where
  | digest (m : Bytes)
  | candidate (pin : Pin) (i : Counter)

-- Instantiate the abstract interface with two byte-addressed oracles.
-- SHAKE responses represent the first 32 output bytes.
def oracles {Ω : Type} (blake shake : Bytes → Ω → Pin) : Query → Ω → Pin
  | .digest m => blake m
  | .candidate pin i => shake (projection pin i)

-- Newest first, so the chronological prefix before a query is its tail.
abbrev History := List (Query × Pin)

def Requested (h : History) (pin : Pin) :=
  ∃ i a, (Query.candidate pin i,a) ∈ h

def First (h : History) (pin : Pin) (prior : History) :=
  (∃ later i a, h = later ++ (Query.candidate pin i,a) :: prior) ∧ ¬Requested prior pin

theorem first {h : History} {pin : Pin} (asked : Requested h pin) :
    ∃ prior, First h pin prior := by
  induction h with
  | nil => simp [Requested] at asked
  | cons e h ih =>
    by_cases earlier : Requested h pin
    · obtain ⟨prior,⟨later,i,a,eq⟩,none⟩ := ih earlier
      exact ⟨prior,⟨e::later,i,a,congrArg (e :: ·) eq⟩,none⟩
    · obtain ⟨i,a,mem⟩ := asked
      obtain rfl | old := List.mem_cons.mp mem
      · exact ⟨h,⟨[],i,a,rfl⟩,earlier⟩
      · exact False.elim (earlier ⟨i,a,old⟩)

-- The verifier checks the declared public plan hash and recomputes
-- the pin on the expanded bytes of a bounded opening. No claim that a
-- plan hash identifies the plan is needed or derived.
def Matches {p : Record.Plan} (h : History) (publicHash pin : Pin)
    (r : WireOpening.Bounded p) :=
  r.planHash = publicHash.val ∧ (Query.digest r.bytes,pin) ∈ h

def Fixed (h : History) :=
  ∀ pin prior, First h pin prior →
    ∀ (p : Record.Plan) (publicHash : Pin) (r : WireOpening.Bounded p),
      Matches h publicHash pin r →
      (Query.digest r.bytes,pin) ∈ prior ∧
      (∀ m, (Query.digest m,pin) ∈ h → m = r.bytes) ∧
      ∀ b : WireOpening.Bounded p, Matches prior publicHash pin b →
        b.nonce = r.nonce ∧ b.words = r.words ∧ b.inputs = r.inputs

-- Maintain uniqueness for queried messages only and chronological
-- availability at *every* candidate request, including repeated reads.
structure Safe (h : History) : Prop where
  unique : ∀ {m n pin}, (Query.digest m,pin) ∈ h → (Query.digest n,pin) ∈ h → m = n
  prior : ∀ {later before : History} {pin i a m},
    h = later ++ (Query.candidate pin i,a) :: before →
    (Query.digest m,pin) ∈ h → (Query.digest m,pin) ∈ before

theorem Safe.fixed {h} (safe : Safe h) : Fixed h := by
  rintro pin prior ⟨⟨later,i,a,eq⟩,_⟩ p publicHash r ⟨declared,opened⟩
  refine ⟨safe.prior eq opened,fun _ hm => safe.unique hm opened,?_⟩
  rintro b ⟨same,found⟩
  apply WireOpening.Bounded.unique (same.trans declared.symm)
  apply safe.unique _ opened
  rw [eq]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ found)

private def target : Query × Pin → Pin
  | (.digest _,a) => a
  | (.candidate pin _,_) => pin

private def Covers (h : History) (targets : List Pin) :=
  ∀ e ∈ h, target e ∈ targets

private theorem Safe.push {h e} (safe : Safe h)
    (ok : ∀ m pin, e = (Query.digest m,pin) →
      e ∈ h ∨ ∀ old ∈ h, target old ≠ pin) :
    Safe (e::h) := by
  have back {m pin} (mem : (Query.digest m,pin) ∈ e::h)
      {old} (seen : old ∈ h) (same : target old = pin) :
      (Query.digest m,pin) ∈ h := by
    obtain eq | hit := List.mem_cons.mp mem
    · exact eq.symm ▸ (ok m pin eq.symm).resolve_right (fun f => f old seen same)
    · exact hit
  constructor
  · intro m n pin left right
    rcases List.mem_cons.mp left with eq|old
    · rcases List.mem_cons.mp right with eq'|old'
      · exact (Query.digest.inj (Prod.mk.inj (eq.trans eq'.symm)).1)
      · exact safe.unique (back left old' rfl) old'
    · exact safe.unique old (back right old rfl)
  · intro later before pin i a m eq mem
    cases later with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      simpa using mem
    | cons x xs =>
      have tail := (List.cons.inj eq).2
      apply safe.prior tail
      have seen : (Query.candidate pin i,a) ∈ h := by rw [tail]; simp
      exact back mem seen rfl

variable {Ω : Type}

-- A split permits side information and other adaptive choices, provided
-- the conditional freshness law still holds at each new digest request.
-- D and C count remaining *distinct addresses* of each kind. A replay
-- copies the old answer and takes a new place in the ordered log.
inductive Run (oracle : Query → Ω → Pin) (log : Ω → History) :
    List Ω → History → Nat → Nat → Prop where
  | done {s h d c} (finish : ∀ ω ∈ s, log ω = h) :
      Run oracle log s h d c
  | split {s l r h d c} (all : s.Perm (l ++ r))
      (left : Run oracle log l h d c) (right : Run oracle log r h d c) :
      Run oracle log s h d c
  | replay {s h d c q a} (seen : (q,a) ∈ h)
      (next : Run oracle log s ((q,a)::h) d c) :
      Run oracle log s h d c
  | candidate {s h d c pin i} (new : ∀ a, (Query.candidate pin i,a) ∉ h)
      (next : ∀ a, Run oracle log (s.filter fun ω => decide (oracle (.candidate pin i) ω = a))
        ((.candidate pin i,a)::h) d c) :
      Run oracle log s h d (c+1)
  | digest {s h d c m} (new : ∀ a, (Query.digest m,a) ∉ h)
      (law : Fresh s (oracle (.digest m)) (2^256))
      (next : ∀ a, Run oracle log (s.filter fun ω => decide (oracle (.digest m) ω = a))
        ((.digest m,a)::h) d c) :
      Run oracle log s h (d+1) c

variable {oracle : Query → Ω → Pin} {log : Ω → History}
  {s : List Ω} {h : History} {d c : Nat}

private theorem Run.consistent (game : Run oracle log s h d c)
    (past : ∀ ω ∈ s, ∀ e ∈ h, oracle e.1 ω = e.2) :
    ∀ ω ∈ s, ∀ e ∈ log ω, oracle e.1 ω = e.2 := by
  induction game with
  | done finish =>
    intro ω mem
    rw [finish ω mem]
    exact past ω mem
  | split all _ _ l r =>
    intro ω mem
    rcases List.mem_append.mp (all.mem_iff.mp mem) with hl|hr
    · exact l (fun x hx => past x (all.mem_iff.mpr (List.mem_append_left _ hx))) ω hl
    · exact r (fun x hx => past x (all.mem_iff.mpr (List.mem_append_right _ hx))) ω hr
  | replay seen _ ih =>
    apply ih
    intro ω mem e he
    rcases List.mem_cons.mp he with rfl|old
    · exact past ω mem _ seen
    · exact past ω mem _ old
  | candidate _ _ ih | digest _ _ _ ih =>
    intro ω mem
    apply ih _ _ ω (List.mem_filter.mpr ⟨mem,decide_eq_true rfl⟩)
    intro v hv e he
    obtain ⟨hmem,eq⟩ := List.mem_filter.mp hv
    rcases List.mem_cons.mp he with rfl|old
    · exact of_decide_eq_true eq
    · exact past v hmem _ old

theorem Run.answers (game : Run oracle log s [] d c) {ω} (mem : ω ∈ s)
    {q a} (read : (q,a) ∈ log ω) : oracle q ω = a :=
  game.consistent (by simp) ω mem _ read

-- A function only of public data and the chronological prefix. Classical
-- choice is sufficient here. This is not a decoder or a knowledge claim.
noncomputable def recover (p : Record.Plan) (publicHash pin : Pin) (prior : History) :
    Option (WireOpening.Bounded p) :=
  if ok : ∃ b : WireOpening.Bounded p, Matches prior publicHash pin b then
    some ok.choose
  else none

/-- The verifier discloses a prepared record, reads its digest and
    compares it with the pin. On a fixed history the whole record,
    including its preparation proof, agrees with the earlier choice. -/
theorem Run.disclosed (game : Run oracle log s [] d c) {ω} (mem : ω ∈ s)
    (fixed : Fixed (log ω)) {p : Record.Plan} {publicHash pin : Pin}
    (r : WireOpening.Bounded p) (declared : r.planHash = publicHash.val)
    (read : ∃ a, (Query.digest r.bytes,a) ∈ log ω)
    (check : oracle (.digest r.bytes) ω = pin) (asked : Requested (log ω) pin) :
    ∃ prior, First (log ω) pin prior ∧ recover p publicHash pin prior = some r := by
  obtain ⟨a,seen⟩ := read
  have eq := (game.answers mem seen).symm.trans check
  subst a
  obtain ⟨prior,start⟩ := first asked
  obtain ⟨old,_,unique⟩ := fixed pin prior start p publicHash r ⟨declared,seen⟩
  refine ⟨prior,start,?_⟩
  have ok : ∃ b : WireOpening.Bounded p, Matches prior publicHash pin b :=
    ⟨r,declared,old⟩
  rw [recover,dif_pos ok]
  apply congrArg some
  generalize hb : ok.choose = b
  have same : Matches prior publicHash pin b := hb ▸ ok.choose_spec
  obtain ⟨nonce,words,inputs⟩ := unique b same
  have plan := same.1.trans declared.symm
  have limbs : b.limbs = r.limbs := by have := b.width; have := r.width; omega
  cases b
  cases r
  simp_all only

private abbrev Paid (fail : Ω → Prop) := Account fail (Charge (2^256))

theorem partitionAnswers {s : List Ω} {fail : Ω → Prop} {k : Nat} (read : Ω → Pin)
    (each : ∀ a, Paid fail (s.filter fun ω => decide (read ω = a)) k) :
    Paid fail s k := by
  by_cases empty : s = []
  · exact .stop (by simp [empty])
  obtain ⟨ω,hm⟩ := List.exists_mem_of_ne_nil s empty
  let a := read ω
  let p := fun v => decide (read v = a)
  have smaller : (s.filter fun v => !p v).length < s.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨ω,hm,by simp [p,a]⟩
  apply Account.split (List.filter_append_perm p s).symm (each a)
  apply partitionAnswers read
  intro b
  by_cases eq : b = a
  · subst b
    apply Account.stop
    simp [p]
  · have same : (s.filter fun v => !p v).filter (fun ω => decide (read ω = b)) =
        s.filter (fun ω => decide (read ω = b)) := by
      rw [List.filter_filter]
      congr 1
      funext v
      by_cases hit : read v = b <;> simp [p,hit,eq]
    rw [same]
    exact each b
termination_by s.length
decreasing_by exact smaller

-- The event paid for at a new digest is membership in the list of
-- prior new digest answers and prior candidate pins, with multiplicity.
theorem targetsCost {read : Ω → Pin} (law : Fresh s read (2^256)) (targets : List Pin) :
    2^256 * Distance.count s (fun ω => read ω ∈ targets) ≤ targets.length * s.length := by
  induction targets with
  | nil => rw [Distance.count_zero (by simp),Nat.mul_zero]; exact Nat.zero_le _
  | cons a as ih =>
    simp only [List.mem_cons]
    rw [List.length_cons,Nat.succ_mul as.length,Nat.add_comm (as.length * s.length)]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Distance.union s))
    rw [Nat.mul_add]
    exact Nat.add_le_add (law a) ih

-- n targets have already been recorded. Reserve room for all c
-- remaining candidate addresses before any of the d remaining digests.
private def budget (n d c : Nat) := d*(n+c) + d*(d-1)/2

private theorem pay (n d c : Nat) :
    budget n (d+1) c = (n+c) + budget (n+1) d c := by
  have tri : (d+1)*d = d*(d-1)+2*d := by
    cases d with
    | zero => rfl
    | succ d =>
      simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_succ]
      omega
  simp only [budget,Nat.add_sub_cancel,tri,Nat.succ_mul,Nat.mul_add,Nat.mul_one]
  omega

private theorem Run.account (game : Run oracle log s h d c)
    {targets : List Pin} (covered : Covers h targets) (safe : Safe h) :
    Paid (fun ω => ¬Safe (log ω)) s (budget targets.length d c) := by
  induction game generalizing targets with
  | done finish =>
    apply Account.stop
    intro ω mem
    rw [finish ω mem]
    exact not_not.mpr safe
  | split all _ _ l r => exact .split all (l covered safe) (r covered safe)
  | replay seen _ ih =>
    apply ih _ (safe.push fun _ _ _ => .inl seen)
    intro e he
    rcases List.mem_cons.mp he with rfl|old
    · exact covered _ seen
    · exact covered _ old
  | @candidate s h d c pin i _ _ ih =>
    have same : budget targets.length d (c+1) = budget (pin::targets).length d c := by
      simp [budget,Nat.add_assoc,Nat.add_comm]
    rw [same]
    apply partitionAnswers (oracle (.candidate pin i))
    intro a
    apply ih a _ (safe.push fun _ _ eq => by cases eq)
    intro e he
    rcases List.mem_cons.mp he with rfl|old
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (covered _ old)
  | @digest s h d c m _ law _ ih =>
    let read := oracle (.digest m)
    generalize hit_def : (fun ω => read ω ∈ targets) = hit
    rw [pay]
    apply Account.fresh (event:=hit)
    · refine ⟨targets.length,2^256,Nat.two_pow_pos _,?_,
        by rw [← hit_def]; exact targetsCost law targets⟩
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    apply partitionAnswers read
    intro a
    by_cases bad : a ∈ targets
    · apply Account.stop
      intro ω mem
      obtain ⟨mem,eq⟩ := List.mem_filter.mp mem
      have ok := of_decide_eq_true (List.mem_filter.mp mem).2
      rw [← hit_def] at ok
      exact False.elim (ok (show read ω ∈ targets from (of_decide_eq_true eq).symm ▸ bad))
    · have same : (s.filter fun ω => decide (¬hit ω)).filter (fun ω => decide (read ω = a)) =
          s.filter (fun ω => decide (read ω = a)) := by
        rw [List.filter_filter]
        congr 1
        funext ω
        by_cases eq : read ω = a <;> simp [← hit_def,eq,bad]
      rw [same]
      apply ih a (targets:=a::targets)
      · intro e he
        rcases List.mem_cons.mp he with rfl|old
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (covered _ old)
      · apply safe.push
        rintro _ _ eq
        cases eq
        exact .inr fun old mem same => bad (same ▸ covered old mem)

theorem coverage {D C} (game : Run oracle log s [] D C) :
    Account (fun ω => ¬Safe (log ω)) (Charge (2^256)) s (D*C + D*(D-1)/2) := by
  simpa only [budget,List.length_nil,Nat.zero_add] using
    game.account (targets:=[]) (by simp [Covers]) (by constructor <;> simp)

/-- The union bound includes both earlier digest outputs and pins used
    for candidate reads before the corresponding digest query. D and C
    are path budgets fixed before the experiment, counting verifier work.
    There is no conditioning on successful sampling or acceptance. -/
theorem bound {D C} (game : Run oracle log s [] D C) :
    2^256 * Distance.count s (fun ω => ¬Fixed (log ω)) ≤
      (D*C + D*(D-1)/2) * s.length := by
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono fun _ _ no safe =>
    no (Safe.fixed safe))) (Account.mixed (coverage game))

#print axioms distinct
#print axioms separate
#print axioms first
#print axioms Run.answers
#print axioms Safe.fixed
#print axioms Run.disclosed
#print axioms coverage
#print axioms bound
end No.PriorFixation

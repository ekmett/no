import NativeHeader
import NativeRaw

/- Conditional completeness after field selection. Keep the first
   failed sampling request on the experiment tape. A failed candidate
   search is a separate event with no assumed density of primes. -/
namespace No.HonestRate
open Classical NativeProjection NativeFri Encoding PrimeField LinkedComplete Distance
open ResidualSweep (Mode)
open WireOpening (Bounded)
open NativeRaw (part member)

variable {Ω : Type} {p : Record.Plan} {m : Mode} {s : Selection}
    {r : Bounded p} {suite : Ω → Suite} {pool : List Ω}

-- The entire strategy, including its response to each possible tuple
-- of mixture weights, is chosen independently of the hash oracle.
abbrev Branch (s : Selection) (n : Nat) :=
  (v : Field s → Field s) × CausalFri.Strategy (Field s) n v

structure Guide (s : Selection) (m : Mode) (p : Record.Plan) where
  trace : Field s → Air.Row (Field s)
  shift : Field s
  branch : Field s → List (Field s) → Branch s (rounds (used m p))

def Correct (r : Bounded p) (ad : Guide s m p) :=
  let k := used m p
  let n := size k
  let g := generator s k
  Trace s m r ad.trace ∧ cosetShift s.field (4*n) = some ad.shift ∧
  ∀ u ws, (∀ x ∈ CausalFri.extension n g ad.shift, x ≠ u) → ws.length = 15 →
    let b := ad.branch u ws
    (∀ x ∈ CausalFri.extension n g ad.shift, b.1 x =
      Batch.sum (Extraction.quotient n ad.trace) (CausalFri.terms n u ad.trace ws) x) ∧
    CausalFri.Runs s.passed n (rounds k) g ad.shift u ad.trace ws b.1 b.2

-- Unused at inadmissible outside points and weight lists.
private def zero (s : Selection) : (n : Nat) → CausalFri.Strategy (Field s) n (fun _ => 0)
  | 0 => .last 0
  | n+1 => .step _ (fun _ _ => 0) (by intro b x _; unfold Fri.pair; grind) (fun _ => zero s n)

theorem prepare {source : String} (parsed : TextRecord.decodePlan source = some p)
    (ok : Record.check p r.inputs = true) (s : Selection) (m : Mode) :
    ∃ ad : Guide s m p, Correct r ad := by
  let k := used m p
  let n := size k
  let g := generator s k
  obtain ⟨fits,small,_⟩ := FriSize.layout parsed m
  have cap : n ≤ 2^15 := Nat.le_trans small (by decide)
  obtain ⟨a,honest⟩ := trace s ok fits cap
  have lo : 2 ≤ n := Nat.le_max_left _ _
  obtain ⟨z,shift⟩ := NativeHeader.shift_exists s (d := 4*n) (by omega) (by omega)
  obtain ⟨nz,disjoint⟩ := shifted (k:=k) cap shift
  obtain ⟨shape,hi,rate,_⟩ := dimensions k cap
  have cert : g^(2*n) = -1 := by
    rw [show 2*n = 2^(rounds k) from rate.symm]
    exact checked_radix s.passed hi
  have valid : Air.Valid ((Coset.points n (g^4) 1).map a) := by
    rw [show g^4 = radix s.passed (depth k) from radix_four s k hi]
    exact honest.valid
  have pick (u : Field s) (ws : List (Field s)) :
      ∃ b : Branch s (rounds k), (∀ x ∈ CausalFri.extension n g z, x ≠ u) → ws.length = 15 →
        (∀ x ∈ CausalFri.extension n g z, b.1 x =
          Batch.sum (Extraction.quotient n a) (CausalFri.terms n u a ws) x) ∧
        CausalFri.Runs s.passed n (rounds k) g z u a ws b.1 b.2 := by
    by_cases good : (∀ x ∈ CausalFri.extension n g z, x ≠ u) ∧ ws.length = 15
    · obtain ⟨v,same,plan,works⟩ := CausalFri.complete (tested := s.passed) shape cert nz
        disjoint honest.degree valid good.1 good.2 rate
      exact ⟨⟨v,plan⟩,fun _ _ => ⟨same,works⟩⟩
    exact ⟨⟨_,zero s _⟩,fun a b => absurd ⟨a,b⟩ good⟩
  exact ⟨⟨a,z,fun u ws => (pick u ws).choose⟩,honest,shift,fun u ws => (pick u ws).choose_spec⟩

-- Record exactly the attempted addresses, including the request that
-- exhausted its budget. No request is logged after that failure.
def mixCalls (h : Suite) (M : Modulus) (msg : Nat → Bytes) : List Nat → List Bytes
  | [] => []
  | i :: is => msg i :: match challenge h 256 M (msg i) with
    | .error _ => []
    | .ok _ => mixCalls h M msg is

def foldCalls {M : Modulus} (h : Suite) (d : HonestFri.Hashes (Residue M))
    (g z : Residue M) (msg : Bytes) :
    {n : Nat} → {v : Residue M → Residue M} → CausalFri.Strategy (Residue M) n v → List Bytes
  | _, _, .last _ => []
  | n+1, _, .step v _ _ more =>
    let digest := HonestFri.root (d.scalar (n+2)) (HonestFri.atIndex g z v) (n+2)
    let next := msg ++ digest
    next :: match challenge h 256 M next with
      | .error _ => []
      | .ok b => foldCalls h d (g*g) (z*z) (next ++ CausalFri.emit M b) (more b)

def Failed (h : Suite) (M : Modulus) (msg : Bytes) :=
  ∃ e, challenge h 256 M msg = .error e

private theorem mix_log (h : Suite) (M : Modulus) (msg : Nat → Bytes) (is : List Nat) :
    let log := mixCalls h M msg is
    log.length ≤ is.length ∧ ((∃ m ∈ log, Failed h M m) ∨
      ∃ ws, is.mapM (fun i => challenge h 256 M (msg i)) = .ok ws) := by
  induction is with
  | nil => exact ⟨Nat.le_refl _,.inr ⟨[],rfl⟩⟩
  | cons i is ih =>
    simp only [mixCalls,List.length_cons,List.mapM_cons]
    cases eq : challenge h 256 M (msg i) with
    | error e => exact ⟨Nat.succ_le_succ (Nat.zero_le _),.inl ⟨_,List.mem_cons_self,e,eq⟩⟩
    | ok b =>
      refine ⟨Nat.succ_le_succ ih.1,?_⟩
      rcases ih.2 with ⟨m,hit,fail⟩|⟨ws,read⟩
      · exact .inl ⟨m,List.mem_cons_of_mem _ hit,fail⟩
      · rw [read]
        exact .inr ⟨b::ws,rfl⟩

private theorem fold_log {n : Nat} {M : Modulus} (h : Suite)
    (d : HonestFri.Hashes (Residue M)) (g z : Residue M) (msg : Bytes)
    {v : Residue M → Residue M} (plan : CausalFri.Strategy (Residue M) n v) :
    let log := foldCalls h d g z msg plan
    log.length ≤ n ∧ ((∃ m ∈ log, Failed h M m) ∨
      ∃ t final, CausalFri.play h 256 d g z msg plan = .ok (t,final)) := by
  induction plan generalizing g z msg with
  | last c => exact ⟨Nat.le_refl _,.inr ⟨.constant c,msg,rfl⟩⟩
  | @step n v next fold more ih =>
    let addr := msg ++ HonestFri.root (d.scalar (n+2)) (HonestFri.atIndex g z v) (n+2)
    simp only [foldCalls,CausalFri.play,List.length_cons]
    cases eq : challenge h 256 M
        (msg ++ HonestFri.root (d.scalar (n+2)) (HonestFri.atIndex g z v) (n+2)) with
    | error e => exact ⟨Nat.succ_le_succ (Nat.zero_le _),.inl ⟨_,List.mem_cons_self,e,eq⟩⟩
    | ok b =>
      have step := ih b (g*g) (z*z) (addr ++ CausalFri.emit M b)
      refine ⟨Nat.succ_le_succ step.1,?_⟩
      rcases step.2 with ⟨m,hit,fail⟩|⟨t,final,read⟩
      · exact .inl ⟨m,List.mem_cons_of_mem _ hit,fail⟩
      · refine .inr ⟨.step v b t,final,?_⟩
        change (CausalFri.play h 256 d (g*g) (z*z) (addr ++ CausalFri.emit M b) (more b) >>= _) = _
        rw [read]
        rfl

def table (r : Bounded p) (ad : Guide s m p) (h : Suite) :=
  tableHeader h m r ad.shift ad.trace

def point (r : Bounded p) (ad : Guide s m p) (h : Suite) :=
  outsidePoint h 256 s.field (pin h r) (table r ad h) ad.shift

def weight (r : Bounded p) (ad : Guide s m p) (h : Suite) (u : Field s) (i : Nat) :=
  (NativeAddress.Address.weight (NativeAddress.scope (pin h r) (table r ad h) ad.shift)
    (NativeAddress.row (ad.trace u)) i).bytes

def calls (r : Bounded p) (ad : Guide s m p) (h : Suite) : List Bytes :=
  match point r ad h with
  | .error _ => []
  | .ok u =>
    mixCalls h s.field (weight r ad h u) (List.range 15) ++
      match mix h 256 s.field (pin h r) (table r ad h) ad.shift (ad.trace u) with
      | .error _ => []
      | .ok ws =>
        foldCalls h (hashes h s m r) (generator s (used m p)) ad.shift
          (start s.field (pin h r) (table r ad h) ad.shift (ad.trace u)) (ad.branch u ws).2

variable {ad : Guide s m p}

def played (r : Bounded p) (ad : Guide s m p) (h : Suite) (u : Field s) (ws : List (Field s)) :=
  CausalFri.play h 256 (hashes h s m r) (generator s (used m p)) ad.shift
    (start s.field (pin h r) (table r ad h) ad.shift (ad.trace u)) (ad.branch u ws).2

def completed (r : Bounded p) (ad : Guide s m p) (h : Suite) :=
  ∃ u ws t final, point r ad h = .ok u ∧
    mix h 256 s.field (pin h r) (table r ad h) ad.shift (ad.trace u) = .ok ws ∧
    played r ad h u ws = .ok (t,final)

theorem reached (r : Bounded p) (ad : Guide s m p) (h : Suite) :
    let log := calls r ad h
    log.length ≤ 15+rounds (used m p) ∧
      ((∃ e, point r ad h = .error e) ∨ (∃ msg ∈ log, Failed h s.field msg) ∨ completed r ad h) := by
  unfold calls
  cases out : point r ad h with
  | error e => exact ⟨Nat.zero_le _,.inl ⟨e,rfl⟩⟩
  | ok u =>
    obtain ⟨len,ready⟩ := mix_log h s.field (weight r ad h u) (List.range 15)
    rw [List.length_range] at len
    dsimp only
    cases mixOk : mix h 256 s.field (pin h r) (table r ad h) ad.shift (ad.trace u) with
    | error e =>
      dsimp only
      refine ⟨by rw [List.append_nil]; omega,.inr (.inl ?_)⟩
      rw [List.append_nil]
      rcases ready with bad|⟨ws,read⟩
      · exact bad
      · change mix h 256 s.field (pin h r) (table r ad h) ad.shift (ad.trace u) = .ok ws at read
        rw [mixOk] at read
        contradiction
    | ok ws =>
      obtain ⟨bound,finished⟩ := fold_log h (hashes h s m r) (generator s (used m p)) ad.shift
        (start s.field (pin h r) (table r ad h) ad.shift (ad.trace u)) (ad.branch u ws).2
      dsimp only
      refine ⟨by rw [List.length_append]; exact Nat.add_le_add len bound,.inr ?_⟩
      rcases finished with ⟨msg,hit,err⟩|⟨t,final,ran⟩
      · exact .inl ⟨_,List.mem_append_right _ hit,err⟩
      exact .inr ⟨u,ws,t,final,out,mixOk,ran⟩

def Honest (source opening : String) (r : Bounded p) (ad : Guide s m p) (h : Suite) :=
  ∃ u ws t final draws, point r ad h = .ok u ∧
    mix h 256 s.field (pin h r) (table r ad h) ad.shift (ad.trace u) = .ok ws ∧
    played r ad h u ws = .ok (t,final) ∧
    BatchBytes.exactRead (BatchBytes.many words 512)
      (h.b3 (final ++ CausalFri.emit s.field (HonestFri.terminal t)) (512*4)) = some draws ∧
    let k := used m p
    let text := NativeHeader.render (header h m r ad.shift ad.trace (ad.branch u ws).1)
    let proof := HonestFri.write (CausalFri.emit s.field) (hashes h s m r)
      (CheckedPaths.picked (rounds k) draws) (generator s k) ad.shift u ad.trace t
    proof.length ≤ 2*1024*1024 ∧ verify h 256 source opening r.nonce (pin h r) m text proof = true

variable {source opening : String}

structure Instance (source opening : String) (r : Bounded p) : Prop where
  parsed : TextRecord.decodePlan source = some p
  spelling : ∃ compact, parseInput opening = some (input r compact)
  active : (ForwardSweep.active .expanded p).isEmpty = false
  valid : Record.check p r.inputs = true

structure Format (source : String) (r : Bounded p) (h : Suite) : Prop where
  plan : r.planHash = NativeProjection.digest h source
  width : ∀ msg, (h.b3 msg 32).length = 32
  stream : ∀ msg, (h.b3 msg (512*4)).length = 512*4

theorem accepts {h : Suite} (instanceOK : Instance source opening r) (format : Format source r h)
    (selected : select h (pin h r) = some s) (good : Correct r ad)
    (done : completed r ad h) : Honest source opening r ad h := by
  obtain ⟨u,ws,t,final,out,mixOk,ran⟩ := done
  obtain ⟨proof,shift,next⟩ := good
  let k := used m p
  let g := generator s k
  let n := size k
  obtain ⟨fits,small,depth⟩ := FriSize.layout instanceOK.parsed m
  have cap : n ≤ 2^15 := Nat.le_trans small (by decide)
  obtain ⟨shape,hi,rate,log⟩ := dimensions k cap
  have cert : g^(2*n) = -1 := by
    rw [show 2*n = 2^(rounds k) from rate.symm]
    exact checked_radix s.passed hi
  obtain ⟨_,away,other⟩ := NativeRetry.eligible out
  change u^(4*n/4) ≠ 1 at away
  rw [show 4*n/4 = n by omega] at away
  have separate : ∀ x ∈ CausalFri.extension n g ad.shift, x ≠ u := by
    intro x hx eq
    subst x
    rw [CausalFri.extension,← Coset.opposite ad.shift cert] at hx
    have power := Coset.constant_power ad.shift cert u hx
    rw [show 2*(2*n) = 4*n by omega] at power
    exact other power
  have works := (next u ws separate (NativeAddress.weights mixOk).1).2
  let head := header h m r ad.shift ad.trace (ad.branch u ws).1
  let text := NativeHeader.render head
  have parsed := NativeHeader.header_text r ad.shift ad.trace (ad.branch u ws).1 fits cap format.width
  have quarter : n = head.size/4 := by change n = 4*n/4; omega
  have len : (pin h r).length = 32 := format.width _
  obtain ⟨draws,nd,decoded,read⟩ := works h 256 (pin h r) text head t final len parsed quarter
    log.symm rfl shift ⟨rfl,rfl⟩ out mixOk ran format.width (format.stream _)
  refine ⟨u,ws,t,final,draws,out,mixOk,ran,decoded,?_,?_⟩
  · have limit : (HonestFri.betas t).length ≤ 15 := by rw [(CausalFri.replay ran).1]; exact depth
    let d := hashes h s m r
    have sizes (k) : HonestFri.Sized (d.scalar k) := NativeHeader.sized format.width _ _ _ _
    have trace : HonestFri.Sized d.trace := NativeHeader.sized format.width _ _ _ _
    have cells (x : Field s) : (CausalFri.emit s.field x).length = 32 := little_length _ _
    have count : (CheckedPaths.picked (rounds k) draws).length = 512 := by
      simp [CheckedPaths.picked,nd]
    exact Nat.le_trans (FriSize.write_size sizes trace cells count g ad.shift u ad.trace t)
      (Nat.le_trans (FriSize.file_ceiling limit) (by decide))
  · obtain ⟨_,spell⟩ := instanceOK.spelling
    have layout : Layout m k head := ⟨rfl,rfl,fits,by unfold rounds at hi; omega,shape⟩
    exact verified instanceOK.parsed spell format.plan instanceOK.active instanceOK.valid len
      selected read layout away proof rfl

-- A raw-block law on an address is required only on the tapes which
-- actually reach it. The slot and address are observed before the
-- response. No test on success of that current response is used.
def prefixKey (r : Bounded p) (ad : Guide s m p) (h : Suite) :=
  (pin h r,(table r ad h).table)

def address (r : Bounded p) (ad : Guide s m p) (suite : Ω → Suite) (j : Nat) (ω : Ω) :=
  (calls r ad (suite ω))[j]?

structure Laws (r : Bounded p) (ad : Guide s m p) (suite : Ω → Suite) (pool : List Ω) : Prop where
  point : ∀ ω ∈ pool, let h := suite ω
    NativeRefusal.Counters suite 256 s.field
      (NativeRefusal.pointMessage s.field (pin h r) (table r ad h) ad.shift)
      (size (used m p)) ad.shift (List.range' 0 128)
      (part pool (fun x => prefixKey r ad (suite x)) (prefixKey r ad h))
  later : ∀ j < 15 + rounds (used m p), ∀ msg,
    let branch := part pool (address r ad suite j) (some msg)
    branch ≠ [] → NativeRefusal.Words suite s.field msg 0 256 branch

private theorem perm_count {l q : List Ω} (perm : l.Perm q) (P : Ω → Prop) :
    count l P = count q P := by
  rw [← filter_count,← filter_count]
  exact (perm.filter _).length_eq

private theorem all_count {P : Ω → Prop} (all : ∀ ω ∈ pool, P ω) :
    count pool P = pool.length := by
  rw [← filter_count,List.filter_eq_self.mpr (by simpa)]

private theorem by_key {A : Type} (key : Ω → A) (defaultKey : A)
    {P Q R : Ω → Prop} {d cost : Nat}
    (each : ∀ a, let branch := part pool key a
      branch ≠ [] → 2^256 * count branch P ≤ d * count branch Q + cost * count branch R) :
    2^256 * count pool P ≤ d * count pool Q + cost * count pool R := by
  have tree := NativeRaw.reveal (s := pool) key defaultKey
    (next := fun branch _ => 2^256 * count branch P ≤ d * count branch Q + cost * count branch R)
    (by dsimp only; rw [count_zero (P:=P) (by simp),Nat.mul_zero]; exact Nat.zero_le _) each
  clear each
  induction tree with
  | answer _ ok => exact ok
  | split perm _ _ left right =>
    rw [perm_count perm P,perm_count perm Q,perm_count perm R,Proximity.count_append,
      Proximity.count_append,Proximity.count_append,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    omega

private theorem rate {A : Type} (key : Ω → A) (defaultKey : A)
    {P : Ω → Prop} {cost : Nat}
    (each : ∀ a, let branch := part pool key a
      branch ≠ [] → 2^256 * count branch P ≤ cost * branch.length) :
    2^256 * count pool P ≤ cost * pool.length := by
  have eq (s : List Ω) : count s (fun _ => True) = s.length := all_count (by simp)
  simpa only [Nat.zero_mul,Nat.zero_add,eq] using
    by_key (pool := pool) (d := 0) (cost := cost) (P := P) (Q := P) (R := fun _ => True) key defaultKey
      (fun a live => by simpa only [Nat.zero_mul,Nat.zero_add,eq] using each a live)

private theorem point_rate (parsed : TextRecord.decodePlan source = some p)
    (width : ∀ ω ∈ pool, ∀ msg, ((suite ω).b3 msg 32).length = 32)
    (law : Laws r ad suite pool) :
    2^256 * count pool (fun ω => ∃ e, point r ad (suite ω) = .error e) ≤ 3 * pool.length := by
  let key := fun ω => prefixKey r ad (suite ω)
  apply rate key ([],[])
  intro pair branch live
  obtain ⟨ω,mem⟩ := List.exists_mem_of_ne_nil _ live
  obtain ⟨hit,rfl⟩ := member.mp mem
  obtain ⟨fits,small,_⟩ := FriSize.layout parsed m
  have cap : size (used m p) ≤ 2^15 := Nat.le_trans small (by decide)
  have head := NativeHeader.header_text r ad.shift ad.trace (fun _ => 0) fits cap (width ω hit)
  have counter := law.point ω hit
  let n := size (used m p)
  have countEq : (header (suite ω) m r ad.shift ad.trace (fun _ => 0)).size/4 = n := by
    change 4*n/4 = n
    omega
  have costs := NativeRefusal.runtime (s:=part pool key (key ω)) (integer:=pin (suite ω) r)
    s.passed head ad.shift (by rw [countEq]; exact counter)
  apply Nat.le_trans _ costs
  apply Nat.mul_le_mul_left
  apply mono
  intro x hx
  have eq := (member.mp hx).2
  obtain ⟨same,tableEq⟩ := Prod.mk.inj eq
  have before : table r ad (suite x) = table r ad (suite ω) := by
    change (table r ad (suite x)).table = (table r ad (suite ω)).table at tableEq
    unfold table tableHeader at *
    exact congrArg (fun root => {blank m (used m p) with table := root}) tableEq
  unfold point
  rw [before,same]
  exact id

def Miss (r : Bounded p) (ad : Guide s m p) (h : Suite) (j : Nat) :=
  ∃ msg, (calls r ad h)[j]? = some msg ∧ Failed h s.field msg

private theorem slot_rate (law : Laws r ad suite pool)
    {j : Nat} (lt : j < 15+rounds (used m p)) :
    2^256 * count pool (fun ω => Miss r ad (suite ω) j) ≤ pool.length := by
  rw [← Nat.one_mul pool.length]
  apply rate (address r ad suite j) none
  intro result branch live
  cases result with
  | none =>
    rw [count_zero (by
      rintro x h ⟨msg,hit,_⟩
      have eq := (member.mp h).2
      exact absurd (hit.symm.trans eq) (by simp)),Nat.mul_zero]
    exact Nat.zero_le _
  | some msg =>
    rw [Nat.one_mul]
    have words := law.later j lt msg live
    apply Nat.le_trans _ (NativeRefusal.any_error s.passed words)
    apply Nat.mul_le_mul_left
    apply mono
    rintro x h ⟨a,hit,fail⟩
    obtain rfl := Option.some.inj (hit.symm.trans (member.mp h).2)
    exact fail

private theorem later_rate (law : Laws r ad suite pool)
    (k : Nat) (le : k ≤ 15 + rounds (used m p)) :
    2^256 * count pool (fun ω => ∃ j < k, Miss r ad (suite ω) j) ≤ k * pool.length := by
  induction k with
  | zero => rw [count_zero (by simp),Nat.mul_zero]; exact Nat.zero_le _
  | succ k ih =>
    specialize ih (by omega)
    have split : count pool (fun ω => ∃ j < k+1, Miss r ad (suite ω) j) ≤
        count pool (fun ω => ∃ j < k, Miss r ad (suite ω) j) +
        count pool (fun ω => Miss r ad (suite ω) k) := by
      apply Nat.le_trans _ (union pool)
      apply mono
      rintro ω _ ⟨j,lt,bad⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|lo
      · exact .inr bad
      · exact .inl ⟨_,lo,bad⟩
    apply Nat.le_trans (Nat.mul_le_mul_left _ split)
    rw [Nat.mul_add,Nat.succ_mul k]
    exact Nat.add_le_add ih (slot_rate law le)

-- Charge 3 units for the outside loop, 15 for the mix, and one for
-- each committed layer. Use the original pool, including all refusals.
theorem selected_rate (instanceOK : Instance source opening r)
    (format : ∀ ω ∈ pool, Format source r (suite ω))
    (selected : ∀ ω ∈ pool, select (suite ω) (pin (suite ω) r) = some s)
    (good : Correct r ad) (law : Laws r ad suite pool) :
    2^256 * count pool (fun ω => ¬Honest source opening r ad (suite ω)) ≤
      (3 + (15 + rounds (used m p))) * pool.length := by
  let k := 15 + rounds (used m p)
  have cover : count pool (fun ω => ¬Honest source opening r ad (suite ω)) ≤
      count pool (fun ω => ∃ e, point r ad (suite ω) = .error e) +
      count pool (fun ω => ∃ j < k, Miss r ad (suite ω) j) := by
    apply Nat.le_trans _ (union pool)
    apply mono
    intro ω hit bad
    obtain ⟨le,rest⟩ := reached r ad (suite ω)
    rcases rest with fail|⟨msg,mem,fail⟩|done
    · exact .inl fail
    · obtain ⟨j,idx⟩ := List.mem_iff_getElem?.mp mem
      have lt := (List.getElem?_eq_some_iff.mp idx).choose
      exact .inr ⟨j,Nat.lt_of_lt_of_le lt le,msg,idx,fail⟩
    exact absurd (accepts instanceOK (format ω hit) (selected ω hit) good done) bad
  apply Nat.le_trans (Nat.mul_le_mul_left _ cover)
  rw [Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add (point_rate instanceOK.parsed (fun ω hit => (format ω hit).width) law)
    (later_rate law _ (Nat.le_refl _))

-- Fix one honest producer per possible certified selection before
-- choosing the pool of tapes or its oracle responses.
abbrev Producer (r : Bounded p) (m : Mode) :=
  (s : Selection) → {ad : Guide s m p // Correct r ad}

noncomputable def producer (instanceOK : Instance source opening r) (m : Mode) :
    Producer r m := fun s => Classical.indefiniteDescription _ (prepare instanceOK.parsed instanceOK.valid s m)

def selection (r : Bounded p) (h : Suite) := select h (pin h r)

def Success (source opening : String) (r : Bounded p) (book : Producer r m) (h : Suite) :=
  ∃ s, selection r h = some s ∧ Honest source opening r (book s).val h

-- Exclude malformed candidate replies here only to identify exactly
-- what the no-selection event means. No distribution on candidates
-- or assumption about the density of certified primes is needed.
private theorem none_before {h : Suite} {root : Bytes}
    (length : ∀ msg, (h.shake msg 32).length = 32)
    {fuel start : Nat} (failed : search (candidate h root) fuel start = none)
    {i : Nat} (lo : start ≤ i) (hi : i < start+fuel) :
    ∃ k a, candidate h root i = some (k,a) ∧ PrimeCheck.test k a = none := by
  induction fuel generalizing start with
  | zero => omega
  | succ n ih =>
    rw [search] at failed
    split at failed
    · rename_i bad
      simp [candidate,length,guard] at bad
    rename_i k a read
    split at failed
    · contradiction
    rename_i test
    by_cases eq : start = i
    · exact ⟨k,a,eq ▸ read,test⟩
    exact ih failed (by omega) (by omega)

theorem no_candidate_pin (root : Bytes) {h : Suite} (length : ∀ msg, (h.shake msg 32).length = 32) :
    select h root = none ↔ ∀ i < limit,
      ∃ k a, candidate h root i = some (k,a) ∧ PrimeCheck.test k a = none := by
  constructor
  · intro fail i lt
    exact none_before length (start:=0) (fuel:=limit) fail (Nat.zero_le _) lt
  intro all
  cases eq : select h root with
  | none => rfl
  | some sel =>
    obtain ⟨lt,read,_⟩ := first (show select h root = some sel from eq)
    obtain ⟨k,a,ans,test⟩ := all sel.counter lt
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ans.symm.trans read))
    rw [sel.passed] at test
    contradiction

theorem no_candidate {h : Suite} (length : ∀ msg, (h.shake msg 32).length = 32) :
    selection r h = none ↔ ∀ i < 100000,
      ∃ k a, candidate h (pin h r) i = some (k,a) ∧ PrimeCheck.test k a = none :=
  no_candidate_pin (pin h r) length

def Conditional (book : Producer r m) (suite : Ω → Suite) (pool : List Ω) :=
  ∀ s, let branch := part pool (fun ω => selection r (suite ω)) (some s)
    branch ≠ [] → Laws r (book s).val suite branch

theorem total {book : Producer r m} (instanceOK : Instance source opening r)
    (format : ∀ ω ∈ pool, Format source r (suite ω)) (law : Conditional book suite pool) :
    2^256 * count pool (fun ω => ¬Success source opening r book (suite ω)) ≤
      2^256 * count pool (fun ω => selection r (suite ω) = none) +
      33 * count pool (fun ω => selection r (suite ω) ≠ none) := by
  apply by_key (fun ω => selection r (suite ω)) none
  intro result branch live
  cases result with
  | none =>
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply Nat.mul_le_mul_left
    exact mono (fun _ hit _ => (member.mp hit).2)
  | some s =>
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    have hit (ω) (h : ω ∈ branch) : selection r (suite ω) = some s := (member.mp h).2
    rw [all_count (P := fun ω => selection r (suite ω) ≠ none) (fun ω h => by simp [hit ω h])]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (mono (Q := fun ω =>
      ¬Honest source opening r (book s).val (suite ω)) ?_))
    · have bound := selected_rate instanceOK (fun ω h => format ω (member.mp h).1)
        hit (book s).property (law s live)
      apply Nat.le_trans bound
      apply Nat.mul_le_mul_right
      have := (FriSize.layout instanceOK.parsed m).2.2
      omega
    · exact fun ω h miss success => miss ⟨s,hit ω h,success⟩

#print axioms prepare
#print axioms reached
#print axioms accepts
#print axioms selected_rate
#print axioms no_candidate
#print axioms total
end No.HonestRate

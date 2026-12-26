import ResidualCore

/- An adaptive search over the native verifier's ideal challenges.
   A query address has one immutable interpretation and one answer.
   The five budgets count distinct issued addresses across all attempts.
   Connecting these addresses to actual transcript bytes is separate. -/
namespace No.Retry
open Classical FreshDraw Record SingleRun Extraction SampledTrace Batch
variable {p : Plan} {n q : Nat} {F : Type} [Lean.Grind.Field F] {xs : List Nat}
  {Ω α : Type}

inductive Stage where
  | candidate | outside | weights | fold | paths
  deriving DecidableEq

abbrev Trace (p : Plan) (n q : Nat) (xs : List Nat) (F : Type) [Lean.Grind.Field F] :=
  Table F n q p.gates (values xs)

-- Every argument of the local exceptional set is fixed at issue, before
-- the answer. A later continuation may be chosen after seeing it.
inductive Query (p : Plan) (n : Nat) : Type → Stage → Type 1 where
  | candidate (inputs xs : List Nat) : Query p n (Word × Word) .candidate
  | outside {F : Type} [Lean.Grind.Field F] {q xs}
      (a : Trace p n q xs F) : Query p n F .outside
  | weights {F : Type} [Lean.Grind.Field F] {q xs}
      (a : Trace p n q xs F) (u : F) : Query p n (List (Col F × F)) .weights
  | fold {F : Type} [Lean.Grind.Field F] {q xs}
      (a : Trace p n q xs F) (pairs : List F) (v : Col F) (d : Nat) :
      Query p n F .fold
  | paths {F : Type} [Lean.Grind.Field F] {q xs}
      (a : Trace p n q xs F) (u : F)
      (ws : List (Col F × F)) (f : Sampling.Transcript F) : Query p n (List F) .paths

abbrev L : Nat := 2^253
def points (n : Nat) := L-1-5*n
def claim (a : Trace p n q xs F) := expected n a.rs a.w
noncomputable def testPath (a : Trace p n q xs F) (ws : List (Col F × F))
    (f : Sampling.Transcript F) := passes f (sum (quotient n a.t) ws)

def PathPremises (a : Trace p n q xs F) (u : F)
    (ws : List (Col F × F)) (f : Sampling.Transcript F) :=
  ¬Heavy n a.pairs a.t u (claim a u) ∧
  ws.map Prod.fst = components n u a.t (claim a u) ∧ Sampling.bound f = 2*n-1 ∧
  regular (Combined.domain a.pairs) (2*n-1) (lost n) (quotient n a.t) ws ∧
  Proximity.Clean a.pairs f (a.pairs.length/6)

def Query.bad : {α : Type} → {j : Stage} → Query p n α j → α → Prop
  | _, _, .candidate inputs xs, pair =>
    (prepare p inputs = some xs ∧ check p inputs = false) ∧
    Candidates.Certified (FreshDraw.candidate pair.1) ∧
    FrequentAt p.gates (values xs) (FreshDraw.candidate pair.1)
  | _, _, @outside _ _ _ _ q xs a, u =>
    (¬FrequentAt p.gates (values xs) q ∧ (∀ g ∈ p.gates, Air.side (values xs) g)) ∧
    u^n ≠ 1 ∧ (∀ x ∈ Combined.domain a.pairs, x ≠ u) ∧ Heavy n a.pairs a.t u (claim a u)
  | _, _, @weights _ _ _ _ _ _ a _, ws =>
    ¬regular (Combined.domain a.pairs) (2*n-1) (lost n) (quotient n a.t) ws
  | _, _, @fold _ _ _ _ _ _ _ pairs v d, c => Proximity.Lucky pairs v d (pairs.length/6) c
  | _, _, @paths _ _ _ _ _ _ a u ws f, seq =>
    PathPremises a u ws f ∧ seq ∈ Sampling.draws a.pairs 512 ∧ seq.all (testPath a ws f) = true

-- Charge the whole vector at the first request for any coordinate.
-- Internally the fifteen draws have conditional laws in proof order.
-- The search may see the whole vector immediately and reuse any index.
def Query.law (s : List Ω) :
    {α : Type} → {j : Stage} → Query p n α j → (Ω → α) → Prop
  | _, _, .candidate .., read => Fresh s (fun ω => (CandidateMask.unpack (read ω).1).1) (2^124)
  | _, _, @outside _ _ _ _ _ _ _, read => Fresh s read (points n)
  | _, _, @weights _ _ _ _ _ _ a u, read => Weights L (fun h ws => ∀ ω ∈ h, read ω = ws)
      (components n u a.t (claim a u)) s
  | _, _, @fold _ _ _ _ _ _ _ pairs _ d, read =>
    pairs.length ≤ 2*n ∧ (∀ x ∈ pairs, x ≠ 0) ∧ (Sampling.square pairs).Nodup ∧
    d+3*(pairs.length/6) < pairs.length ∧ Fresh s read L
  | _, _, @paths _ _ _ _ _ _ a .., read => Fresh s read (a.pairs.length^512)

variable {j : Stage} {s : List Ω} {b : Prices}

def price (b : Prices) (n : Nat) : Stage → Nat
  | .candidate => b.prime
  | .outside => b.point
  | .weights => 15*((lost n+1)*b.field)
  | .fold => ((2*n)/6+1)*b.field
  | .paths => b.paths

-- When an earlier exceptional predicate holds, a later stage need not
-- be charged again. Its event includes the corresponding premise.
private theorem guarded {P : Prop} {event : Ω → Prop} {c d k : Nat}
    (pos : 0 < d) (scale : b.N*c ≤ k*d)
    (rate : P → d * Distance.count s event ≤ c * s.length) :
    Charge b.N s (fun ω => P ∧ event ω) k := by
  refine ⟨c,d,pos,scale,?_⟩
  by_cases h : P
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono fun _ _ x => x.2)) (rate h)
  · rw [Distance.count_zero (fun _ _ x => h x.1),Nat.mul_zero]
    exact Nat.zero_le _

set_option exponentiation.threshold 520 in
theorem charge {request : Query p n α j} {read : Ω → α}
    (prime : b.N * divisorCap p ≤ b.prime * 2^124) (valid : b.valid n L)
    (law : request.law s read) :
    Charge b.N s (fun ω => request.bad (read ω)) (price b n j) := by
  cases request with
  | candidate inputs xs =>
    simp only [Query.bad,price]
    apply guarded (Nat.two_pow_pos _) prime
    rintro ⟨ready,wrong⟩
    have cost := trial_rate (Trial.candidateDraw (D:=divisorCap p) (fun ω => (read ω).1)
      ready wrong (Nat.le_refl _) law)
    simpa only [Nat.one_mul] using cost
  | outside a =>
    simp only [Query.bad,price]
    apply guarded valid.1 valid.2.1
    rintro ⟨ordinary,checks⟩
    exact FreshDraw.outside (read:=read) ordinary a.e a.odd a.linked checks
      a.order a.idle a.roots a.arity a.domain law
  | weights a u =>
    let event := fun ω => ¬regular (Combined.domain a.pairs) (2*n-1)
      (lost n) (quotient n a.t) (read ω)
    have room := Extraction.room n a.domain.size
    rw [← a.domain.length] at room
    have tree : Covered b (fun ω => decide (event ω)) s (price b n .weights + 0) := by
      unfold Query.law at law
      apply SingleRun.weights (quotient n a.t) a.domain.distinct room (Nat.two_pow_pos _)
        valid.2.2 law
      intro h ws same _ reg
      apply Account.stop
      intro ω mem yes
      have fail := of_decide_eq_true yes
      unfold event at fail
      rw [same ω mem] at fail
      exact fail reg
    have cost := Account.mixed tree
    simp only [decide_eq_true_eq,Nat.add_zero] at cost
    exact ⟨_,_,b.positive,Nat.le_of_eq (Nat.mul_comm ..),cost⟩
  | fold a pairs v d =>
    obtain ⟨size,nz,sep,room,mass⟩ := law
    have cost := FreshDraw.fold v a.odd nz sep room mass
    refine ⟨(2*n)/6+1,L,Nat.two_pow_pos _,?_,?_⟩
    · rw [price,Nat.mul_comm b.N,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ valid.2.2
    · exact Nat.le_trans cost (Nat.mul_le_mul_right _ (by omega))
  | paths a u ws f =>
    simp only [Query.bad,price]
    apply guarded (Nat.two_pow_pos _) (show b.N*1 ≤ b.paths*2^134 by simpa using b.last)
    rintro ⟨light,cols,rate,reg,clean⟩
    rw [Nat.one_mul]
    exact FreshDraw.paths light (by rw [a.arity]; have := a.domain.size; omega)
      cols rate reg clean (testPath a ws f) (fun _ _ h => of_decide_eq_true h) law

inductive Entry (p : Plan) (n : Nat) : Type 1 where
  | issued {α : Type} {j : Stage} (address : Nat) (request : Query p n α j) (answer : α)

def Entry.address : Entry p n → Nat
  | .issued i _ _ => i

def Entry.exceptional : Entry p n → Prop
  | .issued _ request answer => request.bad answer

abbrev History (p : Plan) (n : Nat) := List (Entry p n)

def Seen (h : History p n) (request : Query p n α j) (answer : α) :=
  ∃ i, Entry.issued i request answer ∈ h

def Safe (h : History p n) := ∀ e ∈ h, ¬e.exceptional

variable {h : History p n}

private theorem safe_read (prior : Safe h) {r : Query p n α j} {x : α}
    (hit : Seen h r x) : ¬r.bad x := by
  obtain ⟨i,mem⟩ := hit
  exact prior _ mem

def decode (pair : Word × Word) : Candidates.Pair :=
  (CandidateMask.key pair.1.val,pair.2.val)

-- Permit any successful test in the cache. In particular this covers
-- the first success of the actual selector on a stream of issued pairs.
def Tested (h : History p n) (inputs xs : List Nat) (q : Nat) :=
  ∃ pair w, Seen h (.candidate inputs xs) pair ∧
    PrimeCheck.test (decode pair).1 (decode pair).2 = some w ∧ candidate pair.1 = q

theorem first {inputs xs c} {stream : List (Word × Word)}
    (recorded : ∀ pair ∈ stream, Seen h (.candidate inputs xs) pair)
    (selected : Candidates.select (stream.map decode) = some c) :
    Tested h inputs xs c.q := by
  obtain ⟨before,k,y,after,eq,_,_,same,yes⟩ := Candidates.first selected
  have mem : (k,y) ∈ stream.map decode := by rw [eq]; simp
  obtain ⟨pair,issued,decoded⟩ := List.mem_map.mp mem
  exact ⟨pair,c.w,recorded pair issued,by rw [decoded]; exact yes,
    by change PrimeCheck.modulus (decode pair).1 = _; rw [decoded,same]⟩

-- Following a path uses a cached answer for each actual fold layer.
inductive Folded (h : History p n) (a : Trace p n q xs F) :
    List F → Sampling.Transcript F → Prop where
  | last {pairs c} : Folded h a pairs (.constant c)
  | step {pairs ys v c f} (nz : ∀ x ∈ pairs, x ≠ 0) (sep : (Sampling.square pairs).Nodup)
      (layout : Sampling.square pairs = Combined.domain ys)
      (seen : Seen h (.fold a pairs v (Sampling.bound f)) c) (tail : Folded h a ys f) :
      Folded h a pairs (.step v c f)

private theorem clean {a : Trace p n q xs F} {pairs f} (prior : Safe h)
    (folded : Folded h a pairs f) (rate : pairs.length = Sampling.bound f + 1) :
    Proximity.Clean pairs f (pairs.length/6) := by
  induction folded with
  | last => exact .last
  | step nz sep layout seen _ ih =>
    rw [Sampling.bound] at rate
    apply Proximity.Clean.step nz sep layout
    · apply Proximity.room_at_half_rate; omega
    · exact safe_read prior seen
    · rw [Proximity.half_radius layout]
      have len := congrArg List.length layout
      simp only [Combined.domain,Sampling.square,List.length_map,List.length_append] at len
      exact ih (by omega)

-- A complete chain must use the same table, outside claim, weighted
-- columns and layers at every check. It may be chosen after all replies.
def Accepted (h : History p n) (inputs xs : List Nat) :=
  (∀ g ∈ p.gates, Air.side (values xs) g) ∧
  ∃ (q : Nat) (K : Type) (field : Lean.Grind.Field K) (a : @Trace p n q xs K field)
      (u : K) (ws : List (Col K × K)) (f : Sampling.Transcript K) (seq : List K),
    Tested h inputs xs q ∧ Seen h (.outside a) u ∧ u ≠ 0 ∧
    u^n ≠ 1 ∧ (∀ x ∈ Combined.domain a.pairs, x ≠ u) ∧
    Seen h (.weights a u) ws ∧ ws.map Prod.fst = components n u a.t (claim a u) ∧
    Folded h a a.pairs f ∧ Sampling.bound f = 2*n-1 ∧
    Seen h (.paths a u ws f) seq ∧ seq ∈ Sampling.draws a.pairs 512 ∧
    seq.all (testPath a ws f) = true

def Wins (h : History p n) :=
  ∃ inputs xs, prepare p inputs = some xs ∧ check p inputs = false ∧ Accepted h inputs xs

theorem coverage (win : Wins h) : ∃ e ∈ h, e.exceptional := by
  apply Classical.byContradiction
  intro no
  have prior : Safe h := fun e mem hit => no ⟨e,mem,hit⟩
  obtain ⟨inputs,xs,ready,wrong,checks,q,K,field,a,u,ws,f,seq,tested,point,_,
    away,off,weights,cols,folded,rate,paths,support,pass⟩ := win
  obtain ⟨pair,w,issued,yes,rfl⟩ := tested
  have cert : Candidates.Certified (candidate pair.1) := by
    refine ⟨[decode pair],⟨1,candidate pair.1,w⟩,?_,rfl⟩
    unfold decode at yes
    simp [Candidates.select,Candidates.selectFrom,decode,yes,candidate]
  have ordinary := fun frequent => safe_read prior issued ⟨⟨ready,wrong⟩,cert,frequent⟩
  have light := fun heavy => safe_read prior point ⟨⟨ordinary,checks⟩,away,off,heavy⟩
  have reg := not_not.mp (show ¬¬regular (Combined.domain a.pairs) (2*n-1)
    (lost n) (quotient n a.t) ws from safe_read prior weights)
  have ok := clean prior folded (by rw [a.arity,rate]; have := a.domain.size; omega)
  exact safe_read prior paths ⟨⟨light,cols,rate,reg,ok⟩,support,pass⟩

structure Limits where
  candidates : Nat
  outside : Nat
  vectors : Nat
  folds : Nat
  paths : Nat

def Limits.add (z : Limits) : Stage → Limits
  | .candidate => { z with candidates := z.candidates+1 }
  | .outside => { z with outside := z.outside+1 }
  | .weights => { z with vectors := z.vectors+1 }
  | .fold => { z with folds := z.folds+1 }
  | .paths => { z with paths := z.paths+1 }

def Limits.total (z : Limits) (b : Prices) (n : Nat) :=
  z.candidates * price b n .candidate + z.outside * price b n .outside +
  z.vectors * price b n .weights + z.folds * price b n .fold + z.paths * price b n .paths

private theorem debit (z : Limits) (j : Stage) :
    (z.add j).total b n = price b n j + z.total b n := by
  cases j <;> simp only [Limits.total,Limits.add,Nat.succ_mul] <;> omega

-- A leaf only returns its history. The search can abort, repeat an
-- exact entry or interleave fresh requests for any root. Fuel bounds
-- the length of a finite schedule. Repeated requests cost nothing.
def Play (result : Ω → History p n) : Nat → History p n → Limits → List Ω → Prop
  | 0, h, _, s => ∀ ω ∈ s, result ω = h
  | fuel+1, h, z, s =>
    (∀ ω ∈ s, result ω = h) ∨
    ∃ (i : Nat) (α : Type) (j : Stage) (request : Query p n α j),
      (∃ answer, Entry.issued i request answer ∈ h ∧ Play result fuel h z s) ∨
      (∀ e ∈ h, e.address ≠ i) ∧
      ∃ (read : Ω → α) (left : Limits), z = left.add j ∧ request.law s read ∧
        Reveal read (fun t a => Play result fuel (.issued i request a :: h) left t) s

def Search (z : Limits) (s : List Ω) (result : Ω → History p n) :=
  ∃ fuel, Play result fuel [] z s

variable {result : Ω → History p n} {z : Limits}

private theorem returned {read : Ω → α} {next : List Ω → α → Prop}
    (tree : Reveal read next s) {ω : Ω} (mem : ω ∈ s) :
    ∃ t, ω ∈ t ∧ next t (read ω) := by
  induction tree with
  | split all _ _ l r =>
    exact (List.mem_append.mp (all.mem_iff.mp mem)).elim l r
  | answer same move => exact ⟨_,mem,by rw [same ω mem]; exact move⟩

theorem unique (search : Search z s result) {ω : Ω} (mem : ω ∈ s) :
    ((result ω).map Entry.address).Nodup := by
  obtain ⟨fuel,game⟩ := search
  suffices ∀ h : History p n, (h.map Entry.address).Nodup → Play result fuel h z s →
      ((result ω).map Entry.address).Nodup from this [] (by simp) game
  clear game
  induction fuel generalizing s z with
  | zero => intro h sep stop; rw [stop ω mem]; exact sep
  | succ fuel ih =>
    intro h sep play
    rcases play with stop | ⟨i,α,j,request,⟨_,_,again⟩ | ⟨new,read,left,rfl,_,tree⟩⟩
    · rw [stop ω mem]; exact sep
    · exact ih mem h sep again
    · obtain ⟨t,here,next⟩ := returned tree mem
      apply ih here _ _ next
      rw [List.map_cons,List.nodup_cons]
      exact ⟨fun present => by
        obtain ⟨e,h,eq⟩ := List.mem_map.mp present
        exact new e h eq,sep⟩

def Entry.stage : Entry p n → Stage
  | @issued _ _ _ j _ _ _ => j

def Limits.limit (z : Limits) : Stage → Nat
  | .candidate => z.candidates
  | .outside => z.outside
  | .weights => z.vectors
  | .fold => z.folds
  | .paths => z.paths

private theorem balance (h : History p n) (left : Limits) (i : Nat)
    {k : Stage} (r : Query p n α k) (a : α) (j : Stage) :
    ((Entry.issued i r a :: h).map Entry.stage).count j + left.limit j =
      (h.map Entry.stage).count j + (left.add k).limit j := by
  cases k <;> cases j <;>
    simp [Entry.stage,Limits.limit,Limits.add] <;> omega

-- On every tape the five caps bound the numbers of distinct addresses
-- actually issued, including all discarded attempts. Reuse changes none.
theorem counts (search : Search z s result) {ω : Ω} (mem : ω ∈ s) (j : Stage) :
    ((result ω).map Entry.stage).count j ≤ z.limit j := by
  obtain ⟨fuel,game⟩ := search
  suffices ∀ h : History p n, Play result fuel h z s →
      ((result ω).map Entry.stage).count j ≤ (h.map Entry.stage).count j + z.limit j by
    simpa using this [] game
  clear game
  induction fuel generalizing s z with
  | zero =>
    intro h stop
    rw [stop ω mem]
    exact Nat.le_add_right _ _
  | succ fuel ih =>
    intro h play
    rcases play with stop | ⟨i,α,k,r,⟨_,_,again⟩ | ⟨_,read,left,rfl,_,tree⟩⟩
    · rw [stop ω mem]; exact Nat.le_add_right _ _
    · exact ih mem h again
    · obtain ⟨t,here,next⟩ := returned tree mem
      rw [← balance h left i r (read ω) j]
      exact ih here _ next

private theorem account {fuel : Nat}
    (prime : b.N * divisorCap p ≤ b.prime * 2^124) (valid : b.valid n L)
    (game : Play result fuel h z s) (prior : Safe h) :
    Covered b (fun ω => decide (Wins (result ω))) s (z.total b n) := by
  have leaf {h : History p n} {s : List Ω} {z : Limits} (safe : Safe h)
      (stop : ∀ ω ∈ s, result ω = h) :
      Covered b (fun ω => decide (Wins (result ω))) s (z.total b n) := by
    apply Account.stop
    intro ω mem yes
    have win : Wins (result ω) := of_decide_eq_true yes
    rw [stop ω mem] at win
    obtain ⟨e,hit,bad⟩ := coverage win
    exact safe e hit bad
  induction fuel generalizing h z s with
  | zero => exact leaf prior game
  | succ fuel ih =>
    rcases game with stop | ⟨i,α,j,request,⟨_,_,again⟩ | ⟨_,read,left,rfl,law,tree⟩⟩
    · exact leaf prior stop
    · exact ih again prior
    · rw [debit]
      apply SingleRun.branch tree request.bad (charge prime valid law)
      intro t a next ordinary
      apply ih next
      intro e mem
      rcases List.mem_cons.mp mem with eq | tail
      · subst e; exact ordinary
      · exact prior e tail

/-- Count tapes with any complete false acceptance in the cache, even if
    the search abandoned it. No cap depends on which branch succeeds. -/
theorem sound (room : 0 < points n) (search : Search z s result) :
    let b := standard p n room
    b.N * Distance.count s (fun ω => Wins (result ω)) ≤ z.total b n * s.length := by
  obtain ⟨fuel,game⟩ := search
  obtain ⟨prime,valid⟩ := standard_valid p n room
  have bound := Account.mixed (account prime (valid L (Nat.le_refl _)) game (by simp [Safe]))
  simpa only [decide_eq_true_eq] using bound

-- The original fixed record includes the exact checks of omitted
-- definitions and comparisons. Only the residual layout is queried.
def ResidualWins (h : History (ResidualRun.plan p) n) :=
  ∃ r : WireOpening.Fixed p, check p r.inputs = false ∧ Accepted h r.inputs r.words

theorem residual {result : Ω → History (ResidualRun.plan p) n}
    (room : 0 < points n) (search : Search z s result) :
    let b := standard (ResidualRun.plan p) n room
    b.N * Distance.count s (fun ω => ResidualWins (p:=p) (result ω)) ≤ z.total b n * s.length := by
  apply Nat.le_trans _ (sound room search)
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro ω _ ⟨r,wrong,win⟩
  obtain ⟨ready,same⟩ := ResidualRun.restrict r.ready r.omitted
  exact ⟨r.inputs,r.words,ready,same.trans wrong,win⟩

#print axioms charge
#print axioms first
#print axioms coverage
#print axioms unique
#print axioms counts
#print axioms sound
#print axioms residual
end No.Retry

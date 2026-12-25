import FreshDraw

/- A single full-layout oracle interaction. Start from one bounded record,
   try candidates until the first success, bind the linked trace and
   each subsequent FRI layer before its challenge, then query the fixed
   oracles. The supplied tapes model conditional ideal sampling. -/
namespace No.SingleRun
open Classical FreshDraw Record SampledTrace Air Extraction Batch Sampling
variable {Ω α : Type} {F : Type} [Lean.Grind.Field F]

-- Partition histories by the actual answer. Multiple histories carrying
-- the same answer may choose different next moves. No tapes disappear.
inductive Reveal (read : Ω → α) (next : List Ω → α → Prop) : List Ω → Prop where
  | split {s l r} (all : s.Perm (l ++ r)) (left : Reveal read next l)
      (right : Reveal read next r) : Reveal read next s
  | answer {s a} (same : ∀ ω ∈ s, read ω = a) (move : next s a) : Reveal read next s

-- All terms are rounded up in units of 1/N before the run.
structure Prices where
  N : Nat
  prime : Nat
  point : Nat
  field : Nat
  paths : Nat
  positive : 0 < N
  last : N ≤ paths * 2^134

def Prices.valid (b : Prices) (n q : Nat) :=
  0 < q-1-5*n ∧ b.N*(n-1) ≤ b.point*(q-1-5*n) ∧ b.N ≤ b.field*q

abbrev Covered (b : Prices) (out : Ω → Bool) :=
  Account (fun ω => out ω = true) (Charge b.N)

variable {b : Prices} {out : Ω → Bool} {s : List Ω} {k q : Nat}

private theorem slack {j : Nat} (h : Covered b out s k) (le : k ≤ j) :
    Covered b out s j := by
  rw [← Nat.sub_add_cancel le]
  apply Account.fresh (event:=fun _ => False)
  · exact ⟨0,1,by decide,by simp,by rw [Distance.count_zero (by simp)]; simp⟩
  rw [List.filter_eq_self.mpr (by simp)]
  exact h

theorem branch {read : Ω → α} {next : List Ω → α → Prop} {price : Nat}
    (tree : Reveal read next s) (bad : α → Prop)
    (charge : Charge b.N s (fun ω => bad (read ω)) price)
    (rest : ∀ s a, next s a → ¬bad a → Covered b out s k) :
    Covered b out s (price + k) := by
  apply Account.fresh charge
  clear charge
  induction tree with
  | split all _ _ l r =>
    apply Account.split _ l r
    simpa using all.filter (fun ω => decide (¬bad (read ω)))
  | @answer s a same move =>
    by_cases hit : bad a
    · apply Account.stop
      intro ω h
      have ⟨mem,safe⟩ := List.mem_filter.mp h
      exact False.elim (of_decide_eq_true safe ((same ω mem).symm ▸ hit))
    · rw [List.filter_eq_self.mpr (fun ω mem => decide_eq_true (by rw [same ω mem]; exact hit))]
      exact rest s a move hit

private theorem fieldCharge {event : Ω → Prop} {r : Nat}
    (pos : 0 < q) (scale : b.N ≤ b.field*q)
    (rate : q * Distance.count s event ≤ r * s.length) :
    Charge b.N s event (r*b.field) := by
  refine ⟨r,q,pos,?_,rate⟩
  rw [Nat.mul_comm b.N, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ scale

-- The verifier consumes exactly the prescribed columns in order.
def Weights (q : Nat) (finish : List Ω → List (Col F × F) → Prop) :
    List (Col F) → List Ω → Prop
  | [], s => finish s []
  | v :: vs, s => ∃ read : Ω → F, Fresh s read q ∧
      Reveal read (fun h a => Weights q (fun t ws => finish t ((v,a)::ws)) vs h) s

theorem weights {xs : List F} {d r : Nat} (u : Col F)
    (sep : xs.Nodup) (room : d+3*r < xs.length)
    (pos : 0 < q) (scale : b.N ≤ b.field*q)
    {finish : List Ω → List (Col F × F) → Prop} {vs : List (Col F)}
    (game : Weights q finish vs s)
    (done : ∀ h ws, finish h ws → ws.map Prod.fst = vs →
      regular xs d r u ws → Covered b out h k) :
    Covered b out s (vs.length*((r+1)*b.field) + k) := by
  induction vs generalizing s finish u with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact done s [] game rfl trivial
  | cons v vs ih =>
    obtain ⟨read,law,tree⟩ := game
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (vs.length * _),Nat.add_assoc]
    apply branch tree (helpful xs d r u v vs)
      (fieldCharge pos scale (FreshDraw.weight u v vs sep room law))
    intro h a tail good
    apply ih (mix u v a) tail
    intro t ws next cols reg
    exact done t ((v,a)::ws) next (by simp [cols]) ⟨by rw [cols]; exact good,reg⟩

-- A complete evaluation vector v is fixed at this history. Later vectors
-- and the terminal constant may depend on the newly revealed beta.
def Folds (q : Nat) (finish : List Ω → Transcript F → Prop) :
    Nat → List F → List Ω → Prop
  | 0, _, s => ∃ c, finish s (.constant c)
  | l+1, xs, s => ∃ (v : Col F) (ys : List F) (read : Ω → F),
      (∀ x ∈ xs, x ≠ 0) ∧ (square xs).Nodup ∧ square xs = Combined.domain ys ∧
      Fresh s read q ∧
      Reveal read (fun h a => Folds q (fun t f => finish t (.step v a f)) l ys h) s

private theorem folds {xs : List F} {l : Nat} (size : xs.length = 2^l)
    (odd : (2:F) ≠ 0) (pos : 0 < q) (scale : b.N ≤ b.field*q)
    {finish : List Ω → Transcript F → Prop} (game : Folds q finish l xs s)
    (done : ∀ h f, finish h f → bound f = xs.length-1 →
      Proximity.Clean xs f (xs.length/6) → Covered b out h k) :
    Covered b out s (xs.length*b.field + k) := by
  induction l generalizing xs s finish with
  | zero =>
    obtain ⟨c,last⟩ := game
    exact slack (done s (.constant c) last (by simp [bound,size]) .last) (by omega)
  | succ l ih =>
    obtain ⟨v,ys,read,nz,sep,layout,law,tree⟩ := game
    have lengths := congrArg List.length layout
    simp only [square,Combined.domain,List.length_map,List.length_append] at lengths
    rw [Nat.pow_succ] at size
    have positive := Nat.two_pow_pos l
    have child : ys.length = 2^l := by omega
    have room := Proximity.room_at_half_rate (m:=xs.length) (d:=ys.length-1) (by omega)
    have budget : (xs.length/6+1)*b.field + (ys.length*b.field+k) ≤ xs.length*b.field+k := by
      rw [← Nat.add_assoc,← Nat.add_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    apply slack _ budget
    apply branch tree (Proximity.Lucky xs v (ys.length-1) (xs.length/6))
      (fieldCharge pos scale (FreshDraw.fold v odd nz sep room law))
    intro h a tail good
    apply ih child tail
    intro t f next rate clean
    apply done t (.step v a f) next
    · rw [bound,rate]; omega
    apply Proximity.Clean.step nz sep layout
    · rw [rate]; exact room
    · rw [rate]; exact good
    · rw [Proximity.half_radius layout]; exact clean

-- These are the binding, arithmetic and domain premises of the linked
-- full layout. The prover's extension table t is otherwise arbitrary.
structure Table (F : Type) [Lean.Grind.Field F] (n q : Nat) (gs : List Gate) (v : Values) where
  e : Encoding F q
  odd : (2:F) ≠ 0
  f : Values
  linked : Bridge.Linked gs v f q
  padding : List (Row F)
  rs : List F
  pairs : List F
  w : F → Row F
  t : F → Row F
  order : rs.map w = gs.filterMap (lower (e.cast ∘ f)) ++ padding
  idle : ∀ row ∈ padding, row.add = 0 ∧ row.mul = 0
  roots : Roots n rs
  arity : pairs.length = 2*n
  domain : Domain n (Combined.domain pairs)
  depth : Nat
  radix : pairs.length = 2^depth

variable {n : Nat} {gs : List Gate} {v : Values}

-- Both signs must match the composition, and each path must satisfy all
-- fold equations through the constant. Sampling precedes coalescing.
noncomputable def passes (f : Transcript F) (col : Col F) (x : F) : Bool :=
  decide (Combined.Checked f col x)

def Queries (pairs : List F) (col : Col F) (out : Ω → Bool)
    (s : List Ω) (f : Transcript F) :=
  ∃ read : Ω → List F, Fresh s read (pairs.length^512) ∧
    ∀ ω ∈ s, read ω ∈ draws pairs 512 ∧ out ω = (read ω).all (passes f col)

def Reject (s : List Ω) (out : Ω → Bool) := ∀ ω ∈ s, out ω = false

def AfterPoint (a : Table F n q gs v) (out : Ω → Bool) (h : List Ω) (u : F) :=
  ∃ claim : Slot → F,
    if u ≠ 0 ∧ u^n ≠ 1 ∧ (∀ x ∈ Combined.domain a.pairs, x ≠ u) ∧
        claim = expected n a.rs a.w u then
      Weights q (fun t ws => Folds q (Queries a.pairs (sum (quotient n a.t) ws) out)
        a.depth a.pairs t) (components n u a.t claim) h
    else Reject h out

def Outside (a : Table F n q gs v) (out : Ω → Bool) (s : List Ω) :=
  ∃ read : Ω → F, Fresh s read (q-1-5*n) ∧ Reveal read (AfterPoint a out) s

private theorem rejected_branch (h : Reject s out) : Covered b out s k :=
  .stop fun ω mem => by rw [h ω mem]; decide

private theorem survived {event : Ω → Prop} {ω : Ω}
    (h : ω ∈ s.filter fun x => decide (¬event x)) : ¬event ω :=
  of_decide_eq_true (List.mem_filter.mp h).2

set_option exponentiation.threshold 520 in
private theorem query_bound {pairs : List F} {t : F → Row F} {u : F} {claim : Slot → F}
    {ws : List (Col F × F)} {f : Transcript F}
    (light : ¬Heavy n pairs t u claim) (pos : 0 < pairs.length)
    (cols : ws.map Prod.fst = components n u t claim)
    (reg : regular (Combined.domain pairs) (2*n-1) (lost n) (quotient n t) ws)
    (rate : bound f = 2*n-1) (clean : Proximity.Clean pairs f (pairs.length/6))
    (game : Queries pairs (sum (quotient n t) ws) out s f) :
    Covered b out s b.paths := by
  obtain ⟨read,law,test⟩ := game
  have cost := FreshDraw.paths light pos cols rate reg clean
    (passes f (sum (quotient n t) ws)) (fun _ _ h => of_decide_eq_true h) law
  rw [← Nat.add_zero b.paths]
  apply Account.fresh (event:=fun ω => read ω ∈ draws pairs 512 ∧
    (read ω).all (passes f (sum (quotient n t) ws)) = true)
  · exact ⟨1,2^134,Nat.two_pow_pos _,by simpa using b.last,by simpa using cost⟩
  apply Account.stop
  intro ω mem hit
  have member := (List.mem_filter.mp mem).1
  exact survived mem ⟨(test ω member).1,(test ω member).2.symm.trans hit⟩

def Prices.late (b : Prices) (n : Nat) :=
  15*((lost n+1)*b.field) + (2*n*b.field + b.paths)

private theorem after_point (a : Table F n q gs v) (valid : b.valid n q)
    {u : F} (game : AfterPoint a out s u)
    (ordinary : ¬(u^n ≠ 1 ∧ (∀ x ∈ Combined.domain a.pairs, x ≠ u) ∧
      Heavy n a.pairs a.t u (expected n a.rs a.w u))) :
    Covered b out s (b.late n) := by
  obtain ⟨claim,play⟩ := game
  split at play
  case isFalse => exact rejected_branch play
  rename_i ok
  obtain ⟨_,away,off,rfl⟩ := ok
  have light := fun heavy => ordinary ⟨away,off,heavy⟩
  have pos : 0 < q := by have := valid.1; omega
  have fit := room n a.domain.size
  rw [← a.domain.length] at fit
  unfold Prices.late
  rw [← a.arity]
  apply weights (quotient n a.t) a.domain.distinct fit pos valid.2.2 play
  intro h ws next cols reg
  apply folds a.radix a.odd pos valid.2.2 next
  intro t f queries rate clean
  rw [a.arity] at rate
  exact query_bound light (by rw [a.arity]; have := a.domain.size; omega)
    cols reg rate clean queries

private theorem outside_bound (a : Table F n q gs v) (valid : b.valid n q)
    (checks : ∀ g ∈ gs, side v g) (ordinary : ¬FrequentAt gs v q)
    (game : Outside a out s) : Covered b out s (b.point + b.late n) := by
  obtain ⟨read,law,tree⟩ := game
  have cost := FreshDraw.outside (t:=a.t) ordinary a.e a.odd a.linked checks
    a.order a.idle a.roots a.arity a.domain law
  exact branch tree _ ⟨n-1,q-1-5*n,valid.1,valid.2.1,cost⟩
    fun _ _ play => after_point a valid play

-- Select the first successful candidate. The selected characteristic
-- fixes the encoding for this branch. Side comparisons remain exact.
def Selected (n q : Nat) (gs : List Gate) (v : Values) (out : Ω → Bool) (s : List Ω) :=
  if ∀ g ∈ gs, side v g then
    ∃ (K : Type) (field : Lean.Grind.Field K) (a : @Table K field n q gs v),
      Outside a out s
  else Reject s out

def Run (n : Nat) (gs : List Gate) (v : Values) (out : Ω → Bool) :
    Nat → List Ω → Prop
  | 0, s => Reject s out
  | fuel+1, s =>
    ∃ read : Ω → Word × Word,
      Fresh s (fun ω => (CandidateMask.unpack (read ω).1).1) (2^124) ∧
      Reveal read (fun h pair =>
        match PrimeCheck.test (CandidateMask.key pair.1.val) pair.2.val with
        | none => Run n gs v out fuel h
        | some _ => Selected n (candidate pair.1) gs v out h) s

def divisorCap (p : Plan) := (Bridge.bits p.width p.gates - 1) / 253

private theorem cert {x y : Word} {w : Nat}
    (yes : PrimeCheck.test (CandidateMask.key x.val) y.val = some w) :
    Candidates.Certified (candidate x) := by
  refine ⟨[(CandidateMask.key x.val,y.val)],⟨1,candidate x,w⟩,?_,rfl⟩
  simp [Candidates.select,Candidates.selectFrom,yes,candidate]

private theorem account {p : Plan} {inputs xs : List Nat} {A : Nat}
    (ready : prepare p inputs = some xs) (bad : check p inputs = false)
    (price : b.N * divisorCap p ≤ b.prime * 2^124)
    (valid : ∀ q, 2^253 ≤ q → b.valid n q)
    (game : Run n p.gates (Record.values xs) out A s) :
    Covered b out s (A*b.prime + (b.point + b.late n)) := by
  induction A generalizing s with
  | zero => exact rejected_branch game
  | succ A ih =>
    obtain ⟨read,law,tree⟩ := game
    have trial := Trial.candidateDraw (D:=divisorCap p) (fun ω => (read ω).1)
      ready bad (Nat.le_refl _) law
    have cost := trial_rate trial
    rw [Nat.one_mul] at cost
    rw [Nat.succ_mul,Nat.add_comm (A*b.prime),Nat.add_assoc]
    apply branch tree (fun pair => Candidates.Certified (candidate pair.1) ∧
      FrequentAt p.gates (Record.values xs) (candidate pair.1))
      ⟨_,_,Nat.two_pow_pos _,price,cost⟩
    intro h pair rest ordinary
    split at rest
    · exact ih rest
    · rename_i yes
      have rareQ := fun frequent => ordinary ⟨cert yes,frequent⟩
      have large := (PrimeCheck.range (CandidateMask.valid pair.1.val)).1
      unfold Selected at rest
      split at rest
      · rename_i checked
        obtain ⟨K,field,a,play⟩ := rest
        exact slack (outside_bound a (valid _ (Nat.le_of_lt large)) checked rareQ play)
          (Nat.le_add_left _ _)
      · exact rejected_branch rest

/-- Soundness for one ideal linked oracle run, counting failed candidate
    draws against the prior limit A. The verdict is fixed by the verifier
    equations on every terminal history. No coverage premise is needed. -/
theorem sound {p : Plan} {inputs xs : List Nat} {A : Nat}
    (ready : prepare p inputs = some xs) (bad : check p inputs = false)
    (price : b.N * divisorCap p ≤ b.prime * 2^124)
    (valid : ∀ q, 2^253 ≤ q → b.valid n q)
    (game : Run n p.gates (Record.values xs) out A s) :
    b.N * Distance.count s (fun ω => out ω = true) ≤
      (A*b.prime + (b.point + b.late n)) * s.length :=
  Account.mixed (account ready bad price valid game)

-- The same common-denominator inequality for either public gate list.
def Bound (n A D : Nat) (out : Ω → Bool) (s : List Ω) : Prop :=
  let d := 2^253 - 1 - 5*n
  (2^253*d) * Distance.count s (fun ω => out ω = true) ≤
    (A*(2^129*d*D) + (2^253*(n-1) +
      (15*((lost n+1)*d) + (2*n*d + 2^119*d)))) * s.length

def standard (p : Plan) (n : Nat) (room : 0 < 2^253 - 1 - 5*n) : Prices :=
  let d := 2^253 - 1 - 5*n
  {
    N := 2^253*d
    prime := 2^129*d*divisorCap p
    point := 2^253*(n-1)
    field := d
    paths := 2^119*d
    positive := Nat.mul_pos (Nat.two_pow_pos _) room
    last := by rw [Nat.mul_right_comm]; exact Nat.le_refl _ }

theorem standard_valid (p : Plan) (n : Nat) (room : 0 < 2^253 - 1 - 5*n) :
    let b := standard p n room
    b.N * divisorCap p ≤ b.prime * 2^124 ∧ ∀ q, 2^253 ≤ q → b.valid n q := by
  intro b
  let d := 2^253 - 1 - 5*n
  have price : b.N * divisorCap p ≤ b.prime * 2^124 := by
    change 2^253*d*divisorCap p ≤ 2^129*d*divisorCap p*2^124
    rw [Nat.mul_right_comm (2^129*d),Nat.mul_right_comm (2^129)]
    exact Nat.le_refl _
  have valid : ∀ q, 2^253 ≤ q → b.valid n q := by
    intro q large
    have le : d ≤ q-1-5*n := by unfold d; omega
    refine ⟨Nat.lt_of_lt_of_le room le,?_,?_⟩
    · change 2^253*d*(n-1) ≤ 2^253*(n-1)*(q-1-5*n)
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_left _ le
    · change 2^253*d ≤ d*q
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ large
  exact ⟨price,valid⟩

/-- One explicit choice of rates. With d = 2^253 − 1 − 5n, use the
    common denominator 2^253 d for every possible selected field. -/
theorem uniform {p : Plan} {inputs xs : List Nat} {A : Nat}
    (ready : prepare p inputs = some xs) (bad : check p inputs = false)
    (room : 0 < 2^253 - 1 - 5*n)
    (game : Run n p.gates (Record.values xs) out A s) :
    Bound n A (divisorCap p) out s := by
  obtain ⟨price,valid⟩ := standard_valid p n room
  exact sound ready bad price valid game

#print axioms sound
#print axioms uniform
end No.SingleRun

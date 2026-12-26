import LinkedTrial

/- One chronological cache for both proofs. At first issue the request
   fixes every argument of its exceptional event. A future attempt can
   reuse any stored answer with that interpretation. -/
namespace No.LinkedRetry
open Classical FreshDraw SingleRun LinkedTrial Batch
open NativeProjection (Selection)
open Extraction (lost)

inductive Side where
  | late | early
  deriving DecidableEq

inductive Stage where
  | candidate | outside
  | weight (side : Side)
  | fold (side : Side)
  | paths (side : Side)
  deriving DecidableEq

structure Parameters where
  cap : Nat
  late : Nat
  early : Nat
  N : Nat
  exclusions : Nat

def Parameters.rows (p : Parameters) : Side → Nat
  | .late => p.late
  | .early => p.early

def Parameters.draw (p : Parameters) : Side → Nat
  | .late => 2^253
  | .early => p.N

def Parameters.den (p : Parameters) := 2^253*(outsideSize p.late p.exclusions*p.N)
def unitCost (p : Parameters) : Side → Nat
  | .late => outsideSize p.late p.exclusions*p.N
  | .early => 2^253*outsideSize p.late p.exclusions

def price (p : Parameters) : Stage → Nat
  | .candidate => 2^129*(outsideSize p.late p.exclusions*p.N)*p.cap
  | .outside => 2^253*(p.late-1)*p.N
  | .weight i => (lost (p.rows i)+1)*unitCost p i
  | .fold i => ((2*p.rows i)/6+1)*unitCost p i
  | .paths _ => 2^119*(outsideSize p.late p.exclusions*p.N)

-- E fixes the early oracles for a pin. Candidate requests may use
-- different pins on different branches or even within one history.
inductive Query (p : Parameters) : Type → Stage → Type 1 where
  | candidate (E : Experiment Unit) : Query p (Word × Word) .candidate
  | outside {E : Experiment Unit} {sel : Selection} (L : Late E p.late sel) :
      Query p (FieldOf sel) .outside
  | weight {F : Type} [Lean.Grind.Field F] (i : Side) (xs : List F)
      (u v : Col F) (rest : List (Col F)) : Query p F (.weight i)
  | fold {F : Type} [Lean.Grind.Field F] (i : Side) (xs : List F)
      (v : Col F) (d : Nat) : Query p F (.fold i)
  | paths {F : Type} [Lean.Grind.Field F] (i : Side) (xs : List F)
      (f : Sampling.Transcript F) (v : Col F) : Query p (List F) (.paths i)

variable {p : Parameters} {Ω α : Type} {j : Stage} {s : List Ω}

def Few {F : Type} (xs : List F) (ok : F → Bool) :=
  2^134 * ((Sampling.draws xs 512).filter (fun v => v.all ok)).length ≤ xs.length^512

def Query.bad : {α : Type} → {j : Stage} → Query p α j → α → Prop
  | _, _, .candidate E, pair => Scarce E p.cap ∧ Frequent E (FreshDraw.candidate pair.1)
  | _, _, @outside _ E sel L, u => ¬Frequent E sel.field.q ∧ Joint L u
  | _, _, @weight _ _ _ i xs u v rest, a =>
    helpful xs (2*p.rows i-1) (lost (p.rows i)) u v rest a
  | _, _, @fold _ _ _ _ xs v d, a => Proximity.Lucky xs v d (xs.length/6) a
  | _, _, @paths _ _ _ _ xs f v, seq =>
    Few xs (passes f v) ∧ seq ∈ Sampling.draws xs 512 ∧ seq.all (passes f v) = true

def Query.law (s : List Ω) :
    {α : Type} → {j : Stage} → Query p α j → (Ω → α) → Prop
  | _, _, .candidate .., read => Fresh s (fun ω => (CandidateMask.unpack (read ω).1).1) (2^124)
  | _, _, .outside .., read => Fresh s read (outsideSize p.late p.exclusions)
  | _, _, @weight _ _ _ i xs _ _ _, read =>
    Extraction.Domain (p.rows i) xs ∧ Fresh s read (p.draw i)
  | _, _, @fold _ F _ i xs _ d, read =>
    (2:F) ≠ 0 ∧ xs.length ≤ 2*p.rows i ∧ (∀ x ∈ xs, x ≠ 0) ∧ (Sampling.square xs).Nodup ∧
    d+3*(xs.length/6) < xs.length ∧ Fresh s read (p.draw i)
  | _, _, @paths _ _ _ _ xs _ _, read => 0 < xs.length ∧ Fresh s read (xs.length^512)

private theorem guardRate {P : Prop} {event : Ω → Prop} {c d k : Nat}
    (pos : 0 < d) (scale : p.den*c ≤ k*d)
    (rate : P → d * Distance.count s event ≤ c * s.length) :
    Charge p.den s (fun ω => P ∧ event ω) k := by
  refine ⟨c,d,pos,scale,?_⟩
  by_cases h : P
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono fun _ _ x => x.2)) (rate h)
  · rw [Distance.count_zero (fun _ _ x => h x.1),Nat.mul_zero]
    exact Nat.zero_le _

private theorem scalar {i : Side} {event : Ω → Prop} {c : Nat}
    (positive : 0 < p.N)
    (rate : p.draw i * Distance.count s event ≤ c * s.length) :
    Charge p.den s event (c*unitCost p i) := by
  refine ⟨c,p.draw i,?_,?_,rate⟩
  · cases i
    · exact Nat.two_pow_pos _
    · exact positive
  · cases i <;> simp only [Parameters.den,Parameters.draw,unitCost] <;> exact Nat.le_of_eq (by ac_rfl)

set_option exponentiation.threshold 520 in
theorem charge {request : Query p α j} {read : Ω → α}
    (positive : 0 < p.N) (room : 0 < outsideSize p.late p.exclusions)
    (law : request.law s read) :
    Charge p.den s (fun ω => request.bad (read ω)) (price p j) := by
  cases request with
  | candidate E =>
    simp only [Query.bad,price]
    apply guardRate (c:=p.cap) (Nat.two_pow_pos 124)
    · unfold Parameters.den
      rw [Nat.mul_right_comm (2^129*_),Nat.mul_right_comm (2^129)]
      exact Nat.le_refl _
    · exact fun scarce => rare (bad:=Frequent E) (fresh_modulus (word:=fun ω => (read ω).1) law) scarce
  | outside L =>
    simp only [Query.bad,price]
    apply guardRate (c:=p.late-1) room
    · unfold Parameters.den; exact Nat.le_of_eq (by ac_rfl)
    · exact fun ordinary => rare (bad:=Joint L) law (joint_count L ordinary)
  | weight i xs u v rest =>
    obtain ⟨dom,fresh⟩ := law
    have fit := Extraction.room _ dom.size
    rw [← dom.length] at fit
    exact scalar positive (FreshDraw.weight u v rest dom.distinct fit fresh)
  | fold i xs v d =>
    obtain ⟨odd,len,nz,sep,fit,fresh⟩ := law
    apply scalar positive
    exact Nat.le_trans (FreshDraw.fold (d:=d) (r:=xs.length/6) v odd nz sep fit fresh) (Nat.mul_le_mul_right _ (by omega))
  | paths i xs f v =>
    obtain ⟨pos,fresh⟩ := law
    simp only [Query.bad,price]
    apply guardRate (c:=1) (Nat.two_pow_pos 134)
    · unfold Parameters.den; rw [Nat.mul_one,Nat.mul_right_comm (2^119)]
      exact Nat.le_refl _
    · intro few
      rw [Nat.one_mul]
      exact paths_le (passes f v) pos few fresh

inductive Entry (p : Parameters) : Type 1 where
  | issued {α : Type} {j : Stage} (address : Nat) (request : Query p α j) (answer : α)

def Entry.address : Entry p → Nat
  | .issued i _ _ => i

def Entry.stage : Entry p → Stage
  | @issued _ _ j _ _ _ => j

def Entry.exceptional : Entry p → Prop
  | .issued _ request answer => request.bad answer

abbrev History (p : Parameters) := List (Entry p)
def Seen (h : History p) (r : Query p α j) (a : α) := ∃ i, Entry.issued i r a ∈ h
def Safe (h : History p) := ∀ e ∈ h, ¬e.exceptional

variable {h : History p} {z : List Stage} {result : Ω → History p}

theorem Safe.read (safe : Safe h) {r : Query p α j} {a : α}
    (seen : Seen h r a) : ¬r.bad a := by
  obtain ⟨i,mem⟩ := seen
  exact safe _ mem

-- A budget is a multiset represented as a list. The next stage may
-- consume any remaining occurrence. Reading an earlier entry is free,
-- so only first issues appear in this tree. Splits can expose prover
-- randomness. Each subsequent law holds on the resulting subhistory.
def Play (result : Ω → History p) : Nat → History p → List Stage → List Ω → Prop
  | 0, h, _, s => ∀ ω ∈ s, result ω = h
  | fuel+1, h, z, s =>
    (∀ ω ∈ s, result ω = h) ∨
    (∃ l r, s.Perm (l++r) ∧ Play result fuel h z l ∧ Play result fuel h z r) ∨
    ∃ (i : Nat) (α : Type) (j : Stage) (request : Query p α j) (read : Ω → α) (left : List Stage),
      (∀ e ∈ h, e.address ≠ i) ∧ z.Perm (j :: left) ∧ request.law s read ∧
      Reveal read (fun t a => Play result fuel (.issued i request a :: h) left t) s

def Search (z : List Stage) (s : List Ω) (result : Ω → History p) :=
  ∃ fuel, Play result fuel [] z s

private theorem returned {read : Ω → α} {next : List Ω → α → Prop}
    (tree : Reveal read next s) {ω : Ω} (mem : ω ∈ s) :
    ∃ t, ω ∈ t ∧ next t (read ω) := by
  induction tree with
  | split all _ _ l r => exact (List.mem_append.mp (all.mem_iff.mp mem)).elim l r
  | answer same move => exact ⟨_,mem,by rw [same ω mem]; exact move⟩

theorem counts (search : Search z s result) {ω : Ω} (mem : ω ∈ s) (k : Stage) :
    ((result ω).map Entry.address).Nodup ∧
    ((result ω).map Entry.stage).count k ≤ z.count k := by
  obtain ⟨fuel,game⟩ := search
  suffices ∀ h : History p, (h.map Entry.address).Nodup → Play result fuel h z s →
      ((result ω).map Entry.address).Nodup ∧
      ((result ω).map Entry.stage).count k ≤ (h.map Entry.stage).count k + z.count k by
    simpa using this [] (by simp) game
  clear game
  induction fuel generalizing s z with
  | zero =>
    intro h sep stop
    rw [stop ω mem]
    exact ⟨sep,Nat.le_add_right ..⟩
  | succ fuel ih =>
    intro h sep play
    rcases play with stop | ⟨_,_,all,l,r⟩ | ⟨i,α,j,request,read,left,new,spent,_,tree⟩
    · rw [stop ω mem]; exact ⟨sep,Nat.le_add_right ..⟩
    · rcases List.mem_append.mp (all.mem_iff.mp mem) with hit | hit
      · exact ih hit h sep l
      · exact ih hit h sep r
    · obtain ⟨t,here,next⟩ := returned tree mem
      have fresh : ((Entry.issued i request (read ω) :: h).map Entry.address).Nodup := by
        rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,sep⟩
        intro present
        obtain ⟨e,inH,eq⟩ := List.mem_map.mp present
        exact new e inH eq
      obtain ⟨unique,le⟩ := ih here _ fresh next
      refine ⟨unique,?_⟩
      rw [spent.count_eq]
      simp only [List.map_cons,Entry.stage,List.count_cons] at le ⊢
      omega

def total (p : Parameters) (z : List Stage) := (z.map (price p)).sum

def sideCost (p : Parameters) (z : List Stage) (i : Side) :=
  z.count (.weight i) * price p (.weight i) +
  z.count (.fold i) * price p (.fold i) +
  z.count (.paths i) * price p (.paths i)

theorem total_eq (p : Parameters) (z : List Stage) :
    total p z =
      z.count .candidate * price p .candidate +
      z.count .outside * price p .outside +
      sideCost p z .late + sideCost p z .early := by
  induction z with
  | nil => simp [total,sideCost]
  | cons j z ih =>
    have one : total p (j::z) = price p j + total p z := List.sum_cons ..
    rw [one,ih]
    cases j <;> try rename_i i; cases i
    all_goals simp [sideCost,Nat.succ_mul] <;> omega

private theorem debit {left : List Stage} (spent : z.Perm (j :: left)) :
    total p z = price p j + total p left := by
  have same {x y : List Nat} (perm : x.Perm y) : x.sum = y.sum := by
    induction perm with
    | nil => rfl
    | cons _ _ ih => simp only [List.sum_cons,ih]
    | swap => simp only [List.sum_cons]; omega
    | trans _ _ l r => exact l.trans r
  exact (same (spent.map (price p))).trans (List.sum_cons ..)

private theorem account {fuel : Nat}
    (positive : 0 < p.N) (room : 0 < outsideSize p.late p.exclusions)
    (game : Play result fuel h z s) (prior : Safe h) :
    Covered (LinkedTrial.standard p.cap positive room)
      (fun ω => decide (¬Safe (result ω))) s (total p z) := by
  have leaf {h : History p} {s : List Ω} {z : List Stage} (safe : Safe h)
      (stop : ∀ ω ∈ s, result ω = h) :
      Covered (LinkedTrial.standard p.cap positive room)
        (fun ω => decide (¬Safe (result ω))) s (total p z) := by
    apply Account.stop
    intro ω mem yes
    have fail : ¬Safe (result ω) := of_decide_eq_true yes
    rw [stop ω mem] at fail
    exact fail safe
  induction fuel generalizing h z s with
  | zero => exact leaf prior game
  | succ fuel ih =>
    rcases game with stop | ⟨_,_,all,l,r⟩ | ⟨i,α,j,request,read,left,_,spent,law,tree⟩
    · exact leaf prior stop
    · exact .split all (ih l prior) (ih r prior)
    · rw [debit spent]
      apply SingleRun.branch tree request.bad (charge positive room law)
      intro t a next ordinary
      apply ih next
      intro e mem
      rcases List.mem_cons.mp mem with eq | tail
      · subst e; exact ordinary
      · exact prior e tail

theorem unsafe_bound (positive : 0 < p.N) (room : 0 < outsideSize p.late p.exclusions)
    (search : Search z s result) :
    p.den * Distance.count s (fun ω => ¬Safe (result ω)) ≤ total p z * s.length := by
  obtain ⟨_,game⟩ := search
  have bound := Account.mixed (account positive room game (by simp [Safe]))
  simpa only [decide_eq_true_eq] using bound

variable {F : Type} [Lean.Grind.Field F] {i : Side} {pairs : List F}

-- The cache fixes the residual sum and *all* remaining columns at
-- each draw. A reused prefix must give those same arguments.
def Weighted (h : History p) (i : Side) (xs : List F) :
    Col F → List (Col F × F) → Prop
  | _, [] => True
  | u, (v,a)::ws =>
    Seen h (.weight i xs u v (ws.map Prod.fst)) a ∧ Weighted h i xs (mix u v a) ws

theorem Safe.regular {xs : List F} {u : Col F} {ws : List (Col F × F)}
    (safe : Safe h) (game : Weighted h i xs u ws) :
    Batch.regular xs (2*p.rows i-1) (lost (p.rows i)) u ws := by
  induction ws generalizing u with
  | nil => trivial
  | cons head tail ih =>
    obtain ⟨v,a⟩ := head
    exact ⟨safe.read game.1,ih game.2⟩

inductive Folded (h : History p) (i : Side) : List F → Sampling.Transcript F → Prop where
  | last {xs c} : Folded h i xs (.constant c)
  | step {xs ys v c f} (nz : ∀ x ∈ xs, x ≠ 0) (sep : (Sampling.square xs).Nodup)
      (layout : Sampling.square xs = Combined.domain ys)
      (seen : Seen h (.fold i xs v (Sampling.bound f)) c) (tail : Folded h i ys f) :
      Folded h i xs (.step v c f)

theorem Safe.clean {f : Sampling.Transcript F} (safe : Safe h)
    (game : Folded h i pairs f) (rate : pairs.length = Sampling.bound f + 1) :
    Proximity.Clean pairs f (pairs.length/6) := by
  induction game with
  | last => exact .last
  | step nz sep layout seen _ ih =>
    rw [Sampling.bound] at rate
    apply Proximity.Clean.step nz sep layout
    · apply Proximity.room_at_half_rate; omega
    · exact safe.read seen
    · rw [Proximity.half_radius layout]
      have len := congrArg List.length layout
      simp only [Combined.domain,Sampling.square,List.length_map,List.length_append] at len
      exact ih (by omega)

def Checked (h : History p) (i : Side) (pairs : List F) (mask : Col F) (cols : List (Col F)) :=
  ∃ (ws : List (Col F × F)) (f : Sampling.Transcript F) (seq : List F),
    ws.map Prod.fst = cols ∧ Weighted h i (Combined.domain pairs) mask ws ∧
    Folded h i pairs f ∧ Sampling.bound f = 2*p.rows i-1 ∧
    Seen h (.paths i pairs f (sum mask ws)) seq ∧
    seq ∈ Sampling.draws pairs 512 ∧ seq.all (passes f (sum mask ws)) = true

set_option exponentiation.threshold 520 in
theorem Safe.heavy {mask : Col F} {cols : List (Col F)}
    (safe : Safe h) (arity : pairs.length = 2*p.rows i) (pos : 0 < p.rows i)
    (game : Checked h i pairs mask cols) :
    ∃ (ws : List (Col F × F)) (f : Sampling.Transcript F) (ok : F → Bool),
      ws.map Prod.fst = cols ∧ Sampling.bound f = 2*p.rows i-1 ∧
      Batch.regular (Combined.domain pairs) (2*p.rows i-1) (lost (p.rows i)) mask ws ∧
      Proximity.Clean pairs f (pairs.length/6) ∧
      (∀ x ∈ pairs, ok x = true → Combined.Checked f (sum mask ws) x) ∧
      pairs.length^512 < 2^134 * ((Sampling.draws pairs 512).filter (fun v => v.all ok)).length := by
  obtain ⟨ws,f,seq,cols,weights,folds,rate,paths,support,hit⟩ := game
  refine ⟨ws,f,passes f (sum mask ws),cols,rate,safe.regular weights,
    safe.clean folds (by omega),fun _ _ yes => of_decide_eq_true yes,?_⟩
  exact Nat.lt_of_not_ge fun few => safe.read paths ⟨few,support,hit⟩

-- Any tested candidate suffices, so a verifier that insists on the
-- first success is covered. Every candidate request still uses budget.
def Selected (h : History p) (E : Experiment Unit) (sel : Selection) :=
  ∃ pair, Seen h (.candidate E) pair ∧
    CandidateMask.key pair.1.val = sel.k ∧ pair.2.val = sel.a

theorem Safe.ordinary {E : Experiment Unit} {sel : Selection}
    (safe : Safe h) (scarce : Scarce E p.cap) (chosen : Selected h E sel) :
    ¬Frequent E sel.field.q := by
  obtain ⟨pair,seen,k,_⟩ := chosen
  have eq : candidate pair.1 = sel.field.q := congrArg PrimeCheck.modulus k
  exact fun often => safe.read seen ⟨scarce,eq.symm ▸ often⟩

-- A zero projection cap rules out a frequent characteristic for
-- *every* certified choice. The selector's distribution is irrelevant.
def Allowed (h : History p) (E : Experiment Unit) (sel : Selection) :=
  p.cap = 0 ∨ Selected h E sel

theorem Safe.ordinary_of_allowed {E : Experiment Unit} {sel : Selection}
    (safe : Safe h) (scarce : Scarce E p.cap) (chosen : Allowed h E sel) :
    ¬Frequent E sel.field.q := by
  rcases chosen with zero | selected
  · intro frequent
    have few := scarce [sel.field.q] (by simp) (by simpa using frequent)
    simp [zero] at few
  · exact safe.ordinary scarce selected

theorem Safe.excludes_allowed {E : Experiment Unit} {sel : Selection}
    {L : Late E p.late sel} {u : FieldOf sel} {msg : E.Reply sel}
    (safe : Safe h) (scarce : Scarce E p.cap) (chosen : Allowed h E sel)
    (point : Seen h (.outside L) u) (ok : Eligible L u)
    (late : Checked h .late L.pairs L.mask (Columns L u msg)) :
    ¬ E.evidence sel L.sched L.aux u msg := by
  intro early
  exact safe.read point ⟨safe.ordinary_of_allowed scarce chosen,ok,msg,early,
    safe.heavy (i:=.late) L.arity (Nat.lt_of_lt_of_le (by decide : 0 < 2) L.dom.size) late⟩

theorem Safe.excludes {E : Experiment Unit} {sel : Selection}
    {L : Late E p.late sel} {u : FieldOf sel} {msg : E.Reply sel}
    (safe : Safe h) (scarce : Scarce E p.cap) (chosen : Selected h E sel)
    (point : Seen h (.outside L) u) (ok : Eligible L u)
    (late : Checked h .late L.pairs L.mask (Columns L u msg)) :
    ¬ E.evidence sel L.sched L.aux u msg :=
  safe.excludes_allowed scarce (.inr chosen) point ok late

#print axioms charge
#print axioms counts
#print axioms total_eq
#print axioms unsafe_bound
#print axioms Safe.heavy
#print axioms Safe.excludes_allowed
#print axioms Safe.excludes
end No.LinkedRetry

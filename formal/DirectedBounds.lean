import ScalarBounds
import ProducerOwnership
import RunEnvelope
import LateSupply

/- Bound the signed arithmetic of one proposed order of original ANF
   definitions. A repeated result still incurs an evaluation, even
   when an earlier choice has fixed its value. -/
namespace No.DirectedBounds
open Separator (Producer Operation)
open AffineView (Assignment Domain)
open RankedRuns (Span Normal values select)

-- A signed interval survives translations that a single absolute
-- magnitude would forget. A missing bound declines this certificate.
def window (rs : List Span) : Option Domain := do
  let lo ← select rs 0
  let hi ← select rs (RankedRuns.size rs - 1)
  return ⟨some lo,some hi,[]⟩

theorem window_ok {rs c x} (normal : Normal rs) (inside : x ∈ values rs)
    (hit : window rs = some c) : c.allows x := by
  obtain ⟨i,atI,rfl⟩ := List.mem_iff_getElem.mp inside
  have first : 0 < (values rs).length := by omega
  have last : (values rs).length-1 < (values rs).length := by omega
  have l := RunEnvelope.sorted_at normal atI (Nat.zero_le _)
  have r := RunEnvelope.sorted_at (i:=i) normal last (by omega)
  simp [window,RankedRuns.select_eq,← RankedRuns.length,first,last] at hit
  subst c
  simp [Domain.allows,l,r]

theorem original {q g a v c} (ok : LateChoice.Covered q g a)
    (stmt : SignedText.Statement q v) (hit : window a.runs = some c) :
    c.allows (v[a.slot]?.getD 0) := by
  obtain ⟨x,inside,read,_⟩ := ok.complete _ stmt
  simpa [read] using window_ok ok.normal inside hit

def fits (limit : Nat) (d : Domain) : Bool :=
  d.low.any fun l => d.high.any fun h =>
    decide (l ≤ h ∧ l.natAbs ≤ limit ∧ h.natAbs ≤ limit)

theorem fits_ok {limit d x} (small : fits limit d = true) (ok : d.allows x) :
    x.natAbs ≤ limit := by
  simp [fits,Option.any_eq_true] at small
  obtain ⟨l,lo,h,hi,_,a,b⟩ := small
  have := ok.1 l lo
  have := ok.2.1 h hi
  omega

def signed : Operation → SignedText.Op
  | .add => .add
  | .sub => .sub
  | .mul => .mul

private theorem signed_mul (op : Operation) : signed op = .mul ↔ op = .mul := by
  cases op <;> simp [signed]

def holds (v : Assignment) (e : Producer) :=
  (signed e.op).eval (v e.x) (v e.y) = v e.z

-- The work table keeps endpoints only. Inverting a multiplier uses
-- the original ranks separately to certify exclusion of its zero.
private def hull (d : Domain) := {d with excluded := []}

private theorem hull_ok {d : Domain} {x} (inside : d.allows x) :
    (hull d).allows x := ⟨inside.1,inside.2.1,by simp [hull]⟩

def forward (op : Operation) (a b : Domain) := hull (ScalarBounds.image (signed op) false a b)

-- For a nonintegral inverse the inward quotient endpoints can
-- cross. Use their outward span for magnitude checks only. The
-- source equation still requires an exact integer quotient.
private def magnitude (op : Operation) (d : Domain) :=
  hull <| if op = .mul then
    match d.low, d.high with
    | some l, some h => if h < l then {d with low := some h, high := some l} else d
    | _, _ => d
  else d

private theorem magnitude_ok (op) {d : Domain} {x} (hit : d.allows x) :
    (magnitude op d).allows x := by
  unfold magnitude
  apply hull_ok
  split
  · split
    · next l h lo hi =>
      have : ¬ h < l := Int.not_lt.mpr (Int.le_trans (hit.1 _ lo) (hit.2.1 _ hi))
      simp [this,hit]
    · exact hit
  · exact hit

-- A certified lower bound on the magnitude of a divisor gives a
-- second bound on its quotient. Intersect before ordering endpoints.
private def tighten (op : Operation) (cut : Nat) (d out : Domain) :=
  if op = .mul ∧ 0 < cut then
    match out.low, out.high with
    | some l, some h =>
      let r : Int := Int.ofNat (max l.natAbs h.natAbs / cut)
      ScalarBounds.meet d ⟨some (-r),some r,[]⟩
    | _, _ => d
  else d

private theorem tighten_ok {op : Operation} {cut : Nat} {d out : Domain} {x y z : Int}
    (held : d.allows y) (result : out.allows z)
    (product : op = .mul → cut ≤ x.natAbs ∧ x*y = z) :
    (tighten op cut d out).allows y := by
  unfold tighten
  split
  · next active =>
    split
    · next l h lo hi =>
      obtain ⟨bound,eq⟩ := product active.1
      have small : z.natAbs ≤ max l.natAbs h.natAbs := by
        have := result.1 _ lo
        have := result.2.1 _ hi
        omega
      have div : y.natAbs ≤ max l.natAbs h.natAbs / cut := by
        apply (Nat.le_div_iff_mul_le active.2).mpr
        rw [Nat.mul_comm]
        rw [←eq,Int.natAbs_mul] at small
        exact Nat.le_trans (Nat.mul_le_mul_right _ bound) small
      apply ScalarBounds.meet_ok held
      simp [Domain.allows]
      omega
    · exact held
  · exact held

private def reverse (op : Operation) (right : Bool) (d out : Domain) (cut : Nat) :=
  let peer := if op = .mul then {d with excluded := 0::d.excluded} else d
  let any : Domain := ⟨none,none,[]⟩
  let raw := if right then (ScalarBounds.inverse (signed op) false out peer any).2
    else (ScalarBounds.inverse (signed op) false out any peer).1
  magnitude op (tighten op cut raw out)

private theorem inverse_ok {op : Operation} {a c x y z} {cut : Nat}
    (nz : op = .mul → x ≠ 0 ∧ cut ≤ Int.natAbs x)
    (px : Domain.allows a x) (out : Domain.allows c z) :
    ((signed op).eval x y = z → (reverse op true a c cut).allows y) ∧
    ((signed op).eval y x = z → (reverse op false a c cut).allows y) := by
  have safe : (if op = .mul then {a with excluded := 0::a.excluded} else a).allows x := by
    split
    · next h =>
      exact ⟨px.1,px.2.1,fun bad => (List.mem_cons.mp bad).elim (nz h).1 px.2.2⟩
    · exact px
  have any : Domain.allows ⟨none,none,[]⟩ y := by simp [Domain.allows]
  constructor
  · intro eq
    apply magnitude_ok
    apply tighten_ok (x:=x) (ScalarBounds.inverse_ok _ false safe any (by simp) (eq.symm ▸ out)).2 out
    intro opMul
    exact ⟨(nz opMul).2,by simpa [opMul,signed,SignedText.Op.eval] using eq⟩
  · intro eq
    apply magnitude_ok
    apply tighten_ok (x:=x) (ScalarBounds.inverse_ok _ false any safe (by simp) (eq.symm ▸ out)).1 out
    intro opMul
    exact ⟨(nz opMul).2,by simpa [opMul,signed,SignedText.Op.eval,Int.mul_comm] using eq⟩

abbrev Table := Std.HashMap Nat Domain

private def two : Domain := ⟨some 2,some 2,[]⟩

def infer (t : Table) (nz : Nat → Bool) (e : Producer) (cut : Nat → Nat := fun _ => 0) : Option (Nat × Domain) :=
  match t[e.x]?,t[e.y]?,t[e.z]? with
  | some a,some b,none => some (e.z,forward e.op a b)
  | some a,none,some c =>
    if e.op != .mul || nz e.x then some (e.y,reverse e.op true a c (cut e.x)) else none
  | none,some b,some c =>
    if e.op != .mul || nz e.y then some (e.x,reverse e.op false b c (cut e.y)) else none
  | none,none,some c =>
    if e.x = e.y ∧ e.op = .add then some (e.x,reverse .mul true two c 0) else none
  | _,_,_ => none

variable {t : Table} {v w : Assignment} {limit i : Nat} {c : Domain} {nz : Nat → Bool} {cut : Nat → Nat}

theorem inferBound_ok {e : Producer} (s : ∀ i ∈ ports e, ∀ b, t[i]? = some b → v i = w i ∧ b.allows (v i))
    (left : holds v e) (right : holds w e) (valid : ∀ i, nz i = true → v i ≠ 0 ∧ cut i ≤ (v i).natAbs)
    (hit : infer t nz e cut = some (i,c)) : v i = w i ∧ c.allows (v i) := by
  unfold holds at left right
  unfold infer at hit
  split at hit <;> try contradiction
  · next a b x y _ =>
    cases hit
    obtain ⟨sx,hx⟩ := s e.x (by simp [ports]) _ x
    obtain ⟨sy,hy⟩ := s e.y (by simp [ports]) _ y
    exact ⟨by rw [←left,sx,sy,right],
      left ▸ hull_ok (ScalarBounds.image_ok (signed e.op) false hx hy (by simp))⟩
  · next a d x _ z =>
    split at hit <;> try contradiction
    next possible =>
      cases hit
      obtain ⟨sx,hx⟩ := s e.x (by simp [ports]) _ x
      obtain ⟨sz,hz⟩ := s e.z (by simp [ports]) _ z
      have live : e.op = .mul → v e.x ≠ 0 ∧ cut e.x ≤ (v e.x).natAbs :=
        fun h => valid _ (by simpa [h] using possible)
      exact ⟨(LateChoice.cancel_operand (signed e.op) _ _ _
        (fun h => (live ((signed_mul e.op).mp h)).1)).1 (by rw [left,sz,sx,right]),(inverse_ok live hx hz).1 left⟩
  · next b d _ y z =>
    split at hit <;> try contradiction
    next possible =>
      cases hit
      obtain ⟨sy,hy⟩ := s e.y (by simp [ports]) _ y
      obtain ⟨sz,hz⟩ := s e.z (by simp [ports]) _ z
      have live : e.op = .mul → v e.y ≠ 0 ∧ cut e.y ≤ (v e.y).natAbs :=
        fun h => valid _ (by simpa [h] using possible)
      exact ⟨(LateChoice.cancel_operand (signed e.op) _ _ _
        (fun h => (live ((signed_mul e.op).mp h)).1)).2 (by rw [left,sz,sy,right]),(inverse_ok live hy hz).2 left⟩
  · next d _ _ z =>
    split at hit <;> try contradiction
    next possible =>
      cases hit
      obtain ⟨sz,hz⟩ := s e.z (by simp [ports]) _ z
      simp only [←possible.1,possible.2,signed,SignedText.Op.eval] at left right
      have pos : two.allows 2 := by simp [two,Domain.allows]
      exact ⟨by omega,(inverse_ok (op:=.mul) (cut:=0) (by simp) pos hz).1
        (by simp [signed,SignedText.Op.eval]; omega)⟩

theorem infer_ok {e : Producer} (s : ∀ i ∈ ports e, ∀ b, t[i]? = some b → v i = w i ∧ b.allows (v i))
    (left : holds v e) (right : holds w e) (valid : ∀ i, nz i = true → v i ≠ 0)
    (hit : infer t nz e = some (i,c)) : v i = w i ∧ c.allows (v i) :=
  inferBound_ok s left right (fun k h => ⟨valid k h,Nat.zero_le _⟩) hit

def known (t : Table) (i : Nat) := match t[i]? with | none => false | some _ => true

theorem ready {e : Producer} (hit : infer t nz e cut = some (i,c)) :
    i ∈ ports e ∧ t[i]? = none ∧ ∀ j ∈ ports e, j = i ∨ known t j = true := by
  unfold infer at hit
  split at hit <;> try contradiction
  · next a b x y z => cases hit; simp [ports,known,x,y,z]
  · next a d x y z =>
    split at hit <;> cases hit
    simp [ports,known,x,y,z]
  · next b d x y z =>
    split at hit <;> cases hit
    simp [ports,known,x,y,z]
  · next d x y z =>
    split at hit <;> try contradiction
    next same => cases hit; simp [ports,known,y,z,same.1]

structure Result where
  bounds : Table
  writes : List (Nat × Nat)

-- Positions refer to original equations, including repeated queue
-- visits. A job may do nothing even when the queue is not empty.
def walkWith (cut : Nat → Nat) (eqs : Array Producer) (limit : Nat) (nz : Nat → Bool) :
    Table → List Nat → Option Result
  | t,[] => some ⟨t,[]⟩
  | t,j::js => do
    let e ← eqs[j]?
    match infer t nz e cut with
    | none => walkWith cut eqs limit nz t js
    | some (k,b) =>
      guard (fits limit b)
      let rest ← walkWith cut eqs limit nz (t.insert k b) js
      return ⟨rest.bounds,(j,k)::rest.writes⟩

def walk := walkWith (fun _ => 0)

def Extends (t u : Table) := ∀ (i : Nat) (c : Domain), t[i]? = some c → u[i]? = some c

variable {eqs : Array Producer} {js : List Nat} {result : Result}

-- A checked assignment has a witness in the original equation array.
-- Future assignments cannot alter the bounds used at this step.
def Issued (eqs : Array Producer) (limit : Nat) (nz : Nat → Bool)
    (final : Table) (step : Nat × Nat) (cut : Nat → Nat := fun _ => 0) :=
  ∃ e t b, eqs[step.1]? = some e ∧ Extends t final ∧
    infer t nz e cut = some (step.2,b) ∧ final[step.2]? = some b ∧ fits limit b = true

structure Valid (eqs : Array Producer) (limit : Nat) (nz : Nat → Bool)
    (t : Table) (r : Result) (cut : Nat → Nat := fun _ => 0) : Prop where
  keeps : Extends t r.bounds
  steps : Writes eqs (fun i => known t i = true) r.writes
  issued : ∀ pair ∈ r.writes, Issued eqs limit nz r.bounds pair cut
  covered : ∀ i, known r.bounds i = true → known t i = true ∨ i ∈ r.writes.map Prod.snd

private theorem insert_keeps {t u : Table} {b} (fresh : t[i]? = none)
    (more : Extends (t.insert i b) u) : Extends t u := by
  intro k c hit
  have ne : i ≠ k := by intro same; subst k; simp [hit] at fresh
  exact more k c (by simp [Std.HashMap.getElem?_insert,ne,hit])

private theorem marked (t : Table) (k : Nat) (b : Domain) :
    (fun i => known (t.insert k b) i = true) = fun i => i = k ∨ known t i = true := by
  funext i
  by_cases h : k = i <;> simp [known,Std.HashMap.getElem?_insert,h,eq_comm (a:=i) (b:=k)]

theorem walkWith_ok (hit : walkWith cut eqs limit nz t js = some result) :
    Valid eqs limit nz t result cut := by
  induction js generalizing t result with
  | nil =>
    cases hit
    exact ⟨fun _ _ h => h,.nil,by simp,fun _ h => Or.inl h⟩
  | cons j js ih =>
    obtain ⟨e,pos,decide⟩ := Option.bind_eq_some_iff.mp hit
    split at decide
    · exact ih decide
    next k b fire =>
      obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp decide
      obtain ⟨u,recurse,done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
      obtain ⟨port,fresh,others⟩ := ready fire
      have tail := ih recurse
      have keep := insert_keeps fresh tail.keeps
      have placed := tail.keeps k b (by simp)
      have longer := tail.steps
      rw [marked] at longer
      refine ⟨keep,.cons pos port (by simp [known,fresh]) others longer,
        List.forall_mem_cons.mpr ⟨⟨e,t,b,pos,keep,fire,placed,by simpa [guard] using ok⟩,
          tail.issued⟩,?_⟩
      intro i h
      have bound := tail.covered _ h
      rw [show known (t.insert k b) i = true ↔ i = k ∨ known t i = true from
        Iff.of_eq (congrFun (marked _ _ _) i)] at bound
      simp only [List.map_cons,List.mem_cons]
      grind

theorem walk_ok (hit : walk eqs limit nz t js = some result) :
    Valid eqs limit nz t result :=
  walkWith_ok hit

-- A bound on a preassigned output alone says nothing about its
-- intermediate computation. Recheck both input bounds at every job.
def rhs (limit : Nat) (t : Table) (e : Producer) : Bool :=
  t[e.x]?.any fun x => t[e.y]?.any fun y => fits limit (forward e.op x y)

def Bounded (t : Table) (v : Assignment) (i : Nat) :=
  ∃ d, t[i]? = some d ∧ d.allows (v i)

theorem rhs_ok {e : Producer} (ok : rhs limit t e = true)
    (x : Bounded t v e.x) (y : Bounded t v e.y) :
    ((signed e.op).eval (v e.x) (v e.y)).natAbs ≤ limit := by
  obtain ⟨_,l,hx⟩ := x
  obtain ⟨_,r,hy⟩ := y
  simp only [rhs,l,r,Option.any_some] at ok
  exact fits_ok ok (hull_ok (ScalarBounds.image_ok _ _ hx hy (by simp)))

-- The basic pass can divide by a literal or the initial pivot.
-- A derived multiplier requires separate evidence about its value.
structure Source where
  seed : Nat
  runs : List Span
  literals : Std.HashMap Nat Int

def Source.start (s : Source) (limit : Nat) : Option Table := do
  let d ← window s.runs
  guard (fits limit d)
  return (s.literals.map fun _ z => Domain.mk (some z) (some z) []).insert s.seed d

def Source.nonzero (s : Source) (i : Nat) :=
  if i = s.seed then (RankedRuns.rank s.runs 0).isNone
  else s.literals[i]?.any (· != 0)

structure Source.Legal (s : Source) (v : Assignment) : Prop where
  normal : Normal s.runs
  member : v s.seed ∈ values s.runs
  literal : ∀ i z, s.literals[i]? = some z → v i = z

theorem Source.Legal.awake {s : Source} (ok : s.Legal v) :
    ∀ i, s.nonzero i = true → v i ≠ 0 := by
  intro j h
  unfold nonzero at h
  split at h
  · next same =>
    subst j
    let id : AffineView.View := ⟨false,0⟩
    have lost : RankedRuns.rank s.runs (id.eval (id.inverse.eval 0)) = none := by
      simpa [id,AffineView.View.eval,AffineView.View.inverse] using h
    have inside : id.eval (v s.seed) ∈ values s.runs := by
      simpa [id,AffineView.View.eval] using ok.member
    simpa [id,AffineView.View.eval] using (LateChoice.rank_zero_iff ok.normal id id).mp lost _ inside
  · obtain ⟨z,hit,ne⟩ := (Option.any_eq_true ..).mp h
    rw [ok.literal _ _ hit]
    exact bne_iff_ne.mp ne

theorem Source.Legal.bounds {s : Source} (ok : s.Legal v)
    (built : s.start limit = some t) : ∀ i, known t i = true → Bounded t v i := by
  obtain ⟨d,win,rest⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  intro i has
  unfold known at has
  split at has <;> try contradiction
  next h =>
    refine ⟨_,h,?_⟩
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · next eq =>
      cases h
      rw [←beq_iff_eq.mp eq]
      exact window_ok ok.normal ok.member win
    · rw [Std.HashMap.getElem?_map] at h
      obtain ⟨z,hit,rfl⟩ := Option.map_eq_some_iff.mp h
      simp [Domain.allows,ok.literal _ _ hit]

-- The bound concerns the candidate assignment at this step. No
-- assumption about a later check or a full solution is needed.
theorem Issued.bounded {j} (ok : Issued eqs limit nz t (j,i) cut) :
    ∃ e, eqs[j]? = some e ∧ ∀ v w : Assignment, holds v e → holds w e →
      (∀ k, nz k = true → v k ≠ 0 ∧ cut k ≤ (v k).natAbs) →
      (∀ k ∈ ports e, k ≠ i → v k = w k ∧ Bounded t v k) →
      v i = w i ∧ Bounded t v i ∧ (v i).natAbs ≤ limit := by
  obtain ⟨e,u,b,lookup,keeps,found,put,fit⟩ := ok
  refine ⟨e,lookup,?_⟩
  intro a other left right live haveInputs
  have fresh := (ready found).2.1
  obtain ⟨same,inside⟩ := inferBound_ok (w:=other) (v:=a) (t:=u)
    (fun k here d hit => by
      have diff : k ≠ i := by intro eq; subst k; rw [fresh] at hit; contradiction
      obtain ⟨agree,_,got,valid⟩ := haveInputs k here diff
      cases Option.some.inj (got.symm.trans (keeps _ _ hit))
      exact ⟨agree,valid⟩) left right live found
  exact ⟨same,⟨_,put,inside⟩,fits_ok fit inside⟩

theorem Issued.safe {j} (ok : Issued eqs limit nz t (j,i)) :
    ∃ e, eqs[j]? = some e ∧ ∀ v w : Assignment, holds v e → holds w e →
      (∀ k, nz k = true → v k ≠ 0) →
      (∀ k ∈ ports e, k ≠ i → v k = w k ∧ Bounded t v k) →
      v i = w i ∧ Bounded t v i ∧ (v i).natAbs ≤ limit := by
  obtain ⟨e,pos,step⟩ := ok.bounded
  exact ⟨e,pos,fun v w l r live =>
    step v w l r (fun i h => ⟨live i h,Nat.zero_le _⟩)⟩

-- The caller has charged its heap scan already. Debit the incidence
-- index, one seed, each queue pop and the final pass over all equations.
def charge (eqs : Array Producer) (js : List Nat) := 2*eqs.size + 1 + js.length

def certify (eqs : Array Producer) (limit : Nat) (nz : Nat → Bool) (t : Table)
    (free js : List Nat) (work : Nat) : Option Result := do
  guard (charge eqs js < work)
  let r ← walk eqs limit nz t js
  guard (free.all (known r.bounds))
  guard (eqs.all (rhs limit r.bounds))
  guard ((live eqs (known t)).length = r.writes.length)
  return r

-- Every legal competing prefix uses the same supplying equations as
-- this complete proposal. A missing or oversized bound has no verdict.
theorem certified {free work}
    (ok : certify eqs limit nz t free js work = some result) :
    charge eqs js < work ∧ Valid eqs limit nz t result ∧
    (∀ i ∈ free, known result.bounds i = true) ∧
    (∀ e ∈ eqs, rhs limit result.bounds e = true) ∧
    (result.writes.map Prod.fst).Perm (live eqs (known t)) ∧
    ∀ alt, Writes eqs (fun i => known t i = true) alt →
      ∀ step ∈ alt, Issued eqs limit nz result.bounds step := by
  simp [certify,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨enough,_,hit,all,checked,count,rfl⟩ := ok
  have done := walk_ok hit
  obtain ⟨covered,only⟩ := done.steps.exact count
  refine ⟨enough,done,all,?_,covered,fun alt h k mem => done.issued k (only alt h mem)⟩
  intro e here
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp here
  exact checked i hi

private theorem existing {s : Source} (left : s.Legal v) (right : s.Legal w)
    (same : v s.seed = w s.seed) (start : s.start limit = some t)
    (seen : known t i = true) : v i = w i := by
  by_cases eq : i = s.seed
  · exact eq ▸ same
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  cases h : s.literals[i]? with
  | some z => exact (left.literal _ _ h).trans (right.literal _ _ h).symm
  | none => simp [known,Std.HashMap.getElem?_insert,Std.HashMap.getElem?_map,Ne.symm eq,h] at seen

-- A speculative prefix need only satisfy the equations it has used.
-- All other constraints remain available for a later rejection.
def Executed (eqs : Array Producer) (trace : List (Nat × Nat)) (v : Assignment) :=
  ∀ j k e, (j,k) ∈ trace → eqs[j]? = some e → holds v e

private theorem execute {seen trace} (steps : Writes eqs seen trace)
    (issued : ∀ a ∈ trace, Issued eqs limit nz t a)
    (live : ∀ k, nz k = true → v k ≠ 0)
    (l : Executed eqs trace v) (r : Executed eqs trace w)
    (initial : ∀ k, seen k → v k = w k ∧ Bounded t v k) :
    ∀ i ∈ trace.map Prod.snd, v i = w i ∧ Bounded t v i ∧ (v i).natAbs ≤ limit := by
  induction steps with
  | nil => simp
  | @cons seen j e k tail pos _ _ ready _ ih =>
    obtain ⟨d,found,ok⟩ := (issued _ List.mem_cons_self).safe
    have same := Option.some.inj (found.symm.trans pos)
    subst d
    have step := ok _ _ (l _ _ _ List.mem_cons_self pos) (r _ _ _ List.mem_cons_self pos)
      live (fun i h ne => initial _ ((ready _ h).resolve_left ne))
    refine List.forall_mem_cons.mpr ⟨step,
      ih (fun _ hit => issued _ (List.mem_cons_of_mem _ hit))
        (fun i j e h => l i j e (List.mem_cons_of_mem _ h))
        (fun i j e h => r i j e (List.mem_cons_of_mem _ h)) ?_⟩
    rintro i (rfl|h)
    · exact ⟨step.1,step.2.1⟩
    · exact initial _ h

theorem safe_prefix {s : Source} {free work alt} (start : s.start limit = some t)
    (ok : certify eqs limit s.nonzero t free js work = some result)
    (steps : Writes eqs (fun i => known t i = true) alt)
    (left : s.Legal v) (right : s.Legal w) (same : v s.seed = w s.seed)
    (l : Executed eqs alt v) (r : Executed eqs alt w) :
    ∀ i ∈ alt.map Prod.snd,
      v i = w i ∧ Bounded result.bounds v i ∧ (v i).natAbs ≤ limit := by
  obtain ⟨_,done,_,_,_,all⟩ := certified ok
  refine execute steps (all _ steps) left.awake l r ?_
  intro j seen
  obtain ⟨_,hit,value⟩ := left.bounds start j seen
  exact ⟨existing left right same start seen,_,done.keeps _ _ hit,value⟩

-- This statement uses only the supplying equations. Other guards
-- and any still-unassigned fields can remain outside the table.
theorem Valid.completion {s : Source} (done : Valid eqs limit s.nonzero t result)
    (start : s.start limit = some t)
    (left : s.Legal v) (right : s.Legal w) (same : v s.seed = w s.seed)
    (l : Executed eqs result.writes v) (r : Executed eqs result.writes w) :
    ∀ i, known result.bounds i = true → v i = w i ∧ Bounded result.bounds v i := by
  have prior : ∀ j, known t j = true → v j = w j ∧ Bounded result.bounds v j := by
    intro j seen
    obtain ⟨_,read,value⟩ := left.bounds start j seen
    exact ⟨existing left right same start seen,_,done.keeps _ _ read,value⟩
  intro j hit
  rcases done.covered j hit with seen|written
  · exact prior _ seen
  · obtain ⟨agree,bound,_⟩ := execute done.steps done.issued left.awake l r prior j written
    exact ⟨agree,bound⟩

theorem completion {s : Source} {free work} (start : s.start limit = some t)
    (ok : certify eqs limit s.nonzero t free js work = some result)
    (left : s.Legal v) (right : s.Legal w) (same : v s.seed = w s.seed)
    (l : ∀ e ∈ eqs, holds v e) (r : ∀ e ∈ eqs, holds w e) :
    ∀ i ∈ free, v i = w i ∧ Bounded result.bounds v i := by
  obtain ⟨_,done,all,_⟩ := certified ok
  intro j hit
  exact done.completion start left right same
    (fun _ _ _ _ pos => l _ (Array.mem_of_getElem? pos))
    (fun _ _ _ _ pos => r _ (Array.mem_of_getElem? pos)) j (all j hit)

-- X in [-1,5] supplies x=1-X. Keeping x in [-4,2] bounds its cube
-- by 64. Charging exactly the surviving queue pops leaves one unit.
#guard Id.run do
  let s : Source := ⟨0,[⟨-1,5⟩],(∅ : Std.HashMap Nat Int).insert 1 1⟩
  let some t := s.start 64 | return false
  let es : Array Producer := #[⟨.sub,1,0,2⟩,⟨.mul,2,2,3⟩,⟨.mul,2,3,4⟩]
  let run := fun cap work => certify es cap s.nonzero t [0,2,3,4] [0,1,2] work
  let some r := run 64 11 | return false
  let some d := r.bounds[4]? | return false
  return d.low == some (-64) && d.high == some 32 &&
    (run 63 11).isNone && (run 64 10).isNone

-- A nonzero pivot permits inversion. x*y=x^3 has a bounded y but
-- its forward recheck needs room for x times that bound. A second
-- writer for y instead fails the independent ownership condition.
#guard Id.run do
  let s : Source := ⟨0,[⟨-2,-1⟩,⟨1,2⟩],∅⟩
  let some t := s.start 16 | return false
  let es : Array Producer := #[⟨.mul,0,0,1⟩,⟨.mul,1,0,2⟩,⟨.mul,0,3,2⟩]
  let run := fun jobs cap => certify jobs cap s.nonzero t [0,1,2,3] [0,1,2] 20
  return (run es 16).isSome && (run es 8).isNone &&
    (walk es 8 s.nonzero t [0,1,2]).isSome &&
    (run (es.push ⟨.mul,0,0,3⟩) 16).isNone

#print axioms safe_prefix
#print axioms completion
#print axioms original
#print axioms rhs_ok
#print axioms Issued.bounded
#print axioms Issued.safe
#print axioms Valid.completion
#print axioms certified
end No.DirectedBounds

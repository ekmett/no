import DirectedBounds

/- A partially covered producer graph may share literals and one
   mutable port with the remaining equations. Keep all positions in
   the original equation array and the original wire coordinates. -/
namespace No.DirectedBounds.Attachment
open Separator (Producer)
open AffineView (Assignment)

-- Successful assignment directions. A zero product can bind its
-- output even while the other multiplier remains unknown.
inductive Move (v : Assignment) (seen : Nat → Prop) (e : Producer) : Nat → Prop where
  | forward : seen e.x → seen e.y → Move v seen e e.z
  | left : seen e.y → seen e.z → (e.op = .mul → v e.y ≠ 0) → Move v seen e e.x
  | right : seen e.x → seen e.z → (e.op = .mul → v e.x ≠ 0) → Move v seen e e.y
  | twice : e.op = .add → e.x = e.y → seen e.z → Move v seen e e.x
  | zeroLeft : e.op = .mul → seen e.x → v e.x = 0 → Move v seen e e.z
  | zeroRight : e.op = .mul → seen e.y → v e.y = 0 → Move v seen e e.z

inductive Prefix (eqs : Array Producer) (v : Assignment) :
    (Nat → Prop) → List (Nat × Nat) → Prop where
  | nil : Prefix eqs v seen []
  | cons {seen i e k tail} : eqs[i]? = some e → ¬seen k → Move v seen e k →
      Prefix eqs v (fun j => j = k ∨ seen j) tail → Prefix eqs v seen ((i,k)::tail)

variable {v : Assignment} {eqs : Array Producer} {e : Producer} {seen more : Nat → Prop}
  {i k b limit : Nat} {src : Source} {t : Table} {r : Result} {alt : List (Nat × Nat)}

-- The same assignment direction also transports equality between
-- any two solutions that agree on its already known operands.
theorem Move.agree {w : Assignment} {known : Nat → Prop}
    (fire : Move v known e k) (left : holds v e) (right : holds w e)
    (same : ∀ i, known i → v i = w i) : v k = w k := by
  unfold holds at left right
  cases fire with
  | forward x y => rw [←left,←right,same _ x,same _ y]
  | left y z nz =>
    rw [←same _ y,←same _ z] at right
    cases op : e.op <;> simp [op,signed,SignedText.Op.eval] at left right <;> try omega
    exact Int.eq_of_mul_eq_mul_right (nz op) (left.trans right.symm)
  | right x z nz =>
    rw [←same _ x,←same _ z] at right
    cases op : e.op <;> simp [op,signed,SignedText.Op.eval] at left right <;> try omega
    exact Int.eq_of_mul_eq_mul_left (nz op) (left.trans right.symm)
  | twice add alias z =>
    rw [←same _ z] at right
    simp [add,signed,SignedText.Op.eval,alias] at left right ⊢
    omega
  | zeroLeft mul x zero =>
    rw [←left,←right,←same _ x]
    simp [mul,signed,SignedText.Op.eval,zero]
  | zeroRight mul y zero =>
    rw [←left,←right,←same _ y]
    simp [mul,signed,SignedText.Op.eval,zero]

theorem Move.port (fire : Move v seen e k) : k ∈ ports e := by
  cases fire <;> simp [ports]

-- A zero multiplier that enabled an early output can never serve as
-- a divisor on a later visit to the same row.
private theorem Move.spent (fire : Move v seen e k) (keep : ∀ j, seen j → more j)
    (hit : more k) {j} (later : Move v more e j) : more j := by
  cases fire <;> cases later <;> grind

theorem Prefix.retired (read : eqs[i]? = some e) (fire : Move v seen e k)
    (rest : Prefix eqs v more alt) (keep : ∀ j, seen j → more j) (hit : more k) :
    i ∉ alt.map Prod.fst := by
  induction rest with
  | nil => simp
  | @cons now j f d tail lookup unknown step _ ih =>
    rintro mem
    rcases List.mem_cons.mp mem with eq|later
    · change i = j at eq
      subst j
      cases Option.some.inj (lookup.symm.trans read)
      exact unknown (fire.spent keep hit step)
    · exact ih (fun l h => .inr (keep l h)) (.inr hit) later

-- The initial stall test counts occurrences, so even two reads of
-- one literal are enough to rule out a stalled exterior row.
def pinned (s : Source) (i : Nat) := s.literals[i]?.isSome

def stalled (s : Source) (e : Producer) : Bool :=
  decide (((ports e).filter (pinned s)).length < 2) &&
    !(e.op == .mul && (s.literals[e.x]? == some 0 || s.literals[e.y]? == some 0)) &&
    !(e.op == .add && e.x == e.y && pinned s e.z)

private theorem no_move (ok : stalled src e = true) (legal : src.Legal v)
    (old : ∀ j ∈ ports e, seen j → pinned src j = true) (fire : Move v seen e k) : False := by
  have unique : ¬ (pinned src e.x ∧ pinned src e.y) ∧ ¬ (pinned src e.x ∧ pinned src e.z) ∧
      ¬ (pinned src e.y ∧ pinned src e.z) := by
    have count := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    cases x : pinned src e.x <;> cases y : pinned src e.y <;> cases z : pinned src e.z <;>
      simp [ports,x,y,z] at count ⊢
  have zero {j} (port : j ∈ ports e) (bound : seen j) (val : v j = 0) :
      src.literals[j]? = some 0 := by
    obtain ⟨n,slot⟩ := Option.isSome_iff_exists.mp (old j port bound)
    rw [slot,←legal.literal _ _ slot,val]
  have all : seen e.x → pinned src e.x = true := old _ (by simp [ports])
  have any : seen e.y → pinned src e.y = true := old _ (by simp [ports])
  have out : seen e.z → pinned src e.z = true := old _ (by simp [ports])
  cases fire with
  | forward x y => exact unique.1 ⟨all x,any y⟩
  | left y z _ => exact unique.2.2 ⟨any y,out z⟩
  | right x z _ => exact unique.2.1 ⟨all x,out z⟩
  | twice op same z => simp [stalled,op,same,out z] at ok
  | zeroLeft op x val => simp [stalled,op,zero (by simp [ports]) x val] at ok
  | zeroRight op y val => simp [stalled,op,zero (by simp [ports]) y val] at ok

def internal (u : Table) (e : Producer) := (ports e).all (known u)

def attached (s : Source) (u : Table) (b : Nat) (e : Producer) :=
  stalled s e && (ports e).all fun j => !(known u j) || pinned s j || j == b

-- Before the boundary has a value, an exterior row could see only
-- literals. Once the boundary is known, it cannot be assigned again.
private theorem release {u : Table} (test : attached src u b e = true) (legal : src.Legal v)
    (literals : ∀ j, pinned src j = true → seen j)
    (reach : ∀ j, seen j → known u j = true ∨ seen b)
    (fire : Move v seen e k) (fresh : ¬ seen k) :
    seen b ∧ known u k = false := by
  obtain ⟨wait,shared⟩ := Bool.and_eq_true_iff.mp test
  have touch {j} (mem : j ∈ ports e) (inside : known u j = true) :
      pinned src j = true ∨ j = b := by
    simpa [inside] using List.all_eq_true.mp shared j mem
  have unlocked : seen b := by
    apply Classical.byContradiction
    intro blocked
    apply no_move wait legal _ fire
    intro j mem hit
    rcases touch mem ((reach j hit).resolve_right blocked) with lit|rfl
    · exact lit
    · contradiction
  refine ⟨unlocked,?_⟩
  cases h : known u k with
  | false => rfl
  | true =>
    rcases touch fire.port h with pin|rfl
    · exact (fresh (literals _ pin)).elim
    · contradiction

-- A backward product assignment already checked its divisor. Thus
-- even a zero shortcut in a different order cannot steal its slot.
theorem orientation_seen {j d} {nz : Nat → Bool} {cut} (ok : Issued eqs limit nz t (j,d) cut)
    (live : ∀ i, nz i = true → seen i → v i ≠ 0) (read : eqs[j]? = some e)
    (fire : Move v seen e k) (pending : ¬ seen d) : d = k := by
  obtain ⟨f,u,_,found,_,step,_⟩ := ok
  cases Option.some.inj (found.symm.trans read)
  have member := (ready step).1
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at member
  have inverse : e.op = .mul →
      d = e.z ∨ (d = e.x ∧ (seen e.y → v e.y ≠ 0)) ∨ (d = e.y ∧ (seen e.x → v e.x ≠ 0)) := by
    intro mul
    unfold infer at step
    split at step <;> try contradiction
    · cases step; exact .inl rfl
    · split at step <;> try contradiction
      next good =>
        cases step
        exact .inr (.inr ⟨rfl,live _ (by simpa [mul] using good)⟩)
    · split at step <;> try contradiction
      next good =>
        cases step
        exact .inr (.inl ⟨rfl,live _ (by simpa [mul] using good)⟩)
    · simp [mul] at step
  cases fire <;> grind

theorem orientation {j d} (ok : Issued eqs limit src.nonzero t (j,d))
    (legal : src.Legal v) (read : eqs[j]? = some e)
    (fire : Move v seen e k) (pending : ¬ seen d) : d = k :=
  orientation_seen ok (fun i h _ => legal.awake i h) read fire pending

def jobs (eqs : Array Producer) (t u : Table) :=
  (live eqs (known t)).filter fun i => eqs[i]?.any (internal u)

private theorem keeps {u : Table} (extend : Extends t u) {j} (present : known t j = true) :
    known u j = true := by
  unfold known at present
  split at present <;> try contradiction
  next here => simp [known,extend _ _ here]

theorem inside {j d} {nz cut} (ok : Issued eqs limit nz t (j,d) cut)
    (read : eqs[j]? = some e) : internal t e = true := by
  obtain ⟨f,u,_,found,extend,step,put,_⟩ := ok
  cases Option.some.inj (found.symm.trans read)
  apply List.all_eq_true.mpr
  intro k mem
  rcases (ready step).2.2 _ mem with rfl|prior
  · simp [known,put]
  · exact keeps extend prior

private theorem places (ok : Valid eqs limit src.nonzero t r)
    (size : (jobs eqs t r.bounds).length = r.writes.length) :
    (r.writes.map Prod.fst).Perm (jobs eqs t r.bounds) := by
  refine ok.steps.covers ?_ size
  intro j mem
  refine List.mem_filter.mpr ⟨ok.steps.active mem,?_⟩
  obtain ⟨⟨i,k⟩,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,read,_⟩ := ok.steps.edge hit
  exact (Option.any_eq_true ..).mpr ⟨_,read,inside (ok.issued _ hit) read⟩

-- The boundary address b is a proposal. Every occurrence in every
-- exterior equation is checked against this same original address.
def check (eqs : Array Producer) (s : Source) (b limit : Nat)
    (required js : List Nat) (work : Nat) : Option (Table × Result) := do
  guard (charge eqs js < work)
  let t ← s.start limit
  let r ← walk eqs limit s.nonzero t js
  guard (required.all fun i => known r.bounds i && !(pinned s i))
  guard (eqs.all fun e =>
    if internal r.bounds e then rhs limit r.bounds e else attached s r.bounds b e)
  guard ((jobs eqs t r.bounds).length = r.writes.length)
  return (t,r)

structure Certificate (eqs : Array Producer) (s : Source) (b limit : Nat)
    (required : List Nat) (t : Table) (r : Result) : Prop where
  start : s.start limit = some t
  valid : Valid eqs limit s.nonzero t r
  covered : ∀ j ∈ required, known r.bounds j = true
  right : ∀ e ∈ eqs, internal r.bounds e = true → rhs limit r.bounds e = true
  outer : ∀ e ∈ eqs, internal r.bounds e = false → attached s r.bounds b e = true
  order : (r.writes.map Prod.fst).Perm (jobs eqs t r.bounds)

variable {required js : List Nat} {work : Nat}

theorem checked (ok : check eqs src b limit required js work = some (t,r)) :
    charge eqs js < work ∧ Certificate eqs src b limit required t r := by
  simp [check,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨enough,_,start,_,hit,fields,all,count,rfl,rfl⟩ := ok
  have done := walk_ok hit
  refine ⟨enough,start,done,fun i h => (fields i h).1,?_,?_,places done count⟩
  all_goals
    intro e mem flag
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp mem
    simpa [flag] using all i hi

private theorem literal_known (start : src.start limit = some t) (pin : pinned src k = true) :
    known t k = true := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  obtain ⟨z,slot⟩ := Option.isSome_iff_exists.mp pin
  by_cases h : src.seed = k <;> simp [known,Std.HashMap.getElem?_insert,h,slot]

private theorem written (done : Valid eqs limit src.nonzero t r)
    (hit : (i,k) ∈ r.writes) : known r.bounds k = true := by
  obtain ⟨_,_,_,_,_,_,put,_⟩ := done.issued _ hit
  simp [known,put]

private theorem next (cert : Certificate eqs src b limit required t r)
    (legal : src.Legal v) (read : eqs[i]? = some e) (fresh : ¬ seen k)
    (fire : Move v seen e k) (initial : ∀ j, known t j = true → seen j)
    (reach : ∀ j, seen j → known r.bounds j = true ∨ seen b)
    (pending : ∀ d, (i,d) ∈ r.writes → ¬ seen d) :
    if internal r.bounds e then (i,k) ∈ r.writes else seen b ∧ known r.bounds k = false := by
  cases h : internal r.bounds e with
  | false =>
    exact release (cert.outer _ (Array.mem_of_getElem? read) h) legal
      (fun _ pin => initial _ (literal_known cert.start pin)) reach fire fresh
  | true =>
    have liveRow : i ∈ live eqs (known t) := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (Array.getElem?_eq_some_iff.mp read).choose,?_⟩
      refine (Option.any_eq_true ..).mpr ⟨e,read,List.any_eq_true.mpr ⟨k,fire.port,?_⟩⟩
      have unopened : ¬ known t k = true := fun old => fresh (initial _ old)
      simpa using unopened
    have member : i ∈ jobs eqs t r.bounds :=
      List.mem_filter.mpr ⟨liveRow,(Option.any_eq_true ..).mpr ⟨e,read,h⟩⟩
    obtain ⟨⟨j,d⟩,hit,rfl⟩ := List.mem_map.mp (cert.order.symm.subset member)
    have same := orientation (cert.valid.issued _ hit) legal read fire (pending _ hit)
    subst d
    exact hit

-- Preserve the actual interleaving. In particular, the first exterior
-- write must follow an assignment of b unless b was the seed itself.
private theorem follows (cert : Certificate eqs src b limit required t r)
    (legal : src.Legal v) (run : Prefix eqs v seen alt)
    (initial : ∀ j, known t j = true → seen j)
    (reach : ∀ j, seen j → known r.bounds j = true ∨ seen b)
    (pending : ∀ i ∈ alt.map Prod.fst, ∀ d, (i,d) ∈ r.writes → ¬ seen d) :
    ∀ pre post i k e, alt = pre ++ (i,k)::post → eqs[i]? = some e →
      if internal r.bounds e then (i,k) ∈ r.writes
      else (seen b ∨ b ∈ pre.map Prod.snd) ∧ known r.bounds k = false := by
  induction run with
  | nil => simp
  | @cons now i e k tail read fresh fire rest ih =>
    have fired := next cert legal read fresh fire initial reach (pending i List.mem_cons_self)
    have phase : known r.bounds k = true ∨ (now b ∧ known r.bounds k = false) := by
      split at fired
      · exact .inl (written cert.valid fired)
      · exact .inr fired
    have active := rest.retired read fire (fun j h => .inr h) (.inl rfl)
    have admitted : ∀ j, j = k ∨ now j → known r.bounds j = true ∨ (b = k ∨ now b) := by
      rintro j (rfl|h)
      · exact phase.imp_right fun z => .inr z.1
      · exact (reach j h).imp_right Or.inr
    have later := ih (fun j h => .inr (initial j h)) admitted (by
      intro j mem d owner knownAt
      rcases knownAt with same|old
      · subst d
        split at fired
        · exact active ((cert.valid.steps.owner owner fired) ▸ mem)
        · simp [written cert.valid owner] at fired
      · exact pending j (List.mem_cons_of_mem _ mem) d owner old)
    intro pre post j l f eq loc
    cases pre with
    | nil =>
      cases eq
      cases Option.some.inj (read.symm.trans loc)
      simpa using fired
    | cons a pre =>
      obtain ⟨first,restEq⟩ := List.cons.inj eq
      subst a
      have step := later pre post j l f restEq loc
      simpa only [List.map_cons,List.mem_cons,or_assoc,or_left_comm,or_comm] using step

theorem Certificate.interleaving (cert : Certificate eqs src b limit required t r)
    (legal : src.Legal v) (run : Prefix eqs v (fun j => known t j = true) alt)
    {pre post} (atStep : alt = pre ++ (i,k)::post) (read : eqs[i]? = some e) :
    if internal r.bounds e then (i,k) ∈ r.writes ∧ Issued eqs limit src.nonzero r.bounds (i,k)
    else (known t b = true ∨ b ∈ pre.map Prod.snd) ∧ known r.bounds k = false := by
  have step := follows cert legal run (fun _ h => h)
    (fun _ h => .inl (keeps cert.valid.keeps h))
    (fun _ _ _ hit => cert.valid.steps.fresh _ (List.mem_map_of_mem hit))
    _ _ _ _ _ atStep read
  split
  · next h =>
    rw [if_pos h] at step
    exact ⟨step,cert.valid.issued _ step⟩
  · next h => rw [if_neg h] at step; exact step

-- For the required fields only the used equations need to hold.
-- Untested comparisons and the exterior still constrain full solutions.
theorem Certificate.completion {w : Assignment}
    (cert : Certificate eqs src b limit required t r)
    (left : src.Legal v) (right : src.Legal w) (same : v src.seed = w src.seed)
    (l : Executed eqs r.writes v) (h : Executed eqs r.writes w) :
    ∀ j ∈ required, v j = w j ∧ Bounded r.bounds v j := by
  intro j mem
  exact cert.valid.completion cert.start left right same l h j (cert.covered _ mem)

-- X supplies x = 1-X and hence its cube. An exterior product
-- reads x. A second exterior contact with x², a repeated literal, an
-- immediate zero output or an invertible double invalidates the cut.
#guard Id.run do
  let pins := ((∅ : Std.HashMap Nat Int).insert 1 1).insert 7 0
  let s : Source := ⟨0,[⟨-1,5⟩],pins⟩
  let es : Array Producer := #[⟨.sub,1,0,2⟩,⟨.mul,2,2,3⟩,⟨.mul,2,3,4⟩,⟨.mul,2,5,6⟩]
  let pops := [3,0,1,2]
  let run := fun b extra =>
    let rows := es.push extra
    check rows s b 64 [4] pops (charge rows pops + 1)
  let peer : Producer := ⟨.add,5,1,8⟩
  let some (_,r) := run 2 peer | return false
  return r.writes == [(0,2),(1,3),(2,4)] && (run 0 peer).isNone &&
    (run 2 ⟨.mul,3,5,8⟩).isNone && (run 2 ⟨.add,1,1,8⟩).isNone &&
    (run 2 ⟨.mul,7,5,8⟩).isNone && (run 2 ⟨.add,5,5,7⟩).isNone

#print axioms Move.agree
#print axioms checked
#print axioms Certificate.interleaving
#print axioms Certificate.completion
end No.DirectedBounds.Attachment

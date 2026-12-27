import RangeRefinement

/- Ordinary completion uses uniform cells. After the supplied bits
   run out the retained part of a cell need not be dyadic. Keep the
   entire intersection and construct exact replay addresses separately. -/
namespace No.RangeBound.Preference
set_option autoImplicit false
open Window (Bits scan)

variable {w v : Window} {n i j x : Nat} {cut : Nat → Nat} {bs : Bits}

def Bounds (w : Window) :=
  w.low ≤ w.a ∧ w.a < w.b ∧ w.b ≤ w.high ∧ w.high ≤ 2^32

def Contains (w : Window) (x : Nat) := w.a ≤ x ∧ x < w.b

def cell (w : Window) (n : Nat) := uniform n w.low w.high

def Live (w : Window) (n i : Nat) :=
  i < n ∧ cell w n i < w.b ∧ w.a < cell w n (i+1)

def first (w : Window) (n : Nat) :=
  ((w.a-w.low+1)*n-1)/(w.high-w.low)

def prefer (w : Window) (n hint : Nat) :=
  if cell w n hint < w.b ∧ w.a < cell w n (hint+1) then hint else first w n

def clip (w : Window) (n i : Nat) : Window :=
  {w with
    low := cell w n i, high := cell w n (i+1),
    a := max w.a (cell w n i), b := min w.b (cell w n (i+1))}

theorem first_eq (ok : Bounds w) (pos : 0 < n) (room : w.low+n ≤ w.high) :
    first w n = locate n (cell w n) w.a := by
  unfold Bounds at ok
  let k := locate n (cell w n) w.a
  obtain ⟨_,lo,hi⟩ := (even pos room).located (a:=w.a) ok.1 (by omega)
  change w.low + (w.high-w.low)*k/n ≤ w.a at lo
  change w.a < w.low + (w.high-w.low)*(k+1)/n at hi
  have l : (w.high-w.low)*k < (w.a-w.low+1)*n := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have r : (w.a-w.low+1)*n ≤ (w.high-w.low)*(k+1) := (Nat.le_div_iff_mul_le pos).mp (by omega)
  rw [Nat.mul_comm] at l
  rw [Nat.mul_comm (w.high-w.low)] at r
  have wide : 0 < w.high-w.low := by omega
  change ((w.a-w.low+1)*n-1)/(w.high-w.low) = k
  apply Nat.le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul wide).mpr (by rw [Nat.succ_eq_add_one]; omega))
  · exact (Nat.le_div_iff_mul_le wide).mpr (by omega)

theorem chosen (ok : Bounds w) (hint : i < n) (room : w.low+n ≤ w.high) :
    Live w n (prefer w n i) ∧ (Live w n i → prefer w n i = i) ∧
    (¬ Live w n i → ∀ j, Live w n j → prefer w n i ≤ j) := by
  have pos : 0 < n := by omega
  have part : Partition n w.low w.high (cell w n) := even pos room
  unfold Bounds at ok
  obtain ⟨lt,left,right⟩ := part.located (a:=w.a) ok.1 (by omega)
  unfold prefer Live
  split
  next good => exact ⟨⟨hint,good⟩,fun _ => rfl,fun bad => False.elim (bad ⟨hint,good⟩)⟩
  next bad =>
    rw [first_eq ok pos room]
    refine ⟨⟨lt,by omega,right⟩,fun h => False.elim (bad h.2),?_⟩
    rintro _ j ⟨_,_,h⟩
    by_cases early : j+1 < locate n (cell w n) w.a
    · have := part.strict early (Nat.le_of_lt lt); omega
    by_cases eq : j+1 = locate n (cell w n) w.a
    · rw [eq] at h; omega
    omega

theorem retained : Contains (clip w n i) x ↔
    Contains w x ∧ cell w n i ≤ x ∧ x < cell w n (i+1) := by
  simp only [Contains,clip]
  omega

private theorem clipped (ok : Bounds w) (room : w.low+n ≤ w.high) (live : Live w n i) :
    Bounds (clip w n i) := by
  unfold Bounds at ok
  unfold Live at live
  have part : Partition n w.low w.high (cell w n) := even (by omega) room
  have := part.rises _ live.1
  have bound : cell w n (i+1) ≤ w.high := by
    by_cases e : i+1 = n
    · rw [e,part.last]; exact Nat.le_refl _
    have := part.strict (show i+1 < n by omega) (Nat.le_refl _)
    rw [part.last] at this
    omega
  simp only [Bounds,clip]
  omega

-- The clipped window and a replay can have different known intervals,
-- but the arithmetic cell and all normalization counters coincide.
def Same (w v : Window) :=
  w.low = v.low ∧ w.high = v.high ∧ w.emitted = v.emitted ∧ w.deferred = v.deferred

private theorem Same.trans {u : Window} (l : Same w v) (r : Same v u) : Same w u :=
  ⟨l.1.trans r.1,l.2.1.trans r.2.1,l.2.2.1.trans r.2.2.1,l.2.2.2.trans r.2.2.2⟩

private theorem scan_same (n : Nat) (cut : Nat → Nat) (w : Window) (data : Bits) :
    Same w (scan n cut w data).known := by
  induction data generalizing w with
  | nil => rw [scan.eq_def]; cases w.offer n cut <;> exact ⟨rfl,rfl,rfl,rfl⟩
  | cons b data ih =>
    rw [scan.eq_def]
    cases w.offer n cut with
    | some => exact ⟨rfl,rfl,rfl,rfl⟩
    | none => exact Same.trans (by cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩) (ih (w.halve b))

-- The fallback numerator also fits the Rust uniform decoder's word.
theorem product (ok : Bounds w) (pos : 0 < n) (limit : n ≤ 2^30) :
    0 < (w.a-w.low+1)*n ∧ (w.a-w.low+1)*n < 2^64 := by
  unfold Bounds at ok
  have cap := Nat.mul_le_mul (by omega : w.a-w.low+1 ≤ 2^32) limit
  exact ⟨Nat.mul_pos (by omega) pos,by omega⟩

-- Choose only as many extra bits as the scan needs for this slot.
-- The last bit is consumed exactly when the branch becomes forced.
private theorem finish {w : Window} {bs : Bits} (ok : w.Valid bs) (part : Partition n w.low w.high cut)
    (here : Contains w x) (slot : i < n ∧ cut i ≤ x ∧ x < cut (i+1)) :
    ∃ more, let r := scan n cut w more
      r.choice = some i ∧ r.unused = [] ∧ Contains r.known x := by
  unfold Contains at here
  have bounds := ok.bounds
  have owns := (part.exclusive (addr:=x) (by omega) (by omega) i).mpr slot
  obtain ⟨lt,lo,hi⟩ := part.located (a:=w.a) bounds.1 (by omega)
  cases offered : w.offer n cut with
  | some k =>
    simp only [Window.offer] at offered
    split at offered
    next stop =>
      cases offered
      have eq := (part.exclusive (addr:=x) (by omega) (by omega)
        (locate n cut w.a)).mpr ⟨lt,by omega,by omega⟩
      refine ⟨[],?_⟩
      rw [scan.eq_def,Window.offer,if_pos stop]
      exact ⟨congrArg some (eq.symm.trans owns),rfl,here⟩
    · contradiction
  | none =>
    have width : 1 < w.b-w.a := by
      simp only [Window.offer] at offered
      split at offered <;> first | contradiction | omega
    let bit := decide ((w.a+w.b)/2 ≤ x)
    have next := Window.extended ok width bit
    have small : (w.halve bit).b - (w.halve bit).a < w.b-w.a := by
      cases bit <;> simp [Window.halve] <;> omega
    have p : Partition n (w.halve bit).low (w.halve bit).high cut := by
      cases bit <;> exact part
    have point : Contains (w.halve bit) x := by
      simp [Contains,Window.halve,bit]; split <;> simp <;> omega
    obtain ⟨more,done⟩ := finish next p point slot
    exact ⟨bit::more,by rw [scan.eq_def,offered]; exact done⟩
termination_by w.b-w.a


def extend (s : Cursor) (more : Bits) := {s with rest := s.rest ++ more}

private theorem take_more {s t : Cursor} {r : Request} (hit : s.take r = some t) (more : Bits) :
    (extend s more).take r = some (extend t more) := by
  simp only [Cursor.take,extend] at hit ⊢
  split at hit <;> try contradiction
  next legal =>
    rw [if_pos legal]
    split at hit
    next one =>
      rw [if_pos one]
      split at hit <;> try contradiction
      next zero => cases hit; rw [if_pos zero]
    next many =>
      rw [if_neg many]
      split at hit <;> try contradiction
      next chosen =>
        cases hit
        let q := scan r.count (r.boundary s.window) s.window s.rest
        have add : scan r.count (r.boundary s.window) s.window (s.rest ++ more) =
            {q with unused := q.unused ++ more} := by
          simpa [q,chosen] using Window.append s.window r.count (r.boundary s.window) s.rest more
        simp [add,q,chosen,Window.Read.state,Window.Read.target,List.take_append_of_le_length]
        omega

theorem replay_more {s : Cursor} {past : List Request} (hit : replay bs past = some s)
    (more : Bits) : replay (bs ++ more) past = some (extend s more) := by
  suffices ∀ (xs : List Request) (u : Cursor), xs.foldlM Cursor.take u = some s →
      xs.foldlM Cursor.take (extend u more) = some (extend s more) from this past (.start bs) hit
  intro xs
  induction xs with
  | nil => intro u h; cases h; rfl
  | cons r xs ih =>
    intro u h
    obtain ⟨t,one,rest⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨_,take_more one more,ih _ rest⟩


variable {input pref : Bits} {past : List Request} {s : Cursor}

def request (n i : Nat) : Request := ⟨n,[],i⟩

def Exact (pref : Bits) (past : List Request) (w : Window) :=
  ∃ input, pref <+: input ∧ replay input past = some ⟨w,input,[]⟩

-- The first transition resumes a pending scan. Subsequent transitions
-- start immediately after the last bit consumed by an exact replay.
private structure Ready (s : Cursor) (input : Bits) (n : Nat) (w : Window) : Prop where
  valid : w.Valid input
  same : Same s.window w
  resume : ∀ more, scan n (cell s.window n) s.window (s.rest ++ more) =
    scan n (cell w n) w more

private theorem pending (ok : s.Valid input) (pos : 0 < n) (limit : n ≤ 2^30)
    (wait : (scan n (cell s.window n) s.window s.rest).choice = none) :
    Ready s input n (scan n (cell s.window n) s.window s.rest).known := by
  have part : Partition n s.window.low s.window.high (cell s.window n) :=
    even pos (by have := ok.room; omega)
  obtain ⟨used,rest,fit⟩ := Window.scanned ok.range part s.rest
  have same := scan_same n (cell s.window n) s.window s.rest
  constructor
  · rw [fit.pending wait,List.append_nil] at rest
    subst used; rw [ok.same]
    exact fit.valid
  · exact same
  intro more
  have eq : cell s.window n = cell (scan n (cell s.window n) s.window s.rest).known n :=
    by simpa only [cell] using congr (congrArg (uniform n) same.1) same.2.1
  have resumed := Window.append s.window n (cell s.window n) s.rest more
  simp only [wait,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at resumed
  exact resumed.trans (by rw [← eq])

private theorem forced {t : Window} (ok : replay input past = some s)
    (legal : 1 < n) (limit : n ≤ 2^30)
    (picked : (scan n (cell s.window n) s.window s.rest).choice = some i)
    (all : (scan n (cell s.window n) s.window s.rest).unused = [])
    (target : (scan n (cell s.window n) s.window s.rest).target (cell s.window n) i = t) :
    replay input (past ++ [request n i]) = some ⟨t.renormalize,input,[]⟩ := by
  have split := (replayed ok).same
  rw [replay,List.foldlM_append]
  unfold replay at ok
  rw [ok]
  simp only [List.foldlM_cons,List.foldlM_nil,Option.bind_eq_bind,Option.bind_some]
  refine Option.bind_eq_some_iff.mpr ⟨_,?_,rfl⟩
  have valid : (request n i).valid := by simp [request,Request.valid,limit]; omega
  rw [Cursor.take,if_pos valid,if_neg (by change n ≠ 1; omega)]
  change (if (scan n (cell s.window n) s.window s.rest).choice = some i then _ else _) = _
  rw [if_pos picked]
  unfold cell at picked all target
  simp [request,Request.boundary,Window.Read.state,picked,all,target,split]


def Covers (w : Window) (P : Window → Prop) :=
  ∀ x, Contains w x → ∃ v, Same w v ∧ Contains v x ∧ P v

private theorem Ready.force (ok : Ready s input n w) (pastOK : replay input past = some s)
    (legal : 1 < n) (limit : n ≤ 2^30) (here : Contains w x)
    (slot : i < n ∧ cell w n i ≤ x ∧ x < cell w n (i+1)) :
    ∃ v, Same (clip w n i) v ∧ Contains v x ∧
      Exact input (past ++ [request n i]) v.renormalize := by
  have shape := ok.same
  have room := (replayed pastOK).room
  have part : Partition n w.low w.high (cell w n) := even (by omega) (by unfold Same at shape; omega)
  obtain ⟨more,picked,all,point⟩ := finish ok.valid part here slot
  let r := scan n (cell w n) w more
  let v := r.target (cell w n) i
  have same := scan_same n (cell w n) w more
  refine ⟨v,⟨rfl,rfl,same.2.2.1,same.2.2.2⟩,point,
    input ++ more,List.prefix_append _ _,?_⟩
  apply forced (replay_more pastOK more) legal limit
  · exact (congrArg Window.Read.choice (ok.resume more)).trans picked
  · exact (congrArg Window.Read.unused (ok.resume more)).trans all
  · change (scan n (cell s.window n) s.window (s.rest ++ more)).target (cell s.window n) i = _
    rw [ok.resume,show cell s.window n = cell w n by unfold cell; rw [shape.1,shape.2.1]]

-- Normalization is an affine doubling of both intervals. Each slot
-- in the new interval descends from exactly one old integer slot.
private theorem rescale {P : Window → Prop} (fuel : Nat)
    (bounds : Bounds w) (cover : Covers w (fun v => P (v.settle fuel))) :
    Bounds (w.settle fuel) ∧ Covers (w.settle fuel) P := by
  induction fuel generalizing w with
  | zero => exact ⟨bounds,cover⟩
  | succ fuel ih =>
    rw [Window.settle]
    cases step : w.shift with
    | none =>
      refine ⟨bounds,fun x h => ?_⟩
      obtain ⟨v,matchV,here,proved⟩ := cover _ h
      have vs : v.shift = none := by
        simp only [Window.shift,matchV.1,matchV.2.1] at step ⊢
        exact step
      rw [Window.settle,vs] at proved
      exact ⟨v,matchV,here,proved⟩
    | some base =>
      have range : base ≤ w.low ∧ w.high ≤ base + 2^31 := by
        unfold Window.shift at step
        unfold Bounds at bounds
        grind
      apply ih
      · simp only [Bounds,Window.move] at *
        omega
      intro x h
      have source : Contains w (base + x/2) := by
        simp only [Bounds,Contains,Window.move] at *
        omega
      obtain ⟨v,matchV,here,proved⟩ := cover _ source
      have vs : v.shift = some base := by
        simp only [Window.shift,matchV.1,matchV.2.1] at step ⊢
        exact step
      rw [Window.settle,vs] at proved
      refine ⟨v.move base,?_,?_,proved⟩
      · simp [Window.move,Same,matchV.1,matchV.2.1,matchV.2.2.1,matchV.2.2.2]
      · simp only [Contains,Window.move] at h here ⊢
        omega


-- The invariant is closed under later choices, even if the known
-- intersection spans a non-power-of-two number of slots.
structure Covered (pref : Bits) (past : List Request) (w : Window) : Prop where
  bounds : Bounds w
  room : 2^30 < w.high-w.low
  cover : Covers w (Exact pref past)

def descend (w : Window) (n i : Nat) := (clip w n i).renormalize

private theorem advance (ok : Bounds w) (room : w.low+n ≤ w.high)
    (live : Live w n i)
    (force : ∀ x, Contains w x → cell w n i ≤ x → x < cell w n (i+1) →
      ∃ v, Same (clip w n i) v ∧ Contains v x ∧
        Exact pref (past ++ [request n i]) v.renormalize) :
    Covered pref (past ++ [request n i]) (descend w n i) := by
  have all : Bounds (descend w n i) ∧
      Covers (descend w n i) (Exact pref (past ++ [request n i])) := by
    apply rescale 32 (clipped ok room live)
    intro x h
    obtain ⟨here,l,r⟩ := retained.mp h
    exact force x here l r
  obtain ⟨bounds,cover⟩ := all
  refine ⟨bounds,?_,cover⟩
  obtain ⟨v,eq,_,_,_,hit⟩ := cover _ ⟨Nat.le_refl _,bounds.2.1⟩
  rw [eq.1,eq.2.1]
  exact (replayed hit).room

def unfinished (s : Cursor) (n : Nat) := scan n (cell s.window n) s.window s.rest

theorem resume (start : replay input past = some s) (legal : 1 < n) (limit : n ≤ 2^30)
    (wait : (unfinished s n).choice = none) (hint : i < n) :
    let u := (unfinished s n).known
    Live u n (prefer u n i) ∧ ∀ j, Live u n j →
      Covered input (past ++ [request n j]) (descend u n j) := by
  have cursor := replayed start
  have ready := pending cursor (by omega : 0 < n) limit wait
  have bounds : Bounds (unfinished s n).known := ready.valid.bounds
  have room : (unfinished s n).known.low + n ≤ (unfinished s n).known.high := by
    have shape := ready.same
    have := cursor.room
    unfold Same at shape
    unfold unfinished
    omega
  refine ⟨(chosen bounds hint room).1,?_⟩
  intro j live
  apply advance bounds room live
  exact fun _ h l r => ready.force start legal limit h ⟨live.1,l,r⟩

theorem Covered.child (c : Covered pref past w) (legal : 1 < n) (limit : n ≤ 2^30)
    (live : Live w n i) :
    Covered pref (past ++ [request n i]) (descend w n i) := by
  apply advance c.bounds (by have := c.room; omega) live
  intro x here l r
  obtain ⟨v,same,point,input,sub,hit⟩ := c.cover x here
  have ready : Ready ⟨v,input,[]⟩ input n v :=
    ⟨(replayed hit).range,⟨rfl,rfl,rfl,rfl⟩,fun _ => rfl⟩
  have cells : cell w n = cell v n := by unfold cell; rw [same.1,same.2.1]
  rw [cells] at l r
  obtain ⟨target,shape,kept,addr,added,done⟩ :=
    ready.force hit legal limit point ⟨live.1,l,r⟩
  refine ⟨target,Same.trans ?_ shape,kept,addr,sub.trans added,done⟩
  exact ⟨congrFun cells _,congrFun cells _,same.2.2.1,same.2.2.2⟩

theorem Covered.terminal (c : Covered pref past w) {α : Type} (answer : Option α) :
    ∃ input v, pref <+: input ∧ Same w v ∧
      replay input past = some ⟨v,input,[]⟩ ∧
      receive (input,past,answer) = some ((Cursor.mk v input []).receipt answer) ∧
      ((Cursor.mk v input []).receipt answer).ok := by
  obtain ⟨v,shape,_,input,sub,done⟩ := c.cover _ ⟨Nat.le_refl _,c.bounds.2.1⟩
  exact ⟨input,v,sub,shape,done,by simp [receive,done],((replayed done).interval answer).1⟩


private theorem determined {u t : Cursor} (one : s.take (request n i) = some u)
    (two : s.take (request n j) = some t) : i = j := by
  simp only [Cursor.take,request,Request.boundary,List.isEmpty_nil,↓reduceIte] at one two
  split at one <;> try contradiction
  split at two <;> try contradiction
  split at one <;> split at two <;> try contradiction
  all_goals
    split at one <;> split at two <;> try contradiction
    grind

-- Replaying a sibling remains possible after the preferred address
-- was chosen. The two finite witnesses cannot extend one another.
theorem siblings {a b : Bits} {u t : Cursor}
    (one : replay a (past ++ [request n i]) = some u)
    (two : replay b (past ++ [request n j]) = some t)
    (diff : i ≠ j) : ¬ a <+: b := by
  rintro ⟨more,rfl⟩
  have carried := replay_more one more
  simp only [replay,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,
    Option.bind_eq_bind,Option.bind_eq_some_iff] at carried two
  obtain ⟨s,h,x,take,_⟩ := carried
  obtain ⟨r,k,y,read,_⟩ := two
  cases Option.some.inj (h.symm.trans k)
  exact diff (determined take read)


-- Only genuine ordinary splits invoke prefer. Arity one is handled
-- separately by Cursor.singleton and consumes no input.
structure Hint where
  arity : Nat
  index : Nat
  many : 1 < arity
  limit : arity ≤ 2^30
  inside : index < arity

def follow (w : Window) : List Hint → List Request × Window
  | [] => ([],w)
  | h::hs =>
    let i := prefer w h.arity h.index
    let (rest,last) := follow (descend w h.arity i) hs
    (request h.arity i :: rest,last)

theorem Covered.followed (c : Covered pref past w) (hints : List Hint) :
    Covered pref (past ++ (follow w hints).1) (follow w hints).2 := by
  induction hints generalizing w past with
  | nil => simpa [follow]
  | cons h hs ih =>
    have live := (chosen c.bounds h.inside (by have := c.room; have := h.limit; omega)).1
    simpa only [follow,List.append_assoc,List.singleton_append] using
      ih (c.child h.many h.limit live)

theorem completion (start : replay input past = some s) (h : Hint) (hs : List Hint)
    (wait : (unfinished s h.arity).choice = none) :
    let run := follow (unfinished s h.arity).known (h::hs)
    Covered input (past ++ run.1) run.2 := by
  obtain ⟨live,all⟩ := resume start h.many h.limit wait h.inside
  simpa only [follow,List.append_assoc,List.singleton_append] using (all _ live).followed hs

-- After a leading one, the first third is unreachable. The retained
-- middle third still admits its last fifth.
#guard Id.run do
  let pending := unfinished (.start [true]) 3
  let hints : List Hint := [⟨3,0,by decide,by decide,by decide⟩,⟨5,4,by decide,by decide,by decide⟩]
  return pending.choice.isNone && (follow pending.known hints).1.map Request.index == [1,4]

#print axioms first_eq
#print axioms product
#print axioms retained
#print axioms chosen
#print axioms replay_more
#print axioms resume
#print axioms Covered.child
#print axioms Covered.terminal
#print axioms siblings
#print axioms completion
end No.RangeBound.Preference

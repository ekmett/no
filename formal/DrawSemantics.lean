import DrawCursor

/- A rank can have witnesses in several clauses. The public sequence
   forgets those choices. A successful cursor still identifies its
   specific original private row. -/
namespace No.DrawCursor
open AnswerShuffle
open AnswerSupport (Projection)

abbrev Witness := Cursor → Key → Prop

-- The caller specifies which positions can establish each key.
-- A checker error conveys no negative information about that position.
structure Checked (p : Plan) (q : Projection) (valid : Witness) : Prop where
  exact : ∀ i k, q.key? i = some k → (q.accepts k = true ↔
    ∃ b j, Inside p ⟨i,b,j⟩ ∧ valid ⟨i,b,j⟩ k)
  inspect : ∀ c k, Inside p c → q.key? c.rank = some k →
    match p.inspect c with
    | .hit => valid c k
    | .miss => ¬ valid c k
    | .mismatch => ∀ j, c.row ≤ j → Inside p {c with row := j} → ¬ valid {c with row := j} k
    | .error => True

private def remains (p : Plan) (valid : Witness) (c : Cursor) (k : Key) :=
  ∃ b j, Inside p ⟨c.rank,b,j⟩ ∧ valid ⟨c.rank,b,j⟩ k ∧
    c.branch ≤ b ∧ (c.branch = b → c.row ≤ j)

-- A pending supported key must still have a witness at or after
-- the saved position. Releasing that rank twice would lose the head.
def Future (p : Plan) (q : Projection) (valid : Witness) (s : State) (keys : List Key) :=
  ∃ tail, visit q s.deck s.slots = some tail ∧
    match s.pending with
    | none => keys = tail.filter q.accepts
    | some c => ∃ k, q.key? c.rank = some k ∧ keys = (k :: tail).filter q.accepts ∧
        (q.accepts k = true → remains p valid c k)

theorem initial {p q valid ts keys} :
    Future p q valid (start q.size ts) keys ↔ sample q ts = some keys := by
  rw [sampled,Option.map_eq_some_iff]
  simp [Future,start,eq_comm]

theorem initial_order {p valid ts} {q : Projection} (distinct : q.keys.Nodup) (choices : ts ∈ transcripts q.size) :
    ∃ keys, sample q ts = some keys ∧ keys.Perm (q.keys.filter q.accepts) ∧
      Live p (start q.size ts) ∧ Future p q valid (start q.size ts) keys := by
  have mem := (AnswerShuffle.complete distinct).mem_iff.mp (List.mem_map_of_mem choices)
  obtain ⟨ys,order,eq⟩ := List.mem_map.mp mem
  have same := (((AnswerOrder.permutations distinct).2 ys).mp order).filter q.accepts
  exact ⟨_,eq.symm,same,⟨choices,by simp [start]⟩,initial.mpr eq.symm⟩

private theorem reserve_future {p q valid s keys c t}
    (ok : Checked p q valid) (before : Future p q valid s keys)
    (take : select s = some (c,t)) : t.pending = some c ∧ Future p q valid t keys := by
  unfold select at take
  split at take
  · cases take
    exact ⟨by assumption,before⟩
  next free =>
    split at take
    · next slot rest slots =>
      obtain ⟨⟨rank,deck⟩,removed,res⟩ := Option.bind_eq_some_iff.mp take
      cases res
      obtain ⟨all,visited,body⟩ := before
      simp [slots,visit_step,reserve,removed,Option.bind_eq_some_iff] at visited
      obtain ⟨_,⟨key,read,rfl⟩,tail,draw,rfl⟩ := visited
      rw [free] at body
      refine ⟨rfl,tail,draw,key,read,body,?_⟩
      intro accepted
      obtain ⟨b,j,inRange,hit⟩ := (ok.exact _ _ read).mp accepted
      exact ⟨b,j,inRange,hit,Nat.zero_le _,fun _ => Nat.zero_le _⟩
    · contradiction

private theorem retain {p : Plan} {c : Cursor} {w k valid skip}
    (present : p.widths[c.branch]? = some w)
    (no : ∀ j, c.row ≤ j → (skip = true ∨ c.row = j) →
      Inside p {c with row := j} → ¬ valid {c with row := j} k)
    (owed : remains p valid c k) :
    ∃ u, following p c w skip = some u ∧ remains p valid u k := by
  obtain ⟨b,j,pos,hit,after,prior⟩ := owed
  have further (same : c.branch = b) : skip = false ∧ c.row < j ∧ j < w := by
    subst b
    have keep : ¬ (skip = true ∨ c.row = j) := fun h => no j (prior rfl) h pos hit
    obtain ⟨_,got,inside⟩ := pos
    obtain rfl := Option.some.inj (got.symm.trans present)
    have := prior rfl
    exact ⟨by cases skip <;> simp_all,by omega,inside⟩
  unfold following
  split
  · refine ⟨_,rfl,b,j,pos,hit,after,fun same => ?_⟩
    exact (further same).2.1
  · next last =>
    have later : c.branch < b := by
      by_cases eq : c.branch = b
      · obtain ⟨falseSkip,less,inside⟩ := further eq
        simp [falseSkip] at last
        omega
      · omega
    have inBounds : b < p.widths.size := by
      obtain ⟨_,got,_⟩ := pos
      exact (Array.getElem?_eq_some_iff.mp got).choose
    rw [if_pos (by omega : c.branch+1 < p.widths.size)]
    exact ⟨_,rfl,b,j,pos,hit,later,fun _ => Nat.zero_le _⟩

private theorem empty {p q valid s keys} (before : Future p q valid s keys)
    (done : finished s = true) : keys = [] := by
  obtain ⟨tail,seen,pending⟩ := before
  simp [finished] at done
  rw [done.1] at pending
  cases h : s.slots with
  | nil =>
    simp [h,visit_nil,done.2] at seen
    simp [pending,seen]
  | cons => simp [h,visit_step,reserve,Deck.remove,guard,done.2,Option.bind_eq_some_iff] at seen

private theorem missed {p q valid t keys c w skip}
    (before : Future p q valid t keys) (held : t.pending = some c)
    (present : p.widths[c.branch]? = some w)
    (no : ∀ k, q.key? c.rank = some k → ∀ j, c.row ≤ j → (skip = true ∨ c.row = j) →
      Inside p {c with row := j} → ¬ valid {c with row := j} k) (events) :
    Future p q valid {t with pending := following p c w skip,events} keys := by
  obtain ⟨tail,seen,pending⟩ := before
  rw [held] at pending
  obtain ⟨k,read,rfl,owe⟩ := pending
  refine ⟨tail,seen,?_⟩
  cases target : following p c w skip with
  | none =>
    have rejected : q.accepts k = false := by
      cases hit : q.accepts k with
      | false => rfl
      | true =>
        obtain ⟨_,kept,_⟩ := retain present (no k read) (owe hit)
        rw [target] at kept
        contradiction
    simp [rejected]
  | some u =>
    have rank : u.rank = c.rank := by
      unfold following at target
      split at target <;> try split at target
      all_goals cases target <;> rfl
    refine ⟨k,by rw [rank,read],rfl,fun yes => ?_⟩
    obtain ⟨v,eq,rest⟩ := retain present (no k read) (owe yes)
    rwa [← Option.some.inj (eq.symm.trans target)]

def Observed (p : Plan) (q : Projection) (valid : Witness) (keys : List Key) (out : Result) :=
  match out.status with
  | .pause | .error _ => Future p q valid out.state keys
  | .done => keys = []
  | .found c => ∃ k tail, q.key? c.rank = some k ∧ valid c k ∧ keys = k :: tail ∧
      Future p q valid out.state tail
  | .badSlot | .badCursor => False

private theorem found {p q valid t keys c} (ok : Checked p q valid)
    (before : Future p q valid t keys) (held : t.pending = some c)
    (inside : Inside p c) (hit : p.inspect c = .hit) (events) :
    Observed p q valid keys ⟨.found c,{t with pending := none,events}⟩ := by
  obtain ⟨tail,seen,pending⟩ := before
  rw [held] at pending
  obtain ⟨k,read,rfl,_⟩ := pending
  have yes := ok.inspect c k inside read
  rw [hit] at yes
  have accepted := (ok.exact _ _ read).mpr ⟨c.branch,c.row,inside,yes⟩
  exact ⟨_,_,read,yes,by simp [accepted],tail,seen,rfl⟩

private theorem run {p q valid s keys fuel out} (ok : Checked p q valid)
    (before : Future p q valid s keys) (step : next p s fuel = out)
    (slot : out.status ≠ .badSlot) (cursor : out.status ≠ .badCursor) :
    Observed p q valid keys out := by
  induction fuel generalizing s with
  | zero =>
    rw [next] at step
    split at step
    · cases step; exact empty before (by assumption)
    · cases step; exact before
  | succ n ih =>
    rw [next] at step
    split at step
    · cases step; exact empty before (by assumption)
    split at step
    · cases step; exact (slot rfl).elim
    next c t selected =>
      obtain ⟨held,current⟩ := reserve_future ok before selected
      cases present : p.widths[c.branch]? with
      | none => simp [inspect,present] at step; cases step; exact (cursor rfl).elim
      | some w =>
        by_cases inside : c.row < w
        · have range : Inside p c := ⟨w,present,inside⟩
          cases reply : p.inspect c <;> simp [inspect,present,inside,reply] at step
          · apply ih _ step
            apply missed current held present _ _
            intro k read j more _
            have excluded := ok.inspect c k range read
            rw [reply] at excluded
            exact excluded j more
          · apply ih _ step
            apply missed current held present _ _
            intro k read j _ eq _
            have excluded := ok.inspect c k range read
            rw [reply] at excluded
            obtain rfl := eq.resolve_left (by decide)
            exact excluded
          · cases step; exact found ok current held range reply _
          · cases step; exact current
        · simp [inspect,present,inside] at step
          cases step; exact (cursor rfl).elim

-- Reusable after every call. A pause or checker error preserves the
-- remaining sequence. A hit consumes exactly the head and no other key.
theorem advance_future {p q valid s keys} (ok : Checked p q valid)
    (shape : Positive p) (live : Live p s) (before : Future p q valid s keys) (fuel) :
    let out := next p s fuel
    Live p out.state ∧ Observed p q valid keys out := by
  obtain ⟨after,slot,cursor⟩ := safe shape live fuel
  exact ⟨after,run ok before rfl slot cursor⟩

-- This specialization exposes the order for a full choice transcript.
-- It allows early suspension and does not require a successful checker.
theorem draw {p q valid ts} (ok : Checked p q valid)
    (shape : q.size = 0 ∨ Positive p) (distinct : q.keys.Nodup)
    (choices : ts ∈ transcripts q.size) (fuel) :
    let out := next p (start q.size ts) fuel
    ∃ keys, sample q ts = some keys ∧ keys.Perm (q.keys.filter q.accepts) ∧
      Live p out.state ∧ Observed p q valid keys out := by
  obtain ⟨keys,read,perm,live,before⟩ := initial_order (p:=p) (valid:=valid) distinct choices
  refine ⟨keys,read,perm,?_⟩
  rcases shape with zero | positive
  · have done : finished (start q.size ts) = true := by
      simp [finished,start,AnswerShuffle.start,zero]
    have nil := empty before done
    cases fuel <;> simp only [next,done,if_true] <;> exact ⟨live,nil⟩
  · exact advance_future ok positive live before fuel

#print axioms initial
#print axioms initial_order
#print axioms advance_future
#print axioms draw
end No.DrawCursor

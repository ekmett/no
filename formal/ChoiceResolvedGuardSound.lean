import ChoiceResolvedGuard
import ChoiceResolvedSound

namespace No.ChoiceRelation.Resolved
set_option autoImplicit false
open Partial (Link Reduction)
open ChoiceTape (Within)

theorem Guard.allows_number {g : Guard} {n : Nat} :
    g.allows (n+1) ↔ n < 2^256 ∧ g.test.accept n := by
  simp [Guard.allows]
  omega

theorem Guard.allows_iff {g : Guard} {v : Nat} :
    g.allows v ↔ ∃ n, v = n+1 ∧ n < 2^256 ∧ g.test.accept n := by
  cases v with
  | zero => simp [Guard.allows]
  | succ n => simp [Guard.allows_number]

variable {base : Nat} {rows : List Data} {conditions : List GuardCheck}
  {js vs full : List Nat} {q : Reduction}

-- A source digit activates its own comparisons. Even for disequality,
-- neither a missing key nor an opaque terminal can satisfy one.
theorem Holds.number {c : GuardCheck} {ks : List Nat} (h : Holds conditions js ks)
    (mem : c ∈ conditions) (active : js[c.site]? = some c.ordinal) :
    ∃ n, ks[c.guard.row]? = some (n+1) ∧ n < 2^256 ∧ c.guard.test.accept n := by
  obtain ⟨v,read,allowed⟩ := h c mem active
  obtain ⟨n,rfl,bound,test⟩ := Guard.allows_iff.mp allowed
  exact ⟨n,read,bound,test⟩

private abbrev Matches (base : Nat) (rows : List Data) (conditions : List GuardCheck)
    (js : List Nat) :=
  Valid base rows js ∧ Holds conditions js (computed base rows js)

private theorem restoreGuarded (ok : Within (widths rows) js) (sound : Sound base rows)
    (codes : Within (slots base rows) vs) :
    constraints base rows (js ++ vs) ∧ Holds conditions js (keys base rows vs) ↔
      Matches base rows conditions js ∧ numbered base rows js = js ++ vs := by
  rw [restore ok sound codes]
  have eq (same : numbered base rows js = js ++ vs) : keys base rows vs = computed base rows js := by
    rw [numbered] at same
    rw [←List.append_cancel_left same,(encode sound.prior ok (computes sound.prior ok)).2]
  constructor
  · rintro ⟨⟨valid,same⟩,guards⟩
    rw [eq same] at guards
    exact ⟨⟨valid,guards⟩,same⟩
  · rintro ⟨⟨valid,guards⟩,same⟩
    exact ⟨⟨valid,same⟩,by rwa [eq same]⟩

private theorem before {c : GuardCheck} (fit : guardFits rows conditions)
    (mem : c ∈ conditions) : c.guard.row < c.site ∧ c.site < rows.length :=
  let h := of_decide_eq_true (List.all_eq_true.mp fit c mem)
  ⟨h.1,h.2.1⟩

-- One reading lemma handles both original positions and vocabulary
-- ranks. Only the active ordinal has a required label on the left.
private theorem demand_iff {c : GuardCheck} {ks vals : List Nat} {i j v : Nat}
    (ok : Within (widths rows) js) (bound : c.site < rows.length)
    (source : full[c.site]? = js[c.site]?)
    (digit : full[i]? = some j) (value : vals[j]? = some v)
    (key : ks[c.guard.row]? = some v) :
    (c.demand (widths rows).toArray i vals).Agrees full ↔
      (js[c.site]? = some c.ordinal →
        ∃ k, ks[c.guard.row]? = some k ∧ c.guard.allows k) := by
  have size := List.getElem?_eq_getElem (show c.site < (widths rows).length by simpa [widths])
  obtain ⟨k,pick,lt⟩ := Switch.chosen ok size
  have hit := List.getElem?_range lt
  by_cases active : k = c.ordinal <;>
    simp [GuardCheck.demand,Link.Agrees,Endpoint.lookup,source,pick,size,List.getElem?_range lt,
      active,digit,value,key]
  subst k
  cases c.guard.allows v <;> simp [hit]

private theorem directGuard_iff (fit : guardFits rows conditions)
    (direct : guardDirect base rows conditions) (prior : Earlier base rows)
    (ok : Within (widths rows) js) :
    (∀ l ∈ directChecks base rows conditions, l.Agrees js) ↔
      Holds conditions js (computed base rows js) := by
  rw [directChecks,List.forall_mem_map]
  refine forall_congr' fun c => forall_congr' fun mem => ?_
  obtain ⟨lt,site⟩ := before fit mem
  obtain ⟨r,j,v,row,pick,read⟩ := selected ok (Nat.lt_trans lt site)
  have plain := List.all_eq_true.mp direct c mem
  simp [row,List.all_eq_true] at plain
  have small := plain v (List.mem_of_getElem? read)
  have key := (computes prior ok).2 _ _ _ _ row pick read
  apply demand_iff ok site rfl pick _ key
  simp [row,read,result,Resolved.key,small]

private theorem coupledGuard_iff (fit : guardFits rows conditions)
    (ok : Within (widths rows) js) (codes : Within (slots base rows) vs) :
    (∀ l ∈ coupledChecks base rows conditions, l.Agrees (js ++ vs)) ↔
      Holds conditions js (keys base rows vs) := by
  rw [coupledChecks,List.forall_mem_map]
  refine forall_congr' fun c => forall_congr' fun mem => ?_
  obtain ⟨lt,site⟩ := before fit mem
  have len : js.length = rows.length := by simpa [widths] using ok.length_eq
  have bound : c.guard.row < vs.length := by
    rw [codes.length_eq,slots,List.length_replicate]
    exact Nat.lt_trans lt site
  obtain ⟨v,read,key⟩ := lookup codes (List.getElem?_eq_getElem bound)
  apply demand_iff ok site _ _ read key
  · exact List.getElem?_append_left (by omega)
  · rw [←len,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem bound

private theorem direct_accepted {ls : List Link} (valid : sane base rows)
    (fit : guardFits rows conditions) (found : directLinks base rows = some ls)
    (simple : guardDirect base rows conditions) :
    Partial.Valid (widths rows) (ls ++ directChecks base rows conditions) js ↔
      Matches base rows conditions js := by
  have prior := (sane_ok valid).prior
  unfold Matches
  rw [←direct_iff found prior valid]
  simp only [Partial.Valid,List.forall_mem_append,and_assoc]
  exact and_congr_right fun ok => and_congr_right fun _ => directGuard_iff fit simple prior ok

private abbrev connectedGuards (base : Nat) (rows : List Data) (cs : List GuardCheck) :=
  let vs := vocabulary base rows
  Switch.lower (widths rows ++ slots base rows)
    (links base rows vs ++ coupledChecks base rows cs)
    (copies base rows.length vs.length (assignments rows ++ requests rows))

private theorem coupled_accepted (valid : sane base rows) (fit : guardFits rows conditions)
    (ok : Within (widths rows) js) (codes : Within (slots base rows) vs) :
    Switch.Valid (widths rows ++ slots base rows)
      (links base rows (vocabulary base rows) ++ coupledChecks base rows conditions)
      (copies base rows.length (vocabulary base rows).length (assignments rows ++ requests rows))
      (js ++ vs) ↔
      Matches base rows conditions js ∧ numbered base rows js = js ++ vs := by
  rw [←restoreGuarded ok (sane_ok valid) codes]
  simp only [constraints,Switch.Valid,Partial.Valid,List.forall_mem_append,
    coupledGuard_iff fit ok codes]
  simp only [and_left_comm,and_comm]

private theorem coupledRoute (hit : guardedCoupled base rows conditions = some q) :
    ∃ p, connectedGuards base rows conditions = some p ∧
      q = ⟨p.sizes,p.tests,fun js => p.lift (numbered base rows js)⟩ := by
  simp [guardedCoupled,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,p,h,rfl⟩ := hit
  exact ⟨p,h,rfl⟩

-- The first block keeps the chosen ordinals, the next records their
-- resolved keys as vocabulary indices. Switches only add a suffix.
theorem guardedCoupled_numbered (hit : guardedCoupled base rows conditions = some q)
    (js : List Nat) : (q.lift js).take (numbered base rows js).length = numbered base rows js := by
  obtain ⟨p,placed,rfl⟩ := coupledRoute hit
  exact Switch.lower_prefix (js:=numbered base rows js) placed

theorem guardedCoupled_earlier (valid : sane base rows) (_fit : guardFits rows conditions)
    (_hit : guardedCoupled base rows conditions = some q) :
    Earlier base rows := (sane_ok valid).prior

theorem guardedCoupled_prefix (_valid : sane base rows) (_fit : guardFits rows conditions)
    (hit : guardedCoupled base rows conditions = some q) (len : js.length = rows.length) :
    (q.lift js).take rows.length = js := by
  have room : rows.length ≤ (numbered base rows js).length := by simp [numbered,len]
  rw [←Nat.min_eq_left room,←List.take_take,guardedCoupled_numbered hit,numbered,List.take_left' len]

theorem guardedCoupled_complete (valid : sane base rows) (fit : guardFits rows conditions)
    (hit : guardedCoupled base rows conditions = some q)
    (ok : Valid base rows js ∧ Holds conditions js (computed base rows js)) :
    ChoiceRelation.Valid q.sizes q.tests (q.lift js) ∧ (q.lift js).take rows.length = js := by
  obtain ⟨_,real⟩ := ok.1
  have len : js.length = rows.length := by simpa [widths] using real.within.length_eq
  refine ⟨?_,guardedCoupled_prefix valid fit hit len⟩
  obtain ⟨_,placed,rfl⟩ := coupledRoute hit
  have prior := (sane_ok valid).prior
  have codes := (encode prior real.within (computes prior real.within)).1
  exact (Switch.lower_complete placed
    ((coupled_accepted valid fit real.within codes).mpr ⟨ok,rfl⟩)).1

theorem guardedCoupled_exact (valid : sane base rows) (fit : guardFits rows conditions)
    (hit : guardedCoupled base rows conditions = some q) :
    ChoiceRelation.Valid q.sizes q.tests full ↔
      (Valid base rows (full.take rows.length) ∧
        Holds conditions (full.take rows.length) (computed base rows (full.take rows.length))) ∧
      q.lift (full.take rows.length) = full := by
  constructor
  · intro ok
    obtain ⟨_,placed,rfl⟩ := coupledRoute hit
    obtain ⟨test,unpack⟩ := (Switch.lower_exact placed).mp ok
    obtain ⟨original,extra,split,within,codes⟩ := Within.append_iff.mp test.1.1
    rw [split] at test unpack
    obtain ⟨proved,same⟩ := (coupled_accepted valid fit within codes).mp test
    have len : original.length = rows.length := by simpa [widths] using within.length_eq
    have left := congrArg (List.take rows.length) split
    have bound : rows.length ≤ (widths rows ++ slots base rows).length := by simp [widths]
    rw [List.take_take,Nat.min_eq_left bound,←len,List.take_left] at left
    rw [←len,left]
    exact ⟨proved,by simp only [same,unpack]⟩
  rintro ⟨ok,eq⟩
  rw [←eq]
  exact (guardedCoupled_complete valid fit hit ok).1

private theorem guardedRoutes (hit : guardedLower base rows conditions = some q) :
    2^256+1 ≤ base ∧ sane base rows ∧ guardFits rows conditions ∧
    ((∃ ls, directLinks base rows = some ls ∧ guardDirect base rows conditions ∧
        Partial.lower (widths rows) (ls ++ directChecks base rows conditions) = some q) ∨
      guardedCoupled base rows conditions = some q) := by
  simp [guardedLower,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨⟨lo,_⟩,_,_,⟨valid,fit⟩,run⟩ := hit
  refine ⟨lo,valid,fit,?_⟩
  split at run
  case' h_1 =>
    rename_i ls found
    split at run
    case isTrue =>
      rename_i simple
      obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp run
      exact .inl ⟨ls,found,simple,done⟩
  all_goals exact .inr run

theorem guardedLower_earlier (hit : guardedLower base rows conditions = some q) :
    Earlier base rows := (sane_ok (guardedRoutes hit).2.1).prior

theorem guardedLower_prefix (hit : guardedLower base rows conditions = some q)
    (len : js.length = rows.length) :
    (q.lift js).take rows.length = js := by
  obtain ⟨_,valid,fit,direct | coupled⟩ := guardedRoutes hit
  · obtain ⟨_,_,_,placed⟩ := direct
    obtain ⟨_,rfl⟩ := Partial.lowered placed
    rw [←len]; simp [Partial.reduce]
  exact guardedCoupled_prefix valid fit coupled len

theorem guardedLower_complete (hit : guardedLower base rows conditions = some q)
    (ok : Valid base rows js ∧ Holds conditions js (computed base rows js)) :
    ChoiceRelation.Valid q.sizes q.tests (q.lift js) ∧ (q.lift js).take rows.length = js := by
  obtain ⟨_,valid⟩ := ok.1
  have len : js.length = rows.length := by simpa [widths] using valid.within.length_eq
  refine ⟨?_,guardedLower_prefix hit len⟩
  obtain ⟨_,sane,fit,direct | coupled⟩ := guardedRoutes hit
  · obtain ⟨_,links,simple,placed⟩ := direct
    exact (Partial.lower_complete placed ((direct_accepted sane fit links simple).mpr ok)).1
  exact (guardedCoupled_complete sane fit coupled ok).1

theorem guardedLower_exact (hit : guardedLower base rows conditions = some q) :
    ChoiceRelation.Valid q.sizes q.tests full ↔
      (Valid base rows (full.take rows.length) ∧
        Holds conditions (full.take rows.length) (computed base rows (full.take rows.length))) ∧
      q.lift (full.take rows.length) = full := by
  constructor
  · intro ok
    obtain ⟨_,sane,fit,direct | coupled⟩ := guardedRoutes hit
    · obtain ⟨_,links,simple,placed⟩ := direct
      have pair := (Partial.lower_exact placed).mp ok
      rw [direct_accepted sane fit links simple] at pair
      simpa only [widths,List.length_map] using pair
    exact (guardedCoupled_exact sane fit coupled).mp ok
  rintro ⟨ok,eq⟩
  rw [←eq]
  exact (guardedLower_complete hit ok).1

-- A later comparison may need the key block even if every unary
-- guard could use direct links. Switching routes preserves exactly
-- the accepted original choices, including unrelated references.
theorem guardedCoupled_iff {p : Reduction}
    (old : guardedLower base rows conditions = some p)
    (hit : guardedCoupled base rows conditions = some q) (len : js.length = rows.length) :
    ChoiceRelation.Valid q.sizes q.tests (q.lift js) ↔
      ChoiceRelation.Valid p.sizes p.tests (p.lift js) := by
  obtain ⟨_,valid,fit,_⟩ := guardedRoutes old
  rw [guardedCoupled_exact valid fit hit,guardedCoupled_prefix valid fit hit len,
    guardedLower_exact old,guardedLower_prefix old len]
  simp only [and_true]

theorem guardedLower_budget (hit : guardedLower base rows conditions = some q) :
    q.sizes.sum ≤ 4095 ∧ q.tests.length ≤ 16384 ∧
    (q.tests.map fun t => t.left.labels.length + t.right.labels.length).sum ≤ 3 * 16384 := by
  rcases (guardedRoutes hit).2.2.2 with ⟨_,_,_,placed⟩ | coupled
  · exact Partial.lower_budget placed
  obtain ⟨p,placed,rfl⟩ := coupledRoute coupled
  exact Switch.lower_budget (q:=p) placed

theorem guardedLower_numeric (hit : guardedLower base rows conditions = some q)
    (ok : ChoiceRelation.Valid q.sizes q.tests full) {c : GuardCheck}
    (mem : c ∈ conditions) (active : (full.take rows.length)[c.site]? = some c.ordinal) :
    ∃ n, (computed base rows (full.take rows.length))[c.guard.row]? = some (n+1) ∧
      n+1 < base ∧ n < 2^256 ∧ c.guard.test.accept n := by
  have bound := (guardedRoutes hit).1
  obtain ⟨n,read,small,test⟩ := ((guardedLower_exact hit).mp ok).1.2.number mem active
  exact ⟨n,read,by omega,small,test⟩

#print axioms Guard.allows_iff
#print axioms Guard.allows_number
#print axioms Holds.number
#print axioms guardedCoupled_numbered
#print axioms guardedCoupled_earlier
#print axioms guardedCoupled_prefix
#print axioms guardedCoupled_complete
#print axioms guardedCoupled_exact
#print axioms guardedCoupled_iff
#print axioms guardedLower_earlier
#print axioms guardedLower_prefix
#print axioms guardedLower_complete
#print axioms guardedLower_exact
#print axioms guardedLower_budget
#print axioms guardedLower_numeric
end No.ChoiceRelation.Resolved

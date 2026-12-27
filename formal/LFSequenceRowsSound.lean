import LFSequenceRows
import LFSequenceSchemaSound
import ChoicePartialSound

/- Each chosen declaration is checked under its own prefix, with
   precisely the terms at the selected earlier positions installed
   as definitions. No proof of a later goal closes an earlier slot. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry Derives InScope arrayPrefix)
open LFRelative.Sequence (Schedule History scope)
open ChoiceRelation.Partial (Valid)
open Eliminators (Forward)

variable {s : Schedule} {ds : Array Entry} {rows : List Row} {ts : List Raw}
    {xs : Requests} {goal ty t : Raw} {i j start stop : Nat} {c : Candidate}

theorem matches_goal (past : History)
    (ok : matchType start stop goal ty = some xs)
    (satisfied : ∀ p ∈ xs, 3 ≤ p.2 ∧ start+p.1 < stop →
      past[start+p.1]?.join = some (.atom p.2)) :
    Forward (scope ds past).env goal ty := by
  induction goal,ty using matchType.induct generalizing xs with
  | case1 => exact .refl
  | case2 i j ne => simp [matchType,ne] at ok
  | case3 f i g j ih =>
    rw [matchType] at ok
    obtain ⟨ys,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · subst j; cases ok; exact .app (ih hit satisfied) .refl
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨low,lt,pos⟩,rfl⟩ := ok
    rw [List.forall_mem_cons] at satisfied
    refine .app (ih hit satisfied.2) (.delta ?_)
    have h := satisfied.1 ⟨pos,by dsimp; omega⟩
    change past[start+(i-(start+3))]?.join = some (.atom j) at h
    rw [← (LFRelative.Sequence.scope_at ds past _).2,
        show start+(i-(start+3))+3=i by omega] at h
    exact h
  | case4 q a b r x y l k =>
    simp [matchType,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨rfl,as,first,bs,second,rfl⟩ := ok
    rw [List.forall_mem_append] at satisfied
    exact .pi (l first satisfied.1) (k second satisfied.2)
  | case5 t x n m p => rw [matchType.eq_4 _ _ _ _ n m p] at ok; contradiction

theorem result_typed (past : History) (sz : past.size = stop)
    (hit : result ds stop t = some ty) :
    ∃ u, Derives (scope ds past) t ty u ∧ Usage.run u [] = some [] := by
  subst stop
  have registered {k a} (h : Schema.prior ds past.size k = some a) :
      (scope ds past).globals k = some a := Schema.prior_ok h
  unfold result at hit
  split at hit
  · exact ⟨_,.global (registered hit),rfl⟩
  · obtain ⟨a,known,rest⟩ := Option.bind_eq_some_iff.mp hit
    split at rest <;> try contradiction
    simp [guard,Option.bind_eq_some_iff] at rest
    obtain ⟨⟨_,_,b⟩,v,rfl⟩ := rest
    exact Schema.apply (registered known) (registered v) (Schema.object_closed b)
  · obtain ⟨a,known,rest⟩ := Option.bind_eq_some_iff.mp hit
    split at rest <;> try contradiction
    simp [guard,Option.bind_eq_some_iff] at rest
    obtain ⟨⟨_,l,r⟩,rfl⟩ := rest
    exact Schema.eta (registered known) (Schema.object_closed l) (Schema.object_closed r)
  · contradiction

variable {js : List Nat} {row : Row}

theorem registered_at (p : Problem s) (atRow : p.rows[i]? = some row) :
    (row.map Candidate.term).Nodup ∧
    ∃ d, s.decls[p.start+i]? = some d ∧ Schema.formed s.decls.toArray (p.start+i) d.ty ∧
      ∀ c ∈ row, offer s.decls.toArray p.start (p.start+i) d.ty c.term = some c := by
  have h := List.all_eq_true.mp p.checked (row,i) (List.mem_zipIdx_iff_getElem?.mpr atRow)
  simp only [List.getElem?_toArray] at h
  split at h <;> try contradiction
  rename_i d got
  simp [List.all_eq_true] at h
  exact ⟨(RawDistinct.nodup h.1.2).1,d,got,h.1.1,h.2⟩

theorem pick (ok : choose rows js = some ts)
    (slot : rows[i]? = some row) :
    ∃ j c, js[i]? = some j ∧ row[j]? = some c ∧ ts[i]? = some c.term := by
  induction rows generalizing js i ts with
  | nil => simp at slot
  | cons x xs ih =>
    cases js with
    | nil => contradiction
    | cons j rest =>
      simp [choose,Option.bind_eq_some_iff] at ok
      obtain ⟨c,h,out,k,rfl⟩ := ok
      cases i with
      | zero => cases slot; exact ⟨_,_,rfl,h,rfl⟩
      | succ i => exact ih (i:=i) (js:=rest) (ts:=out) k slot

theorem opens {k v : Nat} (ok : choose rows js = some ts)
    (atRow : rows[i]? = some row) (digit : js[i]? = some j)
    (read : row[j]? = some c) (ask : (k,v) ∈ c.needs) (positive : 3 ≤ v)
    (effective : c.needs.lookup k = some v)
    (valid : Valid (rows.map List.length) (conditions rows) js) :
    ts[k]? = some (.atom v) := by
  have found : k ∈ axes row := Permutation.mem_eraseDups.mpr <|
    List.mem_flatMap.mpr ⟨c,List.mem_of_getElem? read,List.mem_map.mpr ⟨_,ask,rfl⟩⟩
  have relation := valid.2 (link rows.toArray row i k) (List.mem_flatMap.mpr
    ⟨(row,i),List.mem_zipIdx_iff_getElem?.mpr atRow,List.mem_map.mpr ⟨k,found,rfl⟩⟩)
  obtain ⟨j',a,pos,label,next⟩ := relation
  change js[i]? = some j' at pos
  cases Option.some.inj (digit.symm.trans pos)
  simp [link,read,effective] at label
  subst a
  have key := next v rfl
  cases known : rows[k]? with
  | none => simp [link,ChoiceRelation.Endpoint.lookup,known] at key
  | some other =>
    obtain ⟨j',d,first,hit,last⟩ := pick ok known
    simp [link,ChoiceRelation.Endpoint.lookup,first,known,hit,Candidate.label] at key
    split at key <;> grind

theorem offered (ok : choose rows js = some ts)
    (atRow : rows[i]? = some row) (digit : js[i]? = some j)
    (read : row[j]? = some c)
    (offered : offer ds start (start+i) goal c.term = some c)
    (size : (history start ts i).size = start+i)
    (valid : Valid (rows.map List.length) (conditions rows) js) :
    InScope (start+i) c.term ∧ ∃ u,
      Derives (scope ds (history start ts i)) c.term goal u ∧ Usage.run u [] = some [] := by
  simp [offer,guard,Option.bind_eq_some_iff,List.all_eq_true] at offered
  obtain ⟨inside,actual,get,needs,asks,consistent,eq⟩ := offered
  obtain ⟨u,typed,usage⟩ := result_typed _ size get
  refine ⟨LFRelative.inScope_iff.mp inside,u,.convert typed
    ⟨actual,.refl,matches_goal _ asks ?_⟩,usage⟩
  rintro ⟨k,v⟩ mem ⟨pos,lt⟩
  have same : needs = c.needs := congrArg Candidate.needs eq
  have effective : c.needs.lookup k = some v := by
    rw [←same]; exact consistent k v mem
  have prior := opens ok atRow digit read (same ▸ mem) pos effective valid
  have h : k < i := Nat.lt_of_add_lt_add_left lt
  simp [history,List.getElem?_append_right,h,prior]

private theorem ordinal {terms : List Raw} (nd : terms.Nodup) :
    terms.idxOf? t = some j ↔ terms[j]? = some t := by
  induction terms generalizing j with
  | nil => simp
  | cons x xs ih =>
    have ⟨new,tail⟩ := List.nodup_cons.mp nd
    rw [List.idxOf?_cons]
    by_cases same : x = t
    · subst t
      cases j with
      | zero => simp
      | succ j =>
        simp only [beq_self_eq_true,ite_true,List.getElem?_cons_succ]
        exact iff_of_false (by simp) fun h => new (List.mem_of_getElem? h)
    cases j <;> simp [same,Option.map_eq_some_iff,ih tail]

theorem positions_iff (nd : ∀ row ∈ rows, (row.map Candidate.term).Nodup) :
    positions rows ts = some js ↔ choose rows js = some ts := by
  induction rows generalizing js ts with
  | nil => cases ts <;> cases js <;> simp [choose,positions]
  | cons row rows ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp nd
    cases ts <;> cases js <;>
      simp [choose,positions,Option.bind_eq_some_iff,ordinal head,ih tail,Option.map_eq_some_iff]
    grind

theorem Problem.position (p : Problem s) :
    positions p.rows ts = some js ↔ choose p.rows js = some ts := by
  apply positions_iff
  intro row mem
  obtain ⟨_,hit⟩ := List.mem_iff_getElem?.mp mem
  exact (registered_at p hit).1

theorem chosen_size (hit : choose rows js = some ts) :
    ts.length = rows.length ∧ js.length = rows.length := by
  induction rows generalizing js ts with
  | nil => cases js <;> cases hit; simp
  | cons row rows ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      simp [choose,Option.bind_eq_some_iff] at hit
      obtain ⟨_,_,_,rest,rfl⟩ := hit
      simp [(ih rest).1,(ih rest).2]

theorem can_open (ok : ChoiceTape.Within (rows.map List.length) js) :
    ∃ ts, choose rows js = some ts := by
  induction rows generalizing js with
  | nil => cases ok; exact ⟨[],rfl⟩
  | cons row rows ih =>
    rw [List.map_cons] at ok
    cases ok with
    | cons lt more =>
      obtain ⟨_,rest⟩ := ih more
      simp [choose,List.getElem?_eq_getElem lt,rest]

structure Answers (s : Schedule) (start : Nat) (ts : List Raw) : Prop where
  order : s.targets = List.range' start ts.length
  size : s.decls.length = start + ts.length
  assumed : ∀ j d, j < start → s.decls[j]? = some d →
    InScope j d.ty ∧ ∃ k, (arrayPrefix s.decls.toArray j).formed d.ty = some k
  typed : ∀ i t, ts[i]? = some t → ∃ d u,
    s.decls[start+i]? = some d ∧ InScope (start+i) d.ty ∧
    (scope s.decls.toArray (history start ts i)).formed d.ty = some .object ∧
    InScope (start+i) t ∧ Derives (scope s.decls.toArray (history start ts i)) t d.ty u ∧
    Usage.run u [] = some []

def Established (s : Schedule) : Prop := ∃ start ts, Answers s start ts

theorem Problem.answers (p : Problem s)
    (valid : Valid (p.rows.map List.length) (conditions p.rows) js)
    (opened : choose p.rows js = some ts) : Answers s p.start ts := by
  have len := (chosen_size opened).1
  refine ⟨by rw [len,p.order],by rw [len,p.size],?_,?_⟩
  · intro j d _ hit
    obtain ⟨_,formation⟩ := Option.isSome_iff_exists.mp p.formed
    simpa using LFRelative.all_formed formation hit
  intro i t slot
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  have slotRow := List.getElem?_eq_getElem (len ▸ lt : i < p.rows.length)
  obtain ⟨j,c,digit,read,e⟩ := pick opened slotRow
  cases Option.some.inj (slot.symm.trans e)
  obtain ⟨_,d,got,formed,check⟩ := registered_at p slotRow
  have size : (history p.start ts i).size = p.start+i := by
    simp [history,Nat.min_eq_left (Nat.le_of_lt lt)]
  obtain ⟨localRefs,u,typed,usage⟩ := offered opened slotRow digit read
    (check c (List.mem_of_getElem? read)) size valid
  exact ⟨d,u,got,Schema.formed_scope formed,Schema.formed_ok formed _ size,localRefs,typed,usage⟩

-- The same earlier body is used at every dependency, including
-- repeated arguments of a single family and different later goals.
theorem Answers.binding (ok : Answers s start ts) (hit : ts[i]? = some t) :
    ∃ σ : Eliminators.Signature, ∃ d u, s.targets[i]? = some (start+i) ∧
      s.decls[start+i]? = some d ∧
      (∀ j, σ.globals (j+3) =
        if j < start+i then s.decls[j]?.map Entry.ty else none) ∧
      (∀ j, σ.env.body (j+3) =
        if start ≤ j ∧ j < start+i then ts[j-start]? else none) ∧
      σ.formed d.ty = some .object ∧
      EventText.Subject.Replay.Has σ t d.ty u ∧ Usage.run u [] = some [] := by
  obtain ⟨d,u,known,_,formed,_,typed,usage⟩ := ok.typed i t hit
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  refine ⟨_,d,u,?_,known,?_,?_,formed,typed.has,usage⟩
  · simp [ok.order,lt]
  · intro j
    simp [(LFRelative.Sequence.scope_at ..).1,history,Nat.min_eq_left (Nat.le_of_lt lt)]
  · intro j
    rw [(LFRelative.Sequence.scope_at ..).2]
    by_cases low : j < start
    · simp [history,List.getElem?_append_left,low,Nat.not_le_of_gt low]
    have h : j-start < i ↔ j < start+i := by omega
    simp [history,List.getElem?_append_right,Nat.le_of_not_gt low]
    simp only [List.getElem?_take,h]; split <;> simp
    cases ts[j-start]? <;> rfl

#print axioms matches_goal
#print axioms result_typed
#print axioms Problem.position
#print axioms Problem.answers
#print axioms Answers.binding
end No.LFSequencePlan

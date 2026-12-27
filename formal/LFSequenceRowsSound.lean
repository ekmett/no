import LFSequenceRows
import LFSequenceSchemaSound
import ChoiceResolvedSound
import ChoiceImmediateSound

/- Each chosen declaration is checked under its own prefix, with
   precisely the terms at the selected earlier positions installed
   as definitions. No proof of a later goal closes an earlier slot. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry Derives InScope arrayPrefix)
open LFRelative.Sequence (Schedule History scope)
open ChoiceRelation
open Eliminators (Forward)

def Tier.Valid (tier : Tier) (base : Nat) (rows : List Resolved.Data) (js : List Nat) :=
  match tier with
  | .immediate => Immediate.Valid base rows js
  | .resolved => Resolved.Valid base rows js

namespace Tier
variable {base : Nat} {rs : List Resolved.Data} {js full : List Nat}
    {q : Partial.Reduction} {tier : Tier}

theorem valid (h : tier.Valid base rs js) : Resolved.Valid base rs js := by
  cases tier
  · exact Immediate.valid h
  · exact h

theorem lower_exact (hit : tier.lower base rs = some q) :
    ChoiceRelation.Valid q.sizes q.tests full ↔
      tier.Valid base rs (full.take rs.length) ∧ q.lift (full.take rs.length) = full := by
  cases tier
  · exact Immediate.lower_exact hit
  · exact Resolved.lower_exact hit

theorem lower_complete (hit : tier.lower base rs = some q) (ok : tier.Valid base rs js) :
    ChoiceRelation.Valid q.sizes q.tests (q.lift js) ∧ (q.lift js).take rs.length = js := by
  cases tier
  · exact Immediate.lower_complete hit ok
  · exact Resolved.lower_complete hit ok

theorem lower_prefix (hit : tier.lower base rs = some q) (len : js.length = rs.length) :
    (q.lift js).take rs.length = js := by
  cases tier
  · exact Immediate.lower_prefix hit len
  · exact Resolved.lower_prefix hit len
end Tier

variable {s : Schedule} {ds : Array Entry} {rows : List Row} {ts : List Raw}
    {xs : Requests} {goal ty t : Raw} {i j start stop : Nat} {c : Candidate}

abbrev Satisfied (ds : Array Entry) (past : History) (start stop : Nat) (xs : Requests) :=
  ∀ p ∈ xs, start+p.1 < stop → p.2 < stop+3 →
    EventText.Join (scope ds past).env (.atom (start+3+p.1)) (.atom p.2)

theorem matches_goal (past : History)
    (ok : matchType start stop goal ty = some xs)
    (satisfied : Satisfied ds past start stop xs) :
    EventText.Join (scope ds past).env goal ty := by
  induction goal,ty using matchType.induct generalizing xs with
  | case1 => exact ⟨_,.refl,.refl⟩
  | case2 i j ne => simp [matchType,ne] at ok
  | case3 f i g j ih =>
    rw [matchType] at ok
    obtain ⟨ys,hit,r⟩ := Option.bind_eq_some_iff.mp ok
    split at r
    · subst j; cases r
      obtain ⟨m,x,y⟩ := ih hit satisfied
      exact ⟨_,.app x .refl,.app y .refl⟩
    obtain ⟨_,bounds,r⟩ := Option.bind_eq_some_iff.mp r
    simp [guard] at bounds
    split at r
    · cases r
      rw [Satisfied,List.forall_mem_cons] at satisfied
      obtain ⟨m,x,y⟩ := ih hit satisfied.2
      have ends := satisfied.1 (by dsimp; omega) (by dsimp; omega)
      dsimp only at ends
      rw [show start+3+(i-(start+3))=i by omega] at ends
      obtain ⟨_,a,b⟩ := ends
      exact ⟨_,.app x a,.app y b⟩
    simp [guard,Option.bind_eq_some_iff] at r
    obtain ⟨_,rfl⟩ := r
    rw [Satisfied,List.forall_mem_cons] at satisfied
    obtain ⟨m,x,y⟩ := ih hit satisfied.2
    have ends := satisfied.1 (by dsimp; omega) (by dsimp; omega)
    dsimp only at ends
    rw [show start+3+(j-(start+3))=j by omega] at ends
    obtain ⟨_,b,a⟩ := ends
    exact ⟨_,.app x a,.app y b⟩
  | case4 q a b r x y l k =>
    simp [matchType,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨rfl,as,first,bs,second,rfl⟩ := ok
    rw [Satisfied,List.forall_mem_append] at satisfied
    obtain ⟨_,l₁,l₂⟩ := l first satisfied.1
    obtain ⟨_,r₁,r₂⟩ := k second satisfied.2
    exact ⟨_,.pi l₁ r₁,.pi l₂ r₂⟩
  | case5 t x n m p => rw [matchType.eq_4 _ _ _ _ n m p] at ok; contradiction

theorem result_typed (past : History) (sz : past.size = stop)
    (hit : result ds start stop t = some (ty,xs))
    (satisfied : Satisfied ds past start stop xs) :
    ∃ u, Derives (scope ds past) t ty u ∧ Usage.run u [] = some [] := by
  subst stop
  have registered {k a} (h : Schema.prior ds past.size k = some a) :
      (scope ds past).globals k = some a := Schema.prior_ok h
  unfold result at hit
  split at hit
  · simp [Option.bind_eq_some_iff] at hit
    obtain ⟨_,reg,rfl,_⟩ := hit
    exact ⟨_,.global (registered reg),rfl⟩
  · obtain ⟨a,known,rest⟩ := Option.bind_eq_some_iff.mp hit
    split at rest <;> try contradiction
    simp [guard,Option.bind_eq_some_iff] at rest
    obtain ⟨⟨_,_,b⟩,actual,v,m,rfl⟩ := rest
    obtain ⟨_,l,r⟩ := matches_goal past m satisfied
    exact Schema.apply (registered known) (registered v) ⟨_,r,l⟩ (Schema.object_closed b)
  · obtain ⟨a,known,rest⟩ := Option.bind_eq_some_iff.mp hit
    split at rest <;> try contradiction
    simp [guard,Option.bind_eq_some_iff] at rest
    obtain ⟨⟨_,l,r⟩,rfl,rfl⟩ := rest
    exact Schema.eta (registered known) (Schema.object_closed l) (Schema.object_closed r)
  · contradiction

variable {js : List Nat} {row : Row}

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

variable {keys : List Nat}

theorem position_lt (p : Problem s)
    (read : p.rows[i]? = some row) (mem : c ∈ row) (eq : c.term = .atom j) :
    3 ≤ j ∧ j < p.start+3+i := by
  obtain ⟨_,d,_,_,possible⟩ := registered_at p read
  have ok := possible c mem
  simp [offer,guard,Option.bind_eq_some_iff,eq,result] at ok
  obtain ⟨inside,actual,domain,⟨_,reg,_⟩,_⟩ := ok
  unfold Schema.prior at reg
  split at reg <;> try contradiction
  simp [LFRelative.inScope,Eliminators.refs] at inside
  omega

-- A synthesized alias is represented by the actual earlier term.
-- Only a lexical reference moves to a smaller slot. An application
-- or a lambda ends the chain with its own name, not a common zero.
theorem resolves (p : Problem s)
    (ok : choose p.rows js = some ts)
    (good : Resolved.Realizes (p.start+3) (factors p.rows) js keys)
    (lim : i ≤ p.rows.length) {v : Nat} (lt : v < p.start+3+i) :
    Forward (scope s.decls.toArray (history p.start ts i)).env (.atom v)
      (.atom (Resolved.key (p.start+3) keys v)) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases opaqueKey : v < p.start+3
    · simp [Resolved.key,opaqueKey]; exact .refl
    let k := v-(p.start+3)
    have before : k < i := by unfold k; omega
    have addr : p.start+3+k = v := by unfold k; omega
    have read := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le before lim)
    obtain ⟨j,c,digit,found,term⟩ := pick ok read
    have current := good.values k _ j c.label
      (by unfold factors; rw [List.getElem?_map,read]; rfl) digit
      (by simp [found])
    have norm : Resolved.key (p.start+3) keys v =
        Resolved.result (p.start+3) keys k c.label := by
      unfold Resolved.key
      rw [if_neg opaqueKey]
      change keys[k]?.getD 0 = _
      rw [current]; rfl
    rw [norm]
    cases ec : c.term with
    | atom u =>
      have bounds := position_lt p read (List.mem_of_getElem? found) ec
      simp [Resolved.result,Candidate.label,ec,show u ≠ 0 by omega]
      refine .trans (.delta ?_) (ih u (by omega) (by omega))
      rw [←addr,show p.start+3+k=p.start+k+3 by omega,(LFRelative.Sequence.scope_at ..).2]
      simp [history,List.getElem?_append_right,before,term,ec]
    | _ => simp [Resolved.result,Candidate.label,ec,addr]; exact .refl

theorem offered (p : Problem s)
    (ok : choose p.rows js = some ts)
    (atRow : p.rows[i]? = some row) (digit : js[i]? = some j)
    (read : row[j]? = some c)
    (offered : offer s.decls.toArray p.start (p.start+i) goal c.term = some c)
    (size : (history p.start ts i).size = p.start+i)
    (valid : Resolved.Valid (p.start+3) (factors p.rows) js) :
    InScope (p.start+i) c.term ∧ ∃ u,
      Derives (scope s.decls.toArray (history p.start ts i)) c.term goal u ∧
        Usage.run u [] = some [] := by
  simp [offer,guard,Option.bind_eq_some_iff] at offered
  obtain ⟨inside,actual,domain,get,needs,asks,eq⟩ := offered
  suffices h : Satisfied s.decls.toArray (history p.start ts i) p.start (p.start+i)
      (domain ++ needs) by
    rw [Satisfied,List.forall_mem_append] at h
    obtain ⟨u,typed,usage⟩ := result_typed _ size get h.1
    obtain ⟨_,l,r⟩ := matches_goal (ds:=s.decls.toArray) (history p.start ts i) asks h.2
    exact ⟨LFRelative.inScope_iff.mp inside,u,.convert typed ⟨_,r,l⟩,usage⟩
  obtain ⟨keys,good⟩ := valid
  have consistent := good.requests i _ j (domain ++ needs)
    (by unfold factors; rw [List.getElem?_map,atRow]; rfl) digit
    (by simp [read,show domain ++ needs = c.needs from congrArg Candidate.needs eq])
  rintro ⟨k,v⟩ mem smaller older
  have hit := consistent (k,v) mem
  have sz := Nat.le_of_lt (List.getElem?_eq_some_iff.mp atRow).choose
  have left := resolves p ok good sz (v:=p.start+3+k) (by dsimp at smaller; omega)
  have same : Resolved.key (p.start+3) keys (p.start+3+k) = Resolved.key (p.start+3) keys v := by
    dsimp at hit
    simp [Resolved.key,Nat.not_lt_of_ge (Nat.le_add_right (p.start+3) k),hit]
  rw [same] at left
  exact ⟨_,left,resolves p ok good sz (v:=v) (by dsimp at older; omega)⟩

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
    (valid : Resolved.Valid (p.start+3) (factors p.rows) js)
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
  obtain ⟨localRefs,u,typed,usage⟩ := offered p opened slotRow digit read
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

#print axioms resolves
#print axioms matches_goal
#print axioms result_typed
#print axioms Problem.position
#print axioms Problem.answers
#print axioms Answers.binding
end No.LFSequencePlan

import LFSequencePins
import ChoiceJointSound
import LFSequenceRows
import LFSequencePreimageSound
import LFSequenceFixedSound
import LFSequenceUnionSound
import ChoiceObserveSound
import LFSequenceObserveSound
import LFSequenceScalarSound
import LFSequenceNumeralSound
import LFSequenceAliasSound
import LFSequenceSpineSound
import LFSequenceEtaSound
import ChoiceResolvedSound
import ChoiceResolvedPairSound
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

-- The guard follows the selected occurrence, including when a
-- filtered row is embedded back into a larger public menu.
def Active (checks : List Demand) (js keys : List Nat) : Prop :=
  ∀ d ∈ checks, js[d.site]? = some d.ordinal →
    match d.test with
    | .unary g => ∃ n, keys[g.row]? = some (n+1) ∧ n < 2^256 ∧ g.test.accept n
    | .binary g => ∃ m n, keys[g.x]? = some (m+1) ∧ keys[g.y]? = some (n+1) ∧
        m < 2^256 ∧ n < 2^256 ∧ g.test.accept m n

private theorem active_iff {checks : List Demand} {js keys : List Nat} :
    Active checks js keys ↔ Resolved.Holds (checks.filterMap Demand.single) js keys ∧
      Resolved.PairHolds (checks.filterMap Demand.pair) js keys := by
  constructor
  · intro ok
    constructor
    · intro d mem used
      obtain ⟨⟨i,j,t⟩,present,eq⟩ := List.mem_filterMap.mp mem
      cases t <;> simp [Demand.single] at eq
      cases eq
      obtain ⟨n,found,small,truth⟩ := ok _ present used
      exact ⟨_,found,Resolved.Guard.allows_number.mpr ⟨small,truth⟩⟩
    · intro d mem used
      obtain ⟨⟨i,j,t⟩,present,eq⟩ := List.mem_filterMap.mp mem
      cases t <;> simp [Demand.pair] at eq
      cases eq
      exact ok _ present used
  · rintro ⟨single,pair⟩ ⟨i,j,t⟩ mem used
    cases t with
    | unary g =>
      exact single.number (c:=⟨i,j,g⟩) (List.mem_filterMap.mpr ⟨_,mem,rfl⟩) used
    | binary g =>
      exact pair.number (c:=⟨i,j,g⟩) (List.mem_filterMap.mpr ⟨_,mem,rfl⟩) used

def Tier.Valid (tier : Tier) (base : Nat) (rows : List Resolved.Data) (js : List Nat) :=
  match tier with
  | .immediate => Immediate.Valid base rows js
  | .resolved => Resolved.Valid base rows js
  | .guarded checks _ _ => Resolved.Valid base rows js ∧
      Active checks js (Resolved.computed base rows js)
  | .observed checks _ _ ds => Resolved.Valid base rows js ∧
      Active checks js (Resolved.computed base rows js) ∧ Observe.Holds ds js

  | .joint prior ns mask => prior.Valid base rows js ∧ Joint.Accepted ns mask js
  | .unary prior i mask => prior.Valid base rows js ∧ Joint.AtRow i mask js

namespace Tier
variable {base : Nat} {rs : List Resolved.Data} {js full : List Nat}
    {q : Partial.Reduction} {tier : Tier}

theorem observed_lower {cs frame slots ds}
    (hit : (Tier.observed cs frame slots ds).lower base rs = some q) :
    ∃ room p, Resolved.pairLower base rs (cs.filterMap Demand.single)
      (cs.filterMap Demand.pair) room = some p ∧
      Observe.lower p rs.length ds = some q := by
  simp [Tier.lower,Option.bind_eq_some_iff,guard] at hit
  obtain ⟨p,first,placed,_⟩ := hit
  exact ⟨_,_,first,placed⟩

theorem joint_lower {prior ns mask}
    (hit : (Tier.joint prior ns mask).lower base rs = some q) :
    ∃ p, prior.lower base rs = some p ∧ Joint.lower p ns mask = some q := by
  simp [Tier.lower,Option.bind_eq_some_iff,guard] at hit
  exact hit.2

theorem unary_lower {prior i mask}
    (hit : (Tier.unary prior i mask).lower base rs = some q) :
    i < rs.length ∧ ∃ p, prior.lower base rs = some p ∧ Joint.atRow p i mask = some q := by
  simpa [Tier.lower,Option.bind_eq_some_iff,guard] using hit

private theorem fitsPrefix {prior ns mask}
    (hit : (Tier.joint prior ns mask).lower base rs = some q) :
    ns.length ≤ rs.length := by
  simp [Tier.lower,Option.bind_eq_some_iff,guard] at hit
  exact hit.1

private theorem keep {ns : List Nat} {mask n} (le : ns.length ≤ n) :
    Joint.Accepted ns mask (js.take n) ↔ Joint.Accepted ns mask js := by
  rw [Joint.Accepted,Joint.Accepted,List.take_take,Nat.min_eq_left le]

theorem samples (h : tier.Valid base rs js) : Observe.Holds tier.observers js := by
  induction tier with
  | joint _ _ _ ih | unary _ _ _ ih => exact ih h.1
  | observed => exact h.2.2
  | _ => simp [observers,Observe.Holds]

theorem valid (h : tier.Valid base rs js) : Resolved.Valid base rs js := by
  induction tier
  · exact Immediate.valid h
  · exact h
  · exact h.1
  · exact h.1
  · rename_i ih; exact ih h.1
  · rename_i ih; exact ih h.1

theorem holds (hit : tier.lower base rs = some q) (h : tier.Valid base rs js)
    {keys : List Nat} (good : Resolved.Realizes base rs js keys) :
    Active tier.checks js keys := by
  induction tier generalizing q with
  | immediate | resolved => simp [checks,Active]
  | guarded cs _ _ =>
    have same := Resolved.unique (Resolved.pairLower_earlier hit)
      good.within ⟨good.length,good.values⟩
    rw [←same]
    exact h.2
  | observed cs _ _ _ =>
    obtain ⟨_,p,placed,_⟩ := observed_lower hit
    have same := Resolved.unique (Resolved.pairLower_earlier placed)
      good.within ⟨good.length,good.values⟩
    rw [←same]
    exact h.2.1
  | joint _ _ _ ih =>
    obtain ⟨_,prev,_⟩ := joint_lower hit
    exact ih prev h.1
  | unary _ _ _ ih =>
    obtain ⟨_,_,prev,_⟩ := unary_lower hit
    exact ih prev h.1

theorem lower_complete (hit : tier.lower base rs = some q) (ok : tier.Valid base rs js) :
    ChoiceRelation.Valid q.sizes q.tests (q.lift js) ∧ (q.lift js).take rs.length = js := by
  induction tier generalizing q
  · exact Immediate.lower_complete hit ok
  · exact Resolved.lower_complete hit ok
  · exact Resolved.pairLower_complete hit ⟨ok.1,active_iff.mp ok.2⟩
  · obtain ⟨_,p,placed,last⟩ := observed_lower hit
    obtain ⟨good,same⟩ := Resolved.pairLower_complete placed
      ⟨ok.1,active_iff.mp ok.2.1⟩
    exact Observe.lower_complete last good same ok.2.2
  · rename_i prior ns mask ih
    obtain ⟨p,prev,last⟩ := joint_lower hit
    obtain ⟨good,same⟩ := ih prev ok.1
    have passed := (keep (js:=p.lift js) (mask:=mask) (fitsPrefix hit)).mp (by rw [same]; exact ok.2)
    refine ⟨?_,Joint.lower_prefix last same
      (by simpa [Resolved.widths] using (valid ok.1).choose_spec.within.length_eq)⟩
    rw [Joint.lower_lift last]
    exact (Joint.lower_complete last good passed).1

  · rename_i prior i mask ih
    obtain ⟨before,p,prev,last⟩ := unary_lower hit
    obtain ⟨good,same⟩ := ih prev ok.1
    have passed := (Joint.atRow_take (js:=p.lift js) (mask:=mask) before).mp (by rw [same]; exact ok.2)
    refine ⟨?_,Joint.atRow_prefix last same⟩
    rw [Joint.atRow_lift last]
    exact Joint.atRow_complete last good passed

theorem lower_exact (hit : tier.lower base rs = some q) :
    ChoiceRelation.Valid q.sizes q.tests full ↔
      tier.Valid base rs (full.take rs.length) ∧ q.lift (full.take rs.length) = full := by
  induction tier generalizing q full
  · exact Immediate.lower_exact hit
  · exact Resolved.lower_exact hit
  · simpa only [Tier.Valid,active_iff] using Resolved.pairLower_exact hit
  · obtain ⟨_,p,placed,last⟩ := observed_lower hit
    constructor
    · intro valid
      obtain ⟨orig,met,eq⟩ := (Observe.lower_exact last).mp valid
      obtain ⟨⟨baseOK,keys⟩,same⟩ := (Resolved.pairLower_exact placed).mp orig
      rw [List.take_take,Nat.min_eq_left (Observe.lower_count last)] at baseOK keys same
      exact ⟨⟨baseOK,active_iff.mpr keys,met⟩,by rw [Observe.lower_lift last,same]; exact eq⟩
    · rintro ⟨ok,same⟩
      rw [←same]
      exact (lower_complete hit ok).1
  · rename_i ih
    obtain ⟨p,prev,last⟩ := joint_lower hit
    constructor
    · intro checked
      obtain ⟨pre,met,done⟩ := (Joint.lower_exact last).mp checked
      obtain ⟨old,eq⟩ := (ih prev).mp pre
      have len := (valid old).choose_spec.within.length_eq
      simp only [Resolved.widths,List.length_map,List.length_take] at len
      rw [List.take_take,Nat.min_eq_left (by omega : rs.length ≤ p.sizes.length)] at old eq
      rw [keep (Joint.lower_count last)] at met
      exact ⟨⟨old,(keep (fitsPrefix hit)).mpr met⟩,by rw [Joint.lower_lift last,eq]; exact done⟩
    · rintro ⟨ok,same⟩
      rw [←same]
      exact (lower_complete hit ok).1

  · rename_i ih
    obtain ⟨before,p,prev,last⟩ := unary_lower hit
    constructor
    · intro checked
      obtain ⟨pre,met⟩ := (Joint.atRow_exact last).mp checked
      obtain ⟨old,eq⟩ := (ih prev).mp pre
      exact ⟨⟨old,(Joint.atRow_take before).mpr met⟩,by rw [Joint.atRow_lift last,eq]⟩
    · rintro ⟨ok,same⟩
      rw [←same]
      exact (lower_complete hit ok).1

theorem lower_prefix (hit : tier.lower base rs = some q) (len : js.length = rs.length) :
    (q.lift js).take rs.length = js := by
  induction tier generalizing q
  · exact Immediate.lower_prefix hit len
  · exact Resolved.lower_prefix hit len
  · exact Resolved.pairLower_prefix hit len
  · obtain ⟨_,p,placed,last⟩ := observed_lower hit
    exact Observe.lower_prefix last (Resolved.pairLower_prefix placed len) len
  · rename_i ih
    obtain ⟨p,prev,last⟩ := joint_lower hit
    exact Joint.lower_prefix last (ih prev) len
  · rename_i ih
    obtain ⟨_,_,prev,last⟩ := unary_lower hit
    exact Joint.atRow_prefix last (ih prev)
end Tier

variable {s : Schedule} {ds : Array Entry} {rows : List Row} {ts : List Raw}
    {xs : Requests} {goal ty t : Raw} {i j start stop : Nat} {c : Candidate}

-- The extended comparison preserves each earlier request in order.
theorem flat_preserved (hit : matchType start stop goal ty = some xs) :
    matchSpines start stop true goal ty = some xs := by
  unfold matchType at hit
  induction goal,ty using matchSpines.induct generalizing xs with
  | case1 | case2 | case7 => simpa [matchSpines] using hit
  | case3 f i g j ih =>
    rw [matchSpines] at hit ⊢
    obtain ⟨ys,earlier,rest⟩ := Option.bind_eq_some_iff.mp hit
    exact Option.bind_eq_some_iff.mpr ⟨ys,ih earlier,rest⟩
  | case4 => rw [matchSpines] at hit; contradiction
  | case5 f i g j ih =>
    rw [matchSpines] at hit ⊢
    obtain ⟨v,small,rest⟩ := Option.bind_eq_some_iff.mp hit
    exact Option.bind_eq_some_iff.mpr ⟨v,small,ih rest⟩
  | case6 q a b r x y l k =>
    simp [matchSpines,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨rfl,as,first,bs,second,rfl⟩ := hit
    simp [matchSpines,guard,l first,k second]
  | case8 t x n m a u p c => rw [matchSpines.eq_7 _ _ _ _ _ n m a u p c] at hit; contradiction

theorem requests_le {nested : Bool} (hit : matchSpines start stop nested goal ty = some xs) :
    xs.length ≤ weight goal := by
  induction goal,ty using matchSpines.induct generalizing xs with
  | case1 | case7 => simp [matchSpines] at hit; simp [hit]
  | case2 _ _ ne => simp [matchSpines,ne] at hit
  | case3 f i g j ih =>
    rw [matchSpines] at hit
    obtain ⟨ys,earlier,rest⟩ := Option.bind_eq_some_iff.mp hit
    have := ih earlier
    split at rest
    · cases rest; simp [weight]; omega
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · cases rest; simp [weight]; omega
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest; simp [weight]; omega
  | case4 f h x g k y l r =>
    simp [matchSpines,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,fs,hf,as,ha,rfl⟩ := hit
    have := l hf
    have := r ha
    rw [List.length_append,weight]
    omega
  | case5 f i g j ih =>
    rw [matchSpines] at hit
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    have := ih rest
    rw [weight]
    omega
  | case6 q a b r x y l k =>
    simp [matchSpines,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨rfl,as,first,bs,second,rfl⟩ := hit
    have := l first
    have := k second
    rw [List.length_append,weight]
    omega
  | case8 t x n m a u p c => rw [matchSpines.eq_7 _ _ _ _ _ n m a u p c] at hit; contradiction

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

theorem inferred_typed {spineFuel : Option Nat} {ls : Requests} {gs : List Condition}
    (past : History) (sz : past.size = stop)
    (hit : inferred ds start stop t spineFuel = some (ty,xs,ls,gs))
    (satisfied : Satisfied ds past start stop xs)
    (nums : Literals ds past start stop ls) (checks : Guards ds past start stop gs) :
    ∃ u, Derives (scope ds past) t ty u ∧ Usage.run u [] = some [] := by
  unfold inferred at hit
  split at hit
  · obtain ⟨⟨s,n⟩,typed,rest⟩ := Option.bind_eq_some_iff.mp hit
    cases rest
    exact inferSpine_typed past sz typed satisfied nums checks
  · obtain ⟨⟨n,fn⟩,peeled,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨s,left⟩,prefixHit,tail⟩ := Option.bind_eq_some_iff.mp rest
    simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at tail
    split at tail <;> try contradiction
    rename_i shape
    cases tail
    obtain ⟨u,proof,used⟩ := inferSpine_typed past sz prefixHit satisfied nums checks
    rw [(Eta.peel_ok peeled).1]
    exact Eta.typed rfl shape.1.1 shape.1.2 shape.2 proof used
  · obtain ⟨⟨_,_⟩,legacy,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    exact result_typed past sz legacy satisfied

theorem matchResult_ok {nested mixed : Bool} {ls : Requests} (past : History)
    (hit : matchResult start stop nested mixed goal ty = some (xs,ls))
    (sat : Satisfied ds past start stop xs) (nums : Literals ds past start stop ls) :
    EventText.Join (scope ds past).env goal ty := by
  unfold matchResult at hit
  split at hit
  · rename_i original
    cases hit
    exact matches_goal past original sat
  split at hit
  · rename_i eq
    have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp eq).2
    subst ty
    exact ⟨_,.refl,.refl⟩
  split at hit <;> try contradiction
  exact numeralMatch_ok past hit sat nums

#print axioms inferred_typed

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

theorem chosen_goals (opened : choose rows js = some ts) :
    ∃ gs, goals rows js = some gs := by
  induction rows generalizing js ts with
  | nil => cases js <;> cases opened; exact ⟨[],rfl⟩
  | cons r rs ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      simp [choose,Option.bind_eq_some_iff] at opened
      obtain ⟨c,read,_,rest,_⟩ := opened
      obtain ⟨_,next⟩ := ih rest
      simp [goals,read,next]

theorem goal_at {gs : List Raw} (actuals : goals rows js = some gs) (slot : rows[i]? = some row)
    (digit : js[i]? = some j) (read : row[j]? = some c) : gs[i]? = some c.actual := by
  induction rows generalizing gs js i with
  | nil => contradiction
  | cons r rs ih =>
    cases js with
    | nil => contradiction
    | cons k ks =>
      simp [goals,Option.bind_eq_some_iff] at actuals
      obtain ⟨d,here,_,rest,rfl⟩ := actuals
      cases i with
      | zero =>
        cases slot
        cases digit
        cases Option.some.inj (read.symm.trans here)
        rfl
      | succ i => exact ih (i:=i) (js:=ks) rest slot digit

-- Returning unused work cannot turn a former success into a failure.
theorem checkedQuery_iff {q : LFRelative.Sequence.Query} {fuel : Nat} :
    (checkedQuery ds q t fuel).isSome = fitsQuery ds q t fuel := by
  unfold checkedQuery fitsQuery
  by_cases zero : q.arity = 0
  · simp [zero,guard]
  simp only [if_neg zero]
  cases formed : Schema.classify ds ds.size t fuel with
  | none => simp [guard,zero]
  | some state =>
    obtain ⟨k,n⟩ := state
    cases k <;> simp [guard,zero] <;> rfl

theorem checkedQuery_ok {q : LFRelative.Sequence.Query} {fuel left : Nat}
    (hit : checkedQuery ds q t fuel = some left) : fitsQuery ds q t fuel ∧ left < fuel := by
  unfold checkedQuery at hit
  obtain ⟨_,openQ,more⟩ := Option.bind_eq_some_iff.mp hit
  simp [guard] at openQ
  obtain ⟨_,formed,rest⟩ := Option.bind_eq_some_iff.mp more
  split at rest <;> try contradiction
  obtain ⟨⟨k,lower,_⟩,matched,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨by simp [fitsQuery,openQ,formed,matched],Nat.lt_of_le_of_lt lower (Schema.classify_lt formed)⟩

-- Every successful trial consumes its actual formation and matching
-- costs. Only the unused portion of a grant is returned.
theorem replay_ok {qs : Array LFRelative.Sequence.Query} {count grant fuel left : Nat}
    {jobs : List (Nat × Raw)}
    (hit : replay ds qs start count grant jobs fuel = some left) :
    left + jobs.length ≤ fuel ∧ ∀ i a, (i,a) ∈ jobs → ∀ q,
      (siteAt ds qs start count i).bind Site.pattern = some q → fitsQuery ds q a grant := by
  induction jobs generalizing fuel with
  | nil => simp [replay] at hit; simp [hit]
  | cons job jobs ih =>
    obtain ⟨i,a⟩ := job
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,paid,g,site,q,pattern,n,cert,rest⟩ := hit
    simp [guard] at paid
    obtain ⟨valid,less⟩ := checkedQuery_ok cert
    obtain ⟨spent,tail⟩ := ih rest
    refine ⟨by rw [List.length_cons]; omega,?_⟩
    intro j b mem k read
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      simp [site,pattern] at read
      exact read ▸ valid
    exact tail j b later k read

theorem Problem.tested (p : Problem s) (atRow : p.rows[i]? = some row)
    (mem : c ∈ row) (plain : c.captures = none) {q : LFRelative.Sequence.Query}
    (read : (siteAt s.decls.toArray s.queries.toArray p.start s.targets.length i).bind
      Site.pattern = some q) :
    ∃ fuel, fitsQuery s.decls.toArray q c.actual fuel := by
  obtain ⟨grant,fuel,matched⟩ := p.matched
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp matched
  refine ⟨grant,(replay_ok hit).2 i c.actual ?_ q read⟩
  apply List.mem_flatMap.mpr
  refine ⟨(row,i),List.mem_zipIdx_iff_getElem?.mpr atRow,?_⟩
  simp only [read,Option.isSome_some,if_true]
  exact List.mem_filterMap.mpr ⟨c,mem,by simp [plain]⟩

namespace Applications

private theorem prior (extra : List Row) (hit : choose rows js = some ts) :
    choose (append rows extra) js = some ts ∧
    goals (append rows extra) js = goals rows js ∧
    (append rows extra).length = rows.length ∧
    ChoiceTape.Within ((append rows extra).map List.length) js ∧
    ∀ (i : Nat) (r : Row) (k : Nat) (c : Candidate),
      (append rows extra)[i]? = some r → js[i]? = some k → r[k]? = some c →
      ∃ old, rows[i]? = some old ∧ old[k]? = some c := by
  induction rows generalizing extra js ts with
  | nil =>
    cases js <;> cases hit
    exact ⟨rfl,rfl,rfl,.nil,by simp [append]⟩
  | cons r rs ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      simp [choose,Option.bind_eq_some_iff] at hit
      obtain ⟨c,here,_,tail,rfl⟩ := hit
      have kept : (r ++ extra.head?.getD [])[j]? = some c := by
        rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).choose]
      obtain ⟨terms,actuals,len,small,old⟩ := ih extra.tail tail
      rw [append]
      refine ⟨by simp [choose,kept,terms],by simp [goals,here,kept,actuals],
        by simp [len],.cons (List.getElem?_eq_some_iff.mp kept).choose small,?_⟩
      rintro (_|i) row k d atRow digit sel
      · cases atRow; cases digit; cases Option.some.inj (kept.symm.trans sel)
        exact ⟨r,rfl,here⟩
      exact old i row k d atRow digit sel

-- Enlarging a table preserves the concrete goal, proof and all demands
-- of each old tuple at the level of names and literals. Comparison
-- activation is checked separately against the final row ordinals.
theorem preserves {base : Nat} {tier : Tier} (extra : List Row)
    (valid : tier.Valid base (factors rows) js) (hit : choose rows js = some ts) :
    Resolved.Valid base (factors (append rows extra)) js ∧
    choose (append rows extra) js = some ts ∧ goals (append rows extra) js = goals rows js := by
  obtain ⟨keys,good⟩ := tier.valid valid
  obtain ⟨terms,actuals,len,small,old⟩ := prior extra hit
  refine ⟨⟨keys,?_,?_,?_,?_⟩,terms,actuals⟩
  · simpa [Resolved.widths,factors,Function.comp_def] using small
  · simpa [factors,len] using good.length
  · intro i r k v slot digit value
    obtain ⟨row,atRow,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ slot)
    obtain ⟨c,pick,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ value)
    obtain ⟨_,prev,read⟩ := old i row k c atRow digit pick
    exact good.values i _ k c.label (by unfold factors; rw [List.getElem?_map,prev]; rfl)
      digit (by simp [read])
  · intro i r k xs slot digit asks
    obtain ⟨row,atRow,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ slot)
    obtain ⟨c,pick,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ asks)
    obtain ⟨_,prev,read⟩ := old i row k c atRow digit pick
    exact good.requests i _ k c.links (by unfold factors; rw [List.getElem?_map,prev]; rfl)
      digit (by simp [read])

#print axioms preserves
end Applications

namespace Label

-- Only positive selector keys are decoded by resolves. In particular
-- the absence marker never certifies the literal zero.
def decode (k : Nat) : Raw :=
  if k < offset then .num (k-1) else .atom (k-offset)

theorem name_pos (i : Nat) : 0 < name i := by unfold name offset; omega
theorem name_decode (i : Nat) : decode (name i) = .atom i := by
  simp [decode,name,Nat.not_lt.mpr (Nat.le_add_right offset i)]

theorem number_decode {n : Nat} (small : n < 2^256) : decode (number n) = .num n := by
  rw [decode,if_pos (by unfold offset number; omega)]
  simp [number]

theorem slot (start k : Nat) : base start + k = name (start+3+k) := by
  simp [base,name,Nat.add_assoc]

theorem prior {start v : Nat} {keys : List Nat} (less : v < start+3) :
    Resolved.key (base start) keys (name v) = name v := by
  rw [Resolved.key,if_pos (by unfold base name; omega)]

theorem current (start i : Nat) (keys : List Nat) :
    Resolved.key (base start) keys (name (start+3+i)) = keys[i]?.getD 0 := by
  rw [←slot,Resolved.key,if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]

theorem literal (start : Nat) (keys : List Nat) {n : Nat} (small : n < 2^256) :
    Resolved.key (base start) keys (number n) = number n := by
  rw [Resolved.key,if_pos (by unfold base name offset number; omega)]

-- Lexical aliases move by their original address difference. A
-- non-atomic body stops at its own slot, distinct from every numeral.
theorem own (start i : Nat) (keys : List Nat) :
    Resolved.result (base start) keys i 0 = name (start+3+i) := by
  simp [Resolved.result,slot]

#print axioms name_decode
#print axioms number_decode
#print axioms own
end Label

theorem registered_or {g : Site} {count : Nat}
    (hit : g.registeredCandidate ds start count c.term c.spineFuel = some c.base) :
    g.candidate ds start count c.term c.spineFuel = some c.base ∨
    g.numeral ds start count c.term = some c.base ∨
    g.sampled ds start count c.term = some c.base := by
  unfold Site.registeredCandidate at hit
  cases h : g.candidate ds start count c.term c.spineFuel with
  | none =>
    cases hn : g.numeral ds start count c.term with
    | none =>
      rw [h,hn] at hit
      exact .inr (.inr hit)
    | some a =>
      rw [h,hn] at hit
      exact .inr (.inl hit)
  | some a =>
    rw [h] at hit
    exact .inl hit

theorem registered_app {g : Site} {count : Nat}
    (typed : g.registeredCandidate ds start count c.term c.spineFuel = some c.base)
    (app : ∃ f x, c.term = .app f x) :
    g.candidate ds start count c.term c.spineFuel = some c.base := by
  rcases registered_or typed with hit | hit
  · exact hit
  obtain ⟨f,x,eq⟩ := app
  rcases hit with hit|hit <;> rw [eq] at hit <;> contradiction

theorem registered_at (p : Problem s) (atRow : p.rows[i]? = some row) :
    (row.map Candidate.key).Nodup ∧ ∃ g,
    siteAt s.decls.toArray s.queries.toArray p.start s.targets.length i = some g ∧
    (!g.binding || Schema.formed s.decls.toArray g.stop g.ty) ∧
    ∀ c ∈ row, localCheck s.decls.toArray p.start s.targets.length g c ∧
      ({g with ty := c.actual} : Site).registeredCandidate s.decls.toArray p.start s.targets.length c.term c.spineFuel = some c.base := by
  have h := List.all_eq_true.mp p.checked (row,i) (List.mem_zipIdx_iff_getElem?.mpr atRow)
  dsimp only at h
  split at h <;> try contradiction
  rename_i g got
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨(RawDistinct.nodup h.1.2).1,g,got,h.1.1,h.2⟩

theorem registered_bind (p : Problem s) (atRow : p.rows[i]? = some row)
    (before : i < s.targets.length) :
    ∃ d, s.decls[p.start+i]? = some d ∧
      Schema.formed s.decls.toArray (p.start+i) d.ty ∧
      ∀ c ∈ row, c.actual = d.ty ∧ (Site.mk (p.start+i) d.ty true none).registeredCandidate
        s.decls.toArray p.start s.targets.length c.term c.spineFuel = some c.base := by
  obtain ⟨_,g,site,formed,checked⟩ := registered_at p atRow
  simp [siteAt,before,Option.bind_eq_some_iff] at site
  obtain ⟨d,hit,rfl⟩ := site
  refine ⟨d,hit,by simpa using formed,?_⟩
  intro c mem
  obtain ⟨actual,offer⟩ := checked c mem
  simp [localCheck] at actual
  rw [actual.1] at offer
  exact ⟨actual.1,offer⟩

variable {keys : List Nat}

-- A binding at nat can only alias a strictly earlier nat declaration.
-- In particular the family-index matcher cannot change its sort.
private theorem position (p : Problem s) (before : i < s.targets.length)
    (read : p.rows[i]? = some row) (mem : c ∈ row) (eq : c.term = .atom j) :
    (c.binding ∧ 3 ≤ j ∧ j < p.start+3+i) ∧
    ∀ past : History, (scope s.decls.toArray past).globals (p.start+i+3) = some .nat →
      (scope s.decls.toArray past).globals j = some .nat := by
  obtain ⟨d,slot,_,possible⟩ := registered_bind p read before
  have natural (past : History)
      (hit : (scope s.decls.toArray past).globals (p.start+i+3) = some .nat) :
      p.start+i < past.size ∧ d.ty = .nat := by
    rw [(LFRelative.Sequence.scope_at ..).1] at hit
    split at hit <;> try contradiction
    exact ⟨by assumption,by simpa [slot] using hit⟩
  rcases registered_or (possible c mem).2 with ok | ok | ok
  · simp [Site.candidate,admissible,offer,assemble,inferred,guard,Option.bind_eq_some_iff,eq,result] at ok
    obtain ⟨_,_,_,_,⟨ty,reg,rfl,_⟩,inside,_,_,fits,same⟩ := ok.1
    unfold Schema.prior at reg
    split at reg <;> try contradiction
    simp [LFRelative.inScope,Eliminators.refs] at inside
    refine ⟨⟨(congrArg Candidate.binding same).symm,by omega,by omega⟩,?_⟩
    intro past hit
    obtain ⟨limit,decl⟩ := natural past hit
    rw [decl] at fits
    have nat : ty = .nat := by
      cases ty <;> simp [matchResult,matchSpines,numeralMatch,LFRelative.comparison] at fits ⊢
    rw [nat] at reg
    have shift : j = j-3+3 := by omega
    rw [shift,(LFRelative.Sequence.scope_at ..).1,if_pos (by omega)]
    rw [shift] at reg
    simpa [arrayPrefix,show j-3 < p.start+i by omega] using reg
  · simp [eq,Site.numeral,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨inside,ty,reg,xs,ls,fits,_,_,_,same⟩ := ok
    unfold Schema.prior at reg
    split at reg <;> try contradiction
    simp [LFRelative.inScope,Eliminators.refs] at inside
    refine ⟨⟨(congrArg Candidate.binding same).symm,by omega,by omega⟩,?_⟩
    intro past hit
    simp [(natural past hit).2,numeralMatch] at fits
  · simp [eq,Site.sampled,guard,Option.bind_eq_some_iff] at ok

theorem position_lt (p : Problem s) (before : i < s.targets.length)
    (read : p.rows[i]? = some row) (mem : c ∈ row) (eq : c.term = .atom j) :
    c.binding ∧ 3 ≤ j ∧ j < p.start+3+i := by
  exact (position p before read mem eq).1

private theorem literal_position (p : Problem s) (before : i < s.targets.length)
    (read : p.rows[i]? = some row) (mem : c ∈ row) (eq : c.term = .num j) :
    c.binding ∧ j < 2^256 := by
  obtain ⟨d,_,_,possible⟩ := registered_bind p read before
  rcases registered_or (possible c mem).2 with ok | ok | ok
  · simp [eq,Site.candidate,offer,inferred,result] at ok
  · simp [eq,Site.numeral,guard,Option.bind_eq_some_iff] at ok
    exact ⟨(congrArg Candidate.binding ok.2).symm,ok.1.2⟩
  · rw [eq] at ok; contradiction

open LFRelative.Sequence (Definitions)

@[simp] theorem sourceBodies_length (defs : Definitions) (start : Nat) :
    (sourceBodies defs start).length = start := by
  unfold sourceBodies
  split <;> simp

theorem history_empty {defs : Definitions} (empty : defs.isEmpty)
    (start : Nat) (ts : List Raw) (i stop : Nat) :
    history defs start ts i stop = history ∅ start ts i stop := by
  simp [history,sourceBodies,empty]

private theorem empty_body {defs : Definitions} (h : defs.isEmpty) (k : Nat) :
    defs[k]? = none :=
  Std.HashMap.getElem?_eq_none (Std.HashMap.isEmpty_iff_forall_not_mem.mp h k)

private theorem sourceBodies_get (defs : Definitions) {k start : Nat} (lt : k < start) :
    (sourceBodies defs start)[k]? = some defs[k]? := by
  unfold sourceBodies
  split
  · rename_i h
    simp [lt,empty_body h]
  · simp [lt]

-- The trailing opaque declarations are visible to queries but carry
-- no bodies. Query answers are absent even when the same goal repeats.
theorem history_size (defs : Definitions) {endPos : Nat} (lim : i ≤ ts.length) (enough : start+i ≤ endPos) :
    (history defs start ts i endPos).size = endPos := by
  simp [history]
  omega

theorem history_body (defs : Definitions) {endPos : Nat} (lim : i ≤ ts.length) (k : Nat) :
    (history defs start ts i endPos)[k]?.join =
      if start ≤ k ∧ k < start+i then ts[k-start]? else if k < start then defs[k]? else none := by
  simp only [history,List.getElem?_toArray,List.getElem?_append,List.length_append,
    sourceBodies_length,List.length_map,List.length_take_of_le lim,List.getElem?_map,
    List.getElem?_take,List.getElem?_replicate]
  by_cases early : k < start
  · rw [sourceBodies_get defs early]
    simp [early,show k < start+i by omega,Nat.not_le_of_gt early]
  by_cases now : k < start+i
  · simp [now,early,Nat.le_of_not_gt early,show k-start < i by omega]
    cases ts[k-start]? <;> rfl
  · simp [now,early]; split <;> rfl

private def Resolution (σ : Eliminators.Signature) (v : Nat) (t : Raw) : Prop :=
  Forward σ.env (.atom v) t ∧ ∀ n, t = .num n → σ.globals v = some .nat →
    ∃ cost, LFRelative.NatRead σ (.atom v) n cost

-- The installed body justifies a step to the selected name or
-- literal. Only a real earlier reference calls the induction hypothesis.
private theorem resolves_path (p : Problem s)
    (ok : choose p.rows js = some ts)
    (good : Resolved.Realizes (Label.base p.start) (factors p.rows) js keys)
    (lim : i ≤ s.targets.length) (endPos : Nat) {v : Nat} (lt : v < p.start+3+i) :
    let key := Resolved.key (Label.base p.start) keys (Label.name v)
    0 < key ∧ Resolution (scope s.decls.toArray (history s.definitions p.start ts i endPos)) v (Label.decode key) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    dsimp only
    by_cases opaqueKey : v < p.start+3
    · rw [Label.prior opaqueKey,Label.name_decode]
      exact ⟨Label.name_pos _,.refl,by simp⟩
    let k := v-(p.start+3)
    have before : k < i := by unfold k; omega
    have addr : p.start+3+k = v := by unfold k; omega
    have read := List.getElem?_eq_getElem (l:=p.rows) (i:=k) (by rw [p.size]; omega)
    obtain ⟨j,c,digit,found,term⟩ := pick ok read
    have current := good.values k _ j c.label
      (by unfold factors; rw [List.getElem?_map,read]; rfl) digit
      (by simp [found])
    have body : (scope s.decls.toArray (history s.definitions p.start ts i endPos)).env.body v =
        some c.term := by
      rw [←addr,show p.start+3+k=p.start+k+3 by omega,(LFRelative.Sequence.scope_at ..).2]
      have bound : i ≤ ts.length := by rw [(chosen_size ok).1,p.size]; omega
      rw [history_body s.definitions bound]
      simp [before,term]
    have norm : Resolved.key (Label.base p.start) keys (Label.name v) =
        Resolved.result (Label.base p.start) keys k c.label := by
      rw [←addr,Label.current,current]; rfl
    rw [norm]
    cases ec : c.term with
    | atom u =>
      obtain ⟨⟨named,_,hi⟩,natural⟩ := position p (by omega) read (List.mem_of_getElem? found) ec
      simp [Resolved.result,Candidate.label,named,ec,Nat.ne_of_gt (Label.name_pos u)]
      obtain ⟨pos,path⟩ := ih u (by omega) (by omega)
      refine ⟨pos,.trans (.delta (ec ▸ body)) path.1,?_⟩
      intro n found declared
      have key : v = p.start+k+3 := by omega
      rw [key] at declared body ⊢
      obtain ⟨cost,typed⟩ := path.2 n found (natural _ declared)
      refine ⟨cost+1,.name declared (ec ▸ body) ?_ typed⟩
      intro j same
      cases same
      omega
    | num n =>
      obtain ⟨named,small⟩ := literal_position p (by omega) read (List.mem_of_getElem? found) ec
      have pos : 0 < Label.number n := Nat.succ_pos _
      simp [Resolved.result,Candidate.label,named,ec,Nat.ne_of_gt pos,
        Label.literal _ _ small,Label.number_decode small]
      refine ⟨pos,.delta (ec ▸ body),?_⟩
      intro _ same declared
      cases same
      have key : v = p.start+k+3 := by omega
      rw [key] at declared body ⊢
      exact ⟨1,.name declared (ec ▸ body) (by simp) (.literal small)⟩
    | _ =>
      simp [Candidate.label,ec,Label.own,addr,Label.name_decode]
      exact ⟨Label.name_pos _,.refl,by simp⟩

theorem resolves (p : Problem s)
    (ok : choose p.rows js = some ts)
    (good : Resolved.Realizes (Label.base p.start) (factors p.rows) js keys)
    (lim : i ≤ s.targets.length) (endPos : Nat) {v : Nat} (lt : v < p.start+3+i) :
    let key := Resolved.key (Label.base p.start) keys (Label.name v)
    0 < key ∧ Forward (scope s.decls.toArray (history s.definitions p.start ts i endPos)).env
      (.atom v) (Label.decode key) := by
  obtain ⟨pos,path,_⟩ := resolves_path p ok good lim endPos lt
  exact ⟨pos,path⟩

private theorem selected_key (p : Problem s)
    (ok : choose p.rows js = some ts)
    (atRow : p.rows[i]? = some row) (digit : js[i]? = some j)
    (read : row[j]? = some c)
    {count : Nat} (limit : count ≤ s.targets.length) (endPos : Nat)
    (good : Resolved.Realizes (Label.base p.start) (factors p.rows) js keys)
    {k v : Nat} (mem : (k,v) ∈ c.links) (lt : k < count) :
    Resolution (scope s.decls.toArray (history s.definitions p.start ts count endPos))
      (p.start+3+k) (Label.decode (Resolved.key (Label.base p.start) keys v)) := by
  have hit := good.requests i _ j c.links
    (by unfold factors; rw [List.getElem?_map,atRow]; rfl) digit
    (by simp [read]) (k,v) mem
  have left := (resolves_path p ok good limit endPos (v:=p.start+3+k) (by omega)).2
  dsimp at hit
  rw [Label.current,hit] at left
  exact left

-- Both the declaration and the logical pattern constrain the
-- same binding history, even when their demands mention one name.
theorem requested (p : Problem s)
    (ok : choose p.rows js = some ts)
    (atRow : p.rows[i]? = some row) (digit : js[i]? = some j)
    (read : row[j]? = some c)
    {count : Nat} (limit : count ≤ s.targets.length) (endPos : Nat)
    (valid : Resolved.Valid (Label.base p.start) (factors p.rows) js)
    {k v : Nat} (mem : (k,v) ∈ c.requirements) (bounds : k < count ∧ v < p.start+3+count) :
    EventText.Join (scope s.decls.toArray (history s.definitions p.start ts count endPos)).env
      (.atom (p.start+3+k)) (.atom v) := by
  obtain ⟨keys,good⟩ := valid
  have encoded : (k,Label.name v) ∈ c.links :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,mem,rfl⟩))
  exact ⟨_,(selected_key p ok atRow digit read limit endPos good encoded bounds.1).1,
    (resolves p ok good limit endPos bounds.2).2⟩

private theorem literal_path (p : Problem s)
    (ok : choose p.rows js = some ts)
    (atRow : p.rows[i]? = some row) (digit : js[i]? = some j)
    (read : row[j]? = some c)
    {count : Nat} (limit : count ≤ s.targets.length) (endPos : Nat)
    (valid : Resolved.Valid (Label.base p.start) (factors p.rows) js)
    {k n : Nat} (mem : (k,n) ∈ c.numbers) (lt : k < count) (small : n < 2^256) :
    Resolution (scope s.decls.toArray (history s.definitions p.start ts count endPos))
      (p.start+3+k) (.num n) := by
  obtain ⟨keys,good⟩ := valid
  have encoded : (k,Label.number n) ∈ c.links :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩))
  have path := selected_key p ok atRow digit read limit endPos good encoded lt
  rwa [Label.literal _ _ small,Label.number_decode small] at path

theorem requested_literal (p : Problem s)
    (ok : choose p.rows js = some ts)
    (atRow : p.rows[i]? = some row) (digit : js[i]? = some j)
    (read : row[j]? = some c)
    {count : Nat} (limit : count ≤ s.targets.length) (endPos : Nat)
    (valid : Resolved.Valid (Label.base p.start) (factors p.rows) js)
    {k n : Nat} (mem : (k,n) ∈ c.numbers) (lt : k < count) (small : n < 2^256) :
    Forward (scope s.decls.toArray (history s.definitions p.start ts count endPos)).env
      (.atom (p.start+3+k)) (.num n) := by
  exact (literal_path p ok atRow digit read limit endPos valid mem lt small).1

theorem Problem.requested_read (p : Problem s)
    (ok : choose p.rows js = some ts)
    (atRow : p.rows[i]? = some row) (digit : js[i]? = some j)
    (read : row[j]? = some c)
    {count : Nat} (limit : count ≤ s.targets.length) (endPos : Nat)
    (valid : Resolved.Valid (Label.base p.start) (factors p.rows) js)
    {k n : Nat} (mem : (k,n) ∈ c.numbers) (lt : k < count) (small : n < 2^256)
    (enough : p.start + count ≤ endPos) (natural : ∃ d, s.decls[p.start+k]? = some d ∧ d.ty = .nat) :
    ∃ cost, LFRelative.NatRead (scope s.decls.toArray (history s.definitions p.start ts count endPos))
      (.atom (p.start+3+k)) n cost := by
  apply (literal_path p ok atRow digit read limit endPos valid mem lt small).2 n rfl
  obtain ⟨d,slot,ty⟩ := natural
  have live : count ≤ ts.length := by rw [(chosen_size ok).1,p.size]; omega
  rw [show p.start+3+k = p.start+k+3 by omega,(LFRelative.Sequence.scope_at ..).1,
    history_size s.definitions live enough,if_pos (by omega)]
  simp [slot,ty]

#print axioms Problem.requested_read
#print axioms requested_literal

private theorem obligations (p : Problem s)
    (ok : choose p.rows js = some ts)
    (atRow : p.rows[i]? = some row) (digit : js[i]? = some j)
    (read : row[j]? = some c)
    {g : Site} {count : Nat}
    (admit : admissible p.start s.targets.length g c)
    (limit : count ≤ s.targets.length)
    (visibility : if g.binding then g.stop = p.start+count else count = s.targets.length)
    (valid : Resolved.Valid (Label.base p.start) (factors p.rows) js) :
    let past := history s.definitions p.start ts count g.stop
    Satisfied s.decls.toArray past p.start g.stop c.needs ∧
      Literals s.decls.toArray past p.start g.stop c.literals := by
  simp only [admissible,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,
    Prod.forall,decide_eq_true_eq] at admit
  have names := fun h => (admit.1.resolve_left h).1
  have literals := fun h => (admit.1.resolve_left h).2
  constructor

  · rintro ⟨k,u⟩ mem earlier smaller
    have bounds : k < count ∧ u < p.start+3+count := by
      dsimp at earlier smaller
      split at visibility
      · omega
      · rename_i q; rw [visibility]; exact names q k u mem
    exact requested p ok atRow digit read limit g.stop valid
      (List.mem_append_left (c.captures.getD {}).names mem) bounds

  · rintro ⟨k,n⟩ mem earlier small
    have lt : k < count := by
      dsimp at earlier
      split at visibility
      · omega
      · rename_i q; rw [visibility]; exact literals q k n mem
    exact ⟨_,requested_literal p ok atRow digit read limit g.stop valid
      (List.mem_append_left (c.captures.getD {}).literals mem) lt small,.refl⟩

-- A comparison sees the same earlier numeric value as the selector.
-- It is active only for this exact site and this candidate ordinal.
private theorem guardsAt (p : Problem s)
    (ok : choose p.rows js = some ts)
    (atRow : p.rows[i]? = some row) (digit : js[i]? = some j)
    (read : row[j]? = some c)
    {g : Site} {count : Nat}
    (admit : admissible p.start s.targets.length g c)
    (limit : count ≤ s.targets.length)
    (visibility : if g.binding then g.stop = p.start+count else count = s.targets.length)
    (valid : p.tier.Valid (Label.base p.start) (factors p.rows) js) :
    Guards s.decls.toArray (history s.definitions p.start ts count g.stop) p.start g.stop c.guards := by
  intro test mem
  have fits := List.all_eq_true.mp (Bool.and_eq_true_iff.mp admit).2 test mem
  have check : (⟨i,j,test⟩ : Demand) ∈ demands p.rows := by
    apply List.mem_flatMap.mpr
    refine ⟨(row,i),List.mem_zipIdx_iff_getElem?.mpr atRow,?_⟩
    apply List.mem_flatMap.mpr
    exact ⟨(c,j),List.mem_zipIdx_iff_getElem?.mpr read,List.mem_map.mpr ⟨test,mem,rfl⟩⟩
  obtain ⟨keys,good⟩ := Tier.valid valid
  have holds := Tier.holds p.lowered valid good
  rw [p.activation] at holds
  have path (k n : Nat) (visible : k < s.targets.length ∧ p.start+k < g.stop)
      (value : keys[k]? = some (n+1)) (small : n < 2^256) :
      Forward (scope s.decls.toArray (history s.definitions p.start ts count g.stop)).env
        (.atom (p.start+3+k)) (.num n) := by
    have earlier : k < count := by split at visibility <;> omega
    have step := (resolves p ok good limit g.stop (v:=p.start+3+k) (by omega)).2
    rw [Label.current,value] at step
    change Forward _ _ (Label.decode (Label.number n)) at step
    rwa [Label.number_decode small] at step
  have met := holds _ check digit
  cases test with
  | unary g =>
    obtain ⟨n,value,small,truth⟩ := met
    exact ⟨n,small,truth,path _ _ (of_decide_eq_true fits) value small⟩
  | binary g =>
    obtain ⟨m,n,left,right,sm,sn,truth⟩ := met
    simp only [Condition.visible,Bool.and_eq_true,decide_eq_true_eq] at fits
    exact ⟨m,n,sm,sn,truth,path _ _ fits.1 left sm,path _ _ fits.2 right sn⟩

#print axioms guardsAt

private theorem numeral_offered (p : Problem s)
    (ok : choose p.rows js = some ts)
    (atRow : p.rows[i]? = some row) (digit : js[i]? = some j)
    (read : row[j]? = some c)
    {g : Site} {count : Nat}
    (proposed : g.numeral s.decls.toArray p.start s.targets.length c.term = some c.base)
    (limit : count ≤ s.targets.length) (live : count ≤ ts.length)
    (stop : p.start+count ≤ g.stop)
    (visibility : if g.binding then g.stop = p.start+count else count = s.targets.length)
    (valid : p.tier.Valid (Label.base p.start) (factors p.rows) js) :
    InScope g.stop c.term ∧ ∃ u,
      Derives (scope s.decls.toArray (history s.definitions p.start ts count g.stop)) c.term g.ty u ∧
        Usage.run u [] = some [] := by
  cases h : c.term <;> rw [h] at proposed <;> try contradiction
  case decide =>
    simp [Site.numeral,guard,Option.bind_eq_some_iff] at proposed
    obtain ⟨_,gs,hit,admit,eq⟩ := proposed
    have tests : gs = c.guards := congrArg Candidate.guards eq
    rw [eq] at admit
    rw [tests] at hit
    exact ⟨by simp [InScope,Eliminators.refs],_,
      decisionGuards_ok _ (history_size s.definitions live stop) hit
        (guardsAt p ok atRow digit read (g:=g) admit limit visibility valid),rfl⟩
  case num n =>
    simp [Site.numeral,guard,Option.bind_eq_some_iff] at proposed
    rw [proposed.1.2.1]
    exact ⟨by simp [InScope,Eliminators.refs],_,.numeral,rfl⟩
  case atom v =>
    simp [Site.numeral,guard,Option.bind_eq_some_iff,List.all_eq_true] at proposed
    obtain ⟨inside,ty,get,xs,ls,check,_,names,literals,same⟩ := proposed
    have eq : xs = c.needs := congrArg Candidate.needs same
    have nums : ls = c.literals := congrArg Candidate.literals same
    let past := history s.definitions p.start ts count g.stop
    have admit : admissible p.start s.targets.length g c := by
      have empty : [] = c.guards := congrArg Candidate.guards same
      simp [admissible,←eq,←nums,←empty,List.all_eq_true]
      exact .inr ⟨names,literals⟩
    obtain ⟨ordinary,digits⟩ := obligations p ok atRow digit read admit limit visibility (Tier.valid valid)
    rw [←eq] at ordinary
    rw [←nums] at digits
    obtain ⟨_,l,r⟩ := numeralMatch_ok past check ordinary digits
    have declared : (scope s.decls.toArray past).globals v = some ty := by
      have size : past.size = g.stop := history_size s.definitions live stop
      rw [←size] at get
      exact Schema.prior_ok get
    exact ⟨LFRelative.inScope_iff.mp inside,_,.convert (.global declared) ⟨_,r,l⟩,rfl⟩

theorem offered_conditions (p : Problem s)
    (ok : choose p.rows js = some ts)
    (atRow : p.rows[i]? = some row) (digit : js[i]? = some j)
    (read : row[j]? = some c)
    {g : Site} {count : Nat}
    (proposed : g.candidate s.decls.toArray p.start s.targets.length c.term c.spineFuel = some c.base)
    (limit : count ≤ s.targets.length)
    (visibility : if g.binding then g.stop = p.start+count else count = s.targets.length)
    (valid : p.tier.Valid (Label.base p.start) (factors p.rows) js) :
    let past := history s.definitions p.start ts count g.stop
    ∃ ty domain ls gs,
      inferred s.decls.toArray p.start g.stop c.term c.spineFuel = some (ty,domain,ls,gs) ∧
      InScope g.stop c.term ∧ Satisfied s.decls.toArray past p.start g.stop domain ∧
      Literals s.decls.toArray past p.start g.stop ls ∧
      Guards s.decls.toArray past p.start g.stop gs ∧
      EventText.Join (scope s.decls.toArray past).env g.ty ty := by
  simp [Site.candidate,guard,Option.bind_eq_some_iff] at proposed
  obtain ⟨offered,admit⟩ := proposed
  simp [offer,assemble,guard,Option.bind_eq_some_iff] at offered
  obtain ⟨ty,domain,ls,gs,get,inside,asks,nums,checked,eq⟩ := offered
  have guards : gs = c.guards := congrArg Candidate.guards eq
  have ns : domain ++ asks = c.needs := congrArg Candidate.needs eq
  have lit : ls ++ nums = c.literals := congrArg Candidate.literals eq
  obtain ⟨sat,all⟩ := obligations p ok atRow digit read (g:=g) admit limit visibility (Tier.valid valid)
  have active := guardsAt p ok atRow digit read (g:=g) admit limit visibility valid
  rw [←guards] at active
  rw [←ns,Satisfied,List.forall_mem_append] at sat
  rw [←lit,Literals,List.forall_mem_append] at all
  exact ⟨ty,domain,ls,gs,get,LFRelative.inScope_iff.mp inside,sat.1,all.1,active,
    matchResult_ok _ checked sat.2 all.2⟩

#print axioms offered_conditions

private theorem sampled_offered (p : Problem s)
    (ok : choose p.rows js = some ts)
    (atRow : p.rows[i]? = some row) (digit : js[i]? = some j)
    (read : row[j]? = some c)
    {g : Site} {count : Nat}
    (proposed : g.sampled s.decls.toArray p.start s.targets.length c.term = some c.base)
    (live : count ≤ ts.length) (stop : p.start+count ≤ g.stop)
    (visibility : if g.binding then g.stop = p.start+count else count = s.targets.length)
    (valid : p.tier.Valid (Label.base p.start) (factors p.rows) js) :
    InScope g.stop c.term ∧ ∃ u,
      Derives (scope s.decls.toArray (history s.definitions p.start ts count g.stop)) c.term g.ty u ∧
        Usage.run u [] = some [] := by
  cases h : c.term <;> rw [h] at proposed <;> try contradiction
  case lam =>
    simp [Site.sampled,guard,Option.bind_eq_some_iff] at proposed
    exact ⟨LFRelative.inScope_iff.mp proposed.1.2.2,Scalar.accepts_ok proposed.1.2.1⟩
  case atom v =>
    simp [Site.sampled,guard,Option.bind_eq_some_iff] at proposed
    obtain ⟨⟨query,_,inside⟩,ty,known,xs,seen,_,same⟩ := proposed
    simp [query] at visibility
    subst count
    let past := history s.definitions p.start ts s.targets.length g.stop
    have declared : (scope s.decls.toArray past).globals v = some ty := by
      have size : past.size = g.stop := history_size s.definitions live stop
      rw [←size] at known
      exact Schema.prior_ok known
    have met := Tier.samples valid
    rw [p.watching] at met
    refine ⟨LFRelative.inScope_iff.mp inside,_,.convert (.global declared) ?_,rfl⟩
    suffices EventText.Join (scope s.decls.toArray past).env g.ty ty by
      obtain ⟨_,a,b⟩ := this
      exact ⟨_,b,a⟩
    apply observe_ok seen
    intro z member
    have bound := (observe_bounds seen z member).1
    have loc := List.getElem?_eq_getElem (l:=p.rows) (i:=z.row) (by rw [p.size]; omega)
    obtain ⟨k,a,pos,cell,term⟩ := pick ok loc
    have chosen : z ∈ c.samples := by
      have eq : xs = c.samples := congrArg Candidate.samples same
      rwa [←eq]
    have check := met _ (List.mem_flatMap.mpr
      ⟨(row,i),List.mem_zipIdx_iff_getElem?.mpr atRow,List.mem_flatMap.mpr
        ⟨(c,j),List.mem_zipIdx_iff_getElem?.mpr read,List.mem_map.mpr ⟨z,chosen,rfl⟩⟩⟩) digit
    obtain ⟨atIndex,found,value⟩ := check
    simp only [List.getElem?_toArray,loc,Option.getD_some] at value
    change js[z.row]? = some atIndex at found
    cases Option.some.inj (found.symm.trans pos)
    simp [cell] at value
    apply observedKey_ok value
    rw [show p.start+3+z.row=p.start+z.row+3 by omega,(LFRelative.Sequence.scope_at ..).2]
    simp [past,history_body s.definitions live,bound,term]

theorem offered (p : Problem s)
    (ok : choose p.rows js = some ts)
    (atRow : p.rows[i]? = some row) (digit : js[i]? = some j)
    (read : row[j]? = some c)
    {g : Site} {count : Nat}
    (proposed : g.registeredCandidate s.decls.toArray p.start s.targets.length c.term c.spineFuel = some c.base)
    (limit : count ≤ s.targets.length) (live : count ≤ ts.length)
    (stop : p.start+count ≤ g.stop)
    (visibility : if g.binding then g.stop = p.start+count else count = s.targets.length)
    (valid : p.tier.Valid (Label.base p.start) (factors p.rows) js) :
    InScope g.stop c.term ∧ ∃ u,
      Derives (scope s.decls.toArray (history s.definitions p.start ts count g.stop)) c.term g.ty u ∧
        Usage.run u [] = some [] := by
  rcases registered_or proposed with proposed|numeric|sampled
  case inr.inl => exact numeral_offered p ok atRow digit read numeric limit live stop visibility valid
  case inr.inr => exact sampled_offered p ok atRow digit read sampled live stop visibility valid
  obtain ⟨_,_,_,_,get,inside,domain,nums,active,_,l,r⟩ :=
    offered_conditions p ok atRow digit read proposed limit visibility valid
  obtain ⟨u,typed,usage⟩ := inferred_typed _ (history_size s.definitions live stop) get domain nums active
  exact ⟨inside,u,.convert typed ⟨_,r,l⟩,usage⟩

private theorem ordinal {α : Type} [BEq α] [LawfulBEq α] {terms : List α} {t : α} (nd : terms.Nodup) :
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

theorem positions_iff {gs : List Raw} (nd : ∀ row ∈ rows, (row.map Candidate.key).Nodup) :
    positions rows gs ts = some js ↔ choose rows js = some ts ∧ goals rows js = some gs := by
  induction rows generalizing js ts gs with
  | nil => cases gs <;> cases ts <;> cases js <;> simp [choose,positions,goals]
  | cons row rows ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp nd
    cases gs <;> cases ts <;> cases js <;>
      simp [choose,positions,goals,Candidate.key,Option.bind_eq_some_iff,ordinal head,ih tail,Option.map_eq_some_iff]
    grind

theorem Problem.position {gs : List Raw} (p : Problem s) :
    positions p.rows gs ts = some js ↔ choose p.rows js = some ts ∧ goals p.rows js = some gs := by
  apply positions_iff
  intro row mem
  obtain ⟨_,hit⟩ := List.mem_iff_getElem?.mp mem
  exact (registered_at p hit).1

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

-- The original placement meets each one-step formation constraint
-- directly. It needs no extension of the sort judgment.
private theorem pinned_ok {pins : Schema.Pins} (p : Problem s)
    (clear : s.definitions.isEmpty ||
      pins.toList.all fun pin => pin.all fun j => s.definitions[j-3]?.isNone)
    (opened : choose p.rows js = some ts) (live : s.targets.length ≤ ts.length)
    (cells : pins.size ≤ s.targets.length) (matching : pinned pins p.rows)
    (endPos : Nat) :
    Schema.Holds (scope s.decls.toArray (history s.definitions p.start ts s.targets.length endPos))
      p.start pins := by
  intro i j request lo hi
  have inside := (Array.getElem?_eq_some_iff.mp request).choose
  have before : i < s.targets.length := by omega
  have row := List.getElem?_eq_getElem (l:=p.rows) (i:=i) (by rw [p.size]; omega)
  obtain ⟨k,c,_,found,term⟩ := pick opened row
  have all := List.all_eq_true.mp matching (_,i) (List.mem_zipIdx_iff_getElem?.mpr row)
  simp [request,List.all_eq_true] at all
  rw [all c (List.mem_of_getElem? found)] at term
  let past := history s.definitions p.start ts s.targets.length endPos
  let σ := scope s.decls.toArray past
  have body : σ.env.body (p.start+3+i) = some (.atom j) := by
    rw [show p.start+3+i=p.start+i+3 by omega]
    rw [(LFRelative.Sequence.scope_at ..).2,history_body s.definitions live]
    simp [before,term]
  have fixed : σ.env.body j = none := by
    have atJ := (LFRelative.Sequence.scope_at s.decls.toArray past (j-3)).2
    rw [Nat.sub_add_cancel lo] at atJ
    rw [atJ,history_body s.definitions live,if_neg (by omega),if_pos (by omega)]
    rcases Bool.or_eq_true_iff.mp clear with empty|all
    · exact empty_body empty _
    have h := List.all_eq_true.mp all _ (List.mem_of_getElem?
      (show pins.toList[i]? = some (some j) by simpa using request))
    simpa using h
  change Eliminators.aliases σ.env 1 (.atom (p.start+3+i)) = Eliminators.aliases σ.env 1 (.atom j)
  simp [Eliminators.aliases,Eliminators.expose,Eliminators.spine,Eliminators.apps,body,fixed]

private theorem reached {pins : Schema.Pins} (p : Problem s)
    (opened : choose p.rows js = some ts) (live : s.targets.length ≤ ts.length)
    (cells : pins.size ≤ s.targets.length) (matching : redirects p.start pins p.rows)
    (valid : Resolved.Valid (Label.base p.start) (factors p.rows) js) (endPos : Nat) :
    Reached (scope s.decls.toArray (history s.definitions p.start ts s.targets.length endPos))
      p.start pins := by
  intro i j request lo hi
  have inside := (Array.getElem?_eq_some_iff.mp request).choose
  have before : i < s.targets.length := by omega
  have row := List.getElem?_eq_getElem (l:=p.rows) (i:=i) (by rw [p.size]; omega)
  obtain ⟨k,c,digit,found,term⟩ := pick opened row
  have all := List.all_eq_true.mp matching (_,i) (List.mem_zipIdx_iff_getElem?.mpr row)
  have link := List.all_eq_true.mp all c (List.mem_of_getElem? found)
  have body : (scope s.decls.toArray (history s.definitions p.start ts s.targets.length endPos)).env.body
      (p.start+3+i) = some c.term := by
    rw [show p.start+3+i=p.start+i+3 by omega]
    rw [(LFRelative.Sequence.scope_at ..).2,history_body s.definitions live]
    simp [before,term]
  cases test : c.redirect with
  | none =>
    simp [request,test] at link
    exact .delta (link ▸ body)
  | some pair =>
    obtain ⟨m,v⟩ := pair
    simp [request,test] at link
    obtain ⟨lt,termEq,rfl⟩ := link
    obtain ⟨keys,good⟩ := valid
    have mem : (m,Label.name v) ∈ c.links := by simp [Candidate.links,test]
    have path := selected_key p opened row digit found (Nat.le_refl _) endPos good mem (by omega)
    rw [Label.prior hi,Label.name_decode] at path
    exact .trans (.delta (termEq ▸ body)) path.1

private theorem pin_view {pins : Schema.Pins} (p : Problem s)
    (opened : choose p.rows js = some ts) (live : s.targets.length ≤ ts.length)
    (cells : pins.size ≤ s.targets.length) (matching : checkedPins s p.start pins p.rows)
    (valid : Resolved.Valid (Label.base p.start) (factors p.rows) js) (endPos : Nat) :
    let past := history s.definitions p.start ts s.targets.length endPos
    let σ := scope s.decls.toArray past
    ∃ env, Schema.Holds {σ with env} p.start pins ∧
      ∀ q ∈ s.queries, q.arity = 0 → q.arithmetic = false → past.size = s.decls.length →
        ({σ with env} : Eliminators.Signature).formed q.goal = some .object →
          LFRelative.FormedObject σ q.goal := by
  dsimp only
  rcases Bool.or_eq_true_iff.mp matching with direct|extra
  · obtain ⟨clear,terms⟩ := Bool.and_eq_true_iff.mp direct
    exact ⟨_,pinned_ok p clear opened live cells terms endPos,fun _ _ _ _ _ h => .strict h⟩
  obtain ⟨allowed,ready⟩ := Bool.and_eq_true_iff.mp extra
  let σ := scope s.decls.toArray (history s.definitions p.start ts s.targets.length endPos)
  refine ⟨(shortcuts σ p.start pins).env,shortcut_pins (σ:=σ) rfl,?_⟩
  intro q mem ground ordinary size hit
  have goal := List.all_eq_true.mp ready q mem
  simp only [ground,ordinary,bne_self_eq_false,Bool.false_or] at goal
  exact (reached p opened live cells allowed valid endPos).formed (by simpa using size) goal hit

private theorem validate_ok {gs : List Site} {fuel rem : Nat} {init out : Schema.Pins}
    (hit : validate ds start gs fuel init = some (rem,out)) (past : History)
    {env : Eliminators.Prefix} (ok : Schema.Holds {scope ds past with env} start out) :
    Schema.Holds {scope ds past with env} start init ∧ ∀ g ∈ gs, past.size = g.stop →
      InScope g.stop g.ty ∧ ∃ k,
        (if g.binding then scope ds past else {scope ds past with env}).formed g.ty = some k ∧
        (g.binding = false → k = .object) := by
  induction gs generalizing fuel init with
  | nil => cases hit; exact ⟨ok,by simp⟩
  | cons site gs ih =>
    rw [validate] at hit
    obtain ⟨⟨k,n,next⟩,checked,more⟩ := Option.bind_eq_some_iff.mp hit
    simp [guard,Option.bind_eq_some_iff] at more
    obtain ⟨after,tail⟩ := ih more.2
    rw [List.forall_mem_cons]
    unfold inspectSite at checked
    split at checked
    case isTrue yes =>
      rw [if_pos yes]
      obtain ⟨⟨c,l⟩,done,same⟩ := Option.bind_eq_some_iff.mp checked
      cases same
      exact ⟨after,fun size => ⟨Schema.classify_scope done,k,Schema.classify_ok done past size,more.1⟩,tail⟩
    case isFalse no =>
      rw [if_neg no]
      obtain ⟨inside,formed,_,before⟩ := Schema.classifyWith_ok checked after
      refine ⟨before,fun size => ⟨inside,k,?_,more.1⟩,tail⟩
      rw [← size] at formed
      exact formed

-- Bindings retain strict formation. Only query goals at the
-- completed signature can use the proof through resolved pins.
def Proven (s : Schedule) (start : Nat) (ts : List Raw) (count stop : Nat)
    (goal term : Raw) (query := false) : Prop :=
  let σ := scope s.decls.toArray (history s.definitions start ts count stop)
  InScope stop goal ∧
    (if query then LFRelative.FormedObject σ goal else σ.formed goal = some .object) ∧
    InScope stop term ∧
    ∃ u, Derives σ term goal u ∧ Usage.run u [] = some []

-- Original binding ordinals determine the exact terms installed
-- before each check. Neither a query nor a later body is installed.
def Fixed.Cleared (s : Schedule) (start : Nat) (ts : List Raw) :=
  ∀ c ∈ s.checks, start < c.stop ∧ c.stop ≤ s.decls.length ∧
    LFRelative.Sequence.FixedAt s.decls.toArray
      (history s.definitions start ts (Fixed.visible start s.targets.length c) c.stop) c

private theorem Fixed.selection (opened : choose rows js = some ts) (k : Nat) :
    ChoiceTape.Within ((rows.take k).map List.length) (js.take k) ∧
    Fixed.read (Fixed.columns rows k) (js.take k) = some (ts.take k) := by
  induction k generalizing rows js ts with
  | zero => exact ⟨by simp; exact .nil,by simp [Fixed.columns,Fixed.read]⟩
  | succ k ih =>
    cases rows with
    | nil =>
      cases js <;> cases opened
      exact ⟨.nil,rfl⟩
    | cons r rows =>
      cases js with
      | nil => contradiction
      | cons j js =>
        simp [choose,Option.bind_eq_some_iff] at opened
        obtain ⟨c,pos,ts,more,rfl⟩ := opened
        obtain ⟨bounded,read⟩ := ih more
        refine ⟨.cons (List.getElem?_eq_some_iff.mp pos).choose bounded,?_⟩
        simp [Fixed.columns,Fixed.read,pos] at read ⊢
        rw [read]; rfl

theorem Problem.cleared (p : Problem s)
    (valid : p.tier.Valid (Label.base p.start) (factors p.rows) js)
    (opened : choose p.rows js = some ts) : Fixed.Cleared s p.start ts := by
  rcases p.testing with ⟨empty,_⟩ | ⟨prior,bits,tier,cert⟩ | ⟨prior,i,row,grant,visible,atRow,tier,_⟩
  · simp [Fixed.Cleared,empty]
  · rw [tier,Tier.Valid] at valid
    have used := valid.2
    have room : Fixed.span s p.start ≤ p.rows.length := by
      rw [p.size]
      exact Nat.le_trans Fixed.span_le (Nat.le_add_right ..)
    unfold Joint.Accepted at used
    rw [List.length_map,List.length_take,Nat.min_eq_left room] at used
    obtain ⟨bounded,read⟩ := Fixed.selection opened (Fixed.span s p.start)
    intro c mem
    obtain ⟨_,_,_,within,exactRead,funded⟩ := cert.origin used bounded read
    obtain ⟨before,after,ok⟩ := Fixed.mask_ok funded within exactRead c mem
    refine ⟨before,after,?_⟩
    rwa [history,List.take_take,Nat.min_eq_left (Fixed.visible_le mem)] at ok
  · rw [tier,Tier.Valid] at valid
    obtain ⟨j,c,digit,chosen,term⟩ := pick opened atRow
    obtain ⟨k,slot,pass⟩ := valid.2
    cases Option.some.inj (slot.symm.trans digit)
    rw [Fixed.oneMask,List.getElem?_map,chosen] at pass
    obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp (Option.some.inj pass)
    intro a mem
    obtain ⟨before,after,typed⟩ := Fixed.runOne_ok ok a mem
    refine ⟨before,by simpa using after,typed _ ?_ ?_⟩
    · have len := (chosen_size opened).1
      rw [p.size] at len
      apply history_size s.definitions <;> unfold Fixed.visible <;> omega
    · intro present
      have len := (chosen_size opened).1
      rw [p.size] at len
      have amount : Fixed.visible p.start s.targets.length a ≤ ts.length := by
        unfold Fixed.visible
        omega
      rw [history_body s.definitions amount]
      rw [if_pos (by unfold Fixed.visible; omega), Nat.add_sub_cancel_left]
      exact term

#print axioms Problem.cleared

structure Answers (s : Schedule) (start : Nat) (ts gs : List Raw) : Prop where
  order : s.targets = List.range' start s.targets.length
  bound : start + s.targets.length ≤ s.decls.length
  size : ts.length = s.targets.length + s.queries.length
  source : CheckedPrefix s start
  assumed : ∀ j d, j < start → s.decls[j]? = some d →
    InScope j d.ty ∧ ∃ k, (arrayPrefix s.decls.toArray j).formed d.ty = some k
  typed : ∀ i t, i < s.targets.length → ts[i]? = some t → ∃ d,
    s.decls[start+i]? = some d ∧ gs[i]? = some d.ty ∧ Proven s start ts i (start+i) d.ty t
  trailing : ∀ j d, start + s.targets.length ≤ j → s.decls[j]? = some d →
    InScope j d.ty ∧ ∃ k,
      (scope s.decls.toArray (history s.definitions start ts s.targets.length j)).formed d.ty = some k
  fixed : Fixed.Cleared s start ts
  queries : ∀ j q, s.queries[j]? = some q → ∃ a t,
    gs[s.targets.length+j]? = some a ∧ ts[s.targets.length+j]? = some t ∧
    LFRelative.Sequence.Realizes
      (scope s.decls.toArray (history s.definitions start ts s.targets.length s.decls.length)) q a ∧
    Proven s start ts s.targets.length s.decls.length a t true

def Established (s : Schedule) : Prop := ∃ start ts gs, Answers s start ts gs

variable {gs : List Raw}

-- In addition to strict header formation, every written body has
-- its actual declaration and checked prefix, including unused ones.
theorem Answers.declared {body : Raw} (ok : Answers s start ts gs)
    (written : s.definitions[i]? = some body) :
    i < start ∧ ∃ d past, s.decls[i]? = some d ∧
      LFRelative.Sequence.Installed s.definitions past [] ∧
      LFRelative.Sequence.FixedAt s.decls.toArray past ⟨i,body,d.ty⟩ := by
  rcases ok.source with empty|⟨earlier,_,_,run⟩
  · rw [empty_body empty] at written
    contradiction
  have inside := earlier _ _ written
  have limit : i < (s.decls.take start).length := by
    have := ok.bound
    simp; omega
  have hit := LFRelative.Sequence.Readings.definitionAt written limit
    (LFRelative.Sequence.prefix_checked run) (by simp)
    (by simp [LFRelative.Sequence.Installed]) (by simp) (by simp)
  exact ⟨inside,by simpa only [List.getElem?_take,if_pos inside] using hit⟩

#print axioms Answers.declared

theorem Problem.answers (p : Problem s)
    (valid : p.tier.Valid (Label.base p.start) (factors p.rows) js)
    (opened : choose p.rows js = some ts) (actuals : goals p.rows js = some gs) :
    Answers s p.start ts gs := by
  have len := (chosen_size opened).1
  have total := len.trans p.size
  have live : s.targets.length ≤ ts.length := by omega
  obtain ⟨_,_,_,_,ready,cells,matching⟩ := p.ready
  have selected := pin_view p opened live cells matching (Tier.valid valid)
  refine ⟨p.order,p.bound,total,p.source,?_,?_,?_,p.cleared valid opened,?_⟩
  · intro j d _ hit
    obtain ⟨_,formation⟩ := Option.isSome_iff_exists.mp p.formed
    simpa using LFRelative.all_formed formation hit
  · intro i t before slot
    have slotRow := List.getElem?_eq_getElem (l:=p.rows) (i:=i) (by omega)
    obtain ⟨j,c,digit,read,e⟩ := pick opened slotRow
    cases Option.some.inj (slot.symm.trans e)
    obtain ⟨d,got,formed,check⟩ := registered_bind p slotRow before
    have lim := Nat.le_trans (Nat.le_of_lt before) live
    obtain ⟨same,proposed⟩ := check c (List.mem_of_getElem? read)
    have typed := offered p opened slotRow digit read proposed
      (Nat.le_of_lt before) lim (Nat.le_refl _) rfl valid
    exact ⟨d,got,(goal_at actuals slotRow digit read).trans (congrArg some same),
      Schema.formed_scope formed,Schema.formed_ok formed _ (history_size s.definitions lim (Nat.le_refl _)),typed⟩
  · intro j d later slot
    let finish := p.start+s.targets.length
    have mem : Site.mk j d.ty true none ∈ remaining s finish := by
      apply List.mem_append_left
      apply List.mem_map.mpr
      refine ⟨(d,j),List.mem_iff_getElem?.mpr ⟨j-finish,?_⟩,rfl⟩
      simp [List.getElem?_zipIdx,List.getElem?_drop,Nat.add_sub_of_le (show finish ≤ j from later),slot]
    obtain ⟨_,ok,_⟩ := selected j
    obtain ⟨inside,k,formed,_⟩ := (validate_ok ready _ ok).2 _ mem (history_size s.definitions live later)
    exact ⟨inside,k,formed⟩
  · intro j q slot
    have lt := (List.getElem?_eq_some_iff.mp slot).choose
    have slotRow := List.getElem?_eq_getElem (l:=p.rows) (i:=s.targets.length+j)
      (by rw [p.size]; omega)
    obtain ⟨k,c,digit,read,term⟩ := pick opened slotRow
    obtain ⟨_,g,site,_,checked⟩ := registered_at p slotRow
    simp [siteAt,slot,Nat.not_lt_of_ge (Nat.le_add_right s.targets.length j)] at site
    subst g
    have size := history_size s.definitions live p.bound
    obtain ⟨auth,off⟩ := checked c (List.mem_of_getElem? read)
    have typed := offered p opened slotRow digit read off (Nat.le_refl _) live p.bound rfl valid
    refine ⟨c.actual,_,goal_at actuals slotRow digit read,term,?_⟩
    by_cases closed : q.arity = 0
    · by_cases computed : q.arithmetic
      · simp [localCheck,closed,computed] at auth
        obtain ⟨present,matchEq⟩ := auth
        obtain ⟨extra,got⟩ := Option.isSome_iff_exists.mp present
        obtain ⟨_,formed,origins,realize⟩ := Preimage.claim_ok (matchEq.trans got)
        have endPos : (history s.definitions p.start ts s.targets.length s.decls.length).size =
            s.decls.toArray.size := by simpa using size
        have evaluated := realize
          (scope s.decls.toArray (history s.definitions p.start ts s.targets.length s.decls.length))
          (fun req mem => by
            obtain ⟨⟨lt,sm,natural⟩,_⟩ := origins req mem
            exact p.requested_read opened slotRow digit read (Nat.le_refl _) s.decls.length
              (Tier.valid valid) (by rw [Candidate.numbers,got]; exact List.mem_append_right c.literals mem)
              lt sm p.bound (by simpa using natural))
        exact ⟨by simpa [LFRelative.Sequence.Realizes,closed,computed] using
                 And.intro evaluated (evaluated.formed formed endPos),
          by simpa using Schema.formed_scope formed,.strict (Schema.formed_ok formed _ endPos),typed⟩
      have mem : Site.mk s.decls.length q.goal false none ∈ remaining s (p.start+s.targets.length) :=
        List.mem_append_right _ (List.mem_map.mpr ⟨q,List.mem_filter.mpr
          ⟨List.mem_of_getElem? slot,by simp [closed,computed]⟩,rfl⟩)
      obtain ⟨_,ok,finish⟩ := selected s.decls.length
      obtain ⟨inside,k,formed,sort⟩ :=
        (validate_ok ready _ ok).2 _ mem size
      have eq : k = .object := sort rfl
      subst k
      have same : c.actual = q.goal := by simp [localCheck,closed,computed] at auth; exact auth.1
      exact ⟨by simp [LFRelative.Sequence.Realizes,closed,computed,same],
        same.symm ▸ inside,same.symm ▸ finish q (List.mem_of_getElem? slot) closed (by simpa using computed) size formed,typed⟩
    · cases ck : c.captures with
      | none =>
        obtain ⟨_,matched⟩ := p.tested slotRow (List.mem_of_getElem? read) ck (q:=q)
          (by simp [siteAt,slot,Nat.not_lt_of_ge (Nat.le_add_right s.targets.length j),closed])
        obtain ⟨inside,formed,real⟩ := fitsQuery_ok matched _ (by simpa using size)
        exact ⟨real,by simpa using inside,LFRelative.FormedObject.strict formed,typed⟩
      | some extras =>
        have matched : aliasNeeds s.decls.toArray p.start s.targets.length q c.actual =
            some extras := by simpa [localCheck,closed,ck] using auth
        have bounds := aliasNeeds_bounds matched
        have joins : ∀ v ∈ extras.names, EventText.Join
            (scope s.decls.toArray (history s.definitions p.start ts s.targets.length s.decls.length)).env
            (.atom (p.start+3+v.1)) (.atom v.2) := by
          rintro ⟨a,b⟩ need
          exact requested p opened slotRow digit read (Nat.le_refl _) s.decls.length (Tier.valid valid)
            (by rw [Candidate.requirements,ck]; exact List.mem_append_right c.needs need)
            (bounds.1 _ need)
        have nums : ∀ v ∈ extras.literals, EventText.Join
            (scope s.decls.toArray (history s.definitions p.start ts s.targets.length s.decls.length)).env
            (.atom (p.start+3+v.1)) (.num v.2) := by
          rintro ⟨a,n⟩ need
          obtain ⟨earlier,small⟩ := bounds.2 _ need
          exact ⟨_,requested_literal p opened slotRow digit read (Nat.le_refl _) s.decls.length (Tier.valid valid)
            (by rw [Candidate.numbers,ck]; exact List.mem_append_right c.literals need)
            earlier small,.refl⟩
        obtain ⟨inside,formed,real⟩ := aliasNeeds_ok matched _ (by simpa using size) joins nums
        exact ⟨real,by simpa using inside,LFRelative.FormedObject.strict formed,typed⟩

theorem Proven.meaning {count : Nat} {query : Bool} (h : Proven s start ts count stop goal t query)
    (lim : count ≤ ts.length) (room : start+count ≤ stop) :
    let σ := scope s.decls.toArray (history s.definitions start ts count stop)
    ∃ u, (∀ j, σ.globals (j+3) =
        if j < stop then s.decls[j]?.map Entry.ty else none) ∧
      (∀ j, σ.env.body (j+3) =
        if start ≤ j ∧ j < start+count then ts[j-start]? else if j < start then s.definitions[j]? else none) ∧
      (if query then LFRelative.FormedObject σ goal else σ.formed goal = some .object) ∧ EventText.Subject.Replay.Has σ t goal u ∧
      Usage.run u [] = some [] := by
  obtain ⟨_,formed,_,u,typed,usage⟩ := h
  refine ⟨_,?_,?_,formed,typed.has,usage⟩
  · intro j
    simp [(LFRelative.Sequence.scope_at ..).1,history_size s.definitions lim room]
  · intro j
    rw [(LFRelative.Sequence.scope_at ..).2,history_body s.definitions lim]

-- The same earlier body is used at every dependency, including
-- repeated arguments of a single family and different later goals.
theorem Answers.binding (ok : Answers s start ts gs) (before : i < s.targets.length)
    (hit : ts[i]? = some t) :
    ∃ σ : Eliminators.Signature, ∃ d u, s.targets[i]? = some (start+i) ∧
      s.decls[start+i]? = some d ∧ gs[i]? = some d.ty ∧
      (∀ j, σ.globals (j+3) =
        if j < start+i then s.decls[j]?.map Entry.ty else none) ∧
      (∀ j, σ.env.body (j+3) =
        if start ≤ j ∧ j < start+i then ts[j-start]? else if j < start then s.definitions[j]? else none) ∧
      σ.formed d.ty = some .object ∧
      EventText.Subject.Replay.Has σ t d.ty u ∧ Usage.run u [] = some [] := by
  obtain ⟨d,known,actual,typed⟩ := ok.typed i t before hit
  obtain ⟨u,checked⟩ := typed.meaning (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hit).choose)
    (Nat.le_refl _)
  refine ⟨_,d,u,?_,known,actual,checked⟩
  rw [ok.order,List.getElem?_range' before,Nat.one_mul]

theorem Answers.query (ok : Answers s start ts gs) {q : LFRelative.Sequence.Query}
    (hit : s.queries[i]? = some q) :
    ∃ σ : Eliminators.Signature, ∃ a t u,
      s.slots[s.targets.length+i]? = some (s.decls.length+i) ∧
      gs[s.targets.length+i]? = some a ∧ ts[s.targets.length+i]? = some t ∧
      (∀ j, σ.globals (j+3) = s.decls[j]?.map Entry.ty) ∧
      (∀ j, σ.env.body (j+3) =
        if start ≤ j ∧ j < start+s.targets.length then ts[j-start]? else if j < start then s.definitions[j]? else none) ∧
      LFRelative.Sequence.Realizes σ q a ∧ LFRelative.FormedObject σ a ∧
      EventText.Subject.Replay.Has σ t a u ∧ Usage.run u [] = some [] := by
  obtain ⟨a,t,actual,term,real,typed⟩ := ok.queries i q hit
  obtain ⟨u,visible,body,checked⟩ := typed.meaning (by rw [ok.size]; omega) ok.bound
  refine ⟨_,a,t,u,?_,actual,term,?_,body,real,checked⟩
  · have lt := (List.getElem?_eq_some_iff.mp hit).choose
    simp [LFRelative.Sequence.Schedule.slots,lt]
  · intro j
    rw [visible]
    split
    · rfl
    · next far => rw [List.getElem?_eq_none (Nat.le_of_not_gt far)]; rfl

#print axioms checkedQuery_iff
#print axioms checkedQuery_ok
#print axioms replay_ok
#print axioms resolves
#print axioms flat_preserved
#print axioms requests_le
#print axioms result_typed
#print axioms Problem.position
#print axioms Problem.answers
#print axioms Answers.binding
#print axioms Answers.query
end No.LFSequencePlan

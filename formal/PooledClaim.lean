import FamilyDecision
import ComputedReplay

/- Check a concrete decidable scalar claim and its input trailer.
   The input handles, the shared setup and the closed family body
   all run in one store. The LF literal adapter is independent. -/
namespace No.PooledClaim
open SignedText SharedCalc ClaimBindings WordPool PooledInput Pooled

def specification (d : Application) : Array Int → Bool :=
  fun shown => d.family.atoms.all fun t => decide (t.holds shown)

variable {h : Hash} {s t : Store} {reduce : Reader} {d : Application} {source : String}
  {all : Bool} {shown hidden : Array Int} {publicWords privateWords : List Word}

def direct (h : Hash) (s : Store) (d : Application) (reduce : Reader)
    (visible hidden : List Word) :=
  checked reduce s d visible.toArray &&
    ClaimBindings.check h s d.args (visible.toArray ++ hidden.toArray)

theorem direct_iff (parsed : Application.parse source all = some d)
    (live : History h s) (room : s.values.size < radix) (faithful : Correct reduce)
    (left : Row s publicWords.toArray shown) (right : Row s privateWords.toArray hidden)
    (width : shown.size = d.arity) (size : shown.size + hidden.size = d.args.size) :
    direct h s d reduce publicWords privateWords ↔ Bindings d.args (shown ++ hidden) := by
  have confirm := sorted (hidden:=hidden) parsed faithful live left width
  simp only [direct,Bool.and_eq_true,check_iff live room (left.append right),
    Array.size_append,size,true_and]
  exact ⟨And.right,fun binds => ⟨confirm binds,binds⟩⟩

private instance (args vs) : Decidable (Bindings args vs) := by unfold Bindings;infer_instance

def matchesRow (d : Application) (vs : Array Int) :=
  decide (Bindings d.args vs) && computations d vs

theorem matches_iff (d vs) :
    matchesRow d vs ↔ Bindings d.args vs ∧ computations d vs := by
  simp [matchesRow]

-- none means an input or matching failure. A present answer records
-- the actual family decision, distinguishing rejection from absence.
def outcome (d : Application) (visible hidden : Array Int) : Option Bool :=
  if matchesRow d (visible ++ hidden) then some (specification d visible) else none

theorem outcome_eq (parsed : Application.parse source all = some d)
    (width : shown.size = d.arity) (size : shown.size + hidden.size = d.args.size) :
    (outcome d shown hidden).getD false = ComputedReplay.accepts d (shown ++ hidden) := by
  have head : d.shown (shown ++ hidden) = shown := by simp [Application.shown,← width]
  rw [width] at size
  apply Bool.eq_iff_iff.mpr
  rw [ComputedReplay.accepts_shared parsed]
  simp only [outcome,matches_iff,specification,
    ComputedReplay.premises,decide_eq_true_eq,Bool.and_eq_true,Array.size_append,
    head,width,size,true_and]
  split <;> simp only [Option.getD_none,Option.getD_some,Array.all_eq_true_iff_forall_mem,
    decide_eq_true_eq] <;> grind

-- With a successful direct check every visible natural argument is
-- nonnegative. No property of the family's truth value is needed.
theorem domains (parsed : Application.parse source all = some d)
    (width : shown.size = d.arity) (valid : Bindings d.args (shown ++ hidden)) :
    FamilyDecision.Domains d.family.sorts shown := by
  refine ⟨width.symm,?_⟩
  intro i natural
  have inside : i < shown.size := by rw [width];exact (Array.getElem?_eq_some_iff.mp natural).choose
  have entry := Application.declared_natural parsed natural
  rw [Application.base] at entry
  cases seen : d.args[i]? with
  | none => simp [seen] at entry
  | some a =>
    simp [seen] at entry
    have atI : (shown ++ hidden)[i]? = some shown[i] := by
      rw [Array.getElem?_append_left inside,Array.getElem?_eq_getElem inside]
    have pair : (d.args.zip (shown ++ hidden))[i]? = some (a,shown[i]) :=
      Array.getElem?_zip_eq_some.mpr ⟨seen,atI⟩
    rw [Array.getElem?_eq_getElem inside]
    exact (valid _ (Array.mem_iff_getElem?.mpr ⟨_,pair⟩)).1 entry

-- The family body runs only after matching every direct and computed
-- argument. Its leaves compare the same live words that were read
-- from the displayed claim, including any arithmetic operands.
def finish (h : Hash) (s : Store) (d : Application) (reduce : Reader)
    (shown : Array Int) (visible hidden : List Word) : Option (Store × Option Bool) := do
  if !direct h s d reduce visible hidden then return (s,none)
  let program ← Stream.compile d
  let out ← PooledSource.evaluate h s d shown program hidden
  if out.failure.isSome then return (out.pool,none)
  let (accepted,u) ← FamilyDecision.all h visible.toArray out.pool d.family.atoms.toList
  return (u,some accepted)

def work (d : Application) (p : Stream.Template) :=
  p.constants.size + p.rows.length + FamilyDecision.capacity d.family.atoms.toList

theorem finish_ok (parsed : Application.parse source all = some d)
    (live : History h s) (room : s.values.size < radix) (faithful : Correct reduce)
    (left : Row s publicWords.toArray shown) (right : Row s privateWords.toArray hidden)
    (width : shown.size = d.arity) (size : shown.size + hidden.size = d.args.size)
    (space : ∀ p, Stream.compile d = some p → s.values.size + work d p ≤ radix) :
    ∃ p t, Stream.compile d = some p ∧
      finish h s d reduce shown publicWords privateWords =
        some (t,outcome d shown hidden) ∧ Growth h s t (work d p) := by
  obtain ⟨p,built,count,unique,inside⟩ := Stream.compiled parsed
  refine ⟨p,?_⟩
  have matched := direct_iff parsed live room faithful left right width size
  have equivalent : matchesRow d (shown ++ hidden) =
      (direct h s d reduce publicWords privateWords && computations d (shown ++ hidden)) := by
    apply Bool.eq_iff_iff.mpr
    rw [matches_iff,Bool.and_eq_true,matched]
  rw [finish,outcome,equivalent]
  cases valid : direct h s d reduce publicWords privateWords with
  | false => exact ⟨s,built,rfl,Growth.refl live _⟩
  | true =>
    have tail : d.hidden (shown ++ hidden) = hidden := by simp [Application.hidden,← width]
    have head : d.shown (shown ++ hidden) = shown := by simp [Application.shown,← width]
    have fixed : ∀ w ∈ privateWords, w.length = 4 := by simpa using right.fixed
    have actual : readback s privateWords = (d.hidden (shown ++ hidden)).toList.map some := by
      simpa [tail] using right.cells
    have capacity := space p built
    unfold work at capacity
    obtain ⟨r,done,grow,_,same⟩ := PooledSource.evaluate_ok live fixed actual p unique inside
      (by rw [tail];omega) (by omega)
    rw [head] at done
    have model := Stream.replay_eq parsed (shown ++ hidden)
    rw [Stream.replay,Stream.prepare,built] at model
    have verdict : r.failure.isNone = computations d (shown ++ hidden) := by rw [same];exact model
    cases hit : r.failure with
    | some error =>
      refine ⟨r.pool,built,by simp [built,done,← verdict,hit],?_⟩
      exact ⟨grow.live,grow.same,grow.monotone,
        Nat.le_trans grow.limit (Nat.add_le_add_left (Nat.le_add_right ..) _),grow.rewind⟩
    | none =>
      have binds := matched.mp valid
      have domain := domains parsed width binds
      have typed := (declaration_typed (Application.legal parsed).1).2
      have limit := grow.limit
      obtain ⟨u,tested,more⟩ := FamilyDecision.all_ok grow.live (left.kept grow.same) domain
        (as:=d.family.atoms.toList) (fun a m => typed a (Array.mem_toList_iff.mp m)) (by omega)
      refine ⟨u,built,?_,grow.compose more⟩
      simp [built,done,← verdict,hit,tested,specification]

-- Keep the displayed handles available for the key visitor until
-- the trial rewinds. No raw handle may cross that boundary.
def stages (h : Hash) (s : Store) (d : Application) (reduce : Reader)
    (text : String) (fuel : Nat) : Option (Store × List Word × Option Bool) := do
  let (literals,body) ← InputCharge.openWords d text
  let (visible,t) ← PooledInput.load h s literals
  let hidden ← PooledInput.run h t (d.args.size-d.arity) body fuel
  if !hidden.complete then return (hidden.pool,visible,none)
  let (u,ok) ← finish h hidden.pool d reduce
    (literals.map InputCharge.Literal.value).toArray visible hidden.words
  return (u,visible,ok)

def process (h : Hash) (s : Store) (d : Application) (reduce : Reader)
    (text : String) (fuel : Nat) : Option (Store × List Word × Bool) := do
  let (t,ws,result) ← stages h s d reduce text fuel
  return (t,ws,result.getD false)

def trial (h : Hash) (s : Store) (d : Application) (reduce : Reader)
    (text : String) (fuel : Nat) : Option (Store × Bool) := do
  let (u,_,ok) ← process h s d reduce text fuel
  return (u.rewind h s.values.size,ok)

def Capacity (horizon : Nat) (d : Application) :=
  horizon + d.args.size < radix ∧
    ∀ p, Stream.compile d = some p → horizon + d.args.size + work d p ≤ radix

theorem decoded_words {text labels}
    (decoded : InputCharge.decode d text = some (shown,hidden,labels)) :
    ∃ literals body, InputCharge.openWords d text = some (literals,body) ∧
      (literals.map InputCharge.Literal.value).toArray = shown ∧
      InputCharge.scan (d.args.size-d.arity) body = some (hidden,labels) := by
  rw [InputCharge.decode,InputCharge.openClaim] at decoded
  obtain ⟨⟨head,body⟩,first,tail⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨⟨literals,more⟩,words,eq⟩ := Option.map_eq_some_iff.mp first
  cases eq
  obtain ⟨value,scan,last⟩ := Option.bind_eq_some_iff.mp tail
  cases last
  exact ⟨literals,more,words,rfl,scan⟩

theorem stages_eq {text labels} (parsed : Application.parse source all = some d)
    (decoded : InputCharge.decode d text = some (shown,hidden,labels))
    (live : History h s) (cache : Numeral.Cached s) (room : Capacity s.values.size d)
    (faithful : Correct reduce) (fuel) :
    ∃ u ws, stages h s d reduce text fuel =
      some (u,ws,if labels.length ≤ fuel then outcome d shown hidden else none) ∧
      History h u ∧ Row u ws.toArray shown ∧ u.rewind h s.values.size = s := by
  obtain ⟨xs,body,opened,rfl,scan⟩ := decoded_words decoded
  let shown := (xs.map InputCharge.Literal.value).toArray
  have width := InputCharge.openWords_size opened
  have size := InputCharge.scan_size scan
  obtain ⟨p,_,count,_⟩ := Stream.compiled parsed
  obtain ⟨fits,allow⟩ := room
  obtain ⟨ws,t,loaded,more,fixed,first⟩ := PooledInput.loaded xs live cache (by omega)
  have bound := more.limit
  obtain ⟨r,read,growth,trace,done,sized,actual⟩ :=
    PooledInput.scanned scan more.live (cache.kept more.same) fuel (by omega)
  have publicRow : Row t ws.toArray shown :=
    ⟨by simpa using fixed,by simpa [shown] using first⟩
  rw [stages,opened]
  simp only [bind,Option.bind,pure,loaded,read]
  by_cases full : labels.length ≤ fuel
  · have yes := done.mpr full
    have upper := growth.limit
    have cost : (InputCharge.charge labels fuel).unpaid = none := by
      simp [InputCharge.charged,List.getElem?_eq_none full]
    simp [cost] at upper
    have privateRow : Row r.pool r.words.toArray hidden := by
      refine ⟨by simpa using sized,?_⟩
      simpa [cost,← Array.length_toList] using actual
    have declared : shown.size = d.arity := by simpa [shown] using width
    obtain ⟨q,u,compiled,checked,extra⟩ := finish_ok parsed growth.live (by omega)
      faithful (publicRow.kept growth.same) privateRow declared
      (show shown.size + hidden.size = d.args.size by omega)
      (by intro program ready; have := allow _ ready;omega)
    rw [show r.complete = true from yes]
    unfold shown at checked
    exact ⟨u,ws,by simp [full,checked],extra.live,
      (publicRow.kept growth.same).kept extra.same,((more.compose growth).compose extra).restore⟩
  · have no := mt done.mp full
    exact ⟨r.pool,ws,by simp [full,no],growth.live,
      publicRow.kept growth.same,(more.compose growth).restore⟩

-- The family can fail only after matching the actual supplied
-- arguments and every use of each shared calculation. Conversely,
-- a false family cannot be confused with a stale operand.
theorem refuted_iff {text labels} (parsed : Application.parse source all = some d)
    (decoded : InputCharge.decode d text = some (shown,hidden,labels))
    (live : History h s) (cache : Numeral.Cached s) (room : Capacity s.values.size d)
    (faithful : Correct reduce) :
    (∃ u ws, stages h s d reduce text labels.length = some (u,ws,some false)) ↔
      Bindings d.args (shown ++ hidden) ∧ computations d (shown ++ hidden) ∧
        ∃ a ∈ d.family.atoms, ¬ a.holds shown := by
  obtain ⟨u,ws,done,_⟩ := stages_eq parsed decoded live cache room faithful labels.length
  have failed : specification d shown = false ↔ ∃ a ∈ d.family.atoms, ¬ a.holds shown := by
    rw [Bool.eq_false_iff,Ne,specification,Array.all_eq_true_iff_forall_mem]
    simp
  rw [done,if_pos (Nat.le_refl _),outcome]
  simp only [Option.some.injEq,Prod.mk.injEq]
  by_cases ok : matchesRow d (shown ++ hidden)
  · rw [if_pos ok]
    obtain ⟨bound,ran⟩ := (matches_iff ..).mp ok
    simp [bound,ran,failed]
  · rw [if_neg ok]
    rw [matches_iff] at ok
    simp
    exact fun bound ran => (ok ⟨bound,ran⟩).elim

theorem processed {text labels} (parsed : Application.parse source all = some d)
    (decoded : InputCharge.decode d text = some (shown,hidden,labels))
    (live : History h s) (cache : Numeral.Cached s) (room : Capacity s.values.size d)
    (faithful : Correct reduce) (fuel) :
    ∃ u ws, process h s d reduce text fuel =
      some (u,ws,decide (labels.length ≤ fuel) && ComputedReplay.accepts d (shown ++ hidden)) ∧
      History h u ∧ Row u ws.toArray shown ∧ u.rewind h s.values.size = s := by
  obtain ⟨u,ws,done,live,row,restored⟩ := stages_eq parsed decoded live cache room faithful fuel
  obtain ⟨xs,body,opened,eq,scan⟩ := decoded_words decoded
  obtain ⟨_,_,count,_⟩ := Stream.compiled parsed
  have width : shown.size = d.arity := by
    rw [← eq,List.size_toArray,List.length_map,InputCharge.openWords_size opened]
  have size : shown.size + hidden.size = d.args.size := by
    rw [width,InputCharge.scan_size scan]; omega
  refine ⟨u,ws,?_,live,row,restored⟩
  rw [process,done]
  by_cases paid : labels.length ≤ fuel <;> simp [paid,outcome_eq parsed width size]

theorem trial_eq {text labels} (parsed : Application.parse source all = some d)
    (decoded : InputCharge.decode d text = some (shown,hidden,labels))
    (live : History h s) (cache : Numeral.Cached s) (room : Capacity s.values.size d)
    (faithful : Correct reduce) (fuel) :
    trial h s d reduce text fuel =
      some (s,decide (labels.length ≤ fuel) && ComputedReplay.accepts d (shown ++ hidden)) := by
  obtain ⟨u,ws,done,_,_,rollback⟩ := processed parsed decoded live cache room faithful fuel
  simp [trial,done,rollback]

-- A body error may be discovered after some earlier inputs were
-- issued. A header error occurs before any operand is loaded.
theorem malformed {text} (bad : InputCharge.decode d text = none)
    (parsed : Application.parse source all = some d)
    (live : History h s) (cache : Numeral.Cached s) (room : Capacity s.values.size d)
    (reduce fuel) :
    trial h s d reduce text fuel = none ∨
      trial h s d reduce text fuel = some (s,false) := by
  rw [InputCharge.decode,InputCharge.openClaim] at bad
  rw [trial,process,stages]
  cases opened : InputCharge.openWords d text with
  | none => exact .inl rfl
  | some pair =>
    obtain ⟨xs,body⟩ := pair
    rw [opened] at bad
    have failed : InputCharge.scan (d.args.size-d.arity) body = none := by
      cases result : InputCharge.scan (d.args.size-d.arity) body with
      | none => rfl
      | some => simp [result] at bad
    have width := InputCharge.openWords_size opened
    obtain ⟨_,_,count,_⟩ := Stream.compiled parsed
    have capacity := room.1
    obtain ⟨ws,t,loaded,more,_⟩ := PooledInput.loaded xs live cache (by omega)
    have bound := more.limit
    have fits : t.values.size + (d.args.size-d.arity) ≤ radix := by omega
    obtain ⟨r,read,growth,_⟩ := prefix_ok more.live (cache.kept more.same) _ body fuel fits
    have replay := PooledInput.replay_eq more.live (cache.kept more.same) _ body fuel fits
    rw [PooledInput.replay,failed,read] at replay
    have no : r.complete = false := congrArg Prod.snd (Option.some.inj replay)
    exact .inr (by simp [loaded,read,no,(more.compose growth).restore])

-- A complete arithmetic check supplies the decision, independently
-- of the phase oracle. The existing trace and the strict whole-trial
-- budget still determine whether the displayed key can be published.
theorem read_eq {text labels shape program} (parsed : Application.parse source all = some d)
    (decoded : InputCharge.decode d text = some (shown,hidden,labels))
    (live : History h s) (cache : Numeral.Cached s) (room : Capacity s.values.size d)
    (faithful : Correct reduce)
    (built : AnswerPhases.compile d shape = some program) (limit) :
    ComputedReplay.read d shape limit text =
      if (trial h s d reduce text labels.length).any Prod.snd then
        ReplayTrace.meter limit shown.toList (ComputedReplay.ticks shape program (shown ++ hidden) labels)
      else .invalid := by
  have decision := trial_eq parsed decoded live cache room faithful labels.length
  obtain ⟨xs,_,opened,eq,_⟩ := decoded_words decoded
  have width : shown.size = d.arity := by
    rw [← eq,List.size_toArray,List.length_map,InputCharge.openWords_size opened]
  rw [ComputedReplay.read,decoded,decision]
  simp only [ComputedReplay.trial,built,width,true_and,decide_eq_true (Nat.le_refl _),
    Bool.true_and,Option.any_some]
  split
  · next accepted =>
    have ok := (ComputedReplay.accepts_iff ..).mp accepted
    have head : d.shown (shown ++ hidden) = shown := by simp [Application.shown,← width]
    rw [AnswerPhases.key_value parsed ok,head]
  · rfl

#print axioms direct_iff
#print axioms stages_eq
#print axioms refuted_iff
#print axioms finish_ok
#print axioms processed
#print axioms trial_eq
#print axioms malformed
#print axioms read_eq
end No.PooledClaim

import ClaimBindings
import ComputedReplay

/- Check a concrete decidable scalar claim and its input trailer.
   LF normalization of single literal heads and the proof of the
   declared family remain independent judgments. -/
namespace No.PooledClaim
open SignedText SharedCalc ClaimBindings WordPool PooledInput Pooled

abbrev Family := Array Int → Bool

def specification (d : Application) : Family :=
  fun shown => d.family.atoms.all fun t => decide (t.holds shown)

variable {h : Hash} {s t : Store} {reduce : Reader} {d : Application} {source : String}
  {all : Bool} {family : Family} {shown hidden : Array Int} {publicWords privateWords : List Word}

def direct (h : Hash) (s : Store) (d : Application) (reduce : Reader)
    (visible hidden : List Word) :=
  checked reduce s d visible.toArray &&
    ClaimBindings.check h s d.args (visible.toArray ++ hidden.toArray)

theorem direct_eq (parsed : Application.parse source all = some d)
    (live : History h s) (room : s.values.size < radix) (faithful : Correct reduce)
    (judge : family shown = specification d shown)
    (left : Row s publicWords.toArray shown) (right : Row s privateWords.toArray hidden)
    (width : shown.size = d.arity) (size : shown.size + hidden.size = d.args.size) :
    (direct h s d reduce publicWords privateWords && family shown) =
      ComputedReplay.premises d (shown ++ hidden) := by
  have head : d.shown (shown ++ hidden) = shown := by simp [Application.shown,← width]
  rw [width] at size
  have confirm := sorted (hidden:=hidden) parsed faithful live left width
  apply Bool.eq_iff_iff.mpr
  simp only [direct,Bool.and_eq_true,check_iff live room (left.append right),judge,
    specification,Array.all_eq_true_iff_forall_mem,decide_eq_true_eq,ComputedReplay.premises,
    Array.size_append,size,head,width,true_and]
  exact ⟨fun t => ⟨t.1.2,t.2⟩,fun t => ⟨⟨confirm t.1,t.1⟩,t.2⟩⟩

-- An unsuccessful direct match bypasses the arithmetic setup.
-- The shared definitions always consume the actual incoming handles.
def finish (h : Hash) (s : Store) (d : Application) (reduce : Reader)
    (family : Family) (shown : Array Int) (visible hidden : List Word) : Option (Store × Bool) := do
  if !direct h s d reduce visible hidden then return (s,false)
  let program ← Stream.compile d
  let out ← PooledSource.evaluate h s d shown program hidden
  return (out.pool,out.failure.isNone && family shown)

def work (p : Stream.Template) := p.constants.size + p.rows.length

theorem finish_ok (parsed : Application.parse source all = some d)
    (live : History h s) (room : s.values.size < radix) (faithful : Correct reduce)
    (judge : family shown = specification d shown)
    (left : Row s publicWords.toArray shown) (right : Row s privateWords.toArray hidden)
    (width : shown.size = d.arity) (size : shown.size + hidden.size = d.args.size)
    (space : ∀ p, Stream.compile d = some p → s.values.size + work p ≤ radix) :
    ∃ p t, Stream.compile d = some p ∧
      finish h s d reduce family shown publicWords privateWords =
        some (t,ComputedReplay.accepts d (shown ++ hidden)) ∧ Growth h s t (work p) := by
  obtain ⟨p,built,count,unique,inside⟩ := Stream.compiled parsed
  refine ⟨p,?_⟩
  rw [finish,ComputedReplay.accepts_shared parsed,
      ← direct_eq parsed live room faithful judge left right width size]
  cases valid : direct h s d reduce publicWords privateWords with
  | false => exact ⟨s,built,rfl,Growth.refl live _⟩
  | true =>
    have tail : d.hidden (shown ++ hidden) = hidden := by simp [Application.hidden,← width]
    have head : d.shown (shown ++ hidden) = shown := by simp [Application.shown,← width]
    have fixed : ∀ w ∈ privateWords, w.length = 4 := by simpa using right.fixed
    have actual : readback s privateWords = (d.hidden (shown ++ hidden)).toList.map some := by
      simpa [tail] using right.cells
    obtain ⟨r,done,grow,_,same⟩ := PooledSource.evaluate_ok live fixed actual p unique inside
      (by rw [tail];omega) (by simpa [work,Nat.add_assoc] using space p built)
    rw [head] at done
    have model := Stream.replay_eq parsed (shown ++ hidden)
    rw [Stream.replay,Stream.prepare,built] at model
    refine ⟨r.pool,built,?_,grow⟩
    simp [built,done,same,← model,Bool.and_comm,Stream.Template.program]

-- Parse and load the visible field literals first. Reading the private
-- trailer can allocate additional words, but never invalidates an
-- earlier one. The trial exposes just the decision after rollback.
def trial (h : Hash) (s : Store) (d : Application) (reduce : Reader) (family : Family)
    (text : String) (fuel : Nat) : Option (Store × Bool) := do
  let (literals,body) ← InputCharge.openWords d text
  let (visible,t) ← PooledInput.load h s literals
  let hidden ← PooledInput.run h t (d.args.size-d.arity) body fuel
  if !hidden.complete then return (hidden.pool.rewind h s.values.size,false)
  let (u,ok) ← finish h hidden.pool d reduce family
    (literals.map InputCharge.Literal.value).toArray visible hidden.words
  return (u.rewind h s.values.size,ok)

def Capacity (horizon : Nat) (d : Application) :=
  horizon + d.args.size < radix ∧
    ∀ p, Stream.compile d = some p → horizon + d.args.size + work p ≤ radix

private theorem decoded_words {text labels}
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

theorem trial_eq {text labels} (parsed : Application.parse source all = some d)
    (decoded : InputCharge.decode d text = some (shown,hidden,labels))
    (live : History h s) (cache : Numeral.Cached s) (room : Capacity s.values.size d)
    (faithful : Correct reduce) (judge : family shown = specification d shown) (fuel) :
    trial h s d reduce family text fuel =
      some (s,decide (labels.length ≤ fuel) && ComputedReplay.accepts d (shown ++ hidden)) := by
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
  rw [trial,opened]
  simp only [bind,Option.bind,pure,loaded,read]
  by_cases full : labels.length ≤ fuel
  · have yes := done.mpr full
    have upper := growth.limit
    have cost : (InputCharge.charge labels fuel).unpaid = none := by
      simp [InputCharge.charged,List.getElem?_eq_none full]
    simp [cost] at upper
    have publicRow : Row t ws.toArray shown :=
      ⟨by simpa using fixed,by simpa [shown] using first⟩
    have privateRow : Row r.pool r.words.toArray hidden := by
      refine ⟨by simpa using sized,?_⟩
      simpa [cost,← Array.length_toList] using actual
    have declared : shown.size = d.arity := by simpa [shown] using width
    obtain ⟨q,u,compiled,checked,extra⟩ := finish_ok parsed growth.live (by omega)
      faithful judge (publicRow.kept growth.same) privateRow declared
      (show shown.size + hidden.size = d.args.size by omega)
      (by intro program ready; have := allow _ ready;omega)
    rw [show r.complete = true from yes]
    simp [full,checked,((more.compose growth).compose extra).restore]
  · have no := mt done.mp full
    simp [full,no,(more.compose growth).restore]

-- A body error may be discovered after some earlier inputs were
-- issued. A header error occurs before any operand is loaded.
theorem malformed {text} (bad : InputCharge.decode d text = none)
    (parsed : Application.parse source all = some d)
    (live : History h s) (cache : Numeral.Cached s) (room : Capacity s.values.size d)
    (reduce family fuel) :
    trial h s d reduce family text fuel = none ∨
      trial h s d reduce family text fuel = some (s,false) := by
  rw [InputCharge.decode,InputCharge.openClaim] at bad
  rw [trial]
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
    (faithful : Correct reduce) (judge : family shown = specification d shown)
    (built : AnswerPhases.compile d shape = some program) (limit) :
    ComputedReplay.read d shape limit text =
      if (trial h s d reduce family text labels.length).any Prod.snd then
        ReplayTrace.meter limit shown.toList (ComputedReplay.ticks shape program (shown ++ hidden) labels)
      else .invalid := by
  have decision := trial_eq parsed decoded live cache room faithful judge labels.length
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

#print axioms direct_eq
#print axioms finish_ok
#print axioms trial_eq
#print axioms malformed
#print axioms read_eq
end No.PooledClaim

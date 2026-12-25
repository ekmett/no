import WriterPlan
import ProducerBoundary

/- A certified one-pivot component may have many writers. A separate
   count on the original equations touching the remaining wires suffices
   to protect its boundary, including when a zero product fires early. -/
namespace No.DirectedBounds.Exterior
open Separator (Producer)
open AffineView (Assignment Domain)
open Attachment (Prefix Move)

abbrev Trace := List (Nat × Nat)

variable {eqs : Array Producer} {core : Nat → Bool} {seen : Nat → Prop}
  {trace : Trace} {i k j d limit : Nat} {src : Source} {nz : Nat → Bool} {cut : Nat → Nat} {t u : Table} {r : Result}
  {e : Producer} {v w : Assignment}

def outside (core : Nat → Bool) (xs : Trace) := xs.filter fun p => !(core p.2)

def localTo (core : Nat → Bool) (e : Producer) := ∀ i ∈ ports e, core i = true

-- Delete writes to a supplied coordinate, retaining every other
-- equation at its original position and with its original direction.
private theorem project (core : Nat → Bool) (steps : Writes eqs seen trace) :
    Writes eqs (fun i => core i = true ∨ seen i) (outside core trace) := by
  induction steps with
  | nil => exact .nil
  | @cons now j e k tail pos port fresh ready rest ih =>
    cases knownK : core k with
    | true =>
      have changeKnown : (fun i => core i = true ∨ i = k ∨ now i) =
          (fun i => core i = true ∨ now i) := by
        funext i
        by_cases h : i = k <;> simp [h,knownK]
      rw [changeKnown] at ih
      simpa [outside,knownK] using ih
    | false =>
      have changeKnown : (fun i => core i = true ∨ i = k ∨ now i) =
          (fun i => i = k ∨ core i = true ∨ now i) := by
        funext i
        simp [or_left_comm]
      rw [changeKnown] at ih
      have pushed := Writes.cons pos port (by simp [knownK,fresh] :
        ¬ (core k = true ∨ now k))
        (fun i mem => (ready i mem).imp_right Or.inr) ih
      simpa [outside,knownK] using pushed

private theorem destination (steps : Writes eqs seen trace)
    (a : (j,k) ∈ trace) (b : (j,d) ∈ trace) : k = d := by
  induction steps with
  | nil => contradiction
  | @cons now i e u tail pos port fresh ready rest ih =>
    have next := (List.nodup_cons.mp
      (Writes.cons pos port fresh ready rest).sources).1
    rcases List.mem_cons.mp a with h|h <;> rcases List.mem_cons.mp b with h'|h'
    · cases h; cases h'; rfl
    · cases h; exact (next (List.mem_map.mpr ⟨(j,d),h',rfl⟩)).elim
    · cases h'; exact (next (List.mem_map.mpr ⟨(j,k),h,rfl⟩)).elim
    · exact ih h h'

structure Partition (eqs : Array Producer) (core : Nat → Bool) (trace : Trace) : Prop where
  owner : ∀ j e, eqs[j]? = some e → ¬ localTo core e →
    ∃ d, (j,d) ∈ trace ∧ core d = false

-- The ordinary count lemma is applied after marking the core known.
-- A row with several exterior ports is counted only once.
theorem partition (steps : Writes eqs seen trace)
    (initial : ∀ i, seen i → core i = true)
    (count : (live eqs core).length = (outside core trace).length) :
    Partition eqs core trace := by
  have projected := project core steps
  have eq : (fun i => core i = true ∨ seen i) = (fun i => core i = true) := by
    funext i
    exact propext ⟨fun h => h.elim id (initial _), Or.inl⟩
  rw [eq] at projected
  have same := (projected.exact count).1
  constructor
  intro j e pos external
  have active : j ∈ live eqs core := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (Array.getElem?_eq_some_iff.mp pos).choose,?_⟩
    apply (Option.any_eq_true ..).mpr
    refine ⟨e,pos,?_⟩
    apply Classical.byContradiction
    intro h
    apply external
    intro i mem
    cases hit : core i with
    | true => rfl
    | false => exact (h (List.any_eq_true.mpr ⟨i,mem,by simp [hit]⟩)).elim
  obtain ⟨⟨j,d⟩,hit,rfl⟩ := List.mem_map.mp (same.symm.subset active)
  obtain ⟨mem,other⟩ := List.mem_filter.mp hit
  exact ⟨d,mem,by simpa using other⟩

theorem Partition.closed (part : Partition eqs core trace)
    (steps : Writes eqs seen trace) (mem : (j,k) ∈ trace)
    (pos : eqs[j]? = some e) (localK : core k = true) : localTo core e := by
  apply Classical.byContradiction
  intro outside
  obtain ⟨d,other,external⟩ := part.owner _ _ pos outside
  cases destination steps mem other
  simp [localK] at external

-- Domains issued by the signed pass are closed endpoint intervals.
-- A zero shortcut may leave one input unknown. Choose an arbitrary
-- member for that input solely when establishing the product bound.
private theorem inhabit {b : Domain} {nz}
    (fire : infer t nz e cut = some (i,b)) (fit : fits limit b = true) :
    ∃ x, b.allows x := by
  have clean : b.excluded = [] := by
    unfold infer at fire
    split at fire <;> try contradiction
    · cases fire; rfl
    all_goals split at fire <;> cases fire <;> rfl
  simp [fits,Option.any_eq_true] at fit
  obtain ⟨l,low,h,high,order,_⟩ := fit
  exact ⟨l,by simp [Domain.allows,low,high,order,clean]⟩

private theorem available (done : Valid eqs limit nz t r cut)
    (start : src.start limit = some t) (legal : src.Legal v) :
    ∃ x, ∀ i, known r.bounds i = true → Bounded r.bounds x i := by
  have all (i : Nat) : ∃ n, known r.bounds i = true →
      ∃ b, r.bounds[i]? = some b ∧ b.allows n := by
    by_cases live : known r.bounds i = true
    · rcases done.covered i live with old|written
      · obtain ⟨b,slot,ok⟩ := legal.bounds start _ old
        exact ⟨_,fun _ => ⟨_,done.keeps _ _ slot,ok⟩⟩
      obtain ⟨⟨j,k⟩,hit,rfl⟩ := List.mem_map.mp written
      obtain ⟨_,_,_,_,_,fire,slot,fit⟩ := done.issued _ hit
      obtain ⟨z,inBounds⟩ := inhabit fire fit
      exact ⟨z,fun _ => ⟨_,slot,inBounds⟩⟩
    · exact ⟨0,fun h => (live h).elim⟩
  exact ⟨fun i => (all i).choose,fun i => (all i).choose_spec⟩

private theorem replace (fire : Move v seen e k) (h : holds v e)
    (same : ∀ i, seen i → w i = v i) (set : w k = v k) : holds w e := by
  unfold holds at *
  cases fire with
  | forward a b => rw [set,same _ a,same _ b,h]
  | left b z _ => rw [set,same _ b,same _ z,h]
  | right a z _ => rw [set,same _ a,same _ z,h]
  | twice add eq z => rw [←eq,set,same _ z]; simpa [←eq] using h
  | zeroLeft mul a zero => rw [set,←h,same _ a]; simp [signed,mul,SignedText.Op.eval,zero]
  | zeroRight mul b zero => rw [set,←h,same _ b]; simp [signed,mul,SignedText.Op.eval,zero]

private theorem safeWrite (issue : Issued eqs limit nz u (j,k) cut)
    (pos : eqs[j]? = some e) (move : Move v seen e k)
    (held : holds v e)
    (live : ∀ i, nz i = true → (seen i → v i ≠ 0 ∧ cut i ≤ (v i).natAbs) ∧
      i ≠ k ∧ w i ≠ 0 ∧ cut i ≤ (w i).natAbs)
    (filler : ∀ i, known u i = true → Bounded u w i)
    (prior : ∀ i, seen i → Bounded u v i) : Bounded u v k ∧ (v k).natAbs ≤ limit := by
  classical
  let val := fun i => if seen i ∨ i = k then v i else w i
  have same : ∀ i, seen i → val i = v i := fun i h => by simp [val,h]
  have put : val k = v k := by simp [val]
  have eq := replace move held same put
  obtain ⟨f,read,ok⟩ := issue.bounded
  cases Option.some.inj (read.symm.trans pos)
  have valid : ∀ i, nz i = true → val i ≠ 0 ∧ cut i ≤ (val i).natAbs := by
    intro i h
    obtain ⟨priorNZ,ne,otherNZ⟩ := live i h
    by_cases known : seen i
    · rw [same i known]; exact priorNZ known
    · simpa [val,known,ne] using otherNZ
  have ins := List.all_eq_true.mp (Attachment.inside issue pos)
  have inputs : ∀ a ∈ ports e, a ≠ k → val a = val a ∧ Bounded u val a := by
    intro a mem ne
    refine ⟨rfl,?_⟩
    by_cases ha : seen a
    · simpa [Bounded,same a ha] using prior a ha
    · simpa [Bounded,val,ha,ne] using filler a (ins _ mem)
  simpa [Bounded,put] using (ok val val eq eq valid inputs).2

-- Any local assignment satisfying the interior equations is covered
-- by the original directed hull on those coordinates alone.
private theorem localBounds (steps : Writes eqs seen trace)
    (issued : ∀ pair ∈ trace, Issued eqs limit nz u pair cut)
    (internal : ∀ j k e, (j,k) ∈ trace → eqs[j]? = some e → core k = true → localTo core e)
    (live : ∀ i, nz i = true → w i ≠ 0 ∧ cut i ≤ (w i).natAbs)
    (held : ∀ e ∈ eqs, localTo core e → holds w e)
    (initial : ∀ i, seen i → core i = true → Bounded u w i) :
    ∀ i ∈ trace.map Prod.snd, core i = true → Bounded u w i ∧ (w i).natAbs ≤ limit := by
  induction steps with
  | nil => simp
  | @cons now j e k tail pos port fresh ready rest ih =>
    have head : core k = true → Bounded u w k ∧ (w k).natAbs ≤ limit := by
      intro tagged
      have allLocal := internal _ _ _ List.mem_cons_self pos tagged
      have eq := held _ (Array.mem_of_getElem? pos) allLocal
      obtain ⟨f,read,ok⟩ := (issued _ List.mem_cons_self).bounded
      cases Option.some.inj (read.symm.trans pos)
      exact (ok w w eq eq live fun a h ne =>
        ⟨rfl,initial _ ((ready _ h).resolve_left ne) (allLocal _ h)⟩).2
    refine List.forall_mem_cons.mpr ⟨head,
      ih (fun _ h => issued _ (List.mem_cons_of_mem _ h))
        (fun a b c h => internal a b c (List.mem_cons_of_mem _ h)) ?_⟩
    rintro a (rfl|old) tag
    · exact (head tag).1
    · exact initial _ old tag

structure Approval (eqs : Array Producer) (src : Source) (limit : Nat)
    (core nz : Nat → Bool) (t : Table) (r : Result) (cut : Nat → Nat := fun _ => 0) : Prop where
  start : src.start limit = some t
  done : Valid eqs limit nz t r cut
  part : Partition eqs core r.writes
  inputs : ∀ i, known t i = true → core i = true
  ready : ∀ e ∈ eqs, Attachment.internal r.bounds e = true
  bounded : ∀ e ∈ eqs, rhs limit r.bounds e = true

-- Take the same pops and arithmetic checks as the directed pass.
-- No pivot values or origin intervals are expanded by this test.
def checkWith (eqs : Array Producer) (src : Source) (limit : Nat) (core nz : Nat → Bool)
    (positions : List Nat) (work : Nat) (cut : Nat → Nat := fun _ => 0) : Option (Table × Result) := do
  guard (charge eqs positions < work)
  let t ← src.start limit
  guard (t.keys.all core)
  let r ← walkWith cut eqs limit nz t positions
  guard (eqs.all fun e => Attachment.internal r.bounds e && rhs limit r.bounds e)
  guard ((live eqs core).length = (outside core r.writes).length)
  return (t,r)

theorem checkedWith {positions work}
    (hit : checkWith eqs src limit core nz positions work cut = some (t,r)) :
    charge eqs positions < work ∧ Approval eqs src limit core nz t r cut := by
  simp [checkWith,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨paid,table,start,initial,_,result,all,count,rfl,rfl⟩ := hit
  have input : ∀ i, known table i = true → core i = true := by
    intro i h
    apply initial
    unfold known at h
    split at h <;> try contradiction
    next read => simp only [← Std.HashMap.isSome_getElem?_iff_mem,read,Option.isSome_some]
  have done := walkWith_ok result
  refine ⟨paid,start,done,partition done.steps input count,input,?_,?_⟩
  · intro e mem
    obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp mem
    exact (all i lt).1
  · intro e mem
    obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp mem
    exact (all i lt).2

abbrev Certificate (eqs : Array Producer) (src : Source) (limit : Nat)
    (core : Nat → Bool) (t : Table) (r : Result) :=
  Approval eqs src limit core src.nonzero t r

def check (eqs : Array Producer) (src : Source) (limit : Nat) (core : Nat → Bool)
    (positions : List Nat) (work : Nat) :=
  checkWith eqs src limit core src.nonzero positions work

theorem checked {positions work}
    (hit : check eqs src limit core positions work = some (t,r)) :
    charge eqs positions < work ∧ Certificate eqs src limit core t r :=
  checkedWith hit

-- Only arithmetic inside the local component must have a complete
-- assignment at this rank. An exterior division may be nonintegral.
structure Interior (eqs : Array Producer) (core : Nat → Bool) (s : Source)
    (v w : Assignment) : Prop where
  legal : s.Legal w
  seed : v s.seed = w s.seed
  held : ∀ e ∈ eqs, localTo core e → holds w e

theorem known_nonzero (start : src.start limit = some t)
    (i : Nat) (h : src.nonzero i = true) : known t i = true := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  by_cases eq : i = src.seed
  · subst i; simp [known]
  obtain ⟨z,slot,_⟩ := (Option.any_eq_true ..).mp (by simpa [Source.nonzero,eq] using h :
    (src.literals[i]?.any (· != 0)) = true)
  simp [known,Std.HashMap.getElem?_insert,Ne.symm eq,slot]

private theorem initial (start : src.start limit = some t) (legal : src.Legal v)
    (base : Interior eqs core src v w) :
    (∀ i, known t i = true → v i = w i) ∧
    (∀ i, src.nonzero i = true → known t i = true) := by
  refine ⟨?_,known_nonzero start⟩
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  intro i seen
  by_cases eq : i = src.seed
  · subst i; exact base.seed
  cases slot : src.literals[i]? with
  | some z => exact (legal.literal _ _ slot).trans (base.legal.literal _ _ slot).symm
  | none => simp [known,Std.HashMap.getElem?_insert,Ne.symm eq,slot] at seen

private def Good (u : Table) (core : Nat → Bool) (v w : Assignment) (i : Nat) :=
  Bounded u v i ∧ (core i = true → v i = w i)

private theorem bounded (cert : Approval eqs src limit core nz t r cut)
    (legal : src.Legal v) (live : ∀ i, nz i = true → core i = true ∧ w i ≠ 0 ∧ cut i ≤ (w i).natAbs)
    (localHolds : ∀ e ∈ eqs, localTo core e → ¬localTo (known t) e → holds w e)
    (steps : Prefix eqs v seen trace) (used : Executed eqs trace v)
    (keep : ∀ i, known t i = true → seen i)
    (prior : ∀ i, seen i → Good r.bounds core v w i)
    (waiting : ∀ j k, (j,k) ∈ r.writes → core k = false → j ∈ trace.map Prod.fst → ¬seen k)
    (localFit : ∀ i ∈ r.writes.map Prod.snd,
      core i = true → Bounded r.bounds w i ∧ (w i).natAbs ≤ limit) :
    (∀ i ∈ trace.map Prod.snd, Good r.bounds core v w i ∧ (v i).natAbs ≤ limit) ∧
    (∀ j k e, (j,k) ∈ trace → eqs[j]? = some e → ¬localTo core e → (j,k) ∈ r.writes) := by
  induction steps with
  | nil => simp
  | @cons now j e k tail pos fresh move rest ih =>
    have held := used _ _ _ List.mem_cons_self pos
    have mem := Array.mem_of_getElem? pos
    -- An earlier interior write must already agree with the checked
    -- formula. This is the only evidence about a multiplier at a zero
    -- shortcut. No unassigned actual wire is assumed nonzero.
    have availableNZ : ∀ i, nz i = true → now i → v i ≠ 0 ∧ cut i ≤ (v i).natAbs := by
      intro i eligible seen
      rw [(prior i seen).2 (live i eligible).1]
      exact (live i eligible).2
    have current : localTo core e ∨ (j,k) ∈ r.writes ∧ core k = false := by
      by_cases inner : localTo core e
      · exact .inl inner
      obtain ⟨d,hit,outer⟩ := cert.part.owner _ _ pos inner
      have missing := waiting _ _ hit outer List.mem_cons_self
      cases Attachment.orientation_seen (cert.done.issued _ hit) (fun i h now => (availableNZ i h now).1) pos move missing
      exact .inr ⟨hit,outer⟩
    have head : Good r.bounds core v w k ∧ (v k).natAbs ≤ limit := by
      rcases current with inner|⟨hit,external⟩
      · let merged := fun i => if core i then w i else v i
        have knownEq : ∀ i, now i → v i = merged i := by
          intro i h
          unfold merged
          split
          · next onCore => exact (prior _ h).2 onCore
          · rfl
        have ok : holds merged e := by
          simpa [holds,merged,inner e.x (by simp [ports]),inner e.y (by simp [ports]),
            inner e.z (by simp [ports])] using
            localHolds _ mem inner (fun all => fresh (keep _ (all _ move.port)))
        have matched : v k = w k := by
          simpa [merged,inner _ move.port] using move.agree held ok knownEq
        have live := List.all_eq_true.mp (cert.ready _ mem) _ move.port
        have written := (cert.done.covered _ live).resolve_left (fun h => fresh (keep _ h))
        obtain ⟨inside,small⟩ := localFit k written (inner k move.port)
        exact ⟨⟨by simpa [Bounded,matched] using inside,fun _ => matched⟩,by rwa [matched]⟩
      · obtain ⟨f,h⟩ := available cert.done cert.start legal
        let fill := fun i => if core i then w i else f i
        have enough : ∀ i, known r.bounds i = true → Bounded r.bounds fill i := by
          intro i has
          by_cases inner : core i = true
          · have tight : Bounded r.bounds w i := by
              rcases cert.done.covered i has with old|written
              · obtain ⟨slot,read,inside⟩ := (prior i (keep i old)).1
                exact ⟨_,read,by rwa [←(prior i (keep i old)).2 inner]⟩
              · exact (localFit i written inner).1
            simpa [Bounded,fill,inner] using tight
          · simpa [Bounded,fill,inner] using h i has
        have mayUse : ∀ i, nz i = true → (now i → v i ≠ 0 ∧ cut i ≤ (v i).natAbs) ∧
            i ≠ k ∧ fill i ≠ 0 ∧ cut i ≤ (fill i).natAbs := by
          intro i yes
          obtain ⟨inner,ne,lower⟩ := live i yes
          exact ⟨availableNZ i yes,by rintro rfl; simp [inner] at external,by simp [fill,inner,ne,lower]⟩
        obtain ⟨inside,small⟩ := safeWrite (cert.done.issued _ hit) pos move held
          mayUse enough (fun a yes => (prior a yes).1)
        exact ⟨⟨inside,by simp [external]⟩,small⟩
    have pending : ∀ p d, (p,d) ∈ r.writes → core d = false →
        p ∈ tail.map Prod.fst → ¬(d = k ∨ now d) := by
      intro p d hit ext later known
      rcases known with rfl|old
      · rcases current with inner|owner
        · simp [inner _ move.port] at ext
        · cases cert.done.steps.owner hit owner.1
          exact Prefix.retired pos move rest (fun _ h => Or.inr h) (Or.inl rfl) later
      · exact waiting _ _ hit ext (List.mem_cons_of_mem _ later) old
    obtain ⟨safe,order⟩ := ih (fun _ _ _ h => used _ _ _ (List.mem_cons_of_mem _ h))
      (fun i h => .inr (keep i h))
      (by rintro i (rfl|old); exact head.1; exact prior i old) pending
    refine ⟨List.forall_mem_cons.mpr ⟨head,safe⟩,?_⟩
    intro p d f hit edge outside
    rcases List.mem_cons.mp hit with eq|later
    · cases eq
      cases Option.some.inj (pos.symm.trans edge)
      exact (current.resolve_left outside).1
    · exact order _ _ _ later edge outside

-- No exterior equation is assumed to hold in the local row w.
-- Every speculative write nevertheless fits the original signed
-- hull. Interior writes also agree with w in every such prefix.
theorem safeWith (cert : Approval eqs src limit core nz t r cut)
    (live : ∀ i, nz i = true → core i = true ∧ w i ≠ 0 ∧ cut i ≤ (w i).natAbs)
    (legal : src.Legal v) (base : Interior eqs core src v w)
    (steps : Prefix eqs v (fun i => known t i = true) trace) (used : Executed eqs trace v) :
    (∀ i ∈ trace.map Prod.snd, Bounded r.bounds v i ∧
      (core i = true → v i = w i) ∧ (v i).natAbs ≤ limit) ∧
    (∀ j k e, (j,k) ∈ trace → eqs[j]? = some e → ¬localTo core e → (j,k) ∈ r.writes) ∧
    (∀ e ∈ eqs, (known t e.x = true ∨ e.x ∈ trace.map Prod.snd) →
      (known t e.y = true ∨ e.y ∈ trace.map Prod.snd) →
      ((signed e.op).eval (v e.x) (v e.y)).natAbs ≤ limit) := by
  have input {x : Assignment} (ok : src.Legal x) (i) (seen : known t i = true) :
      Bounded r.bounds x i := by
    obtain ⟨_,slot,yes⟩ := ok.bounds cert.start _ seen
    exact ⟨_,cert.done.keeps _ _ slot,yes⟩
  have localFit := localBounds cert.done.steps cert.done.issued
    (fun _ _ _ => cert.part.closed cert.done.steps) (fun i h => (live i h).2) base.held
    (fun i h _ => input base.legal i h)
  obtain ⟨all,routed⟩ := bounded cert legal live
    (fun e mem inner _ => base.held e mem inner) steps used (fun _ h => h)
    (fun i h => ⟨input legal i h,fun _ => (initial cert.start legal base).1 _ h⟩)
    (fun _ k _ exterior _ ready => by simp [cert.inputs k ready] at exterior) localFit
  have valid (i) (seen : known t i = true ∨ i ∈ trace.map Prod.snd) : Bounded r.bounds v i :=
    seen.elim (input legal _) fun hit => (all _ hit).1.1
  exact ⟨fun i h => ⟨(all _ h).1.1,(all _ h).1.2,(all _ h).2⟩,
    routed,
    fun _ mem x y => rhs_ok (cert.bounded _ mem) (valid _ x) (valid _ y)⟩

theorem safe (cert : Certificate eqs src limit core t r)
    (legal : src.Legal v) (base : Interior eqs core src v w)
    (steps : Prefix eqs v (fun i => known t i = true) trace) (used : Executed eqs trace v) :
    (∀ i ∈ trace.map Prod.snd, Bounded r.bounds v i ∧
      (core i = true → v i = w i) ∧ (v i).natAbs ≤ limit) ∧
    (∀ j k e, (j,k) ∈ trace → eqs[j]? = some e → ¬localTo core e → (j,k) ∈ r.writes) ∧
    (∀ e ∈ eqs, (known t e.x = true ∨ e.x ∈ trace.map Prod.snd) →
      (known t e.y = true ∨ e.y ∈ trace.map Prod.snd) →
      ((signed e.op).eval (v e.x) (v e.y)).natAbs ≤ limit) := by
  exact safeWith cert (fun i h =>
    ⟨cert.inputs i (known_nonzero cert.start i h),base.legal.awake i h,Nat.zero_le _⟩) legal base steps used

-- If the direct count succeeds, only the initially supplied ports
-- need be marked local. A row confined to them can never fire, so
-- it need not hold in a speculative prefix.
theorem direct (cert : Certificate eqs src limit (known t) t r)
    (legal : src.Legal v) (steps : Prefix eqs v (fun i => known t i = true) trace)
    (used : Executed eqs trace v) : ∀ i ∈ trace.map Prod.snd, (v i).natAbs ≤ limit := by
  have input (i) (seen : known t i = true) : Good r.bounds (known t) v v i := by
    obtain ⟨_,slot,yes⟩ := legal.bounds cert.start i seen
    exact ⟨⟨_,cert.done.keeps _ _ slot,yes⟩,fun _ => rfl⟩
  obtain ⟨all,_⟩ := bounded cert legal
    (fun i h => ⟨known_nonzero cert.start i h,legal.awake i h,Nat.zero_le _⟩)
    (fun _ _ inside outside => (outside inside).elim)
    steps used (fun _ h => h) input (fun _ _ _ h _ seen => by simp [seen] at h)
    (fun i mem old => (cert.done.steps.fresh i mem old).elim)
  exact fun i h => (all i h).2

-- Physical cells are read after transporting the signed affine views.
-- A constant with an owner still belongs to that physical source.
abbrev Cells := Nat → Option WriterPlan.Cell

def formula (src : Source) (cells : Cells) (i : Nat) : Option SpanRows.Poly := do
  if let some n := src.literals[i]? then return SpanRows.constant n
  let c ← cells i
  match c.owner with
  | none => return SpanRows.constant c.form.bias
  | some owner =>
    guard (owner = src.seed)
    return c.form

def interior (src : Source) (cells : Cells) (i : Nat) := (formula src cells i).isSome

def projected (src : Source) (cells : Cells) (x : Int) (i : Nat) :=
  ((formula src cells i).map (SpanCheck.eval · x)).getD 0

private def equalAt (src : Source) (a b : SpanRows.Poly) :=
  src.runs.all fun span => SpanCheck.check span (SpanRows.minus a b) false true

private theorem equalAt_ok {a b x} (ok : equalAt src a b = true)
    (inside : x ∈ RankedRuns.values src.runs) : SpanCheck.eval a x = SpanCheck.eval b x := by
  obtain ⟨s,mem,hit⟩ := (RankedRuns.mem_values ..).mp inside
  have eq := SpanCheck.check_ok (List.all_eq_true.mp ok s mem) hit
  simp [SpanRows.eval_minus] at eq
  omega

-- Independently check the retained local restrictions by intervals.
-- A skipped or unrepresentable local definition cannot certify a row.
def retained (src : Source) (cells : Cells) (eqs : Array Producer) :=
  (formula src cells src.seed).any (equalAt src ⟨1,0,0⟩) &&
    eqs.all fun e =>
      match formula src cells e.x, formula src cells e.y, formula src cells e.z with
      | some a, some b, some c =>
        (SpanRows.combine (signed e.op) a b).any fun d => equalAt src d c
      | _, _, _ => true

theorem retained_ok {cells} (verified : retained src cells eqs = true) (legal : src.Legal v) :
    Interior eqs (interior src cells) src v (projected src cells (v src.seed)) := by
  obtain ⟨identity,all⟩ := Bool.and_eq_true_iff.mp verified
  obtain ⟨p,read,eq⟩ := (Option.any_eq_true ..).mp identity
  have same : v src.seed = projected src cells (v src.seed) src.seed := by
    simpa [projected,read,SpanCheck.eval,QuadraticBounds.term] using equalAt_ok eq legal.member
  refine ⟨⟨legal.normal,?_,?_⟩,same,?_⟩
  · rw [←same]
    exact legal.member
  · intro i z slot
    simp [projected,formula,slot,SpanRows.eval_constant]
  intro e h localE
  obtain ⟨i,valid,rfl⟩ := Array.mem_iff_getElem.mp h
  obtain ⟨a,first⟩ := Option.isSome_iff_exists.mp (localE eqs[i].x (by simp [ports]))
  obtain ⟨b,second⟩ := Option.isSome_iff_exists.mp (localE eqs[i].y (by simp [ports]))
  obtain ⟨c,out⟩ := Option.isSome_iff_exists.mp (localE eqs[i].z (by simp [ports]))
  have tested := Array.all_eq_true.mp all i valid
  simp only [first,second,out] at tested
  obtain ⟨d,lowered,eq⟩ := (Option.any_eq_true ..).mp tested
  simpa [holds,projected,first,second,out,SpanRows.eval_combine lowered] using
    equalAt_ok eq legal.member

-- Two producers for the local square, then z=y*y and d+d=z.
-- Odd x can fail at d. A second producer for z invalidates the
-- exterior count even when its value would agree at some ranks.
#guard Id.run do
  let s : Source := ⟨0,[⟨-49999,49999⟩],∅⟩
  let cells : Cells := fun i =>
    if i = 0 then some ⟨some 0,⟨1,0,0⟩⟩
    else if i = 1 then some ⟨some 0,⟨0,1,0⟩⟩ else none
  let es : Array Producer :=
    #[⟨.mul,0,0,1⟩,⟨.mul,0,0,1⟩,⟨.mul,1,1,2⟩,⟨.add,3,3,2⟩]
  let attempt := fun eqs => check eqs s (10^20) (interior s cells) [0,1,2,3] 20
  return retained s cells es && (attempt es).isSome &&
    (attempt (es.push ⟨.mul,1,1,2⟩)).isNone

#print axioms retained_ok
#print axioms partition
#print axioms checked
#print axioms direct
#print axioms safeWith
#print axioms safe
end No.DirectedBounds.Exterior

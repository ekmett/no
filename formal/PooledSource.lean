import PooledInput

/- Assign the exact hidden words to the free operand IDs of a
   compiled scalar application. A direct occurrence fixes the
   source sort. A purely private occurrence uses the pool sign. -/
namespace No.SharedCalc.PooledSource
open SignedText QueryRows Pooled WordPool PooledInput

private def role (d : Application) (j : Nat) (x : AnswerKey.Cell) :=
  match d.args[d.arity+j]? with
  | some a => if a.origin < d.arity then a.natural else !Arithmetic.negative x
  | none => false

private theorem role_eq {d : Application} {vs j} {x : AnswerKey.Cell} (valid : x.Valid)
    (atSlot : (d.hidden vs)[j]? = some x.value) :
    role d j x = d.native vs (d.arity+j) := by
  have seen : vs[d.arity+j]? = some x.value := by
    rw [Application.hidden,Array.getElem?_extract] at atSlot
    split at atSlot <;> first | assumption | contradiction
  have sign : (!Arithmetic.negative x) = decide (0 ≤ x.value) := by
    apply Bool.eq_iff_iff.mpr
    by_cases neg : x.tag = .negative
    · have pos := valid.2 neg
      simp [Arithmetic.negative,AnswerKey.Cell.value,neg]; omega
    · simp [Arithmetic.negative,AnswerKey.Cell.value,neg]
  rw [role,Application.native,seen,Option.getD_some,sign]
  cases d.args[d.arity+j]? <;> rfl

private theorem first {names : List Nat} {j i} (once : names.Nodup)
    (atSlot : names[j]? = some i) : names.idxOf i = j := by
  induction names generalizing j with
  | nil => contradiction
  | cons n ns ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp once
    cases j with
    | zero => simp at atSlot; simp [atSlot]
    | succ j =>
      rw [List.getElem?_cons_succ] at atSlot
      have different : n ≠ i := by
        rintro rfl
        exact fresh (List.mem_iff_getElem?.mpr ⟨_,atSlot⟩)
      rw [List.idxOf_cons,beq_eq_false_iff_ne.mpr different]
      simp [ih rest atSlot]

-- Literals may add entries to the pool. Attaching the already loaded
-- input handles neither reparses their decimal digits nor interns them.
def attach (d : Application) (s : Store) :
    Nat → List Nat → List Word → File → Option File
  | _,[],[],m => some m
  | j,i::ids,w::ws,m => do
    let x ← WordPool.read s.values w false
    attach d s (j+1) ids ws (m.insert i ⟨w,role d j x⟩)
  | _,_,_,_ => none

variable {d : Application} {h : Hash} {s t : Store} {m : File} {v : Stream.Registers}

private theorem attach_ok {ids : List Nat} {ws : List Word} {j : Nat}
    (source : Nat → Scalar) (base : Represents s m v)
    (size : ids.length = ws.length) (fixed : ∀ w ∈ ws, w.length = 4)
    (paired : ∀ k i w, ids[k]? = some i → ws[k]? = some w →
      ∃ x, WordPool.read s.values w false = some x ∧ source i = (x.value,role d (j+k) x)) :
    ∃ file, attach d s j ids ws m = some file ∧ Represents s file (Stream.install source v ids) := by
  induction ids generalizing ws m v j with
  | nil =>
    obtain rfl : ws = [] := by simpa using size.symm
    exact ⟨m,rfl,base⟩
  | cons i ids ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨width,tail⟩ := List.forall_mem_cons.mp fixed
      obtain ⟨x,hit,aligned⟩ := paired 0 i w rfl rfl
      have holds : Holds s ⟨w,role d j x⟩ (source i) := ⟨width,x,hit,aligned.symm⟩
      obtain ⟨file,made,ok⟩ := ih (j:=j+1) (base.insert holds i) (Nat.succ.inj size)
        tail (fun k z y a b => by
          simpa [Nat.add_assoc,Nat.add_comm 1] using paired (k+1) z y a b)
      exact ⟨file,by simp [attach,hit,made],ok⟩

private theorem paired {vs : Array Int} {ws : List Word} (live : History h s)
    (values : readback s ws = (d.hidden vs).toList.map some)
    (p : Stream.Template) (once : p.names.Nodup) (inside : ∀ i ∈ p.names, i < p.count)
    {j i w} (name : p.names[j]? = some i) (word : ws[j]? = some w) :
    ∃ x, WordPool.read s.values w false = some x ∧
      p.source d vs i = (x.value,role d j x) := by
  have length := congrArg List.length values
  simp only [readback,List.length_map,Array.length_toList] at length
  have room : j < (d.hidden vs).size := by
    rw [← length]
    exact (List.getElem?_eq_some_iff.mp word).choose
  have raw := congrArg (fun xs => xs[j]?) values
  simp only [readback,List.getElem?_map,word,Option.map_some,Array.getElem?_toList,
    Array.getElem?_eq_getElem room] at raw
  obtain ⟨x,hit,eq⟩ := Option.map_eq_some_iff.mp (Option.some.inj raw)
  have atSlot : (d.hidden vs)[j]? = some x.value := by rw [eq,Array.getElem?_eq_getElem room]
  refine ⟨x,hit,?_⟩
  have pos := positioned_at (inside i (List.mem_iff_getElem?.mpr ⟨j,name⟩)) d p.names vs
  dsimp only at pos
  rw [first once name,atSlot,Option.getD_some] at pos
  rw [role_eq (live.canonical hit) atSlot]
  exact pos

def evaluate (h : Hash) (s : Store) (d : Application) (shown : Array Int)
    (p : Stream.Template) (ws : List Word) : Option Pooled.Report := do
  let (constants,t) := Pooled.prepare h s p.constants.toList
  let m ← attach d t 0 p.names ws constants
  return Pooled.run h p.groups (demand d shown) p.rows t m

private theorem shown_again (d : Application) (vs) : demand d (d.shown vs) = demand d vs := by
  have same : d.shown (d.shown vs) = d.shown vs := by
    simp [Application.shown,Array.extract_extract]
  funext i v
  rw [demand,demand,same]

theorem evaluate_ok {vs : Array Int} {ws : List Word} (live : History h s)
    (fixed : ∀ w ∈ ws, w.length = 4)
    (values : readback s ws = (d.hidden vs).toList.map some)
    (p : Stream.Template) (once : p.names.Nodup) (inside : ∀ i ∈ p.names, i < p.count)
    (size : p.names.length = (d.hidden vs).size)
    (room : s.values.size + p.constants.size + p.rows.length ≤ radix) :
    let model := Stream.scan p.groups (demand d vs) p.rows (p.program d vs).seed
    ∃ r, evaluate h s d (d.shown vs) p ws = some r ∧
      Growth h s r.pool (p.constants.size + p.rows.length) ∧
      Represents r.pool r.registers model.memory ∧ r.failure = model.failure := by
  have count := congrArg List.length values
  simp only [readback,List.length_map,Array.length_toList] at count
  have words := Pooled.loaded live p.constants (by omega)
  rw [evaluate,shown_again]
  cases initial : Pooled.prepare h s p.constants.toList with
  | mk constants t =>
    rw [initial] at words
    obtain ⟨growth,base⟩ := words
    obtain ⟨m,done,ok⟩ := attach_ok (d:=d) (j:=0) (p.source d vs) base
      (size.trans count.symm) fixed (fun k i w name word => by
        obtain ⟨x,read,assigned⟩ := paired live values p once inside name word
        exact ⟨x,retained growth.same read,by simpa using assigned⟩)
    have limit := growth.limit
    obtain ⟨more,rep,same⟩ := correct p.groups (demand d vs) p.rows growth.live ok (by omega)
    exact ⟨_,by simp [done],growth.compose more,rep,same⟩

inductive Status
  | trailer (unpaid : Option Nat)
  | checked (failure : Option (Nat × Stream.Failure))
  deriving DecidableEq

-- The caller has checked the displayed LF claim. The local status
-- keeps malformed and exhausted input trailers distinct from arithmetic
-- mismatches. Only that status can escape the trial.
def trial (h : Hash) (s : Store) (d : Application) (text : String) (fuel : Nat) :
    Option (Store × Status) := do
  let (shown,body) ← InputCharge.openClaim d text
  let p ← Stream.compile d
  let inputs ← PooledInput.run h s (d.args.size-d.arity) body fuel
  if !inputs.complete then
    return (inputs.pool.rewind h s.values.size,.trailer inputs.trace.unpaid)
  let out ← evaluate h inputs.pool d shown p inputs.words
  return (out.pool.rewind h s.values.size,.checked out.failure)

def allows (s : Store) (d : Application) (p : Stream.Template) :=
  s.values.size + (d.args.size-d.arity) + p.constants.size + p.rows.length ≤ radix

def decision (d : Application) (p : Stream.Template) (vs : Array Int) :=
  (Stream.scan p.groups (demand d vs) p.rows (p.program d vs).seed).failure

-- Starting with a well-shaped visible claim still leaves delimiter,
-- magnitude and trailing-input errors to detect. An incomplete word
-- is never attached, and no arithmetic definition is started.
theorem invalid {source all text body shown} (parsed : Application.parse source all = some d)
    (opened : InputCharge.openClaim d text = some (shown,body))
    (bad : InputCharge.scan (d.args.size-d.arity) body = none)
    (live : History h s) (cache : Numeral.Cached s) (fuel)
    (room : s.values.size + (d.args.size-d.arity) ≤ radix) :
    ∃ unpaid, trial h s d text fuel = some (s,.trailer unpaid) := by
  obtain ⟨p,built,_⟩ := Stream.compiled parsed
  obtain ⟨r,done,grow,_⟩ := PooledInput.prefix_ok live cache _ body fuel room
  have replay := PooledInput.replay_eq live cache _ body fuel room
  rw [PooledInput.replay,bad,done] at replay
  have failed : r.complete = false := congrArg Prod.snd (Option.some.inj replay)
  exact ⟨r.trace.unpaid,by simp [trial,opened,built,done,failed,grow.restore]⟩

-- A syntactically valid assignment need not satisfy the computations.
-- The physical walk preserves the first error as well as success.
theorem trial_ok {source all text vs labels body} (parsed : Application.parse source all = some d)
    (opened : InputCharge.openClaim d text = some (d.shown vs,body))
    (read : InputCharge.scan (d.args.size-d.arity) body = some (d.hidden vs,labels))
    (width : vs.size = d.args.size)
    (live : History h s) (cache : Numeral.Cached s) (fuel)
    (room : ∀ p, Stream.compile d = some p → allows s d p) :
    ∃ p, Stream.compile d = some p ∧
      trial h s d text fuel = some (s,
        if labels.length ≤ fuel then .checked (decision d p vs)
        else .trailer labels[fuel]?) := by
  obtain ⟨p,built,size,once,inside⟩ := Stream.compiled parsed
  have enough := room p built
  unfold allows at enough
  have private_size : (d.hidden vs).size = d.args.size-d.arity := by
    simp [Application.hidden,width]
  obtain ⟨inputs,received,growth,cost,complete,fixed,values⟩ :=
    PooledInput.scanned read live cache fuel (by omega)
  refine ⟨p,built,?_⟩
  rw [trial,opened,built]
  simp only [bind,Option.bind,pure,received]
  rw [InputCharge.charged] at cost values growth
  by_cases paid : labels.length ≤ fuel
  · have ok := complete.mpr paid
    have full : readback inputs.pool inputs.words = (d.hidden vs).toList.map some := by
      simpa [List.getElem?_eq_none paid,← Array.length_toList] using values
    have bound := growth.limit
    simp [List.getElem?_eq_none paid] at bound
    obtain ⟨r,computed,more,_,same⟩ :=
      evaluate_ok growth.live fixed full p once inside (by omega) (by omega)
    simp [paid,ok,computed,(growth.compose more).restore,same,decision]
  · have short := mt complete.mp paid
    simp [short,growth.restore,cost,paid]

-- On a generated certificate, the lexical projection and input
-- ordering follow from the actual checked source and hidden suffix.
theorem certificate {bits source p vs} (src : SignedText.problem bits source = some p)
    (ready : p.call.Realizes vs) (live : History h s) (cache : Numeral.Cached s) (fuel)
    (room : ∀ t, Stream.compile p.call = some t → allows s p.call t) :
    trial h s p.call (SignedText.certificate p vs) fuel =
      some (s,if InputCharge.count p.call vs ≤ fuel then .checked none
        else .trailer (InputCharge.visits p.call vs)[fuel]?) := by
  have parsed := (problem_ok src).1
  obtain ⟨t,built,run⟩ := trial_ok parsed (InputCharge.opened src ready)
    (InputCharge.declared ready) ready.1.symm live cache fuel room
  rw [InputCharge.visits_length] at run
  have same := Stream.replay_eq parsed vs
  rw [Stream.replay,Stream.prepare,built,(computations_iff parsed vs).mpr ready.2.2.2] at same
  have good : decision p.call t vs = none := Option.isNone_iff_eq_none.mp same
  rwa [good] at run

#print axioms evaluate_ok
#print axioms invalid
#print axioms trial_ok
#print axioms certificate
end No.SharedCalc.PooledSource

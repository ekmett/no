import ModuleGraph

/- Checked import prefixes. The per-file LF operation is a parameter:
   it may inspect the whole installed signature and fail. A successful
   operation extends multiple arenas and updates scalar metadata. No
   checked suffix, address translation or locality law is assumed. -/
namespace No.Revision

-- Each address space grows independently, e.g. declarations,
-- expressions, modes, names and pooled numbers.
abbrev Arenas (α : Type) := Nat → List α

structure Effect (α σ : Type) where
  append : Arenas α
  control : σ
  exports : List Id
  ticks : Nat
  projection : Nat := 0

structure Checker (α σ : Type) where
  initial : Arenas α
  initialControl : σ
  reserved : Arenas α → σ → List Id
  check : Arenas α → σ → File → Scope → Option (Effect α σ)

structure Mark (σ : Type) where
  sizes : Nat → Nat
  control : σ
  left : Nat

structure Interface (σ : Type) where
  file : File
  exports : List Id
  after : Mark σ

structure Snapshot (α σ : Type) where
  arenas : Arenas α
  control : σ
  left : Nat
  credit : Nat
  history : List (Interface σ)

variable {α σ : Type}

def fresh (c : Checker α σ) (budget : Nat) : Snapshot α σ :=
  ⟨c.initial,c.initialControl,budget,0,[]⟩

def Snapshot.files (s : Snapshot α σ) := s.history.map Interface.file

def Snapshot.scope (s : Snapshot α σ) (c : Checker α σ) (header : Header) :=
  bind (s.history.map fun e => (e.file.1,e.exports)) (c.reserved s.arenas s.control) header

-- Editor checkpoints retain discovery work. Discovery for a standalone
-- verifier refunds only the temporary search projections at each mark.
inductive Mode where
  | verifier
  | editor
  | discovery
  deriving DecidableEq

def Snapshot.replay (s : Snapshot α σ) :=
  {s with left := s.left + s.credit, credit := 0}

def Snapshot.mark (s : Snapshot α σ) : Mark σ :=
  ⟨fun i => (s.arenas i).length,s.control,s.left + s.credit⟩

def spend (mode : Mode) (e : Effect α σ) :=
  e.ticks + if mode = .verifier then 0 else e.projection

def record (mode : Mode) (s : Snapshot α σ) (f : File) (e : Effect α σ) :=
  let next : Snapshot α σ :=
    ⟨fun i => s.arenas i ++ e.append i,e.control,s.left - spend mode e,
      s.credit + if mode = .discovery then e.projection else 0,s.history⟩
  {next with history := s.history ++ [Interface.mk f e.exports next.mark]}

def step (c : Checker α σ) (mode : Mode) (s : Snapshot α σ) (f : File) := do
  let scope ← s.scope c f.2.header
  let e ← c.check s.arenas s.control f scope
  guard (spend mode e ≤ s.left)
  return record mode s f e

def install (c : Checker α σ) (mode : Mode) (s : Snapshot α σ) :
    List File → Option (Snapshot α σ)
  | [] => some s
  | f::fs => do install c mode (← step c mode s f) fs

variable {c : Checker α σ} {mode : Mode} {s t : Snapshot α σ}
  {fs : List File} {f : File} {budget : Nat}

theorem install_append (c : Checker α σ) (mode : Mode) (s : Snapshot α σ) (xs ys) :
    install c mode s (xs ++ ys) =
      (install c mode s xs).bind fun cut => install c mode cut ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons f xs ih =>
    simp only [List.cons_append,install]
    cases step c mode s f with
    | none => rfl
    | some u => exact ih u

private theorem recorded (ok : step c mode s f = some t) :
    ∃ e, spend mode e ≤ s.left ∧ t = record mode s f e := by
  simp [step,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,e,_,allowed,rfl⟩ := ok
  exact ⟨e,allowed,rfl⟩

-- A history stores only marks. Every retained arena is a prefix of
-- the final one, regardless of the declarations in the later files.
theorem extension (ok : install c mode s fs = some t) :
    t.files = s.files ++ fs ∧ s.history <+: t.history ∧
    (∀ i, s.arenas i <+: t.arenas i) ∧ t.left + t.credit ≤ s.left + s.credit := by
  induction fs generalizing s with
  | nil => cases ok; simp
  | cons f fs ih =>
    obtain ⟨u,one,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨e,room,rfl⟩ := recorded one
    obtain ⟨files,hist,arena,left⟩ := ih more
    refine ⟨?_,?_,?_,?_⟩
    · simpa [Snapshot.files,record] using files
    · exact List.IsPrefix.trans (l₂:=(record mode s f e).history) ⟨_,rfl⟩ hist
    · intro i
      exact List.IsPrefix.trans ⟨e.append i,rfl⟩ (arena i)
    · cases mode <;> simp [record,spend] at room left <;> omega

private def AtMark (s : Snapshot α σ) :=
  s.history = [] ∨ s.history.getLast?.map Interface.after = some s.mark

private theorem at_mark (ok : install c mode s fs = some t) (init : AtMark s) : AtMark t := by
  induction fs generalizing s with
  | nil => cases ok; assumption
  | cons f fs ih =>
    obtain ⟨u,one,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,rfl⟩ := recorded one
    apply ih more
    right
    simp [record,Snapshot.mark]

private theorem uncredited (stable : mode ≠ .discovery)
    (ok : install c mode s fs = some t) (init : s.credit = 0) : t.credit = 0 := by
  induction fs generalizing s with
  | nil => cases ok; assumption
  | cons f fs ih =>
    obtain ⟨u,one,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,rfl⟩ := recorded one
    exact ih more (by simp [record,init,stable])

def fork (c : Checker α σ) (budget : Nat) (t : Snapshot α σ) (n : Nat) : Snapshot α σ :=
  let history := t.history.take n
  match history.getLast? with
  | none => fresh c budget
  | some e =>
    ⟨fun i => (t.arenas i).take (e.after.sizes i), e.after.control,e.after.left,0,history⟩

theorem fork_exact (stable : mode ≠ .discovery)
    (full : install c mode (fresh c budget) fs = some t) {n : Nat} (le : n ≤ fs.length) :
    install c mode (fresh c budget) (fs.take n) = some (fork c budget t n) := by
  have split := install_append c mode (fresh c budget) (fs.take n) (fs.drop n)
  rw [List.take_append_drop,full,eq_comm] at split
  obtain ⟨u,first,rest⟩ := Option.bind_eq_some_iff.mp split
  rw [first]
  obtain ⟨_,hist,arena,_⟩ := extension rest
  have len : u.history.length = n := by
    simpa [Snapshot.files,fresh,le] using congrArg List.length (extension first).1
  have take : t.history.take n = u.history :=
    by rw [← len]; exact (List.prefix_iff_eq_take.mp hist).symm
  have credit := uncredited stable first rfl
  rcases at_mark first (.inl rfl) with empty | kept
  · have zero : n = 0 := by simp [empty] at len; omega
    rw [zero] at first ⊢
    simpa [install,fork] using first.symm
  · obtain ⟨e,found,eq⟩ := Option.map_eq_some_iff.mp kept
    have same : (fun i => (t.arenas i).take (u.arenas i).length) = u.arenas :=
      funext fun i => (List.prefix_iff_eq_take.mp (arena i)).symm
    simp [fork,take,found,eq,Snapshot.mark,same,credit]
    cases u; simp_all

#print axioms extension
#print axioms fork_exact

-- Only the identical ordered prefix can supply a mark. A matching name
-- somewhere in a reordered suffix is insufficient.
def common : List File → List File → Nat
  | x::xs,y::ys => if x = y then common xs ys + 1 else 0
  | _,_ => 0

theorem agreement (xs ys : List File) : common xs ys ≤ xs.length ∧
    common xs ys ≤ ys.length ∧ xs.take (common xs ys) = ys.take (common xs ys) := by
  induction xs generalizing ys with
  | nil => simp [common]
  | cons x xs ih =>
    cases ys with
    | nil => simp [common]
    | cons y ys =>
      by_cases h : x = y
      · subst y; simpa [common] using ih ys
      · simp [common,h]

theorem longest {xs ys : List File} {k} (lx : k ≤ xs.length) (ly : k ≤ ys.length)
    (same : xs.take k = ys.take k) : k ≤ common xs ys := by
  induction k generalizing xs ys with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        simp at same
        obtain ⟨rfl,rest⟩ := same
        simpa [common] using ih (Nat.le_of_succ_le_succ lx) (Nat.le_of_succ_le_succ ly) rest

def resume (c : Checker α σ) (mode : Mode) (budget : Nat) (s : Snapshot α σ)
    (next : List File) :=
  let n := common s.files next
  install c mode (fork c budget s n) (next.drop n)

theorem resume_eq (stable : mode ≠ .discovery)
    (valid : install c mode (fresh c budget) s.files = some s) (next : List File) :
    resume c mode budget s next = install c mode (fresh c budget) next := by
  obtain ⟨le,_,same⟩ := agreement s.files next
  have pre := fork_exact stable valid le
  rw [same] at pre
  have split := install_append c mode (fresh c budget)
    (next.take (common s.files next)) (next.drop (common s.files next))
  rw [List.take_append_drop,pre] at split
  exact split.symm

private theorem refund {e : Effect α σ} (fit : spend .discovery e ≤ s.left) (f) :
    record .verifier s.replay f e = (record .discovery s f e).replay := by
  simp [spend] at fit
  have fee : s.left + s.credit - e.ticks = s.left - (e.ticks + e.projection) +
      (s.credit + e.projection) := by omega
  simp [record,Snapshot.replay,Snapshot.mark,spend,fee]

-- Success of discovery implies successful standalone verification with
-- every checking step still charged, including at intermediate marks.
theorem replay (done : install c .discovery s fs = some t) :
    install c .verifier s.replay fs = some t.replay := by
  induction fs generalizing s with
  | nil => cases done; rfl
  | cons f fs ih =>
    obtain ⟨u,one,more⟩ := Option.bind_eq_some_iff.mp done
    simp [step,guard,Option.bind_eq_some_iff] at one
    obtain ⟨scope,bound,e,checked,allowed,rfl⟩ := one
    refine Option.bind_eq_some_iff.mpr ⟨_,?_,ih more⟩
    have enough : spend .verifier e ≤ s.replay.left := by
      simp [spend,Snapshot.replay] at allowed ⊢
      omega
    have visible : s.replay.scope c f.2.header = some scope := bound
    have run : c.check s.replay.arenas s.replay.control f scope = some e := checked
    simp [step,visible,run,enough,guard,refund allowed]

structure Checked (α σ : Type) where
  imports : Snapshot α σ
  scope : Scope

def finish (c : Checker α σ) (m : Manifest) (t : Snapshot α σ) : Option (Checked α σ) := do
  return ⟨t,← t.scope c m.entry⟩

def cold (parse : Parser) (c : Checker α σ) (mode : Mode) (budget : Nat) (m : Manifest) := do
  let files ← resolve parse [] m
  let t ← install c mode (fresh c budget) files
  finish c m t

def recheck (parse : Parser) (c : Checker α σ) (mode : Mode) (budget : Nat)
    (old : Snapshot α σ) (m : Manifest) := do
  let files ← resolve parse old.files m
  let t ← resume c mode budget old files
  finish c m t

structure Valid (parse : Parser) (c : Checker α σ) (mode : Mode) (budget : Nat)
    (s : Snapshot α σ) : Prop where
  parsed : Parsed parse s.files
  checked : install c mode (fresh c budget) s.files = some s

variable {parse : Parser} {m : Manifest} {out : Checked α σ}

theorem initial (parse) (c : Checker α σ) mode budget :
    Valid parse c mode budget (fresh c budget) :=
  ⟨by simp [Parsed,fresh,Snapshot.files],rfl⟩

theorem cold_valid (accepted : cold parse c mode budget m = some out) :
    Valid parse c mode budget out.imports := by
  simp [cold,finish,Option.bind_eq_some_iff] at accepted
  obtain ⟨files,plan,t,done,scope,_,rfl⟩ := accepted
  have eq : t.files = files := by simpa [fresh,Snapshot.files] using (extension done).1
  constructor
  · exact eq.symm ▸ (resolved (by simp [Parsed]) plan).2.1
  · change install _ _ _ t.files = _
    rwa [eq]

theorem for_proof (accepted : cold parse c .discovery budget m = some out) :
    cold parse c .verifier budget m = some ⟨out.imports.replay,out.scope⟩ := by
  simp [cold,finish,Option.bind_eq_some_iff] at accepted ⊢
  obtain ⟨files,plan,t,done,scope,entry,rfl⟩ := accepted
  exact ⟨files,plan,replay done,entry⟩

-- The entry header is rebound even if every imported file was reused.
theorem recheck_eq (stable : mode ≠ .discovery) (old : Valid parse c mode budget s)
    (next : Manifest) :
    recheck parse c mode budget s next = cold parse c mode budget next := by
  unfold recheck cold
  rw [resolve_eq old.parsed]
  have same := funext (resume_eq stable old.checked)
  simp only [same]

abbrev Verify (α σ : Type) := Snapshot α σ → Manifest → Option (Checked α σ)

-- A rejected revision is observable but cannot advance the last good
-- state. Subsequent revisions still use its checked marks and headers.
def edits (check : Verify α σ) (s : Snapshot α σ) :
    List Manifest → List (Option (Checked α σ)) × Snapshot α σ
  | [] => ([],s)
  | m::ms =>
    let answer := check s m
    let next := (answer.map Checked.imports).getD s
    let (results,last) := edits check next ms
    (answer :: results,last)

theorem edits_eq (stable : mode ≠ .discovery) (old : Valid parse c mode budget s)
    (ms : List Manifest) :
    edits (recheck parse c mode budget) s ms =
      edits (fun _ => cold parse c mode budget) s ms := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    rw [edits,edits,recheck_eq stable old]
    cases h : cold parse c mode budget m with
    | none => simp only [Option.map_none,Option.getD_none,ih old]
    | some answer => simp only [Option.map_some,Option.getD_some,ih (cold_valid h)]

#print axioms longest
#print axioms resume_eq
#print axioms replay
#print axioms for_proof
#print axioms recheck_eq
#print axioms edits_eq

-- Changing the entry's open names reuses both imported files. Dropping
-- the second and checking a different sibling requires the first mark's
-- control bit and both arena lengths, including an initially nonempty one.
#guard Id.run do
  let parse : Parser := fun _ _ => some ⟨[],[]⟩
  let c : Checker Nat Bool := {
    initial := fun i => if i = 0 then [0] else []
    initialControl := false
    reserved := fun _ _ => []
    check := fun arena flag f _ => some {
      append := fun i => [f.1 + (arena i).length + if flag then 10 else 0]
      control := !flag, exports := [f.1], ticks := 3, projection := 2 } }
  let m : Manifest := ⟨⟨[1,2],[]⟩,0,[(1,5),(2,6),(3,7)]⟩
  let some d := cold parse c .discovery 12 m | return false
  let some e := cold parse c .editor 12 m | return false
  let some reopened := recheck parse c .verifier 12 d.imports.replay
    {m with entry := ⟨[1,2],[1]⟩} | return false
  let change := {m with entry := ⟨[1,3],[]⟩}
  let some v := recheck parse c .verifier 12 reopened.imports change | return false
  let some u := recheck parse c .editor 12 e.imports change | return false
  return reopened.scope.opened == [(1,1)] && v.scope.opened.isEmpty &&
    v.imports.arenas 0 == [0,2,15] && v.imports.arenas 1 == [1,14] &&
    v.imports.left == 6 && u.imports.left == 2 && u.imports.control == false &&
    (cold parse c .editor 9 change).isNone && (cold parse c .verifier 9 change).isSome

end No.Revision

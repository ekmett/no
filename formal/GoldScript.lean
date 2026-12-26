import GoldFiles

/- A deterministic program over the finite ideal byte streams. Its
   branching inputs are exactly the groups already opened. A terminal
   step names all files to submit, before the release check. -/
namespace No.GoldScript
open Classical GoldAgenda GoldJournal GoldFiles
open LinkedRetry (Parameters Stage)
open GoldBlind (Scoped)
open NativeRaw (Support part member)
open NativeWorld (Tape hashes pool xof)
open Encoding (Bytes)

variable {p : Parameters} {support : Support} {horizon D R : Nat}
    {z : List Stage} {x : State p} {s : List Tape}

inductive Program (p : Parameters) : Type 1 where
  | send (files : List Bytes)
  | declare (root : MerklePrefix.Pin) (next : Program p)
  | openGroup (keys : Support) (write : Reply → Cache p)
      (left : Reply → List Stage) (next : Reply → Program p)

def advance (x : State p) (keys : Support) (write : Reply → Cache p) (a : Reply) : State p :=
  ⟨keys ++ x.used,extend a keys x.tree,write a⟩

noncomputable def execute (ω : Tape) : Program p → State p → State p × List Bytes
  | .send files,x => (x,files)
  | .declare root next,x => execute ω next {x with tree := .declare root :: x.tree}
  | .openGroup keys write _ next,x =>
    let a := observe hashes keys ω
    execute ω (next a) (advance x keys write a)

-- A reader must work for any population which has not inspected
-- its new streams. No condition on the eventual submitted files is
-- allowed in the decoder law.
def Legal (support : Support) (horizon : Nat) (ω : Tape) :
    Program p → State p → Nat → Nat → List Stage → Prop
  | .send _,_,_,_,_ => True
  | .declare root next,x,D,R,z =>
    0 < R ∧ Legal support horizon ω next {x with tree := .declare root :: x.tree} D (R-1) z
  | .openGroup keys write left next,x,D,R,z =>
    let a := observe hashes keys ω
    keys ⊆ support ∧ (∀ k ∈ keys, k ∉ x.used) ∧ keys.Nodup ∧ prefixes keys ≤ D ∧
    (∀ t, Scoped hashes (pool support horizon) t x.used →
      Decode (observe hashes keys) keys write left t x.cache z) ∧
    Legal support horizon ω (next a) (advance x keys write a) (D-prefixes keys) R (left a)

variable {release : Tape → State p → Prop} {final : Tape → State p}

theorem realize (code : Program p)
    (branch : Scoped hashes (pool support horizon) s x.used)
    (legal : ∀ ω ∈ s, Legal support horizon ω code x D R z)
    (computed : ∀ ω ∈ s, final ω = (execute ω code x).1)
    (done : ∀ ω ∈ s, release ω (final ω)) :
    Run hashes support final release s x D R z := by
  induction code generalizing s x D R z with
  | send files =>
    have eq : ∀ ω ∈ s, final ω = x := computed
    exact .done eq fun ω mem => by rw [← eq ω mem]; exact done _ mem
  | declare root next ih =>
    by_cases empty : s = []
    · exact .done (by simp [empty]) (by simp [empty])
    obtain ⟨ω,mem⟩ := s.exists_mem_of_ne_nil empty
    have pos := (legal ω mem).1
    cases R with
    | zero => contradiction
    | succ n =>
      apply Run.declare root
      exact ih branch (fun a hit => (legal a hit).2) computed done
  | openGroup keys write left next ih =>
    by_cases empty : s = []
    · exact .done (by simp [empty]) (by simp [empty])
    obtain ⟨ω,mem⟩ := s.exists_mem_of_ne_nil empty
    obtain ⟨allowed,new,distinct,room,decode,_⟩ := legal ω mem
    rw [← Nat.sub_add_cancel room]
    apply Run.group keys write left allowed new distinct (decode s branch)
    intro a _
    apply ih a
    · exact branch.branch (by simp) _ (fun _ _ eq => observed fun g m hit =>
        eq g m (List.mem_append_left _ hit)) _
    · intro v hit
      obtain ⟨here,same⟩ := member.mp hit
      have step := (legal v here).2.2.2.2.2
      rwa [same] at step
    · intro v hit
      obtain ⟨here,same⟩ := member.mp hit
      rw [computed v here,execute,same]
      rfl
    · exact fun _ hit => done _ (member.mp hit).1

noncomputable def state (code : Program p) (ω : Tape) := (execute ω code (start p)).1
noncomputable def files (code : Program p) (ω : Tape) := (execute ω code (start p)).2

variable {P : Record.Plan} {m : GoldProtocol.Mode} {fuel : Nat} {source : String}

theorem execution (code : Program (GoldLink.params m P))
    (legal : ∀ ω ∈ pool support horizon,
      Legal support horizon ω code (start _) D R z)
    (checked : ∀ ω ∈ pool support horizon,
      submit xof fuel m P source (files code) ω (state code ω)) :
    Execution xof fuel m P source (files code) support (state code)
      (pool support horizon) D R z :=
  realize code (Scoped.start _ _) legal (fun _ _ => rfl) checked

theorem sound (code : Program (GoldLink.params m P))
    (parsed : TextRecord.decodePlan source = some P)
    (legal : ∀ ω ∈ pool support horizon,
      Legal support horizon ω code (start _) D R z)
    (checked : ∀ ω ∈ pool support horizon,
      submit xof fuel m P source (files code) ω (state code ω)) :
    Bound hashes fuel m P source (files code) (state code) (pool support horizon) D R z :=
  finite parsed (execution code legal checked)

-- Key lookup checks the full typed request and answer. Identifying
-- a stream with a different role or prior oracle cannot pass twice.
def role : Draw p → Stage
  | @Draw.issued _ _ j _ _ _ => j

theorem binding {Ω : Type} {suites : Ω → NativeFri.Suite}
    {law : ∀ ω, NativeJoint.Xof (suites ω)} {pool : List Ω}
    {out : Ω → List Bytes} {final : Ω → State (GoldLink.params m P)}
    (game : Execution law fuel m P source out support final pool D R z)
    {ω : Ω} (mem : ω ∈ pool)
    {a b : Bytes} (ha : a ∈ out ω) (hb : b ∈ out ω)
    {d e : Draw (GoldLink.params m P)}
    (left : d ∈ (GoldReplay.required (NativeJoint.proper law ω) fuel m P source a
      (final ω).tree).draws)
    (right : e ∈ (GoldReplay.required (NativeJoint.proper law ω) fuel m P source b
      (final ω).tree).draws)
    (same : d.key = e.key) : d = e ∧ role d = role e := by
  have checked := (released game (by simp [start]) mem).1
  have read {f : Bytes} (sent : f ∈ out ω) {entry : Draw (GoldLink.params m P)}
      (hit : entry ∈ (GoldReplay.required (NativeJoint.proper law ω) fuel m P source f
        (final ω).tree).draws) : fetch (final ω) entry.key = some entry := by
    have replayed := List.all_eq_true.mp checked f sent
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp replayed).2 entry hit)
  have equal := Option.some.inj ((read ha left).symm.trans (by rw [same]; exact read hb right))
  exact ⟨equal,congrArg role equal⟩

#print axioms realize
#print axioms execution
#print axioms sound
#print axioms binding
end No.GoldScript

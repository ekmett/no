import NativeReplay
import NativeNormalize

/- Online file checks interleaved with arbitrary observer requests.
   Compile the whole driver to one byte-call program. Every reached
   submission, including one that fails, is kept with its verdict. -/
namespace No.NativeDriver
open Encoding NativeCalls NativeJoint NativeRetry
open ResidualSweep (Mode)

inductive Driver (fuel : Nat) (A : Type) where
  | done (value : A)
  | observe (q : Request) (next : Bytes → Driver fuel A)
  | submit (file : Attempt) (atLimit : file.fuel = fuel) (next : Bool → Driver fuel A)

abbrev Report (A : Type) := List (Attempt × Bool) × A
variable {A : Type} {fuel : Nat} {hash : NativeFri.Suite} {m : Mode} {source : String}

def live (hash : NativeFri.Suite) (source : String) (m : Mode) :
    Driver fuel A → Report A
  | .done x => ([],x)
  | .observe q next => live hash source m (next (q.answer hash))
  | .submit file _ next =>
    let yes := NativeProjection.verify hash file.fuel source file.opening file.nonce file.pin m
      file.statement file.proof
    let later := live hash source m (next yes)
    ((file,yes) :: later.1,later.2)

def compile (source : String) (m : Mode) : Driver fuel A → Program (Report A)
  | .done x => .done ([],x)
  | .observe q next => .ask q fun value => compile source m (next value)
  | .submit file _ next => do
    let yes ← NativeFile.program source m file
    let later ← compile source m (next yes)
    return ((file,yes) :: later.1,later.2)

theorem erase (valid : NativeMerkle.Proper hash) (d : Driver fuel A) :
    (compile source m d).value hash = live hash source m d := by
  induction d with
  | done => rfl
  | observe q next ih => exact ih (q.answer hash)
  | submit file _ next ih =>
    have same := NativeFile.erase valid source m file
    change (NativeFile.program source m file).value hash = _ at same
    rw [compile,live]
    simp only [Program.value_bind,Program.value_pure,same,ih]

theorem included (valid : NativeMerkle.Proper hash) (d : Driver fuel A)
    {file : Attempt} {verdict : Bool}
    (hit : (file,verdict) ∈ (live hash source m d).1) :
    file.fuel = fuel ∧ (NativeFile.collect hash source m file).2 = verdict ∧
      (NativeFile.collect hash source m file).1 ⊆ ((compile source m d).run hash).1 := by
  induction d with
  | done => contradiction
  | observe q next ih =>
    obtain ⟨width,same,sub⟩ := ih _ hit
    exact ⟨width,same,fun _ mem => List.mem_cons_of_mem _ (sub mem)⟩
  | submit f width next ih =>
    have same := NativeFile.erase valid source m f
    change ((NativeFile.program source m f).run hash).2 = _ at same
    rw [compile,Program.run_bind,same,Program.run_bind]
    rcases List.mem_cons.mp hit with eq|later
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨width,same,fun _ h => List.mem_append_left _ h⟩
    · obtain ⟨limit,yes,sub⟩ := ih _ later
      exact ⟨limit,yes,fun _ h => List.mem_append_right _ (List.mem_append_left _ (sub h))⟩

theorem persists {j more : Journal} {file : Attempt} {verdict : Bool}
    (law : Xof hash) (sync : Consistent hash more) (complete : NativeOwnership.Complete more)
    (earlier : NativeFile.Served j (NativeFile.collect hash source m file).1)
    (later : NativeNormalize.Extends j more) (same : (NativeFile.collect hash source m file).2 = verdict) :
    NativeReplay.verify more source m file = some verdict := by
  rw [← same]
  apply NativeReplay.served _ law sync complete
  intro e mem
  obtain ⟨⟨a,hit,answer⟩,ready⟩ := earlier e mem
  refine ⟨⟨a,?_,answer⟩,later.readable ready⟩
  obtain ⟨_,rfl⟩ := later
  exact List.mem_append_right _ hit

-- Run from any already established prefix and allow further calls
-- after the driver returns. Earlier answers still replay at the end.
theorem execute {j : Journal} (law : Xof hash) (sync : Consistent hash j)
    (complete : NativeOwnership.Complete j) (d : Driver fuel A) :
    let result := NativeNormalize.execute hash j (compile source m d)
    result.2 = live hash source m d ∧
      ∀ {more calls}, NativeNormalize.History hash result.1 calls more →
        ∀ {file yes}, (file,yes) ∈ result.2.1 →
          NativeReplay.verify more source m file = some yes := by
  intro result
  obtain ⟨ran,val⟩ := NativeNormalize.executed hash (compile source m d) complete
  have valid : NativeMerkle.Proper hash := fun msg => law.size .blake msg 32
  have same : result.2 = live hash source m d := val.trans (erase valid d)
  refine ⟨same,?_⟩
  intro more calls later file yes hit
  rw [same] at hit
  obtain ⟨_,checked,subset⟩ :=
    included (hash:=hash) (fun msg => law.size .blake msg 32) d hit
  obtain ⟨ok,past⟩ := ran.invariant law complete sync
  obtain ⟨full,final⟩ := later.invariant law ok past
  exact persists law final full (fun e mem => NativeNormalize.served ran e (subset mem))
    later.extends_log checked

def files (hash : NativeFri.Suite) (source : String) (m : Mode) (d : Driver fuel A) :=
  (live hash source m d).1.map Prod.fst

def journal (hash : NativeFri.Suite) (source : String) (m : Mode) (d : Driver fuel A) :=
  (NativeNormalize.normalize hash (compile source m d)).1

theorem replay (law : Xof hash) (d : Driver fuel A) :
    NativeReplay.run (journal hash source m d) (compile source m d) =
      some (live hash source m d) := by
  obtain ⟨trace,_,full,sync⟩ := NativeNormalize.run law (compile source m d)
  have result := NativeReplay.served _ law sync full (NativeNormalize.served trace)
  exact result.trans (congrArg some (erase (fun msg => law.size .blake msg 32) d))

theorem completed (law : Xof hash) (d : Driver fuel A) :
    NativeReplay.completed (journal hash source m d) source m fuel (files hash source m d) =
      files hash source m d := by
  obtain ⟨same,replay⟩ := execute (source:=source) (m:=m) law (NativeJoint.empty hash)
    NativeOwnership.empty d
  apply List.filter_eq_self.mpr
  intro file mem
  obtain ⟨⟨_,yes⟩,hit,rfl⟩ := List.mem_map.mp mem
  have eq := (included (hash:=hash) (fun msg => law.size .blake msg 32) d hit).1
  have finished := replay (.done) (same.symm ▸ hit)
  simp only [journal,NativeNormalize.normalize,eq,beq_self_eq_true,finished,
    Option.isSome_some,Bool.and_true]

variable {Ω : Type} {tapes : List Ω} {hashes : Ω → NativeFri.Suite}
    {law : ∀ ω, Xof (hashes ω)} {p : Record.Plan} {z : Retry.Limits} {D R : Nat}

-- No file or completion set is supplied by the caller. Both come
-- from running the very same adaptive driver on each tape.
theorem sound (d : Driver fuel A) (room : 0 < Retry.points (rows m p))
    (parsed : TextRecord.decodePlan source = some p)
    (game : Execution m p fuel law (fun ω => journal (hashes ω) source m d) tapes D R z) :
    let n := rows m p
    let b := SingleRun.standard (NativeProjection.plan m p) n room
    (2^256 * b.N) * Distance.count tapes (fun ω =>
      NativePrior.FalseFile p source m (hashes ω) (files (hashes ω) source m d)) ≤
      (2^256 * z.total b n +
        b.N * (D*R + 3*(D*(D-1)/2) + (D*z.candidates + D*(D-1)/2))) * tapes.length := by
  have bound := NativeReplay.sound (files:=fun ω => files (hashes ω) source m d)
    room parsed game
  simpa only [completed (law _) d] using bound

theorem relation (d : Driver fuel A) (room : 0 < Retry.points (rows m p))
    (parsed : TextRecord.decodePlan source = some p)
    (game : Execution m p fuel law (fun ω => journal (hashes ω) source m d) tapes D R z) :
    let n := rows m p
    let b := SingleRun.standard (NativeProjection.plan m p) n room
    (2^256 * b.N) * Distance.count tapes (fun ω =>
      NativeRelation.FalseAnswer p source m (hashes ω) (files (hashes ω) source m d)) ≤
      (2^256 * z.total b n +
        b.N * (D*R + 3*(D*(D-1)/2) + (D*z.candidates + D*(D-1)/2))) * tapes.length := by
  exact NativeRelation.transfer parsed (sound d room parsed game)

#print axioms erase
#print axioms included
#print axioms persists
#print axioms execute
#print axioms replay
#print axioms completed
#print axioms sound
#print axioms relation
end No.NativeDriver

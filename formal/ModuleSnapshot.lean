import ModuleSource

/- File identities here are logical sibling names. Literal text includes
   prose and line endings. Only the suffix tag selects the literate reader. -/
namespace No.EventText.ModuleSnapshot

structure File where
  stem : String
  literate : Bool
  text : String
  deriving DecidableEq, Repr

def File.path (f : File) := f.stem ++ if f.literate then ".lno" else ".no"

structure Snapshot where
  entry : File
  files : List File
  deriving DecidableEq, Repr

def Snapshot.bytes (s : Snapshot) :=
  s.entry.text.utf8ByteSize + (s.files.map fun f => f.text.utf8ByteSize).sum

def sibling (f : File) :=
  (ModuleSource.read (some f.stem) f.path f.text).toOption

def resolve (s : Snapshot) : Option ModuleSource.Source := do
  guard (s.files.length ≤ ModuleSource.maxFiles && s.bytes ≤ ModuleSource.maxBytes)
  let entry ← (ModuleSource.read none s.entry.path s.entry.text).toOption
  let files ← s.files.mapM sibling
  ModuleSource.assemble s.entry.stem entry files

def FromFile (f : File) (u : ModuleSource.Unit) :=
  ModuleSource.read (some f.stem) f.path f.text = .ok u

-- Pair each supplied text with its own decoded unit, in the original
-- order. The resolved postorder permutes this entire inventory.
structure Resolved (s : Snapshot) (src : ModuleSource.Source) : Prop where
  size : s.files.length ≤ ModuleSource.maxFiles ∧ s.bytes ≤ ModuleSource.maxBytes
  entry : ModuleSource.read none s.entry.path s.entry.text = .ok src.entry
  ordered : ∃ units, s.files.mapM sibling = some units ∧
    ModuleSource.assemble s.entry.stem src.entry units = some src ∧
    ModuleSource.Ordered s.entry.stem src.entry units src ∧ src.files.Perm units
  origin : ∀ u ∈ src.files, ∃ f ∈ s.files, FromFile f u
  used : ∀ f ∈ s.files, ∃ u ∈ src.files, FromFile f u

private theorem read_ok {α : Type} {result : Except String α} {a : α}
    (ok : result.toOption = some a) : result = .ok a := by
  cases result <;> simp_all [Except.toOption]

private theorem paired {files : List File} {units}
    (ok : files.mapM sibling = some units) :
    (∀ u ∈ units, ∃ f ∈ files, FromFile f u) ∧
    (∀ f ∈ files, ∃ u ∈ units, FromFile f u) := by
  induction files generalizing units with
  | nil => cases ok; simp
  | cons f files ih =>
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨u,hit,us,rest,rfl⟩ := ok
    have pair : FromFile f u := read_ok hit
    obtain ⟨origin,used⟩ := ih rest
    constructor
    · intro x mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨f,List.mem_cons_self,pair⟩
      obtain ⟨g,present,eq⟩ := origin x later
      exact ⟨g,List.mem_cons_of_mem _ present,eq⟩
    · intro g mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨u,List.mem_cons_self,pair⟩
      obtain ⟨x,present,eq⟩ := used g later
      exact ⟨x,List.mem_cons_of_mem _ present,eq⟩

theorem resolved {s src} (ok : resolve s = some src) : Resolved s src := by
  simp [resolve,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨limits,entry,head,units,files,assembled⟩ := ok
  have order := ModuleSource.ordered assembled
  obtain ⟨origin,used⟩ := paired files
  rw [← order.1] at head assembled order
  refine ⟨limits,read_ok head,⟨units,files,assembled,order,order.perm⟩,?_,?_⟩
  · exact fun u mem => origin u (order.perm.mem_iff.mp mem)
  · intro f mem
    obtain ⟨u,inside,eq⟩ := used f mem
    exact ⟨u,order.perm.mem_iff.mpr inside,eq⟩

#print axioms resolved

#guard Id.run do
  let entry : File := ⟨"main",false,"%import x\n%import y\n"⟩
  let dep : File := ⟨"d",true,"Prose\n\n> a : type\n"⟩
  let x : File := ⟨"x",false,"%import d\n"⟩
  let y : File := ⟨"y",false,"%import d\n"⟩
  let some src := resolve ⟨entry,[x,dep,y]⟩ | return false
  return (src.files.map (·.owner)) == [some "d",some "x",some "y"] &&
    (resolve ⟨entry,[x,y]⟩).isNone && (resolve ⟨entry,[x,dep,y,dep]⟩).isNone &&
    (resolve ⟨entry,[x,dep,y,⟨"unused",false,""⟩]⟩).isNone

end No.EventText.ModuleSnapshot

import ReadLimit
import ModuleSnapshot

namespace No.EventText.ModuleFiles
open No.Revision.Overlay
open ModuleSnapshot (File Snapshot)
open System (FilePath)

-- Permission and inspection errors must not turn an ambiguous request
-- into a unique one. As in the sibling loader, metadata follows symlinks.
private def inspect (path : FilePath) : IO (Option IO.FS.Metadata) := do
  match ← path.metadata.toBaseIO with
  | .ok info => return some info
  | .error (.noFileOrDirectory ..) => return none
  | .error err => throw err

-- Caller-supplied operands may be streams. A short read does not mark
-- EOF. At the exact limit, request one more byte to distinguish overflow.
def decode (bytes : ByteArray) : Option String :=
  (String.fromUTF8? bytes).filter fun text => text.toUTF8 == bytes

def readText {σ : Type} (path : FilePath) (limit : Nat)
    (read : BoundedRead.Pull IO.Error σ) : EStateM IO.Error σ String := do
  let bytes ← BoundedRead.limited read limit fun _ =>
    IO.userError s!"{path} exceeds the remaining {limit} bytes"
  let some text := decode bytes | throw (IO.userError s!"invalid UTF-8 in {path}")
  return text

def bounded (path : FilePath) (limit : Nat) : IO String :=
  IO.FS.withFile path .read fun h => readText path limit h.read

private def sibling (entry : FilePath) (name : String) (left : Nat) :
    IO (File × ModuleSource.Unit × Nat) := do
  unless No.LFSyntax.identifier name do throw (IO.userError "invalid module name")
  let plain := entry.withFileName (name ++ ".no")
  let lit := entry.withFileName (name ++ ".lno")
  let a ← inspect plain
  let b ← inspect lit
  let (path, info) ← match choose (if a.isSome then .present else .missing)
      (if b.isSome then .present else .missing), a, b with
    | .ok .plain, some m, _ => pure (plain, m)
    | .ok .literate, _, some m => pure (lit, m)
    | .error .ambiguous, _, _ => throw (IO.userError s!"ambiguous module {name}: both {plain} and {lit} exist")
    | .error .missing, _, _ => throw (IO.userError s!"missing module {name}: expected {plain} or {lit}")
    | _, _, _ => throw (IO.userError s!"cannot inspect module {name}")
  unless info.type == .file do throw (IO.userError s!"{path} is not a regular file")
  let size := info.byteSize.toNat
  if size > left then throw (IO.userError s!"{path} exceeds the remaining {left} bytes")
  let text ← bounded path size
  unless text.utf8ByteSize == size do throw (IO.userError s!"size changed while reading {path}")
  let raw : File := ⟨name,path.toString.endsWith ".lno",text⟩
  match ModuleSource.read (some name) raw.path text with
  | .ok file => return (raw, file, left - text.utf8ByteSize)
  | .error cause => throw (IO.userError s!"{path}: {cause}")

private inductive Task where
  | visit (name : String)
  | finish (name : String)

abbrev Collected := List File × ModuleSource.Unit × List ModuleSource.Unit

-- Left-to-right DFS with a shared completed set. Each import consumes
-- source bytes and each distinct sibling schedules one finish. The pure
-- resolver independently checks and orders the resulting snapshot.
def collect (path : FilePath) (raw code : String) :
    IO Collected := do
  let root := path.fileStem.getD ""
  let entry ← match ModuleSource.parse none code with
    | .ok file => pure file
    | .error cause => throw (IO.userError s!"{path}: {cause}")
  -- The root is active throughout, outside the count of sibling files.
  let mut seen := ({} : Std.HashMap String Bool).insert root false
  let mut tasks := entry.imports.map Task.visit
  let mut files := []
  let mut texts := []
  let mut left := ModuleSource.maxBytes - raw.utf8ByteSize
  for _ in [:ModuleSource.maxBytes + ModuleSource.maxFiles + 1] do
    let task :: tail := tasks | return (texts.reverse,entry,files.reverse)
    tasks := tail
    match task with
    | .finish name => seen := seen.insert name true
    | .visit name =>
      match seen[name]? with
      | some true => continue
      | some false => throw (IO.userError s!"import cycle through {name}")
      | none =>
        if seen.size > ModuleSource.maxFiles then throw (IO.userError "too many imported modules")
        let (text, file, rest) ← sibling path name left
        texts := text :: texts
        left := rest
        seen := seen.insert name false
        files := file :: files
        tasks := file.imports.map Task.visit ++ .finish name :: tasks
  throw (IO.userError "module work limit exceeded")

def imported (code : String) : Bool := Id.run do
  for line in code.splitOn "\n" do
    let body := line.dropWhile No.LFSyntax.Layout.space
    if body.isEmpty || body.front == '#' then continue
    if !body.startsWith "%import" then return false
    return (No.LFSyntax.Lexer.scan body.data "" [] false).head? == some "%import"
  return false

def snapshot (path : FilePath) (raw : String) (siblings : List File) : Snapshot :=
  ⟨⟨path.fileStem.getD "",path.toString.endsWith ".lno",raw⟩,siblings⟩

abbrev Loader (σ : Type) := String → String → EStateM IO.Error σ Collected

-- Inspect only the entry to choose the route. Preserve the untouched
-- operand for single-file plans, even when it contains literate prose.
def route {σ : Type} (path : FilePath) (entry : EStateM IO.Error σ String) (load : Loader σ) :
    EStateM IO.Error σ ((String × String) ⊕ (Snapshot × ModuleSource.Unit × List ModuleSource.Unit)) := do
  let raw ← entry
  let code ← match Literate.source path.toString raw with
    | .ok code => pure code
    | .error cause => throw (IO.userError s!"{path}: {cause}")
  if imported code then
    let (siblings,main,units) ← load raw code
    return .inr (snapshot path raw siblings,main,units)
  return .inl (raw,code)

-- A definition has a separate "=" token. Prose, comments and the
-- lambda arrow cannot select this route. The snapshot target still
-- checks the full grammar and the disjointness of the two readers.
def spine {σ : Type} (path : FilePath) (entry : EStateM IO.Error σ String)
    (load : Loader σ) : EStateM IO.Error σ (String ⊕ Snapshot) := do
  match ← route path entry load with
  | .inr (snap,_,_) => return .inr snap
  | .inl (raw,code) =>
    if (No.LFSyntax.tokens code).contains "=" then
      return .inr (snapshot path raw [])
    return .inl raw

def readSpine (path : FilePath) : IO (String ⊕ Snapshot) :=
  spine path (bounded path ModuleSource.maxBytes) (collect path)

-- The closed verifier can use the units already decoded by the walk.
def readClosed (path : FilePath) : IO (String ⊕ ModuleSource.Source) := do
  match ← route path (bounded path ModuleSource.maxBytes) (collect path) with
  | .inl (_,code) => return .inl code
  | .inr (snap,entry,files) =>
    let some src := ModuleSource.assemble snap.entry.stem entry files
      | throw (IO.userError "invalid module graph")
    return .inr src

#print axioms readSpine
#print axioms readClosed

end No.EventText.ModuleFiles

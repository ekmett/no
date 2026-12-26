import ModuleSnapshot
import CompareText

/- Exact logical input to a module plan. Role and suffix are independent
   tags. Lengths count UTF-8 bytes, including NULs and literate prose. -/
namespace No.ModuleFrame
open EventText.ModuleSnapshot

inductive Role where
  | entry | sibling

def Role.tag : Role → Char
  | .entry => 'E'
  | .sibling => 'S'

def number (n : Nat) := (toString n).data ++ [':']
def field (s : String) := number s.utf8ByteSize ++ s.data

def file (role : Role) (f : File) :=
  role.tag :: (if f.literate then 'L' else 'P') :: (field f.stem ++ field f.text)

def frame (snap : Snapshot) : String :=
  String.mk (number snap.files.length ++ file .entry snap.entry ++ snap.files.flatMap (file .sibling))

def readNumber (cs : List Char) : Option (Nat × List Char) := do
  let ':' :: tail := cs.dropWhile Char.isDigit | failure
  return (← (String.mk (cs.takeWhile Char.isDigit)).toNat?,tail)

-- Stop only at a character boundary. In particular, lengths ending
-- inside a multibyte character cannot truncate it or consume the next tag.
def splitBytes (n : Nat) (acc : List Char) (cs : List Char) :
    Option (String × List Char) :=
  if n = 0 then some (String.mk acc.reverse,cs)
  else match cs with
    | [] => none
    | c :: tail =>
      if c.utf8Size ≤ n then splitBytes (n-c.utf8Size) (c::acc) tail else none

def readField (cs : List Char) : Option (String × List Char) := do
  let (n,tail) ← readNumber cs
  splitBytes n [] tail

def readFile (role : Role) (cs : List Char) : Option (File × List Char) := do
  let r :: suffix :: fields := cs | failure
  guard (r = role.tag ∧ (suffix = 'L' ∨ suffix = 'P'))
  let (stem,tail) ← readField fields
  let (text,rest) ← readField tail
  return (⟨stem,suffix == 'L',text⟩,rest)

def readSiblings (acc : List File) (cs : List Char) : Nat → Option (List File)
  | 0 => if cs.isEmpty then some acc.reverse else none
  | n+1 => do
    let (f,tail) ← readFile .sibling cs
    readSiblings (f::acc) tail n

def decode (text : String) : Option Snapshot := do
  let (count,tail) ← readNumber text.data
  let (entry,rest) ← readFile .entry tail
  let snap : Snapshot := ⟨entry,← readSiblings [] rest count⟩
  guard (frame snap = text)
  return snap

-- Compare.publicData starts each word with a one and appends at most
-- 31 bytes, most significant first. Repack to reject alternate chunking.
def unpack (word : Nat) (acc : List UInt8) : Nat → Option (List UInt8)
  | 0 => if word = 1 then some acc else none
  | n+1 => if word = 1 then some acc else unpack (word / 256) (word.toUInt8::acc) n

def readWords (packed : Record.Slots) : Option String := do
  let chunks ← packed.mapM fun slot => do unpack (← slot) [] 31
  let text ← String.fromUTF8? ⟨chunks.flatten.toArray⟩
  guard (Compare.publicWords text = packed)
  return text

-- A public word count immediately precedes the module tag. No property
-- of the variable or constant slots before the frame is assumed.
def recover (slots : Record.Slots) : Option Snapshot := do
  let some 1 :: some n :: rest := slots.reverse | failure
  guard (n ≤ rest.length)
  decode (← readWords (rest.take n).reverse)

theorem recover_unique {slots a b} (left : recover slots = some a)
    (right : recover slots = some b) : a = b :=
  Option.some.inj (left.symm.trans right)

#print axioms recover_unique
end No.ModuleFrame

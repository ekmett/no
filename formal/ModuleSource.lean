import Literate
import LFSyntax
import ModuleOverlay

namespace No.EventText.ModuleSource

structure Unit where
  owner : Option String
  imports : List String
  opens : List String
  tokens : List String
  deriving Repr, DecidableEq

structure Source where
  files : List Unit
  entry : Unit
  deriving Repr, DecidableEq

def maxBytes := 262144
def maxFiles := 4096

-- The shared scanner has already decided every token boundary, including
-- comments and punctuation. Retain the physical line to check adjacency
-- before accepting a single qualified name.
private def tokens (marks : String) (piece : LFSyntax.Layout.Piece) : Except String (List String) := do
  let words := LFSyntax.Layout.read marks piece
  if words == ["<invalid>"] then throw "invalid LF line"
  let .line cs := piece | return words
  let mut chars := cs
  let mut rest := words
  let mut out := []
  for _ in words do
    let name :: tail := rest | break
    let start := chars.dropWhile LFSyntax.Layout.space
    let written := LFSyntax.Lexer.spelling name start
    unless written.data.isPrefixOf start do throw "invalid LF token"
    chars := start.drop written.length
    if let ':' :: ':' :: more := chars then
      let ":" :: ":" :: item :: after := tail | throw "invalid qualified name"
      unless LFSyntax.identifier name && LFSyntax.identifier item && item.data.isPrefixOf more do
        throw "invalid qualified name"
      out := (name ++ "::" ++ item) :: out
      chars := more.drop item.length
      rest := after
    else
      if name == ":" && tail.head? == some ":" then throw "invalid qualification"
      out := name :: out
      rest := tail
  return out.reverse

private def directive (s : String) := s == "%import" || s == "%open"

private def directives (imports opens : List String) : List String →
    Except String (List String × List String × List String)
  | "%import" :: name :: ";" :: tail =>
    if !LFSyntax.identifier name then .error "expected a flat module name"
    else if name ∈ imports then .error s!"duplicate import {name}"
    else directives (name::imports) opens tail
  | "%open" :: name :: ";" :: tail =>
    if name ∉ imports then .error s!"import {name} before opening it"
    else if name ∈ opens then .error s!"duplicate open {name}"
    else directives imports (name::opens) tail
  | rest =>
    if rest.any directive then .error "malformed or misplaced module directive"
    else .ok (imports.reverse,opens.reverse,rest)

def header (input : List String) := directives [] [] input

private theorem valid {imports opens input is os body}
    (start : imports.Nodup ∧ opens.Nodup ∧ opens ⊆ imports)
    (ok : directives imports opens input = .ok (is,os,body)) :
    is.Nodup ∧ os.Nodup ∧ os ⊆ is := by
  induction imports, opens, input using directives.induct <;>
    rw [directives] at ok <;> simp_all [List.cons_subset]
  split at ok
  · contradiction
  cases ok
  exact ⟨(List.reverse_perm _).nodup_iff.mpr start.1,(List.reverse_perm _).nodup_iff.mpr start.2.1,
    fun _ h => List.mem_reverse.mpr (start.2.2 (List.mem_reverse.mp h))⟩

theorem direct {input is os body} (ok : header input = .ok (is,os,body)) :
    is.Nodup ∧ os.Nodup ∧ os ⊆ is := valid (by simp) ok

-- The ordinary declaration parsers receive complete names. Colons
-- left over on two adjacent tokens cannot qualify across a line break.
private def boundaries : List String → Bool
  | a :: b :: rest =>
    !(a == ":" && b == ":") && !(a == "where" && b == ";") &&
      (!b.startsWith "%" || a == ";") && boundaries (b::rest)
  | _ => true

private def parseWith (marks : String) (owner : Option String) (code : String) : Except String Unit :=
  if code.utf8ByteSize > maxBytes then .error "source too large"
  else if owner.any (!LFSyntax.identifier ·) then .error "invalid module name"
  else do
    let lines ← (LFSyntax.Layout.pieces code.data (ordinary := true)).mapM (tokens marks)
    let words := lines.flatten
    if !boundaries words then .error "invalid LF token boundary"
    else
      let (imports, opens, body) ← header words
      return ⟨owner,imports,opens,body⟩

def parse (owner : Option String) (code : String) : Except String Unit :=
  parseWith LFSyntax.Lexer.marks owner code

-- Proof terms can contain additive pairs. Keep angle brackets out of
-- the ordinary module grammar and use the same physical name checks.
def parseProof (owner : Option String) (code : String) : Except String Unit :=
  parseWith (LFSyntax.Lexer.marks ++ "<>") owner code

def read (owner : Option String) (path text : String) : Except String Unit := do
  if text.utf8ByteSize > maxBytes then throw "source too large"
  parse owner (← Literate.source path text)

-- Position i in the input array has module number i+1. Zero is reserved
-- for the entry, so an absent import cannot resolve to any supplied file.
private def index (stem : String) (files : List Unit) : Option (Std.HashMap String Nat) := do
  guard (files.length ≤ maxFiles)
  let mut ids := ({} : Std.HashMap String Nat).insert stem 0
  for f in files do
    let some n := f.owner | failure
    guard (LFSyntax.identifier n && !ids.contains n)
    ids := ids.insert n ids.size
  return ids

private def intern (ids : Std.HashMap String Nat) (f : Unit) : Revision.Header :=
  let number := fun s => ids.getD s 0
  ⟨f.imports.map number, f.opens.map number⟩

private def manifest (ids : Std.HashMap String Nat) (entry : Unit) (count : Nat) :
    Revision.Manifest := ⟨intern ids entry, 0, (List.range count).map fun i => (i+1,i)⟩

private def decode (ids : Std.HashMap String Nat) (units : Array Unit) : Revision.Parser :=
  fun _ i => units[i]?.map (intern ids)

def assemble (stem : String) (entry : Unit) (files : List Unit) : Option Source := do
  guard (entry.owner = none)
  let ids ← index stem files
  let units := files.toArray
  let order ← Revision.resolve (decode ids units) [] (manifest ids entry units.size)
  guard (order.length = units.size)
  let actual ← order.mapM fun row => units[row.2.text]?
  return ⟨actual,entry⟩

-- Transport ModuleGraph's exact dependency closure back to the files
-- used by the checker. Body.text is the slot of the complete source.
def Ordered (stem : String) (entry : Unit) (files : List Unit) (src : Source) : Prop :=
    src.entry = entry ∧ entry.owner = none ∧
    ∃ ids order, index stem files = some ids ∧
      let m := manifest ids entry files.length
      let parse := decode ids files.toArray
      let load := Revision.load parse [] m
      Revision.Ordered load m.entry order ∧ Revision.Parsed parse order ∧
      (∀ i, i ∈ Revision.names order ↔ Revision.Reach load m.entry i) ∧
      order.length = files.length ∧
      (order.mapM fun row => files[row.2.text]?) = some src.files

theorem ordered {stem entry files src} (ok : assemble stem entry files = some src) :
    Ordered stem entry files src := by
  simp [assemble,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨root,ids,hit,order,resolved,len,actual,project,rfl⟩ := ok
  obtain ⟨cert,parsed,_,all⟩ := Revision.resolved (by simp [Revision.Parsed]) resolved
  exact ⟨rfl,root,ids,order,hit,cert,parsed,all,len,project⟩

#print axioms ordered
#print axioms direct

private theorem perm_of_subset {xs ys : List Nat} (nd : xs.Nodup)
    (len : xs.length = ys.length) (sub : xs ⊆ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => simp [List.length_eq_zero_iff.mp len.symm]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have h : x ∈ ys := sub (by simp)
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨h,ih tail (by simp [List.length_erase_of_mem h,← len]) ?_⟩
    intro y hy
    have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
    exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hy]))

private theorem projected {α β : Type} {f : α → Option β} {xs : List α} {ys}
    (ok : xs.mapM f = some ys) : xs.filterMap f = ys := by
  induction xs generalizing ys with
  | nil => simpa using ok
  | cons x xs ih =>
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨b,hit,bs,rest,rfl⟩ := ok
    simp [hit,ih rest]

private theorem inventory (files : List Unit) :
    (List.range files.length).filterMap (fun i => files[i]?) = files := by
  induction files with
  | nil => rfl
  | cons x xs ih =>
    simp [List.range_succ_eq_map,List.filterMap_map,Function.comp_def,ih]

-- Manifest identifiers are successors of source slots. The distinct
-- identifiers and the length guard force every slot to occur once.
theorem Ordered.perm {stem entry files src} (h : Ordered stem entry files src) :
    src.files.Perm files := by
  obtain ⟨_,_,ids,order,_,cert,_,_,len,project⟩ := h
  have slots (row : Revision.File) (mem : row ∈ order) :
      row.1 = row.2.text + 1 ∧ row.2.text < files.length := by
    have hit := cert.source row mem
    simp [Revision.load,Option.bind_eq_some_iff] at hit
    obtain ⟨slot,lookup,_,_,body⟩ := hit
    obtain ⟨pre,post,eq,_⟩ := List.lookup_eq_some_iff.mp lookup
    have present : (row.1,slot) ∈ (manifest ids entry files.length).files := by simp [eq]
    simp [manifest] at present
    rw [← body]
    simp [present]
  have perm : (order.map fun row => row.2.text).Perm (List.range files.length) := by
    apply perm_of_subset _ (by simp [len])
    · intro i mem
      obtain ⟨row,hr,rfl⟩ := List.mem_map.mp mem
      exact List.mem_range.mpr (slots row hr).2
    · apply List.pairwise_map.mpr
      apply (List.pairwise_map.mp cert.unique).imp_of_mem
      intro a b ha hb ne eq
      exact ne ((slots a ha).1.trans ((congrArg Nat.succ eq).trans (slots b hb).1.symm))
  have full := perm.filterMap (fun i => files[i]?)
  rw [inventory,List.filterMap_map,Function.comp_def,projected project] at full
  exact full

#print axioms Ordered.perm

theorem parsed {owner code f} (ok : parse owner code = .ok f) :
    f.owner = owner ∧ f.imports.Nodup ∧ f.opens.Nodup ∧ f.opens ⊆ f.imports := by
  simp only [parse,parseWith,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  cases ok
  exact ⟨rfl,direct (by assumption)⟩

#print axioms parsed

-- A terminal case closes at the next declaration without closing a
-- member block. Continuations never create a sibling separator.
#guard (parse none "barrierLaw : 1 b : barrier. restored b =
  b => case b return restored of
    lowered => refl barrier lowered
    raised => refl barrier raised
%norm twice lowered : barrier").toOption.map Unit.tokens ==
  some ["barrierLaw",":","1","b",":","barrier",".","restored","b","=","b","=>","case","b",
    "return","restored","of","<arms>","lowered","=>","refl","barrier","lowered","<arm>",
    "raised","=>","refl","barrier","raised","<endcase>",";","%norm","twice","lowered",":","barrier",";"]
#guard (parse none "f : (t
  -> t) = λof x =>
    case of return
    m::of of # family
  m::red =>
    x
  m::blue => of").toOption.map Unit.tokens ==
  some ["f",":","(","t","->","t",")","=","λ","of","x","=>","case","of","return","m::of","of",
    "<arms>","m::red","=>","x","<arm>","m::blue","=>","of","<endcase>",";"]
#guard Id.run do
  let read := fun s => (parse none s).toOption.map Unit.tokens
  let head := "f x = case x of"
  let first := head ++ "\n    red => blue"
  let second := "blue => red"
  let good := read (first ++ "\n    " ++ second)
  return good.any (·.contains "<arm>") && (read head).isNone &&
    (read (first ++ "\n   " ++ second)).isNone &&
    [" ", "\n     ", " <arm> "].all (fun gap => read (first ++ gap ++ second) != good) &&
    read "of return = return of of\n  return of" ==
      some ["of","return","=","return","of","of","return","of",";"]

-- A qualified reference is an exact physical spelling. Prose, spaces,
-- comments and continuations may not join separate pieces of a name.
#guard (parse none "%synth use : m::a⊸m::a").toOption ==
    some ⟨none,[],[],["%synth","use",":","m::a","-o","m::a",";"]⟩
#guard (parse none "%synth use : m::a⊸m ::a").toOption.isNone
#guard (read none "caller.lno"
  "A caller\n\n> %import m\n> %open m\n> %synth use : m::t\n").toOption ==
    some ⟨none,["m"],["m"],["%synth","use",":","m::t",";"]⟩
#guard ["m ::x","m: :x","m:: x","m::\n  x","m :\n  :x","m:# gap\n  :x",
  "m::x::y","m::let","::x","m::"].all fun s => (parse none ("v : a = " ++ s)).toOption.isNone
#guard ["%open a","%open a\n%import a","%import a\n%import a","%import a\n%open a\n%open a",
  "%import ../a","%import a::b","%import a.b","%import a\n  %open a",
  "x : t\n%import a"].all fun s => (parse none s).toOption.isNone

-- Resolution returns each shared sibling once in import order.
#guard Id.run do
  let d : Unit := ⟨some "d",[],[],[]⟩
  let a : Unit := ⟨some "a",["d"],[],[]⟩
  let b : Unit := ⟨some "b",["d"],[],[]⟩
  let main : Unit := ⟨none,["a","b"],[],[]⟩
  let resolve := assemble "main" main
  return resolve [b,d,a] == some ⟨[d,a,b],main⟩ &&
    (resolve [a,b]).isNone && (resolve [a,b,d,d]).isNone &&
    (resolve [a,b,{d with imports := ["a"]}]).isNone &&
    (resolve [a,b,{d with imports := ["main"]}]).isNone &&
    (resolve [a,b,d,{d with owner := some "unused"}]).isNone

end No.EventText.ModuleSource

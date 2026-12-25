import EventText

/- Each eliminator binds the source declaration of its family.
   A constructor alone still has its ordinary DAG. -/
namespace No.EventText

private def used (h : Header) (g : Graph) :=
  let entries := (h.objects ++ h.extra g).toArray
  Std.HashSet.ofList (g.objects.filterMap fun i => entries[i]?.map Prod.fst)

def selected (h : Header) (g : Graph) :=
  let refs := used h g
  h.data.filter fun d => (Eliminators.Rule.simple :: indexedModes).any fun m =>
    refs.contains (d.operatorName m)

def CaseName (d : DataBlock) (name : Option String) :=
  ∃ m ∈ Eliminators.Rule.simple :: indexedModes, name = some (d.operatorName m)

theorem selected_iff {h g d} :
    d ∈ selected h g ↔ d ∈ h.data ∧
      ∃ i ∈ g.objects, CaseName d (((h.objects ++ h.extra g)[i]?).map Prod.fst) := by
  simp only [selected,List.mem_filter,List.any_eq_true,CaseName]
  simp [used]
  grind

-- Reachability is read from the actual DAG. Neither an unrelated
-- declaration nor another constructor in the same family suffices.
theorem case_used {h dag g d} (ok : readGraph h dag = some g) :
    d ∈ selected h g ↔ d ∈ h.data ∧
      ∃ i j, g.code j = some (.global i) ∧
        CaseName d (((h.objects ++ h.extra g)[i]?).map Prod.fst) := by
  simp only [selected_iff,read_global_iff ok]
  constructor
  · rintro ⟨mem,i,⟨j,hit⟩,name⟩
    exact ⟨mem,i,j,hit,name⟩
  · rintro ⟨mem,i,j,hit,name⟩
    exact ⟨mem,i,⟨j,hit⟩,name⟩

theorem ordinary_used {h dag g d i j} (ok : readGraph h dag = some g) (mem : d ∈ h.data)
    (hit : g.code j = some (.global i))
    (name : (h.objects[i]?).map Prod.fst = some (d.name ++ "_case")) :
    d ∈ selected h g := by
  obtain ⟨_,slot,_⟩ := Option.map_eq_some_iff.mp name
  refine (case_used ok).mpr ⟨mem,i,j,hit,.simple,by simp,?_⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp slot).choose]
  exact name

theorem projected_used {h dag g i p} (ok : readGraph h dag = some g)
    (hit : g.projection i = some p) : p.owner ∈ selected h g := by
  obtain ⟨code,mem,_,entry⟩ := read_projection ok hit
  refine (case_used ok).mpr ⟨mem,_,i,code,p.mode,?_,by rw [entry]; rfl⟩
  cases p.mode <;> simp [indexedModes]

-- Prefix syntax with fixed arities. Each token occupies one line.
-- Source identifiers cannot contain whitespace. Only global names and
-- de Bruijn indices survive, so alpha renaming leaves the bytes intact.
private abbrev Write := StateT String Option

private def emit (token : String) : Write Unit := do
  let s ← get
  -- The plan has at most 4096 words, each packing 31 bytes. Bound work
  -- even if a long global identifier occurs many times in a small tree.
  guard (s.utf8ByteSize + token.utf8ByteSize + 1 ≤ 4096 * 31)
  set (s ++ token ++ "\n")

private def ix : Index.Ix → Write Unit
  | .var i => emit s!"index {i}"
  | .lit n => emit s!"lit {n}"
  | .add x y => do emit "add"; ix x; ix y
  | .mul x y => do emit "mul"; ix x; ix y

private def grade : Kernel.Grade → String
  | .zero => "0"
  | .one => "1"
  | .many => "w"

-- The original unary encoding omits its argument count. Every
-- other arity carries the count on the same line as its tag.
private def motiveToken (tag : String) (arity : Nat) :=
  if arity = 1 then tag else s!"{tag} {arity}"

private def formBytes (atoms families : Array String) : Form → Write Unit
  | .atom i => do
    let some label := atoms[i]? | failure
    emit ("atom " ++ label)
  | .head i => do
    let some label := families[i]? | failure
    emit ("family " ++ label)
  | .bound i => emit s!"type {i}"
  | .motive i xs => do
    emit (motiveToken s!"motive {i}" xs.length)
    for x in xs do ix x
  | .all hidden b => do
    emit (if hidden then "implicit-type" else "all-type")
    formBytes atoms families b
  | .allMotive hidden n b => do
    emit (motiveToken (if hidden then "implicit-motive" else "all-motive") n)
    formBytes atoms families b
  | .implicitNat b => do emit "implicit-nat"; formBytes atoms families b
  | .natArg h x => do emit "nat-arg"; formBytes atoms families h; ix x
  | .tyArg h t => do emit "type-arg"; formBytes atoms families h; formBytes atoms families t
  | .arr named q a b => do
    emit ((if named then "pi " else "arrow ") ++ grade q)
    formBytes atoms families a
    formBytes atoms families b
  | .both a b => do emit "both"; formBytes atoms families a; formBytes atoms families b
  | .neg a => do emit "not"; formBytes atoms families a

private def declarations (h : Header) (ds : List DataBlock) : Write Unit := do
  let atoms := h.atoms.toArray
  let families := (h.families.map Prod.fst).toArray
  for d in ds do
    emit s!"data {d.name} {d.params.length} {d.ctors.length}"
    for param in d.params do
      emit (match param with | .nat => "nat" | .ty => "type")
    for (name,ty) in d.ctors do
      emit ("constructor " ++ name)
      formBytes atoms families ty

-- The manifest and the event checker must consult the same object
-- signature. Check this on selected cases before serializing the block.
private def registered (h : Header) (d : DataBlock) :=
  let label := d.name ++ "_case"
  h.objects.all fun e => decide (e.1 = label → e.2 = d.caseType)

-- The order in each constructor list fixes its ordinals. The family
-- kind and telescope determine the generated case product.
def manifest (h : Header) (g : Graph) : Option String := do
  let ds := selected h g
  if ds.isEmpty then return ""
  guard (ds.all (registered h))
  let (_,encoded) ← declarations h ds ""
  guard (!encoded.isEmpty)
  return encoded

def frame (dag payload : String) :=
  if payload.isEmpty then dag
  else s!"NO-LF-CASE-1\n{dag.utf8ByteSize}\n{dag}{payload.utf8ByteSize}\n{payload}"

theorem legacy {h g} (none : selected h g = []) (dag : String) :
    (manifest h g).map (frame dag) = some dag := by
  rw [manifest,none]
  rfl

theorem manifest_empty {h g bytes} (ok : manifest h g = some bytes) :
    bytes.isEmpty = true ↔ selected h g = [] := by
  unfold manifest at ok
  dsimp only at ok
  split at ok
  · rename_i empty
    cases ok
    exact ⟨fun _ => List.isEmpty_iff.mp empty,fun _ => rfl⟩
  · rename_i nonempty
    simp [Option.bind_eq_some_iff,guard] at ok
    have ne := ok.2.2
    have notNil : selected h g ≠ [] := fun e => nonempty (by rw [e]; rfl)
    simp [ne,notNil]

theorem declared_case {h g bytes d} {i : Nat} (ok : manifest h g = some bytes)
    (chosen : d ∈ selected h g)
    (hit : (h.objects[i]?).map Prod.fst = some (d.name ++ "_case")) :
    h.objects[i]? = some (d.name ++ "_case",d.caseType) := by
  unfold manifest at ok
  dsimp only at ok
  split at ok
  · rename_i empty
    rw [List.isEmpty_iff.mp empty] at chosen
    contradiction
  · simp [Option.bind_eq_some_iff,guard] at ok
    obtain ⟨⟨name,ty⟩,slot,rfl⟩ := Option.map_eq_some_iff.mp hit
    have all := ok.1 d chosen
    have same := of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_of_getElem? slot))
    rw [slot]
    exact congrArg some (Prod.ext rfl (same rfl))

#print axioms declared_case
#print axioms projected_used
#print axioms case_used
#print axioms manifest_empty
#print axioms selected_iff
#print axioms legacy
end No.EventText

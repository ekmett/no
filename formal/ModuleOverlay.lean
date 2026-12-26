import ModuleRevision

/- Flat sibling identities after path normalization. Source identifiers
   denote exact decoded text, as in ModuleGraph. Inspection precedes
   reading: a present but unreadable file still conflicts with its peer. -/
namespace No.Revision.Overlay

inductive Suffix where
  | plain | literate
  deriving DecidableEq, Repr

inductive Status where
  | missing | failed | present
  deriving DecidableEq, Repr

structure Candidate where
  disk : Status := .missing
  body : Option Source := none
  buffers : List (Option Source) := []

def Candidate.inspect (c : Candidate) : Status :=
  match c.buffers with
  | [] => c.disk
  | [_] => .present
  | _ => .failed

-- No sources from failed inspection or a duplicate buffer are used.
-- A unique open buffer replaces disk even when decoding it fails.
def Candidate.read (c : Candidate) : Option Source :=
  match c.buffers with
  | [] => if c.disk = .present then c.body else none
  | [b] => b
  | _ => none

structure Siblings where
  plain : Candidate := {}
  literate : Candidate := {}

inductive Problem where
  | missing | inspection | ambiguous
  deriving DecidableEq, Repr

def choose : Status → Status → Except Problem Suffix
  | .failed, _ | _, .failed => .error .inspection
  | .present, .present => .error .ambiguous
  | .missing, .missing => .error .missing
  | .present, .missing => .ok .plain
  | .missing, .present => .ok .literate

def Siblings.pick (s : Siblings) := choose s.plain.inspect s.literate.inspect

def Siblings.body (s : Siblings) : Suffix → Option Source
  | .plain => s.plain.read
  | .literate => s.literate.read

def Siblings.source (s : Siblings) := s.pick.toOption.bind s.body

-- A plain inspection error short-circuits the second probe. Otherwise
-- even a missing alternative matters. Only a unique owner is read.
structure Same (a b : Siblings) : Prop where
  plain : a.plain.inspect = b.plain.inspect
  literate : a.plain.inspect ≠ .failed → a.literate.inspect = b.literate.inspect
  body : ∀ k, a.pick = .ok k → a.body k = b.body k

private theorem Same.source {a b} (h : Same a b) : a.source = b.source := by
  have equal : a.pick = b.pick := by
    unfold Siblings.pick
    rw [← h.plain]
    by_cases fail : a.plain.inspect = .failed
    · simp [fail,choose]
    rw [h.literate fail]
  unfold Siblings.source
  rw [← equal]
  cases got : a.pick with
  | error => rfl
  | ok k => exact h.body k got

-- A finite domain and one pair of candidates per normalized stem.
-- Absent names decode to missing on both sides, even across snapshots
-- with different domains.
structure Workspace where
  stems : List Id
  candidates : Id → Siblings

def atStem (w : Workspace) (i : Id) : Siblings :=
  if i ∈ w.stems then w.candidates i else {}

def manifest (w : Workspace) (root : Id) (entry : Header) : Manifest :=
  ⟨entry,root,w.stems.filterMap fun i => (w.candidates i).source.map (i,·)⟩

private theorem lookup (w : Workspace) (i root entry) :
    (manifest w root entry).files.lookup i = (atStem w i).source := by
  obtain ⟨ids,s⟩ := w
  simp only [manifest,atStem]
  induction ids with
  | nil => rfl
  | cons j ids ih =>
    simp only [List.filterMap_cons]
    by_cases eq : i = j
    · subst j
      cases h : (s i).source <;> simp [h,ih]
      split <;> first | exact h | rfl
    have diff : (i == j) = false := by simp [eq]
    cases (s j).source <;> simp [List.lookup_cons,ih,eq,diff]

private def free (m : Manifest) (active : List Id) :=
  (m.files.map Prod.fst).filter fun i => active.all (i != ·)

private theorem descend (m : Manifest) (i active) :
    (free m active).filter (· != i) = free m (i::active) := by
  simp [free,List.filter_filter]

private theorem available (w : Workspace) (i active root entry) :
    i ∈ free (manifest w root entry) active ↔
      i ∉ active ∧ (atStem w i).source.isSome := by
  rw [← lookup w i root entry]
  rw [free,List.mem_filter,List.lookup_isSome_iff]
  simp only [List.all_eq_true,List.mem_map,bne_iff_ne,beq_iff_eq]
  grind

-- A demand is generated before any read at a fresh stem. In particular
-- no membership in the successful manifest is needed to observe it.
-- A later sibling depends on successful completion of the earlier
-- subtree, as witnessed by the original ordered visitor.
inductive Asked (parse : Parser) (m : Manifest) :
    List Id → List Id → List File → Id → Prop where
  | skip : i ∈ names done → Asked parse m active rest done j →
      Asked parse m active (i::rest) done j
  | here : i ∉ names done → i ∉ active → Asked parse m active (i::rest) done i
  | child : i ∉ names done → i ∉ active → load parse [] m i = some f →
      Asked parse m (i::active) f.header.imports done j →
      Asked parse m active (i::rest) done j
  | next : i ∉ names done → i ∉ active → load parse [] m i = some f →
      visit (load parse [] m) (free m (i::active)) f.header.imports done = some fs →
      Asked parse m active rest (fs ++ [(i,f)]) j →
      Asked parse m active (i::rest) done j

def Unchanged (parse : Parser) (root : Id) (entry : Header) (a b : Workspace) : Prop :=
  ∀ i, Asked parse (manifest a root entry) [root] entry.imports [] i →
    Same (atStem a i) (atStem b i)

variable {parse : Parser} {root : Id} {entry : Header} {a b : Workspace}

private theorem visit_same (ids active todo done)
    (shape : ids = free (manifest a root entry) active)
    (same : ∀ i, Asked parse (manifest a root entry) active todo done i →
      Same (atStem a i) (atStem b i)) :
    visit (load parse [] (manifest a root entry)) ids todo done =
      visit (load parse [] (manifest b root entry)) (free (manifest b root entry) active) todo done := by
  induction ids, todo, done using visit.induct generalizing active with
  | case1 => simp [visit]
  | case2 ids done i rest known ih =>
    rw [visit.eq_2,visit.eq_2,if_pos known,if_pos known]
    exact ih _ shape (fun _ ask => same _ (.skip known ask))
  | case3 ids done i rest pending member children siblings =>
    subst ids
    obtain ⟨fresh,live⟩ := (available ..).mp member
    have seen := (same i (.here pending fresh)).source
    have available' := (available b i active root entry).mpr ⟨fresh,seen ▸ live⟩
    have read : load parse [] (manifest b root entry) i =
        load parse [] (manifest a root entry) i := by simp only [load,lookup,seen]
    rw [visit.eq_2,visit.eq_2,if_neg pending,if_neg pending,dif_pos member,dif_pos available',read]
    cases hit : load parse [] (manifest a root entry) i with
    | none => rfl
    | some f =>
      have deps := children f (i::active) (descend ..)
        (fun _ ask => same _ (.child pending fresh hit ask))
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [deps,← descend]
      apply Option.bind_congr
      intro fs ok
      rw [descend] at ok
      have earlier := deps.trans ok
      apply siblings f fs active rfl
      intro j ask
      refine same _ (.next pending fresh hit ?_ ask)
      rw [← descend]
      exact earlier
  | case4 ids done i rest pending absent =>
    subst ids
    have missing : i ∉ free (manifest b root entry) active := by
      intro hb
      obtain ⟨fresh,live⟩ := (available ..).mp hb
      have seen := (same i (.here pending fresh)).source
      exact absent ((available ..).mpr ⟨fresh,seen.symm ▸ live⟩)
    rw [visit.eq_2,visit.eq_2,if_neg pending,if_neg pending,dif_neg absent,dif_neg missing]

-- The old workspace alone determines the reads. Its manifest can
-- omit a failing stem that becomes available in the new workspace.
theorem ordered (same : Unchanged parse root entry a b) {old}
    (cache : Parsed parse old) :
    resolve parse old (manifest b root entry) = resolve parse [] (manifest a root entry) := by
  rw [resolve_eq cache,resolve,resolve]
  symm
  simpa [manifest,free] using
    (visit_same (free (manifest a root entry) [root]) [root] entry.imports [] rfl same)

-- The entire imported snapshot and rebound entry scope agree. No
-- success of resolution or of the declaration checker is assumed.
theorem checked {α σ : Type} {c : Checker α σ} {mode budget s}
    (same : Unchanged parse root entry a b)
    (stable : mode ≠ .discovery) (old : Valid parse c mode budget s) :
    recheck parse c mode budget s (manifest b root entry) =
      cold parse c mode budget (manifest a root entry) := by
  rw [recheck_eq stable old]
  unfold cold
  rw [ordered same (old:=[]) (by simp [Parsed])]
  rfl

#print axioms ordered
#print axioms checked

-- A failing first import imposes no condition on later siblings.
example {i} (rest : List Id) (same : Same (atStem a i) (atStem b i))
    (failed : (atStem a i).source = none) :
    Unchanged parse root ⟨i::rest,[]⟩ a b := by
  intro j ask
  cases ask with
  | skip done => simp [names] at done
  | here => exact same
  | child _ _ hit | next _ _ hit => simp [load,lookup,failed] at hit

-- An open replacement supplies the shared leaf despite a disk error.
-- An unreadable alternative still blocks that choice. An open buffer
-- with failed decoding cannot fall back to a readable disk file.
#guard Id.run do
  let parse : Parser := fun _ src => some ⟨if src = 0 then [] else [src],[]⟩
  let leaf : Siblings := { plain := { disk := .failed, buffers := [some 0] } }
  let .error .ambiguous := ({ leaf with literate := { disk := .present } }).pick | return false
  let .error .inspection := ({ leaf with literate := { disk := .failed } }).pick | return false
  let parent : Siblings := { literate := { disk := .present, body := some 1 } }
  let test := fun (file : Siblings) =>
    let w : Workspace := ⟨[1,2,3],fun i => if i = 1 then file else parent⟩
    resolve parse [] (manifest w 9 ⟨[2,3],[]⟩)
  let some files := test leaf | return false
  return names files == [1,2,3] &&
    (test {}).isNone &&
    (test { plain := { disk := .present, body := some 0, buffers := [none] } }).isNone &&
    (test { plain := { buffers := [some 0,some 0] } }).isNone &&
    (test { plain := { buffers := [some 2] } }).isNone

end No.Revision.Overlay

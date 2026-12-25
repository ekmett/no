import RevisionIndex
import RecordBytes

/- Revisions are indexed by original declaration, not by gate order or
   an affine representative. The numeric overlay and the delayed token
   updates describe two disjoint kinds of edits to an immutable prior. -/
namespace No.TapeRevision
open Record RecordLimbs

structure Word where
  token : String
  digits : Words

abbrev Bank := Nat → Option Word
abbrev Edits := List (Nat × Word)
abbrev Data := Nat → Option Words

def contents (bank : Bank) : Data := fun i => (bank i).map Word.digits

-- A nonempty spelling can only be reused after a successful parse.
def Checked (n : Nat) (w : Word) :=
  Fits n w.digits ∧ (w.token ≠ "" → parse n w.token = some w.digits)

theorem same_spelling {n : Nat} {a b : Word} (old : Checked n a) (now : Checked n b)
    (sent : b.token ≠ "") (same : a.token = b.token) : a.digits = b.digits := by
  have prior := old.2 (same.symm ▸ sent)
  rw [same] at prior
  exact Option.some.inj (prior.symm.trans (now.2 sent))

def changed (old : Bank) (entry : Nat × Word) :=
  decide (contents old entry.1 ≠ some entry.2.digits)

def edits (width : Nat) (old : Bank) (xs : Edits) :=
  Index.build width (xs.filter (changed old))

def next (old : Bank) (xs : Edits) : Bank := fun i =>
  (xs.lookup i).orElse (fun _ => old i)

def borrow (old : Bank) (p : Index Word) : Data := fun i =>
  ((p.read i).map Word.digits).orElse (fun _ => contents old i)

-- A spelling-only proposal updates the prior token without installing
-- any replacement limbs. No field projection consults the new spelling.
def publish (width : Nat) (old : Bank) (xs : Edits) : Bank := fun i =>
  match (xs.filter fun a => !(changed old a)).lookup i with
  | some w => (old i).map fun prior => {prior with token := w.token}
  | none => ((edits width old xs).read i).orElse (fun _ => old i)

structure Valid (width : Nat) (xs : Edits) : Prop where
  fits : width < 65535
  inside : ∀ i ∈ xs.map Prod.fst, i < width
  unique : (xs.map Prod.fst).Nodup

private theorem absent {xs : Edits} {i : Nat} (missing : i ∉ xs.map Prod.fst) :
    xs.lookup i = none := by
  cases hit : xs.lookup i with
  | none => rfl
  | some w =>
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    simp [eq] at missing

private theorem filtered {xs : Edits} (fresh : (xs.map Prod.fst).Nodup)
    (keep : Nat × Word → Bool) (i : Nat) :
    (xs.filter keep).lookup i = (xs.lookup i).filter fun w => keep (i,w) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨k,w⟩ := a
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp fresh
    by_cases same : k = i
    · subst k
      cases chosen : keep (i,w) <;>
        simp [chosen,ih tail,absent miss,Option.filter]
    · cases chosen : keep (k,w) <;>
        simp [chosen,ih tail,beq_eq_false_iff_ne.mpr (Ne.symm same),List.lookup_cons]

variable {width : Nat} {xs : Edits}

theorem Valid.lookup (ok : Valid width xs) (old : Bank) (i : Nat) :
    (edits width old xs).read i =
      (xs.lookup i).filter fun w => changed old (i,w) := by
  have sub : ((xs.filter (changed old)).map Prod.fst).Sublist (xs.map Prod.fst) :=
    List.filter_sublist.map _
  exact (Index.read_build ok.fits (fun _ h => ok.inside _ (sub.subset h))
    (ok.unique.sublist sub) i).trans (filtered ok.unique (changed old) i)

theorem Valid.overlay (ok : Valid width xs) (old : Bank) (i : Nat) :
    publish width old xs i = next old xs i ∧
    borrow old (edits width old xs) i = contents (next old xs) i ∧
    ((edits width old xs).read i = none ↔ contents old i = contents (next old xs) i) := by
  unfold publish borrow
  rw [ok.lookup old,filtered ok.unique]
  cases get : xs.lookup i with
  | none => simp [next,contents,get]
  | some w =>
    by_cases same : contents old i = some w.digits
    · obtain ⟨prev,prior,equal⟩ := Option.map_eq_some_iff.mp same
      simp [next,changed,contents,get,prior,equal,Option.filter]
    · have read : contents (next old xs) i = some w.digits := by simp [contents,next,get]
      simp [next,changed,get,same,Option.filter,read]

theorem Valid.borrow (ok : Valid width xs) (old : Bank) :
    TapeRevision.borrow old (edits width old xs) = contents (next old xs) :=
  funext fun i => (ok.overlay old i).2.1

theorem Valid.publish (ok : Valid width xs) (old : Bank) :
    TapeRevision.publish width old xs = next old xs :=
  funext fun i => (ok.overlay old i).1

#print axioms same_spelling
#print axioms Valid.lookup
#print axioms Valid.overlay
end No.TapeRevision

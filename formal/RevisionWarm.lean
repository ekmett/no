import RevisionWords

/- Words in the Rust arena have separate spellings and one contiguous
   limb buffer. A warm revision reads the sparse buffer at its own slots
   and updates the corresponding prior slots without changing addresses. -/
namespace No.TapeRevision
open RecordLimbs

def arena (t : Index Word) := (t.entries.toList.map Word.digits).flatten.toArray

def block (n : Nat) (t : Index Word) (i : Nat) :=
  if t.slot i = 65535 then none else some (Scratch.slice n (arena t) (t.slot i))

def Uniform (n : Nat) (xs : Edits) := ∀ e ∈ xs, e.2.digits.length = n

private theorem storage (width : Nat) (xs : Edits) :
    (Index.build width xs).entries.toList = xs.reverse.map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; simp [Index.build,Index.put,ih]

private theorem at_slice {n : Nat} {ws : List Word} {w : Word} {i : Nat}
    (same : ∀ a ∈ ws, a.digits.length = n) (hit : ws[i]? = some w) :
    Scratch.slice n (ws.map Word.digits).flatten.toArray i = w.digits := by
  induction ws generalizing i with
  | nil => contradiction
  | cons a ws ih =>
    obtain ⟨size,rest⟩ := List.forall_mem_cons.mp same
    cases i with
    | zero =>
      cases Option.some.inj hit
      simp [Scratch.slice,←size]
    | succ i =>
      have next := ih rest (i:=i) hit
      simp [Scratch.slice,Nat.succ_mul] at next ⊢
      rw [Nat.add_comm (i*n) n,←List.drop_drop,←size,List.drop_left,size]
      exact next

variable {width n : Nat} {prior xs : Edits}

theorem Valid.block (ok : Valid width xs) (fit : Uniform n xs) (i) :
    TapeRevision.block n (Index.build width xs) i = contents (Index.build width xs).read i := by
  let p := Index.build width xs
  have off : p.slot i = 65535 ↔ p.read i = none := Index.absent_iff ok.fits ok.inside ok.unique _
  change TapeRevision.block n p i = (p.read i).map Word.digits
  cases hit : p.read i with
  | none => rw [TapeRevision.block,if_pos (off.mpr hit)]; rfl
  | some w =>
    rw [TapeRevision.block,if_neg (fun h => by cases (off.mp h).symm.trans hit)]
    have slot : p.entries.toList[p.slot i]? = some w := by
      rw [Array.getElem?_toList]
      exact hit
    have equal : ∀ a ∈ p.entries.toList, a.digits.length = n := by
      unfold p
      rw [storage,List.forall_mem_map]
      exact fun a mem => fit a (List.mem_reverse.mp mem)
    exact congrArg some (at_slice equal slot)

private theorem member {i w} (found : xs.lookup i = some w) : (i,w) ∈ xs := by
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp found
  simp [eq]

def refreshed (width : Nat) (prior xs : Edits) :=
  let read := publish width (Index.build width prior).read xs
  prior.map fun (i,w) => (i,(read i).getD w)

private theorem refreshed_keys :
    (refreshed width prior xs).map Prod.fst = prior.map Prod.fst := by
  simp [refreshed,List.map_map,Function.comp_def]

private theorem remapped (f : Nat → Word → Word) (i : Nat) :
    (prior.map fun (j,w) => (j,f j w)).lookup i = (prior.lookup i).map (f i) := by
  induction prior with
  | nil => rfl
  | cons a prior ih =>
    obtain ⟨j,w⟩ := a
    by_cases same : i = j
    · subst j; simp
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr same,ih]

-- The source and destination orders are independent. In particular a
-- computed cut may precede the inputs that changed it in one arena.
theorem warm (old : Valid width prior) (ok : Valid width xs)
    (fit : Uniform n prior) (sized : Uniform n xs)
    (covered : xs.map Prod.fst ⊆ prior.map Prod.fst) :
    let original := Index.build width prior
    let sparse := edits width original.read xs
    let post := Index.build width (refreshed width prior xs)
    post.slots = original.slots ∧ post.read = next original.read xs ∧
    ∀ i, block n post i = (block n sparse i).orElse (fun _ => block n original i) := by
  intro original sparse post
  have original_at (i) : original.read i = prior.lookup i :=
    Index.read_build old.fits old.inside old.unique _
  have valid : Valid width (refreshed width prior xs) :=
    ⟨old.fits,by rw [refreshed_keys]; exact old.inside,by rw [refreshed_keys]; exact old.unique⟩
  have committed : post.read = next original.read xs := by
    funext i
    unfold post
    rw [Index.read_build valid.fits valid.inside valid.unique,refreshed,ok.publish,
      remapped (fun j w => (next original.read xs j).getD w)]
    simp only [next,←original_at]
    cases a : xs.lookup i with
    | none => cases original.read i <;> simp
    | some w =>
      have mem : i ∈ prior.map Prod.fst := covered (List.mem_map_of_mem (member a))
      cases hit : original.read i with
      | some v => simp
      | none =>
        rw [original_at] at hit
        obtain ⟨⟨j,w⟩,found,rfl⟩ := List.mem_map.mp mem
        have bad := List.lookup_eq_none_iff.mp hit _ found
        simp at bad
  have all : Uniform n (refreshed width prior xs) := by
    unfold Uniform refreshed
    rw [List.forall_mem_map,ok.publish]
    rintro ⟨i,w⟩ mem
    change ((next original.read xs i).getD w).digits.length = n
    rw [next,original_at]
    cases hit : xs.lookup i with
    | none =>
      cases priorHit : prior.lookup i with
      | none => exact fit _ mem
      | some a => exact fit _ (member priorHit)
    | some a => exact sized _ (member hit)
  refine ⟨(Index.remap (width:=width) prior (fun i w => (publish width original.read xs i).getD w)).1,
    committed,?_⟩
  intro i
  let updates := xs.filter (changed original.read)
  have sub : (updates.map Prod.fst).Sublist (xs.map Prod.fst) := List.filter_sublist.map _
  have fresh : Valid width updates :=
    ⟨ok.fits,fun _ mem => ok.inside _ (sub.subset mem),ok.unique.sublist sub⟩
  have subset : Uniform n updates := fun _ mem => sized _ (List.mem_filter.mp mem).1
  have fromSparse : block n sparse i = contents sparse.read i := fresh.block subset i
  have fromPost : block n post i = contents post.read i := valid.block all i
  rw [fromPost,committed,old.block fit,fromSparse]
  exact (congrFun (ok.borrow original.read) i).symm

#print axioms Valid.block
#print axioms warm
end No.TapeRevision

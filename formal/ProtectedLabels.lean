import ProtectedStages

/- Root prefix dependence and finite mixtures over public oracle tables.
   The public index is sampled first and may itself be released. -/
namespace No.ProtectedSelection
open NativeProjection (Selection)
open SaltedBatch (Word Site Tag Parents Key Schedule)
open ProtectedBatch (schedule)
open LinkedComplete (Field)
noncomputable section
set_option exponentiation.threshold 520

def labelRoot (s : Schedule) (labels : Site → Word) (node : Parents) (t : Tag) :=
  Merkle.root ⟨fun p => labels (t,p.1),node t⟩
    (Merkle.Batch.segment (fun _ => ((0 : Word), ([] : Encoding.Bytes))) 0 (s.height t))

theorem root_order (l g : Nat) (labels : Site → Word) (node : Parents) :
    let root := labelRoot (schedule l g) labels node
    (schedule l g).roots labels node =
      [root ⟨0,0⟩,root ⟨1,0⟩,root ⟨1,1⟩,root ⟨2,0⟩,root ⟨2,1⟩] := rfl

theorem root_eq {s : Schedule} {labels other : Site → Word} (node : Parents) (t : Tag)
    (same : ∀ i < 2^s.height t, labels (t,i) = other (t,i)) :
    labelRoot s labels node t = labelRoot s other node t := by
  let subtree := fun (lab : Site → Word) start h =>
    Merkle.root ⟨fun p => lab (t,p.1),node t⟩
      (Merkle.Batch.segment (fun _ => ((0 : Word), ([] : Encoding.Bytes))) start h)
  suffices ∀ start h, start + 2^h ≤ 2^s.height t →
      subtree labels start h = subtree other start h from this 0 _ (by simp)
  intro start h lim
  induction h generalizing start with
  | zero => exact same start (by omega)
  | succ h ih =>
    rw [Nat.pow_succ] at lim
    have eq := congr (congrArg (node t) (ih start (by omega))) (ih (start+2^h) (by omega))
    exact eq

variable {P : Record.Plan} {A W : Type} {l g n : Nat}
    (r : Rows.Witness (MaskedSound.layout P)) (valid : RetainedRecord.Valid P)
    (p : Protocol P A l g n)

-- Changing a later occupied-site label cannot influence an earlier
-- challenge. The two prefix lengths are one and three trees.
theorem first {labels other : Site → Word} (node : Parents)
    (same : ∀ i < 2^(g+2), labels (⟨0,0⟩,i) = other (⟨0,0⟩,i)) :
    p.field (((schedule l g).roots labels node)[0]?.getD 0) =
      p.field (((schedule l g).roots other node)[0]?.getD 0) :=
  congrArg p.field (root_eq (s:=schedule l g) node ⟨0,0⟩ same)

theorem native {labels other : Site → Word} (node : Parents) (sel : Selection)
    (same : ∀ t : Tag, t.stage < 2 → ∀ i < 2^(schedule l g).height t,
      labels (t,i) = other (t,i)) :
    let pick := fun zs =>
      let rs := (schedule l g).roots zs node
      p.outside sel (rs[0]?.getD 0) (rs[1]?.getD 0) (rs[2]?.getD 0)
    pick labels = pick other := by
  have h (t : Tag) (lt : t.stage < 2) := root_eq (s:=schedule l g) node t (same t lt)
  exact congr (congr (congrArg (p.outside sel) (h ⟨0,0⟩ (by decide)))
    (h ⟨1,0⟩ (by decide))) (h ⟨1,1⟩ (by decide))

-- The public table may select both the protocol functions and the
-- background and node oracles. It is sampled independently of the
-- occupied labels, salts and arithmetic coins. Repeated entries are
-- allowed and represent the corresponding multiplicities.
theorem tables (checked : Record.check (Compare.compile P) r.inputs = true)
    (tables : List W) (live : 0 < tables.length)
    (protocol : W → Protocol P A l g n) (background : W → Key → Word) (node : W → Parents) :
    let real := fun w => ((protocol w).real r valid (background w) (node w)).map (w,·)
    let model := fun w => ((protocol w).model (background w) (node w)).map (w,·)
    0 < (DependentMixture.mix tables real).length ∧
    0 < (DependentMixture.mix tables model).length ∧
    LateMask.Close 1 (Protocol.cost n) (DependentMixture.mix tables real)
      (DependentMixture.mix tables model) := by
  intro real model
  have law (w) := (protocol w).joint r valid (background w) (node w) checked
  have pos (w) (_ : w ∈ tables) :
      0 < (real w).length ∧ 0 < (model w).length := by
    simp only [real,model,List.length_map]
    exact ⟨(law w).1,(law w).2.1⟩
  exact ⟨DependentMixture.positive live (fun w hw => (pos w hw).1),
    DependentMixture.positive live (fun w hw => (pos w hw).2),
    DependentMixture.combine _ _ _ pos (fun w _ => (law w).2.2.map (w,·))⟩

end
#print axioms first
#print axioms native
#print axioms tables
end No.ProtectedSelection

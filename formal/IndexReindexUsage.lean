import IndexReindex
import CaseResource
import GradedSubstitution

/- Natural substitution changes an index into a whole computation.
A lexical variable counts binders of its own sort, while a linear
read counts all intervening quantity-one binders on the shared tape. -/
namespace No.Index
open Kernel (Grade)
open Usage (Flow)
open Quantitative (lookup linear scope arg)
open Quantitative.Substitution (Action Moves)

-- Locate the variable in the full telescope, including other sorts.
-- An out-of-range variable stays out of range after this translation.
private def position (want : Kind) : Grades → Nat → Nat
  | [], _ => 0
  | (k,_)::gs, i =>
    if k = want ∧ i = 0 then 0
    else position want gs (if k = want then i-1 else i) + 1

private theorem locate (w : Kind) (gs : Grades) (i n : Nat) :
    use w gs i n =
      match (gs.map Prod.snd)[position w gs i]? with
      | some .one => .read (n + ((gs.map Prod.snd).take (position w gs i)).countP linear)
      | some .many => .skip
      | _ => .blocked := by
  induction gs generalizing n i with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨k,q⟩ := g
    by_cases hit : k = w ∧ i = 0
    · cases q <;> simp [use,position,hit]
    · cases q <;> simp [use,position,hit,ih,linear,Nat.add_assoc,Nat.add_comm 1]

private theorem lookup_eq (w gs i) :
    use w gs i 0 = lookup (gs.map Prod.snd) (position w gs i) := by
  simp only [locate,lookup,Nat.zero_add]
  rfl

private def cross (k w : Kind) (i : Nat) := if k = w then i+1 else i

private theorem crossed (k w : Kind) (gs : Grades) (q : Grade) (i : Nat) :
    use w ((k,q)::gs) (cross k w i) 0 =
      lookup (q :: gs.map Prod.snd) (position w gs i + 1) := by
  by_cases h : k = w <;> simp [lookup_eq,position,cross,h]

private theorem fresh (w gs q) :
    use w ((w,q)::gs) 0 0 = lookup (q :: gs.map Prod.snd) 0 := by
  simp [lookup_eq,position]

private theorem across {gs m w i f g q} (k) (old : Moves m (use w gs i 0) f)
    (wk : Moves (Quantitative.Substitution.extend q) f g) :
    Moves (m.under q) (use w ((k,q)::gs) (cross k w i) 0) g := by
  rw [crossed]
  rw [lookup_eq] at old
  exact old.tail wk

private theorem use_weaken (gs k q w i) :
    Moves (Quantitative.Substitution.extend q) (use w gs i 0)
      (use w ((k,q)::gs) (cross k w i) 0) := by
  rw [crossed,lookup_eq]
  exact Quantitative.Substitution.shift_lookup _ _ _

private theorem Ix.weaken_use (gs k q) (x : Ix) :
    Moves (Quantitative.Substitution.extend q) (x.flow gs)
      ((if k = Kind.index then shift x else x).flow ((k,q)::gs)) := by
  induction x with
  | var i =>
    by_cases eq : k = Kind.index <;>
      simpa [cross,eq,shift,replace,Ix.flow] using use_weaken gs k q .index i
  | lit => split <;> exact Moves.skip _
  | add _ _ l r | mul _ _ l r =>
    by_cases h : k = Kind.index <;> simp [h] at l r ⊢ <;> exact l.seq r

private structure Agreement (gs ds : Grades) (σ : Nat → Ix) (m : Action) : Prop where
  index : ∀ i, Moves m (use .index gs i 0) ((σ i).flow ds)
  proof : ∀ i, Moves m (use .proof gs i 0) (use .proof ds i 0)

private theorem Agreement.under {gs ds σ m} (ok : Agreement gs ds σ m) (k q) :
    Agreement ((k,q)::gs) ((k,q)::ds) (if k = .index then lift σ else σ) (m.under q) := by
  constructor
  · by_cases eq : k = Kind.index
    · subst k
      rintro (_|i)
      · simp only [if_true,lift,Ix.flow,fresh]
        exact Quantitative.Substitution.head m
      · exact across .index (ok.index i) (Ix.weaken_use ds .index q (σ i))
    · intro i
      have h := across k (ok.index i) (Ix.weaken_use ds k q (σ i))
      simp [eq,cross] at h
      rw [if_neg eq]
      exact h
  · by_cases eq : k = Kind.proof
    · subst k
      rintro (_|i)
      · rw [fresh,fresh]
        exact Quantitative.Substitution.head m
      · exact across .proof (ok.proof i) (use_weaken ds .proof q .proof i)
    · intro i
      have h := across k (ok.proof i) (use_weaken ds k q .proof i)
      simp [eq,cross] at h
      exact h

private theorem Agreement.ix {gs ds σ m} (ok : Agreement gs ds σ m) (x : Ix) :
    Moves m (x.flow gs) ((replace σ x).flow ds) := by
  induction x with
  | var i => exact ok.index i
  | lit => exact Moves.skip _
  | add _ _ l r | mul _ _ l r => exact l.seq r

private theorem Agreement.moves {gs ds σ m} (ok : Agreement gs ds σ m) (e : Proof) :
    Moves m (e.flow gs) ((e.reindex σ).flow ds) := by
  induction e generalizing gs ds σ m with
  | localVar i => exact ok.proof i
  | base | decide => exact Moves.skip _
  | natural x => exact ok.ix x
  | lam q _ ih => exact Moves.scope (ih (ok.under .proof q))
  | intro q _ ih => exact Moves.scope (ih (ok.under .index q))
  | introTy _ ih => exact ih (ok.under .typeVar .zero)
  | introMotive _ ih => exact ih (ok.under .motive .zero)
  | atTy _ _ _ ih | atMotive _ _ _ _ ih =>
    simp only [Proof.reindex,Proof.adjust_flow,Proof.flow]
    exact ih ok
  | app q _ _ _ l r => exact (l ok).seq ((r ok).arg q)
  | atNat q _ _ x ih =>
    simp only [Proof.reindex,Proof.adjust_flow,Proof.flow]
    exact (ih ok).seq ((ok.ix x).arg q)
  | pair _ _ l r => exact (l ok).alt (r ok)
  | fst _ _ ih | snd _ _ ih | convert _ _ ih | double _ ih | cancel _ ih
  | inl _ ih | inr _ ih => exact ih ok
  | cases _ _ _ _ _ s l r => exact (s ok).seq ((l ok).alt (r ok))
  | counter q x _ ih => exact ((ok.ix x).arg q).seq (ih ok)
  | unpack _ _ _ _ l r | cut _ _ _ l r => exact (l ok).seq (r ok)

private theorem replace_agrees {gs q x z} (u : Footprint.Uses (arg q (Ix.flow gs x)) z) :
    Agreement ((.index,q)::gs) gs (Core.cons x Ix.var) (Quantitative.Substitution.replace z q) := by
  constructor
  · rintro (_|i)
    · rw [fresh]
      exact Quantitative.Substitution.replace_head u
    · change Moves _ (use .index _ (cross .index .index i) 0) (use .index gs i 0)
      rw [crossed,lookup_eq]
      exact Quantitative.Substitution.replace_tail _ _ _ _
  · intro i
    change Moves _ (use .proof _ (cross .index .proof i) 0) _
    rw [crossed,lookup_eq]
    exact Quantitative.Substitution.replace_tail _ _ _ _

/-- A successful mixed natural beta redex has the same residual after
    substitution. The proof needs no assumption about unused slots. -/
theorem Proof.reindex_flow (gs : Grades) (q : Grade) (e : Proof) (x : Ix) :
    Usage.Simulates (.seq (scope q (e.flow ((.index,q)::gs))) (arg q (x.flow gs)))
      ((e.reindex (Core.cons x Ix.var)).flow gs) := by
  intro b r ok
  obtain ⟨_,used,_⟩ := Footprint.extract ok
  obtain ⟨_,u,pay⟩ := Quantitative.Substitution.redex used
  exact used.replay (pay ((replace_agrees u).moves e)) ok

#print axioms Proof.reindex_flow

end No.Index

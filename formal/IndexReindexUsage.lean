import IndexSupply
import CaseResource
import GradedSubstitution

/- A substitution replaces an index or object by a whole computation.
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

-- Lifting an object substitution requires weakening its argument.
-- Prove the common traversal first for renamings, where a lifted
-- object variable is still a variable, then for both substitutions.
private inductive Mode where
  | renaming | substitution

private inductive Opening : Mode → Type where
  | rename (ρ : Renaming) : Opening .renaming
  | index (σ : Nat → Ix) : Opening .substitution
  | proof (slot : Nat) (x : Proof) : Opening .substitution

private def Opening.ix : Opening mode → Ix → Ix
  | .rename ρ => ρ.ix
  | .index σ => replace σ
  | .proof .. => id

private def Opening.act : Opening mode → Proof → Proof
  | .rename ρ => Proof.rename ρ
  | .index σ => Proof.reindex σ
  | .proof slot x => fun e => e.supply slot x

private def Opening.under (k : Kind) : Opening mode → Opening mode
  | .rename ρ => .rename (ρ.under k)
  | .index σ => .index (if k = .index then lift σ else σ)
  | .proof slot x => .proof (cross k .proof slot) (x.push k)

private def Opening.Weakens (o : Opening mode) : Prop :=
  ∀ gs k q i, Moves (Quantitative.Substitution.extend q) ((o.act (.localVar i)).flow gs)
    (((o.under k).act (.localVar (cross k .proof i))).flow ((k,q)::gs))

private structure Agreement (gs ds : Grades) (o : Opening mode) (m : Action) : Prop where
  index : ∀ i, Moves m (use .index gs i 0) ((o.ix (.var i)).flow ds)
  proof : ∀ i, Moves m (use .proof gs i 0) ((o.act (.localVar i)).flow ds)

-- Crossing a binder of another sort changes only the linear rank.
-- For the same sort, preserve the new head and shift every older use.
private theorem lift_uses {gs ds : Grades} {w k q m} {before after : Nat → Flow}
    (old : ∀ i, Moves m (use w gs i 0) (before i))
    (new : k = w → after 0 = use w ((k,q)::ds) 0 0)
    (tail : ∀ i, Moves (Quantitative.Substitution.extend q) (before i) (after (cross k w i))) :
    ∀ i, Moves (m.under q) (use w ((k,q)::gs) i 0) (after i) := by
  have move i := across k (old i) (tail i)
  by_cases same : k = w
  · subst k
    rintro (_|i)
    · rw [new rfl,fresh,fresh]
      exact Quantitative.Substitution.head m
    · simpa only [cross,if_pos rfl] using move i
  · simpa only [cross,if_neg same] using move

private theorem Agreement.under {gs ds m} {o : Opening mode} (ok : Agreement gs ds o m)
    (wk : o.Weakens) (k q) :
    Agreement ((k,q)::gs) ((k,q)::ds) (o.under k) (m.under q) := by
  constructor
  · refine lift_uses (ds:=ds) ok.index ?_ ?_
    · rintro rfl
      cases o <;> rfl
    · intro i
      have shiftVar : (o.under k).ix (.var (cross k .index i)) =
          (if k = .index then shift (o.ix (.var i)) else o.ix (.var i)) := by
        cases o <;> cases k <;> rfl
      rw [shiftVar]
      exact Ix.weaken_use ds k q _
  · refine lift_uses (ds:=ds) ok.proof ?_ (wk ds k q)
    rintro rfl
    cases o <;> simp [Opening.under,Opening.act,cross,Proof.reindex,Proof.supply,Proof.rename,
      Renaming.under,Core.liftIndex,Proof.flow]

private theorem Agreement.ix {gs ds m} {o : Opening mode} (ok : Agreement gs ds o m) (x : Ix) :
    Moves m (x.flow gs) ((o.ix x).flow ds) := by
  induction x with
  | var i => exact ok.index i
  | lit => cases o <;> exact Moves.skip _
  | add _ _ l r | mul _ _ l r => cases o <;> exact l.seq r

private theorem Agreement.moves {gs ds m} {o : Opening mode} (ok : Agreement gs ds o m)
    (wk : ∀ a : Opening mode, a.Weakens) (e : Proof) :
    Moves m (e.flow gs) ((o.act e).flow ds) := by
  induction e generalizing gs ds o m with
  | localVar i => exact ok.proof i
  | base | decide => cases o <;> exact Moves.skip _
  | natural x => cases o <;> exact ok.ix x
  | lam q _ ih => cases o <;> exact Moves.scope (ih (ok.under (wk _) .proof q))
  | intro q _ ih => cases o <;> exact Moves.scope (ih (ok.under (wk _) .index q))
  | introTy _ ih => cases o <;> exact ih (ok.under (wk _) .typeVar .zero)
  | introMotive _ ih => cases o <;> exact ih (ok.under (wk _) .motive .zero)
  | atTy _ _ _ ih | atMotive _ _ _ _ ih =>
    cases o <;> simp only [Opening.act,Proof.rename,Proof.reindex,Proof.supply,Proof.adjust_flow,Proof.flow] <;>
      exact ih ok
  | app q _ _ _ l r => cases o <;> exact (l ok).seq ((r ok).arg q)
  | atNat q _ _ x ih =>
    cases o <;> simp only [Opening.act,Proof.rename,Proof.reindex,Proof.supply,Proof.adjust_flow,Proof.flow] <;>
      exact (ih ok).seq ((ok.ix x).arg q)
  | pair _ _ l r => cases o <;> exact (l ok).alt (r ok)
  | fst _ _ ih | snd _ _ ih | convert _ _ ih | double _ ih | cancel _ ih
  | inl _ ih | inr _ ih => cases o <;> exact ih ok
  | cases _ _ _ _ _ s l r => cases o <;> exact (s ok).seq ((l ok).alt (r ok))
  | counter q x _ ih => cases o <;> exact ((ok.ix x).arg q).seq (ih ok)
  | unpack _ _ _ _ l r | cut _ _ _ l r => cases o <;> exact (l ok).seq (r ok)

-- A movement for every variable of both runtime sorts lifts to any
-- proof using the same renaming, including beneath mixed binders.
theorem Proof.rename_flow {gs ds m} (ρ : Renaming)
    (indices : ∀ i, Moves m (use .index gs i 0) (use .index ds (ρ .index i) 0))
    (objects : ∀ i, Moves m (use .proof gs i 0) (use .proof ds (ρ .proof i) 0))
    (x : Proof) : Moves m (x.flow gs) ((x.rename ρ).flow ds) := by
  have ok : Agreement gs ds (.rename ρ) m := ⟨indices,objects⟩
  refine ok.moves ?_ x
  rintro ⟨σ⟩ ks w r i
  cases w <;> exact use_weaken ks _ r .proof (σ .proof i)

private theorem Proof.push_flow (gs k q) (x : Proof) :
    Moves (Quantitative.Substitution.extend q) (x.flow gs) ((x.push k).flow ((k,q)::gs)) := by
  refine Proof.rename_flow (.insert k) ?_ ?_ x
  all_goals intro i; cases k <;> exact use_weaken gs _ q _ i

#print axioms Proof.rename_flow

theorem Proof.push_empty {gs x} (ok : Footprint.Uses (Proof.flow gs x) Footprint.zero) (k q) :
    Footprint.Uses ((x.push k).flow ((k,q)::gs)) Footprint.zero := by
  have hit := Proof.push_flow gs k q x ok
  rw [Action.empty] at hit
  exact hit (by intro i; exact Nat.zero_le _)

#print axioms Proof.push_empty

private theorem Opening.proof_weaken (o : Opening .substitution) : o.Weakens := by
  intro gs k q i
  cases o with
  | index σ => exact use_weaken gs k q .proof i
  | proof slot x =>
    by_cases hit : i = slot
    · subst i
      simpa only [under,act,Proof.supply,if_pos rfl,Proof.flow] using Proof.push_flow gs k q x
    have different : cross k .proof i ≠ cross k .proof slot := by
      unfold cross
      split <;> omega
    have gap : (if cross k .proof i < cross k .proof slot then cross k .proof i
        else cross k .proof i - 1) = cross k .proof (if i < slot then i else i-1) := by
      by_cases same : k = Kind.proof
      · by_cases lower : i < slot <;> simp [cross,same,lower] <;> omega
      · simp [cross,same]
    simp only [under,act,Proof.supply,if_neg different,if_neg hit,gap,Proof.flow]
    exact use_weaken gs k q .proof _

private theorem replace_agrees {gs q x z} (u : Footprint.Uses (arg q (Ix.flow gs x)) z) :
    Agreement ((.index,q)::gs) gs (.index (Core.cons x Ix.var)) (Quantitative.Substitution.replace z q) := by
  constructor
  · rintro (_|i)
    · rw [fresh]
      exact Quantitative.Substitution.replace_head u
    · change Moves _ (use .index _ (cross .index .index i) 0) (use .index gs i 0)
      rw [crossed,lookup_eq]
      exact Quantitative.Substitution.replace_tail _ _ _ _
  · intro i
    change Moves _ (use .proof _ (cross .index .proof i) 0) (use .proof gs i 0)
    rw [crossed,lookup_eq]
    exact Quantitative.Substitution.replace_tail _ _ _ _

private theorem supply_agrees {gs q x z} (u : Footprint.Uses (arg q (Proof.flow gs x)) z) :
    Agreement ((.proof,q)::gs) gs (.proof 0 x) (Quantitative.Substitution.replace z q) := by
  constructor
  · intro i
    change Moves _ (use .index _ (cross .proof .index i) 0) (use .index gs i 0)
    rw [crossed,lookup_eq]
    exact Quantitative.Substitution.replace_tail _ _ _ _
  · rintro (_|i)
    · rw [fresh]
      exact Quantitative.Substitution.replace_head u
    · change Moves _ (use .proof _ (cross .proof .proof i) 0) (use .proof gs i 0)
      rw [crossed,lookup_eq]
      exact Quantitative.Substitution.replace_tail _ _ _ _

private theorem beta {gs q f k} {o : Opening .substitution} (e : Proof)
    (agree : ∀ {z}, Footprint.Uses (arg q f) z →
      Agreement ((k,q)::gs) gs o (Quantitative.Substitution.replace z q)) :
    Usage.Simulates (.seq (scope q (e.flow ((k,q)::gs))) (arg q f))
      ((o.act e).flow gs) := by
  intro b r ok
  obtain ⟨_,used,_⟩ := Footprint.extract ok
  obtain ⟨_,u,pay⟩ := Quantitative.Substitution.redex used
  exact used.replay (pay ((agree u).moves Opening.proof_weaken e)) ok

theorem Proof.reindex_flow (gs : Grades) (q : Grade) (e : Proof) (x : Ix) :
    Usage.Simulates (.seq (scope q (e.flow ((.index,q)::gs))) (arg q (x.flow gs)))
      ((e.reindex (Core.cons x Ix.var)).flow gs) :=
  beta (o:=.index (Core.cons x Ix.var)) e replace_agrees

theorem Proof.supply_flow (gs : Grades) (q : Grade) (e x : Proof) :
    Usage.Simulates (.seq (scope q (e.flow ((.proof,q)::gs))) (arg q (x.flow gs)))
      ((e.supply 0 x).flow gs) :=
  beta (o:=.proof 0 x) e supply_agrees

#print axioms Proof.reindex_flow
#print axioms Proof.supply_flow
end No.Index

/- A declaration checked in an earlier signature keeps its type, scope,
   and usage when later unrestricted objects are appended. Its lexical
   addresses are unchanged, including indices under motive applications. -/
namespace No.Index
open Quantitative.Substitution (Moves)

theorem Proof.rename_id (e : Proof) : e.rename (fun _ => id) = e := by
  have under (k) : Renaming.under (fun _ => id) k = fun _ => id := by
    funext w i
    by_cases h : w = k <;> cases i <;> simp [Renaming.under,h,Core.liftIndex]
  have ty (a) : Renaming.ty (fun _ => id) a = a := renAll_id a
  have ix (x) : Renaming.ix (fun _ => id) x = x := by
    change replace (Ix.var ∘ id) x = x
    induction x <;> simp_all [replace]
  induction e <;> simp_all only [Proof.rename,id_eq,liftMany_id,renAll_id]

-- Appending declarations can make a formerly blocked read available.
-- A successful earlier read already names an unrestricted declaration.
private theorem later_use (globals extra : List Ty) (k i) :
    Moves (Quantitative.Substitution.extend .many) (use k (signature globals) i 0)
      (use k (signature (globals ++ extra)) i 0) := by
  induction globals generalizing i with
  | nil => intro x impossible; cases impossible
  | cons h globals ih =>
    simp only [List.cons_append,signature,List.map_cons,use]
    split
    · exact Moves.skip _
    · exact ih _

theorem verify_append {globals goal e} (ok : verify globals goal e)
    {extra : List Ty} (fits : extra.all (Ty.fits 0)) :
    verify (globals ++ extra) goal e := by
  simp only [verify,List.all_append,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  obtain ⟨⟨⟨⟨closed,target⟩,inScope⟩,typed⟩,paid⟩ := ok
  refine ⟨⟨⟨⟨⟨closed,fits⟩,target⟩,inScope⟩,?_⟩,?_⟩
  · have moved := Proof.rename_checked (Δ:=globals ++ extra) (fun _ => id) (by
      intro i a hit
      change (globals ++ extra)[i]? = some (renAll id id id a)
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit]
      exact congrArg some (renAll_id a).symm) typed
    rwa [Renaming.ty,renAll_id,Proof.rename_id] at moved
  · have old : Footprint.Uses (e.flow (signature globals)) Footprint.zero :=
      (Footprint.exhausts 0 _).mp paid
    have moved := Proof.rename_flow (fun _ => id) (later_use globals extra .index)
      (later_use globals extra .proof) e old
    rw [Proof.rename_id,Quantitative.Substitution.Action.empty] at moved
    exact (Footprint.exhausts 0 _).mpr (moved fun _ => Nat.zero_le _)

#print axioms Proof.rename_id
#print axioms verify_append
end No.Index

import DefinitionCase

/- A source global can be checked in a larger, opaque signature.
   A body whose actual references all precede its slot can instead
   be checked before the slot exists, with the very same usage flow. -/
namespace No.EventText.MixedReduct
open Index IndexEvents
open Explicit (Raw)
open Eliminators (Ref refs)

private theorem local_rank {ks : Roles} {i : Nat} (h : ks[i]? = some .proof) :
    (ks.take i).count .proof < ks.count .proof := by
  have hit : (ks.drop i)[0]? = some .proof := by simp [h]
  have pos := List.count_pos_iff.mpr (List.mem_of_getElem? hit)
  have count := List.count_append (a:=Kind.proof) (l₁:=ks.take i) (l₂:=ks.drop i)
  rw [List.take_append_drop] at count
  omega

private def objects (gs : Grades) := (gs.map Prod.fst).count Kind.proof

private theorem signature_size (Γ : List Ty) : objects (Index.signature Γ) = Γ.length := by
  induction Γ <;> simp_all [objects,Index.signature]

private theorem proof_use {gs : Grades} (more : Grades) (k n : Nat) (live : k < objects gs) :
    use .proof (gs ++ more) k n = use .proof gs k n := by
  induction gs generalizing k n with
  | nil => contradiction
  | cons g gs ih =>
    obtain ⟨role,q⟩ := g
    simp only [List.cons_append,use]
    split
    · rfl
    · rename_i miss
      apply ih
      cases role <;> simp [objects] at * <;> omega

private theorem index_use (gs : Grades) (more : List Ty) (k n : Nat) :
    use .index (gs ++ Index.signature more) k n = use .index gs k n := by
  induction gs generalizing k n with
  | nil =>
    induction more with
    | nil => rfl
    | cons a tail ih => simpa [Index.signature,use] using ih
  | cons g gs ih =>
    cases g
    simp only [List.cons_append,use]
    split
    · rfl
    · exact ih _ _

private theorem natural_flow (gs : Grades) (more : List Ty) (x : Ix) :
    x.flow (gs ++ Index.signature more) = x.flow gs := by
  induction x <;> simp_all [Ix.flow,index_use]

private def Before (slot depth : Nat) (x : Raw) :=
  ∀ j, .global (objectKey j) ∈ refs depth x → j < slot

private theorem trim {ks : Roles} {x : Raw} {e : Proof} {c : Option Graph}
    (rep : Readback c ks x e) {slot depth : Nat} {Γ Δ : List Ty} {gs : Grades} {a : Ty}
    (prior : Before slot depth x)
    (size : Γ.length = ks.count .proof + slot) (roles : objects gs = ks.count .proof + slot)
    (typed : Index.check (Γ ++ Δ) a e) :
    Index.check Γ a e ∧ e.flow (gs ++ Index.signature Δ) = e.flow gs := by
  induction rep generalizing Γ Δ gs depth a with
  | localVar hit =>
    have rank := local_rank hit
    rw [Index.check,List.getElem?_append_left (by omega)] at typed
    exact ⟨typed,by rw [Proof.flow,Proof.flow,proof_use _ _ _ (by omega)]⟩
  | @global ks j =>
    have rank := prior j (by simp [refs])
    rw [Index.check,List.getElem?_append_left (by omega)] at typed
    exact ⟨typed,by rw [Proof.flow,Proof.flow,proof_use _ _ _ (by omega)]⟩
  | natural read => exact ⟨typed,natural_flow ..⟩
  | @lam _ _ _ q _ ih =>
    cases a <;> simp [Index.check] at typed
    rename_i _ t b
    obtain ⟨rfl,yes⟩ := typed
    obtain ⟨body,flow⟩ := ih (Γ:=t::Γ) (Δ:=Δ) (gs:=(.proof,q)::gs) (depth:=depth+1)
      prior (by simp; omega) (by simp [objects] at roles ⊢; omega) yes
    exact ⟨by simp [Index.check,body],congrArg (Quantitative.scope _) flow⟩
  | @intro _ _ _ q _ ih =>
    cases a <;> simp [Index.check] at typed
    obtain ⟨rfl,yes⟩ := typed
    obtain ⟨body,flow⟩ := ih (gs:=(.index,q)::gs) (depth:=depth+1)
      prior (by simp [size]) (by simpa [objects] using roles) yes
    refine ⟨by simp [Index.check,body],?_⟩
    simpa [Proof.flow,Index.signature,Function.comp_def] using congrArg (Quantitative.scope q) flow
  | introTy _ ih =>
    cases a <;> simp [Index.check] at typed
    obtain ⟨body,flow⟩ := ih (gs:=(.typeVar,.zero)::gs) (depth:=depth+1)
      prior (by simp [size]) (by simpa [objects] using roles) typed
    exact ⟨body,by simpa [Index.signature,Proof.flow,Function.comp_def] using flow⟩
  | introMotive _ ih =>
    cases a <;> simp [Index.check] at typed
    obtain ⟨body,flow⟩ := ih (gs:=(.motive,.zero)::gs) (depth:=depth+1)
      prior (by simp [size]) (by simpa [objects] using roles) typed
    exact ⟨body,by simpa [Index.signature,Proof.flow,Function.comp_def] using flow⟩
  | app _ _ l r | pair _ _ l r =>
    simp only [Index.check] at typed
    try split at typed <;> try contradiction
    obtain ⟨yes,also⟩ := Bool.and_eq_true_iff.mp typed
    obtain ⟨x,lflow⟩ := l (depth:=depth) (fun j mem => prior j (List.mem_append_left _ mem)) size roles yes
    obtain ⟨y,rflow⟩ := r (depth:=depth) (fun j mem => prior j (List.mem_append_right _ mem)) size roles also
    exact ⟨Bool.and_eq_true_iff.mpr ⟨x,y⟩,by simp only [Proof.flow,lflow,rflow]⟩
  | atNat _ _ _ ih | atTy _ _ ih | atMotive _ _ ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp typed
    obtain ⟨f,flow⟩ := ih (depth:=depth) (fun j mem => prior j (List.mem_append_left _ mem)) size roles rest
    exact ⟨Bool.and_eq_true_iff.mpr ⟨first,f⟩,by simp only [Proof.flow,flow,natural_flow]⟩
  | fst _ ih | snd _ ih =>
    exact ih (depth:=depth) prior size roles typed
  | inl _ ih | inr _ ih =>
    simp only [Index.check] at typed
    split at typed <;> try contradiction
    exact ih (depth:=depth) prior size roles typed
  | convert _ ih =>
    obtain ⟨head,body⟩ := Bool.and_eq_true_iff.mp typed
    obtain ⟨yes,flow⟩ := ih prior size roles body
    exact ⟨Bool.and_eq_true_iff.mpr ⟨head,yes⟩,flow⟩
  | cases _ _ _ s l r =>
    simp only [Index.check,Bool.and_eq_true] at typed
    obtain ⟨x,f⟩ := s (depth:=depth)
      (fun j mem => prior j (List.mem_append_left _ (List.mem_append_left _ mem))) size roles typed.1.1
    obtain ⟨y,g⟩ := l (depth:=depth)
      (fun j mem => prior j (List.mem_append_left _ (List.mem_append_right _ mem))) size roles typed.1.2
    obtain ⟨z,h⟩ := r (depth:=depth)
      (fun j mem => prior j (List.mem_append_right _ mem)) size roles typed.2
    exact ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨x,y⟩,z⟩,by simp only [Proof.flow,f,g,h]⟩

-- Keep the actual annotation, including every conversion. Neither
-- type checking nor the usage traversal needs a fresh proof term.
theorem Readback.verify_before {globals : List Ty} {goal e c x slot}
    (view : Readback c [] x e) (prior : Delta.earlier slot x)
    (ok : Index.verify globals goal e) :
    Index.verify (globals.take slot) goal e ∧
      e.flow (Index.signature globals) = e.flow (Index.signature (globals.take slot)) := by
  by_cases h : slot ≤ globals.length
  · have refsOK : Before slot 0 x := by
      intro i hit
      have lt := of_decide_eq_true (List.all_eq_true.mp prior (.global (objectKey i)) hit)
      simp [objectKey] at lt
      omega
    have head : (globals.take slot).length = slot := by simp [Nat.min_eq_left h]
    rw [← List.take_append_drop slot globals] at ok
    simp only [Index.verify,List.all_append,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨closed,_⟩,goalOK⟩,scope⟩,typed⟩,run⟩ := ok
    obtain ⟨check,same⟩ := trim view (gs:=Index.signature (globals.take slot)) refsOK
      (by simpa using head) (by simp [signature_size,head]) typed
    have eq : Index.signature (globals.take slot ++ globals.drop slot) =
        Index.signature (globals.take slot) ++ Index.signature (globals.drop slot) :=
      List.map_append
    rw [eq,same] at run
    refine ⟨by simp [Index.verify,closed,goalOK,scope,check,run],?_⟩
    rw [← eq] at same
    rwa [List.take_append_drop] at same
  · rw [List.take_of_length_le (by omega : globals.length ≤ slot)]
    exact ⟨ok,rfl⟩

#print axioms Readback.verify_before
end No.EventText.MixedReduct

namespace No.EventText.Delta
open Index

variable {real raw source dag bodySource bodyDag tape record bodyTape bodyRecord : String}

theorem Declaration.body_before (d : Declaration real raw source dag bodySource bodyDag)
    (caller : EventProof.linkText dag source tape record)
    (body : EventProof.linkText bodyDag bodySource bodyTape bodyRecord) :
    Index.verify (d.caller.state.globals.take d.slot) d.callee.state.goal d.callee.proof.term ∧
      d.callee.proof.term.flow (Index.signature d.caller.state.globals) =
        d.callee.proof.term.flow (Index.signature (d.caller.state.globals.take d.slot)) := by
  have ok := d.caller.checked caller
  simp only [Index.verify,Bool.and_eq_true] at ok
  have defn := d.checked ok.1.1.1.1 (d.callee.checked body)
  obtain ⟨t,slot,checked⟩ := defn.checked
  obtain rfl := Option.some.inj (slot.symm.trans d.declared)
  exact defn.view.verify_before d.prior checked

#print axioms Declaration.body_before
end No.EventText.Delta

import CaseFlow

namespace No.EventText.CasePrefix
open Index IndexEvents

-- Stop at the declared arity, even when specialization makes the result
-- itself a function. Only the corresponding sort can shift across a binder.
def ret : Nat → Ty → Ty → Ty
  | 0, _, r => r
  | n+1, .pi q b, r => .pi q (ret n b (weaken r))
  | n+1, .allTy b, r => .allTy (ret n b (weakenTy r))
  | n+1, .allMotive k b, r => .allMotive k (ret n b (weakenMotive r))
  | n+1, .arr q a b, r => .arr q a (ret n b r)
  | _+1, _, r => r

-- Extending the outer context leaves previously resolved operands intact.
theorem ix_append {ks x y} (ok : readIx ks x = some y) (tail : Roles) :
    readIx (ks ++ tail) x = some y := by
  induction x generalizing y with
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at ok ⊢
    obtain ⟨hit,rfl⟩ := ok
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
    simp [List.getElem?_append_left lt,List.take_append_of_le_length (Nat.le_of_lt lt),hit]
  | lit => exact ok
  | add _ _ l r | mul _ _ l r =>
    simp [readIx,Option.bind_eq_some_iff] at ok ⊢
    obtain ⟨_,x,_,y,rfl⟩ := ok
    exact ⟨_,l x,_,r y,rfl⟩

theorem ixs_append {ks} {xs ys : List Ix} (ok : xs.mapM (readIx ks) = some ys)
    (tail : Roles) : xs.mapM (readIx (ks ++ tail)) = some ys := by
  induction xs generalizing ys with
  | nil => exact ok
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok ⊢
    obtain ⟨_,x,_,tailOK,rfl⟩ := ok
    exact ⟨_,ix_append x tail,_,ih tailOK,rfl⟩

theorem resolve_append {ks f xs a} (ok : resolve ks f xs = some a) (tail : Roles) :
    resolve (ks ++ tail) f xs = some a := by
  induction f generalizing ks xs a with
  | head => exact ok
  | atom => cases xs <;> exact ok
  | bound i | motive i =>
    cases xs <;> simp [resolve,guard,Option.bind_eq_some_iff] at ok ⊢
    obtain ⟨hit,more⟩ := ok
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
    rw [List.getElem?_append_left lt,List.take_append_of_le_length (Nat.le_of_lt lt)]
    first
    | exact ⟨hit,more⟩
    | obtain ⟨_,x,rfl⟩ := more
      exact ⟨hit,_,ixs_append x tail,rfl⟩
  | natArg _ _ ih =>
    simp [resolve,Option.bind_eq_some_iff] at ok ⊢
    obtain ⟨_,x,t⟩ := ok
    exact ⟨_,ix_append x tail,ih t⟩
  | tyArg _ _ ih arg =>
    simp [resolve,Option.bind_eq_some_iff] at ok ⊢
    obtain ⟨_,x,t⟩ := ok
    exact ⟨_,arg x,ih t⟩
  | all _ _ ih | allMotive _ _ _ ih | implicitNat _ ih | neg _ ih =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at ok ⊢
    obtain ⟨_,body,rfl⟩ := ok
    exact ⟨_,ih body,rfl⟩
  | arr _ q dom _ arg ih =>
    cases xs <;> by_cases h : dom = .atom 0 <;>
      simp [resolve,h,guard,Option.bind_eq_some_iff] at ok ⊢
    · obtain ⟨_,body,rfl⟩ := ok
      exact ⟨_,ih body,rfl⟩
    · obtain ⟨grade,_,x,_,body,rfl⟩ := ok
      exact ⟨grade,_,arg x,_,ih body,rfl⟩
  | both _ _ l r =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at ok ⊢
    obtain ⟨_,x,_,y,rfl⟩ := ok
    exact ⟨_,l x,_,r y,rfl⟩

private theorem push_result {ks tail : Roles} {i j} (k : Kind)
    (result : resolve (ks ++ tail) (.bound (ks.length+i)) .nil = some (.tvar j)) :
    resolve ((k::ks) ++ tail) (.bound ((k::ks).length+i)) .nil =
      some (.tvar (j + if k == .typeVar then 1 else 0)) := by
  simpa [resolve,guard,Option.bind_eq_some_iff,List.count_cons,Nat.succ_add] using result

-- A handler uses exactly the fields of its constructor. Its result names
-- the enclosing result binder, after all indices and the subject.
theorem branch_at {ks tail : Roles} {f : Form} {a b : Ty} {i j : Nat}
    (base : resolve ks f .nil = some a)
    (result : resolve (ks ++ tail) (.bound (ks.length+i)) .nil = some (.tvar j))
    (arm : resolve (ks ++ tail) (branch (ks.length+i) f) .nil = some b) :
    b = ret (Eliminators.telescope f.dataRaw).1.length a (.tvar j) := by
  induction f generalizing ks a b j with
  | all _ f ih | allMotive _ _ f ih | implicitNat f ih =>
    simp [branch,resolve,Option.bind_eq_some_iff] at base arm
    obtain ⟨_,body,rfl⟩ := base
    obtain ⟨_,suffix,rfl⟩ := arm
    simp only [Form.dataRaw,Eliminators.telescope,List.length_cons,ret]
    congr 1
    exact ih body (push_result _ result) (by simpa [Nat.succ_add] using suffix)
  | arr _ q dom _ _ ih =>
    by_cases h : dom = .atom 0
    · simp [branch,h,resolve,Option.bind_eq_some_iff] at base arm
      obtain ⟨_,body,rfl⟩ := base
      obtain ⟨_,suffix,rfl⟩ := arm
      simp only [Form.dataRaw,Eliminators.telescope,List.length_cons,ret]
      congr 1
      exact ih body (push_result _ result) (by simpa [Nat.succ_add] using suffix)
    · simp [branch,resolve,guard,Option.bind_eq_some_iff] at base arm
      obtain ⟨_,_,domain,_,body,rfl⟩ := base
      obtain ⟨_,_,domain',_,suffix,rfl⟩ := arm
      have same := Option.some.inj (domain'.symm.trans (resolve_append domain tail))
      simp only [Form.dataRaw,Eliminators.telescope,List.length_cons,ret,same]
      congr 1
      exact ih body (push_result _ result) (by simpa [Nat.succ_add] using suffix)
  | motive i xs =>
    simp only [branch,Form.dataRaw,telescope_apps (h:=.var i) rfl,List.length_nil,ret] at arm ⊢
    exact Option.some.inj (arm.symm.trans result)
  | atom n =>
    cases n <;> simp only [branch,Form.dataRaw,Eliminators.telescope,List.length_nil,ret] at arm ⊢ <;>
      exact Option.some.inj (arm.symm.trans result)
  | _ =>
    simp only [branch,Form.dataRaw,Eliminators.telescope,List.length_nil,ret] at arm ⊢
    exact Option.some.inj (arm.symm.trans result)

open CaseFlow (mixedGrades)

theorem ret_ren (ν τ κ n a r) :
    renAll ν τ κ (ret n a r) = ret n (renAll ν τ κ a) (renAll ν τ κ r) := by
  induction n generalizing ν τ κ a r with
  | zero => rfl
  | succ n ih =>
    cases a <;> simp only [ret,renAll,ih]
    all_goals simp only [weaken,weakenTy,weakenMotive,ren,renAll_comp] <;> rfl

theorem ret_normal (n a r) : normal (ret n a r) = ret n (normal a) (normal r) := by
  induction n generalizing a r with
  | zero => rfl
  | succ n ih =>
    cases a <;> simp only [ret,normal,ih]
    · rw [weaken,normal_ren]
    · rw [weakenTy,normal_ren]
    · rw [weakenMotive,normal_renAll]
    · unfold arrow
      split <;> simp only [ret,weaken,ren,ret_ren]

private theorem id_replaces (x : Ix) : x = replace (Ix.var ∘ id) x := by
  symm
  induction x <;> simp_all [replace]

theorem mixed_weakenTy (σ τ b) :
    mixed σ (Core.cons (.tvar 0) (weakenTy ∘ τ)) (weakenTy b) = weakenTy (mixed σ τ b) :=
  mixed_square (fun i => id_replaces (σ i)) (fun _ => rfl) b

-- A substituted variable or motive may itself become an arrow.
-- Transport only the prefix present before specialization.
theorem ret_mixed (σ τ) {n a} (le : n ≤ (mixedGrades a).length) (r) :
    mixed σ τ (ret n a r) = ret n (mixed σ τ a) (mixed σ τ r) := by
  induction n generalizing σ τ a r with
  | zero => rfl
  | succ n ih =>
    cases a <;> simp [mixedGrades] at le
    all_goals simp only [ret,mixed,ih _ _ le]
    · rw [mixed_weaken]
    · rw [mixed_weakenTy]
    · congr 2
      exact mixed_square (fun i => id_replaces (σ i)) (fun _ => rfl) r

theorem ret_motives (π) {n a} (le : n ≤ (mixedGrades a).length) (r) :
    motives π (ret n a r) = ret n (motives π a) (motives π r) := by
  induction n generalizing π a r with
  | zero => rfl
  | succ n ih =>
    cases a <;> simp [mixedGrades] at le
    all_goals simp only [ret,motives,ih _ le]
    · rw [motives_weaken]
    all_goals
      congr 2
      exact motives_square (by intro i k; rw [liftMany_id]; rfl) r

-- Replacing only the declared result preserves the arity constraint on
-- an enclosing motive. Crossing a motive binder shifts the tracked slot.
theorem ret_arity {a r : Ty} {i k : Nat} (body : a.arityOk i k)
    (out : r.arityOk i k) (n : Nat) : (ret n a r).arityOk i k := by
  induction n generalizing a r i with
  | zero => exact out
  | succ n ih =>
    cases a with
    | pi q b =>
      exact ih (a:=b) body (arity_rename (κ:=id) out (fun _ h => h) Nat.succ id)
    | allTy b =>
      exact ih (a:=b) body (arity_rename (κ:=id) out (fun _ h => h) id Nat.succ)
    | allMotive arity b =>
      exact ih (a:=b) (i:=i+1) body
        (arity_rename (κ:=Nat.succ) out (fun _ h => Nat.succ.inj h) id id)
    | arr q a b =>
      obtain ⟨domain,codomain⟩ := Bool.and_eq_true_iff.mp body
      exact Bool.and_eq_true_iff.mpr ⟨domain,ih codomain out⟩
    | _ => exact out

#print axioms ret_arity
#print axioms branch_at
#print axioms ret_ren
#print axioms ret_normal
#print axioms ret_mixed
#print axioms ret_motives
end No.EventText.CasePrefix

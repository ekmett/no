import ParameterLaws

/- Removing an erased slot moves one coordinate space. A nested motive
   keeps all its own formal indices and its explicitly declared width. -/
namespace No.Index.TypeSubst

def Fits (s : TypeSubst) (m u n : Nat) :=
  (∀ w, (s.family w).fitsIn m u (n+w)) ∧ s.slot < (if s.sort = .typeVar then u+1 else m+1)

abbrev types (s : TypeSubst) (u : Nat) := if s.sort = .typeVar then u+1 else u
abbrev motives (s : TypeSubst) (m : Nat) := if s.sort = .motive then m+1 else m

variable {s : TypeSubst} {m u n : Nat}

private theorem close_fits {a : Ty} {d : Nat} (ok : a.fitsIn m u (n+d)) :
    (close d a).fitsIn m u n := by
  induction d generalizing n with
  | zero => exact ok
  | succ d ih =>
    rw [show n+(d+1) = n+1+d from by omega] at ok
    exact ih ok

private theorem liftTy_fits {a : Ty} (ok : a.fitsIn m u n) (d : Nat) :
    (liftTy d a).fitsIn m u (n+d) := by
  induction d with
  | zero => change (renAll id id id a).fitsIn m u n; rwa [renAll_id]
  | succ d ih =>
    rw [← Nat.add_assoc]
    have h := Scope.weaken_fits ih
    simp only [weaken,ren,liftTy,renAll_comp] at h
    exact h

theorem Fits.bind {a : Ty} {k : Nat} (ok : a.fitsIn m u (n+k)) (sort : ErasedKind) :
    (TypeSubst.bind sort k a).Fits m u n := by
  refine ⟨?_,by cases sort <;> simp [TypeSubst.bind]⟩
  intro w
  simp only [TypeSubst.bind,atWidth]
  split
  · apply close_fits
    rwa [show n+w+(k-w) = n+k from by omega]
  · have hit := liftTy_fits ok (w-k)
    rwa [show n+k+(w-k) = n+w from by omega] at hit

theorem Fits.under (ok : s.Fits m u n) (k : Kind) :
    (s.under k).Fits (if k = .motive then m+1 else m)
      (if k = .typeVar then u+1 else u) (if k = .index then n+1 else n) := by
  constructor
  · intro w
    apply (Scope.ty_scope ..).mpr
    have eq := congrArg (protect k w).ty ((Scope.ty_scope ..).mp (ok.1 w))
    simp only [TypeSubst.under,Renaming.ty,renAll_comp,Scope.raise_add,protect,
      ↓reduceIte,liftMany_comp] at eq ⊢
    cases k <;> exact eq
  · have bound := ok.2
    cases sort : s.sort <;> cases k <;>
      simp [TypeSubst.under,sort,ErasedKind.kind] at bound ⊢ <;> omega

theorem Fits.many (ok : s.Fits m u n) (d : Nat) : (s.underMany d).Fits m u (n+d) := by
  induction d with
  | zero =>
    have same : s.underMany 0 = s := by
      cases s
      simp only [TypeSubst.underMany,show (· + 0) = (id : Nat → Nat) by rfl,liftMany_id,renAll_id]
    rwa [same]
  | succ d ih =>
    have same : s.underMany (d+1) = (s.underMany d).under .index := by
      cases s with
      | mk kind slot a => cases kind <;> simp [TypeSubst.underMany,TypeSubst.under,ErasedKind.kind,
          protect,Renaming.insert,Renaming.ty,renAll_comp,liftMany_comp] <;> rfl
    rw [same,← Nat.add_assoc]
    exact ih.under .index

mutual
  theorem Fits.ty {s : TypeSubst} {m u n : Nat} {a : Ty} (ok : s.Fits m u n)
      (fit : a.fitsIn (s.motives m) (s.types u) n) : (s.act a).fitsIn m u n := by
    cases a with
    | tvar i =>
      have bound := ok.2
      cases sort : s.sort <;> simp [types,Ty.fitsIn,act,typeMap,slotAt,sort] at bound fit ⊢
      · split
        · exact ok.1 0
        · simp only [Option.map_some,Option.getD_some,Ty.fitsIn,decide_eq_true_eq]; split <;> omega
      · exact fit
    | motive i xs =>
      have bound := ok.2
      cases sort : s.sort <;> simp [motives,Ty.fitsIn,act,slotAt,sort] at bound fit ⊢
      · exact fit
      · split
        · exact Scope.instMany_fits (ok.1 xs.length) fit.2
        · simp only [Ty.fitsIn,Bool.and_eq_true,decide_eq_true_eq]
          refine ⟨?_,List.all_eq_true.mpr fit.2⟩
          rename_i _ j read
          split at read <;> try contradiction
          obtain rfl := Option.some.inj read
          split <;> omega
    | arr _ a b | both a b =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp fit
      exact Bool.and_eq_true_iff.mpr ⟨ok.ty l,ok.ty r⟩
    | neg a => exact ok.ty (a:=a) fit
    | family _ _ => exact ok.args fit
    | pi _ b => exact (ok.under .index).ty (a:=b) fit
    | allTy b =>
      apply (ok.under .typeVar).ty (a:=b)
      cases sort : s.sort <;> simpa [types,motives,TypeSubst.under,Ty.fitsIn,sort] using fit
    | allMotive _ b =>
      apply (ok.under .motive).ty (a:=b)
      cases sort : s.sort <;> simpa [types,motives,TypeSubst.under,Ty.fitsIn,sort] using fit
    | _ => exact fit
  termination_by structural a

  theorem Fits.args {s : TypeSubst} {m u n : Nat} {xs : Args} (ok : s.Fits m u n)
      (fit : xs.fitsIn (s.motives m) (s.types u) n) : (s.args xs).fitsIn m u n := by
    cases xs with
    | nil => rfl
    | nat _ _ =>
      obtain ⟨x,tail⟩ := Bool.and_eq_true_iff.mp fit
      exact Bool.and_eq_true_iff.mpr ⟨x,ok.args tail⟩
    | ty _ _ =>
      obtain ⟨x,tail⟩ := Bool.and_eq_true_iff.mp fit
      exact Bool.and_eq_true_iff.mpr ⟨ok.ty x,ok.args tail⟩
  termination_by structural xs
end

-- A retained motive has a lower rank than the deleted motive (if
-- any). An inserted argument cannot capture that retained occurrence.
private structure Retains (s : TypeSubst) (j k : Nat) : Prop where
  bound : s.sort = .motive → j < s.slot
  safe : ∀ w, (s.family w).arityOk j k = true

private theorem Retains.under {j k} (h : Retains s j k) (r : Kind) :
    Retains (s.under r) (if r = .motive then j+1 else j) k := by
  constructor
  · intro hit
    have lt := h.bound hit
    change s.sort = .motive at hit
    cases r <;> simp [TypeSubst.under,hit,ErasedKind.kind] <;> omega
  · intro w
    apply arity_rename (h.safe w)
    cases r <;> simp [protect,Renaming.insert]

mutual
  private theorem Retains.ty {s : TypeSubst} {j k} {a : Ty}
      (keep : Retains s j k) (valid : a.arityOk j k) : (s.act a).arityOk j k := by
    cases a with
    | tvar i =>
      rw [act,typeMap]
      cases slotAt s .typeVar i
      · exact keep.safe 0
      · rfl
    | motive i xs =>
      rw [act]
      by_cases hit : s.sort = .motive
      · have lt := keep.bound hit
        by_cases same : i = s.slot
        · simp only [slotAt,hit,same,if_true,instMany,map_arity]
          exact keep.safe _
        · simp only [slotAt,hit,if_true,if_neg same,Ty.arityOk,decide_eq_true_eq] at valid ⊢
          intro eq
          apply valid
          split at eq <;> omega
      · simpa only [slotAt,if_neg hit] using valid
    | family _ _ => exact keep.args valid
    | pi _ b => exact (keep.under .index).ty (a:=b) valid
    | allTy b => exact (keep.under .typeVar).ty (a:=b) valid
    | allMotive _ b => exact (keep.under .motive).ty (a:=b) valid
    | arr _ _ _ | both _ _ =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp valid
      exact Bool.and_eq_true_iff.mpr ⟨keep.ty l,keep.ty r⟩
    | neg b => exact keep.ty (a:=b) valid
    | _ => rfl
  termination_by structural a

  private theorem Retains.args {s : TypeSubst} {j k} {xs : Args}
      (keep : Retains s j k) (valid : xs.arityOk j k) : (s.args xs).arityOk j k := by
    cases xs with
    | nil => rfl
    | nat _ xs => exact keep.args (xs:=xs) valid
    | ty _ _ =>
      obtain ⟨x,tail⟩ := Bool.and_eq_true_iff.mp valid
      exact Bool.and_eq_true_iff.mpr ⟨keep.ty x,keep.args tail⟩
  termination_by structural xs
end

theorem arity (s : TypeSubst) {b : Ty} {k} (h : b.arityOk 0 k) :
    ((s.under .motive).act b).arityOk 0 k := by
  refine Retains.ty ⟨?_,?_⟩ h
  case refine_2 =>
    intro w
    simpa [TypeSubst.under,protect,Renaming.ty,Renaming.insert,liftMany_id,weakenMotive] using
      arity_weakenMotive (s.family w) k
  intro hit
  change s.sort = .motive at hit
  simp [TypeSubst.under,hit,ErasedKind.kind]

#print axioms Fits.under
#print axioms Fits.many
#print axioms Fits.ty
#print axioms arity
end No.Index.TypeSubst

/- Move the complete indexed derivation under erased substitution.
   The checker validates every conversion at its actual source type,
   including inside the domains of a sum elimination. -/
namespace No.Index
open Scope TypeSubst

private theorem true_fixed (s : TypeSubst) {a : Ty} {b : Bool} (ok : truth a = some b) :
    s.act a = a := by
  cases a with
  | lt | ne => rfl
  | neg a =>
    obtain ⟨_,body,_⟩ := Option.bind_eq_some_iff.mp ok
    exact congrArg Ty.neg (true_fixed s body)
  | both a b =>
    obtain ⟨_,left,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,right,_⟩ := Option.bind_eq_some_iff.mp tail
    rw [act,true_fixed s left,true_fixed s right]
  | _ => contradiction
termination_by structural a

theorem Proof.adapted {Γ m u n a b} {e : Proof}
    (same : normal a = normal b) (scope : a.fitsIn m u n)
    (typed : check Γ a e) (fit : e.fitsIn m u n) :
    check Γ b (adapt a b e) ∧ (adapt a b e).fitsIn m u n := by
  unfold adapt
  split
  · subst b; exact ⟨typed,fit⟩
  · exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true same,typed⟩,
      Bool.and_eq_true_iff.mpr ⟨scope,fit⟩⟩

private theorem source_eq (s : TypeSubst) {a b} (changed : s.act b = a) :
    normal (normal a) = normal (s.act (normal b)) := by rw [normal_idem,s.normal_act,changed]

private theorem ty_depth (s : TypeSubst) (n) :
    (s.under .typeVar).types (n+1) = s.types n + 1 := by
  cases s with | mk k i a => cases k <;> rfl

private theorem motive_depth (s : TypeSubst) (n) :
    (s.under .motive).motives (n+1) = s.motives n + 1 := by
  cases s with | mk k i a => cases k <;> rfl

private theorem underIndex (Γ : List Ty) (s : TypeSubst) :
    (Γ.map weaken).map (s.under .index).act = (Γ.map s.act).map weaken := by
  simp [List.map_map,Function.comp_def,shift_index]

private theorem underType (Γ : List Ty) (s : TypeSubst) :
    (Γ.map weakenTy).map (s.under .typeVar).act = (Γ.map s.act).map weakenTy := by
  simp [List.map_map,Function.comp_def,shift_type]

private theorem underMotive (Γ : List Ty) (s : TypeSubst) :
    (Γ.map weakenMotive).map (s.under .motive).act = (Γ.map s.act).map weakenMotive := by
  simp [List.map_map,Function.comp_def,shift_motive]

theorem Proof.specialize_checked {s : TypeSubst} {m u n Γ a} {e : Proof}
    (sub : s.Fits m u n) (goal : a.fitsIn (s.motives m) (s.types u) n)
    (ok : check Γ a e) (scope : e.fitsIn (s.motives m) (s.types u) n) :
    check (Γ.map s.act) (s.act a) (e.specialize s a) ∧ (e.specialize s a).fitsIn m u n := by
  induction e generalizing Γ a s m u n with
  | localVar i =>
    have hit := of_decide_eq_true ok
    exact ⟨decide_eq_true (by rw [List.getElem?_map,hit]; rfl),rfl⟩
  | base =>
    cases a <;> simp [check] at ok
    exact ⟨ok,rfl⟩
  | natural x =>
    obtain rfl := of_decide_eq_true ok
    exact ⟨decide_eq_true rfl,scope⟩
  | decide =>
    have same := true_fixed s (eq_of_beq ok : truth a = some true)
    rw [same]
    exact ⟨ok,rfl⟩
  | lam q _ ih =>
    cases a <;> simp [check] at ok
    obtain ⟨rfl,valid⟩ := ok
    obtain ⟨done,fit⟩ := ih sub (Bool.and_eq_true_iff.mp goal).2 valid scope
    exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,done⟩,fit⟩
  | app q d f x l r =>
    simp only [check,fitsIn,Bool.and_eq_true] at ok scope
    have head := arrow_fits q scope.1.1 goal
    obtain ⟨fn,fnScope⟩ := l sub head ok.1 scope.1.2
    obtain ⟨head,checked⟩ := adapted (s.arrow_convert q d a) (sub.ty head) fn fnScope
    obtain ⟨arg,argFit⟩ := r sub scope.1.1 ok.2 scope.2
    exact ⟨Bool.and_eq_true_iff.mpr ⟨head,arg⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨sub.ty scope.1.1,checked⟩,argFit⟩⟩
  | intro q _ ih =>
    cases a <;> simp [check] at ok
    obtain ⟨rfl,valid⟩ := ok
    obtain ⟨done,fit⟩ := ih (sub.under .index) goal valid scope
    rw [underIndex] at done
    exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,done⟩,fit⟩
  | introTy _ ih =>
    cases a <;> simp [check] at ok
    simp only [Ty.fitsIn,Proof.fitsIn] at goal scope
    rw [← ty_depth] at goal scope
    obtain ⟨done,fit⟩ := ih (sub.under .typeVar) goal ok scope
    rw [underType] at done
    exact ⟨done,fit⟩
  | introMotive _ ih =>
    cases a <;> simp [check] at ok
    simp only [Ty.fitsIn,Proof.fitsIn] at goal scope
    rw [← motive_depth] at goal scope
    obtain ⟨done,fit⟩ := ih (sub.under .motive) goal ok scope
    rw [underMotive] at done
    exact ⟨done,fit⟩
  | atNat q b f x ih =>
    simp only [check,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok scope
    obtain ⟨rfl,valid⟩ := ok
    obtain ⟨fn,fit⟩ := ih (a:=.pi q b) sub scope.1.1 valid scope.1.2
    have body := (sub.under .index).ty scope.1.1
    refine adapted (source_eq s (s.at_index b x)) (normal_fits (inst_fits body scope.2)) ?_ ?_
    · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,fn⟩
    · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨body,fit⟩,scope.2⟩
  | atTy b d f ih =>
    simp only [check,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok scope
    obtain ⟨rfl,valid⟩ := ok
    obtain ⟨fn,fit⟩ := ih (a:=.allTy b) sub scope.1.1 valid scope.2
    have arg := sub.ty scope.1.2
    rw [← ty_depth] at scope
    have body := (sub.under .typeVar).ty scope.1.1
    refine adapted (source_eq s (s.at_type b d)) (normal_fits (instTy_fits body arg)) ?_ ?_
    · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,fn⟩
    · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨body,arg⟩,fit⟩
  | atMotive k b p f ih =>
    simp only [check,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok scope
    obtain ⟨⟨rfl,arity⟩,valid⟩ := ok
    obtain ⟨fn,fit⟩ := ih (a:=.allMotive k b) sub scope.1.1 valid scope.2
    have arg := (sub.many k).ty scope.1.2
    rw [← motive_depth] at scope
    have body := (sub.under .motive).ty scope.1.1
    have width := s.arity arity
    refine adapted (source_eq s (s.at_motive p arity))
      (normal_fits (instMotive_fits width body arg)) ?_ ?_
    · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,width⟩,fn⟩
    · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨body,arg⟩,fit⟩
  | pair _ _ l r =>
    cases a <;> simp [check] at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp goal
    obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp scope
    obtain ⟨left,u⟩ := l sub a ok.1 f
    obtain ⟨right,v⟩ := r sub b ok.2 g
    exact ⟨Bool.and_eq_true_iff.mpr ⟨left,right⟩,Bool.and_eq_true_iff.mpr ⟨u,v⟩⟩
  | fst b _ ih =>
    obtain ⟨dom,fit⟩ := Bool.and_eq_true_iff.mp scope
    rw [check] at ok
    obtain ⟨typed,valid⟩ := ih (a:=.both a b) sub (Bool.and_eq_true_iff.mpr ⟨goal,dom⟩) ok fit
    exact ⟨typed,Bool.and_eq_true_iff.mpr ⟨sub.ty dom,valid⟩⟩
  | snd d _ ih =>
    obtain ⟨dom,fit⟩ := Bool.and_eq_true_iff.mp scope
    rw [check] at ok
    obtain ⟨typed,valid⟩ := ih (a:=.both d a) sub (Bool.and_eq_true_iff.mpr ⟨dom,goal⟩) ok fit
    exact ⟨typed,Bool.and_eq_true_iff.mpr ⟨sub.ty dom,valid⟩⟩
  | inl _ ih | inr _ ih =>
    simp only [check] at ok
    split at ok <;> try contradiction
    first | exact ih sub (Bool.and_eq_true_iff.mp goal).1 ok scope
          | exact ih sub (Bool.and_eq_true_iff.mp goal).2 ok scope
  | cases d c t _ _ base left right =>
    simp only [check,Proof.fitsIn,Bool.and_eq_true] at ok scope
    have ⟨sd,sc⟩ := scope.1.1.1
    have l := arrow_fits .one sd goal
    have r := arrow_fits .one sc goal
    obtain ⟨head,valid⟩ := base (a:=either d c) sub (Bool.and_eq_true_iff.mpr ⟨sd,sc⟩) ok.1.1 scope.1.1.2
    obtain ⟨hl,fl⟩ := left sub l ok.1.2 scope.1.2
    obtain ⟨hr,fr⟩ := right sub r ok.2 scope.2
    obtain ⟨hl,fl⟩ := adapted (s.arrow_convert .one d a) (sub.ty l) hl fl
    obtain ⟨hr,fr⟩ := adapted (s.arrow_convert .one c a) (sub.ty r) hr fr
    simp only [Proof.specialize,check,Proof.fitsIn,Bool.and_eq_true]
    exact ⟨⟨⟨head,hl⟩,hr⟩,⟨⟨⟨⟨sub.ty sd,sub.ty sc⟩,valid⟩,fl⟩,fr⟩⟩
  | counter q x p ih =>
    simp only [check] at ok
    split at ok <;> try contradiction
    obtain ⟨index,scope⟩ := Bool.and_eq_true_iff.mp scope
    obtain ⟨same,valid⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨typed,fit⟩ := ih (a:=.neg (inst _ x)) sub (inst_fits goal index) valid scope
    simp only [act,s.at_index] at typed
    exact ⟨Bool.and_eq_true_iff.mpr ⟨same,typed⟩,Bool.and_eq_true_iff.mpr ⟨index,fit⟩⟩
  | unpack q b p k left right =>
    simp only [check,Proof.fitsIn,Bool.and_eq_true] at ok scope
    obtain ⟨typed,fit⟩ := left (a:=.neg (.pi q b)) sub scope.1.1 ok.1 scope.1.2
    obtain ⟨arm,valid⟩ := right (a:=.pi q (.arr .one (.neg b) (weaken a))) sub
      (Bool.and_eq_true_iff.mpr ⟨scope.1.1,weaken_fits goal⟩) ok.2 scope.2
    simp only [act,s.shift_index] at arm
    exact ⟨Bool.and_eq_true_iff.mpr ⟨typed,arm⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(sub.under .index).ty scope.1.1,fit⟩,valid⟩⟩
  | cut d _ _ l r =>
    simp only [check,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok scope
    obtain ⟨⟨rfl,left⟩,right⟩ := ok
    obtain ⟨typed,fit⟩ := l sub scope.1.1 left scope.1.2
    obtain ⟨arg,valid⟩ := r (a:=.neg d) sub scope.1.1 right scope.2
    simp only [Proof.specialize,check,Proof.fitsIn,Bool.and_eq_true]
    exact ⟨⟨⟨decide_eq_true rfl,typed⟩,arg⟩,⟨⟨sub.ty scope.1.1,fit⟩,valid⟩⟩
  | double _ ih =>
    simp only [check] at ok
    split at ok <;> try contradiction
    exact ih sub goal ok scope
  | cancel _ ih =>
    rw [check] at ok
    exact ih (a:=.neg (.neg a)) sub goal ok scope
  | convert source x ih =>
    simp only [check,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok scope
    obtain ⟨typed,fit⟩ := ih sub scope.1 ok.2 scope.2
    have same := congrArg (fun a => normal (s.act a)) ok.1
    simp only [normal_act] at same
    exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true same,typed⟩,
      Bool.and_eq_true_iff.mpr ⟨sub.ty scope.1,fit⟩⟩

#print axioms Proof.specialize_checked
end No.Index

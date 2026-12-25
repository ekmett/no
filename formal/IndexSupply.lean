import IndexReindex

/- Specialization can put a natural argument in an object slot.
   Opening that slot changes proof ranks, while replacing an index
   would change natural ranks and type annotations. -/
namespace No.Index

def Proof.supply (slot : Nat) (x : Ix) : Proof → Proof
  | .localVar i =>
    if i = slot then .natural x else .localVar (if i < slot then i else i-1)
  | .lam q body => .lam q (body.supply (slot+1) x)
  | .app q a f t => .app q a (f.supply slot x) (t.supply slot x)
  | .intro q body => .intro q (body.supply slot (shift x))
  | .introTy body => .introTy (body.supply slot x)
  | .introMotive body => .introMotive (body.supply slot x)
  | .atNat q b f i => .atNat q b (f.supply slot x) i
  | .atTy b a f => .atTy b a (f.supply slot x)
  | .atMotive k b p f => .atMotive k b p (f.supply slot x)
  | .pair l r => .pair (l.supply slot x) (r.supply slot x)
  | .fst b t => .fst b (t.supply slot x)
  | .snd a t => .snd a (t.supply slot x)
  | .inl t => .inl (t.supply slot x)
  | .inr t => .inr (t.supply slot x)
  | .cases a b s l r => .cases a b (s.supply slot x) (l.supply slot x) (r.supply slot x)
  | .counter q i e => .counter q i (e.supply slot x)
  | .unpack q b p k => .unpack q b (p.supply slot x) (k.supply slot x)
  | .cut a t n => .cut a (t.supply slot x) (n.supply slot x)
  | .double t => .double (t.supply slot x)
  | .cancel t => .cancel (t.supply slot x)
  | .convert a t => .convert a (t.supply slot x)
  | e => e

theorem Proof.supply_fits {m u n} {x : Ix} {e : Proof}
    (fit : e.fitsIn m u n) (arg : x.fits n) (slot : Nat) :
    (e.supply slot x).fitsIn m u n := by
  induction e generalizing slot m u n x with
  | localVar i =>
    simp only [supply]
    split
    · exact arg
    · rfl
  | intro q e ih =>
    have up : Scope.Within (Ix.var ∘ Nat.succ) n (n+1) :=
      fun _ h => decide_eq_true (Nat.succ_lt_succ h)
    exact ih (n:=n+1) fit (up.index arg) slot
  | _ =>
    simp only [supply,fitsIn,Bool.and_eq_true] at fit ⊢
    all_goals try exact fit
    all_goals grind

private theorem supply_slot {pre post : List Ty} {i a} (x : Ix)
    (ok : (pre ++ .base .nat::post)[i]? = some a) :
    check (pre ++ post) a ((Proof.localVar i).supply pre.length x) := by
  rw [Proof.supply]
  split
  · subst i
    simp at ok
    simp [check,ok]
  · rename_i ne
    by_cases front : i < pre.length
    · rw [List.getElem?_append_left front] at ok
      exact decide_eq_true (by rw [if_pos front,List.getElem?_append_left front,ok])
    · obtain ⟨j,rfl⟩ : ∃ j, i = pre.length+j+1 := ⟨i-pre.length-1,by omega⟩
      have bound : pre.length ≤ pre.length+j+1 := by omega
      rw [List.getElem?_append_right bound] at ok
      simp only [show pre.length+j+1-pre.length=j+1 by omega,List.getElem?_cons_succ] at ok
      simp [if_neg front,check,List.getElem?_append_right,ok]

private theorem supply_check {pre post : List Ty} {e : Proof} {a : Ty}
    (ok : check (pre ++ .base .nat::post) a e) (arg : Ix) :
    check (pre ++ post) a (e.supply pre.length arg) := by
  induction e generalizing pre post a arg with
  | localVar i => exact supply_slot arg (of_decide_eq_true ok)
  | natural | decide | base => exact ok
  | lam q _ ih =>
    cases a <;> simp [check] at ok
    rename_i _ b _
    obtain ⟨rfl,body⟩ := ok
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ih (pre:=b::pre) body arg⟩
  | intro q _ ih =>
    cases a <;> simp [check] at ok
    obtain ⟨rfl,body⟩ := ok
    simp only [Proof.supply,check,List.map_append,decide_true]
    simpa only [List.length_map] using ih (pre:=pre.map weaken) body (shift arg)
  | introTy _ ih | introMotive _ ih =>
    cases a <;> simp [check] at ok
    simp only [Proof.supply,check,List.map_append]
    first
    | simpa only [List.length_map] using ih (pre:=pre.map weakenTy) ok arg
    | simpa only [List.length_map] using ih (pre:=pre.map weakenMotive) ok arg
  | app _ _ _ _ l r | unpack _ _ _ _ l r =>
    simp only [check,Proof.supply,Bool.and_eq_true] at ok ⊢
    exact ⟨l ok.1 arg,r ok.2 arg⟩
  | fst _ _ ih | snd _ _ ih | cancel _ ih =>
    simp only [check,Proof.supply] at ok ⊢
    exact ih ok arg
  | atTy _ _ _ ih | atNat _ _ _ _ ih | atMotive _ _ _ _ ih | convert _ _ ih =>
    simp only [check,Proof.supply,Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1,ih ok.2 arg⟩
  | pair _ _ l r =>
    cases a <;> simp [check] at ok
    exact Bool.and_eq_true_iff.mpr ⟨l ok.1 arg,r ok.2 arg⟩
  | inl _ ih | inr _ ih | double _ ih =>
    simp only [check] at ok
    split at ok <;> try contradiction
    exact ih ok arg
  | cases _ _ _ _ _ s l r =>
    simp only [Proof.supply,check,Bool.and_eq_true] at ok ⊢
    exact ⟨⟨s ok.1.1 arg,l ok.1.2 arg⟩,r ok.2 arg⟩
  | cut _ _ _ l r =>
    simp only [Proof.supply,check,Bool.and_eq_true] at ok ⊢
    exact ⟨⟨ok.1.1,l ok.1.2 arg⟩,r ok.2 arg⟩
  | counter _ _ _ ih =>
    simp only [check] at ok
    split at ok <;> try contradiction
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp ok).1,ih (Bool.and_eq_true_iff.mp ok).2 arg⟩

theorem Proof.supply_checked {Γ a} {e : Proof}
    (ok : check (.base .nat::Γ) a e) (x : Ix) : check Γ a (e.supply 0 x) :=
  supply_check (pre:=[]) ok x

#print axioms Proof.supply_fits
#print axioms Proof.supply_checked
end No.Index

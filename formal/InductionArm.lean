import FamilyModel
import CasePrefix

/- A constructor's fields supply the premises of a projected method.
   Each direct child also carries the proposed invariant at the child's
   own index. Replay those indices after the remaining fields and the
   earlier induction hypotheses, even under mixed binders. -/
namespace No.IndexPositive
open EventText Index IndexEvents CasePrefix
open Kernel (Grade)

def unary (P : Nat → Prop) : Fiber := fun i => ∀ n, i = [.inl n] → P n

-- The source mixes all binder sorts. The natural environment grows
-- only when the binder crossed is itself a natural.
private theorem ix_push {ks x y} (ok : readIx ks x = some y) (kind : Kind) :
    readIx (kind::ks) (shift x) = some (if kind = .index then shift y else y) := by
  induction x generalizing y with
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hit,rfl⟩ := ok
    cases kind <;> simp [shift,replace,readIx,guard,hit]
  | lit => cases ok; cases kind <;> rfl
  | add _ _ l r | mul _ _ l r =>
    simp [readIx,Option.bind_eq_some_iff] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    have x := l left
    have y := r right
    unfold shift at x y
    cases kind <;> simp [shift,replace,readIx] at x y ⊢ <;> simp [x,y]

variable {ks : Roles} {P : Nat → Prop} {ρ : Env} {δ : Props} {μ : Motives}
  {v : Props} {R : Relations} {hs : Pending} {a : Ty}

private def Ready (ks : Roles) (P : Nat → Prop) (ρ : Env) (hs : Pending) :=
  ∀ h ∈ hs, ∃ y, readIx ks h.2 = some y ∧ P (eval ρ y)

private theorem Ready.push (ready : Ready ks P ρ hs) (kind : Kind) (n := 0) :
    Ready (kind::ks) P (if kind = .index then Core.cons n ρ else ρ) (shiftPending hs) := by
  intro h hit
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨_,read,ok⟩ := ready row mem
  refine ⟨_,ix_push read kind,?_⟩
  split
  · rwa [eval_shift]
  · exact ok

private def tail : Roles := [.proof,.index,.motive]

private theorem motive_read {x y} (ix : readIx ks x = some y) :
    resolve (ks ++ tail) (.motive (ks.length+2) x) .nil =
      some (.motive (ks.count .motive) y) := by
  have slot : (ks ++ tail)[ks.length+2]? = some .motive := by simp [tail]
  have count : ((ks ++ tail).take (ks.length+2)).count .motive = ks.count .motive := by
    rw [List.take_append]
    simp [tail,List.take_of_length_le (show ks.length ≤ ks.length+2 by omega)]
  simp [resolve,guard,slot,count,ix_append ix tail]

private theorem implication {dom body q named}
    (ne : dom ≠ Form.atom 0) (ok : resolve ks (.arr named q dom body) .nil = some a) :
    ∃ b, resolve ks dom .nil = some b ∧
      ∃ t, resolve (.proof :: ks) body .nil = some t ∧ .arr q b t = a := by
  simp [resolve,guard,Option.bind_eq_some_iff] at ok
  exact ok.2

private theorem apply_hypotheses {x y}
    (motive : μ (ks.count .motive) = P) (ready : Ready ks P ρ hs)
    (ix : readIx ks x = some y)
    (read : resolve (ks ++ tail) (projectedResult (ks.length+2) hs x) .nil = some a)
    (handler : holds v R ρ a δ μ) : P (eval ρ y) := by
  generalize size : hs.length = len
  induction len generalizing ks hs x a with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero size
    rw [projectedResult,motive_read ix] at read
    cases read
    rwa [holds,motive] at handler
  | succ len ih =>
    obtain ⟨⟨q,z⟩,hs,rfl⟩ := List.exists_cons_of_ne_nil
      (show hs ≠ [] from by intro h; simp [h] at size)
    rw [projectedResult] at read
    obtain ⟨b,field,t,rest,rfl⟩ := implication (by simp) read
    obtain ⟨w,r,target⟩ := ready (q,z) List.mem_cons_self
    obtain rfl := Option.some.inj (field.symm.trans (motive_read r))
    have more : Ready ks P ρ hs := fun item mem => ready item (List.mem_cons_of_mem _ mem)
    have arg : holds v R ρ (.motive (ks.count .motive) w) δ μ := by rwa [holds,motive]
    exact ih (ks:=.proof::ks) (hs:=shiftPending hs) (x:=shift x)
      (by simpa [List.count_cons] using motive) (more.push .proof)
      (by simpa using ix_push ix .proof) rest (handler arg) (by simpa [shiftPending] using size)

variable {k n arity : Nat} {m : Eliminators.Rule}

-- Strengthening the recursive relation does not change any ordinary
-- field type. For a direct child the original premise is still present.
private theorem premise (arg : Free k a ∨ ∃ xs, a = .family k xs ∧ FreeArgs k xs)
    (h : holds v (update R k (strengthen R k (unary P))) ρ a δ μ) :
    holds v R ρ a δ μ := by
  have lifted := field_mono arg (Y:=R k) (fun _ member => member.1) h
  rwa [update_self] at lifted

private theorem method {f t b}
    (pos : Positive k arity a)
    (base : resolve ks f .nil = some a)
    (projected : projectedArm m (.head k) (ks.length+2) hs f = some t)
    (read : resolve (ks ++ tail) t .nil = some b)
    (motive : μ (ks.count .motive) = P) (pending : Ready ks P ρ hs)
    (ready : Produces k v (update R k (strengthen R k (unary P))) [.inl n] ρ δ μ a)
    (handler : holds v R ρ b δ μ) : P n := by
  induction f generalizing ks a t b ρ δ μ hs arity with
  | all _ _ ih | allMotive _ _ ih | implicitNat _ ih =>
    simp [projectedArm,resolve,Option.bind_eq_some_iff] at base projected
    obtain ⟨_,inside,rfl⟩ := base
    obtain ⟨_,arm,rfl⟩ := projected
    simp [resolve,Option.bind_eq_some_iff] at read
    obtain ⟨_,res,rfl⟩ := read
    obtain ⟨x,body⟩ := ready
    cases pos
    all_goals
      rename_i sub
      first
      | exact ih sub inside arm res (by simpa [List.count_cons,Core.cons] using motive)
          (pending.push .typeVar) body (handler x)
      | exact ih sub inside arm res (by simpa [List.count_cons,Core.cons] using motive)
          (pending.push .motive) body (handler x)
      | exact ih sub inside arm res (by simpa [List.count_cons,Core.cons] using motive)
          (pending.push .index x) body (handler x)
  | arr _ q dom _ _ ih =>
    rw [projectedArm] at projected
    obtain ⟨slot,detect,rest⟩ := Option.bind_eq_some_iff.mp projected
    cases slot with
    | none =>
      obtain ⟨_,arm,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      by_cases nat : dom = .atom 0
      · simp [resolve,nat,Option.bind_eq_some_iff] at base read
        obtain ⟨_,inside,rfl⟩ := base
        obtain ⟨_,res,rfl⟩ := read
        obtain ⟨x,body⟩ := ready
        cases pos with
        | nat sub =>
          exact ih sub inside arm res (by simpa [List.count_cons] using motive)
            (pending.push .index x) body (handler x)
      · obtain ⟨_,field,_,inside,rfl⟩ := implication nat base
        obtain ⟨_,arg,_,res,rfl⟩ := implication nat read
        obtain rfl := Option.some.inj (arg.symm.trans (resolve_append field tail))
        cases pos with
        | field guard sub =>
          exact ih sub inside arm res (by simpa [List.count_cons] using motive)
            (pending.push .proof) ready.2 (handler (premise guard ready.1))
    | some x =>
      obtain ⟨_,rfl⟩ := recursiveIndex_some detect
      obtain ⟨_,arm,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨_,field,_,inside,rfl⟩ := implication (by simp) base
      obtain ⟨_,arg,_,res,rfl⟩ := implication (by simp) read
      obtain rfl := Option.some.inj (arg.symm.trans (resolve_append field tail))
      simp [resolve,Option.bind_eq_some_iff] at field
      obtain ⟨e,ix,rfl⟩ := field
      have child := ready.1
      simp only [holds,arguments,update,if_true,strengthen] at child
      have more : Ready ks P ρ (hs ++ [(q,x)]) := by
        intro item mem
        rcases List.mem_append.mp mem with earlier | last
        · exact pending item earlier
        · obtain rfl := List.mem_singleton.mp last
          exact ⟨e,ix,child.2 _ rfl⟩
      cases pos with
      | field _ sub =>
        exact ih sub inside arm res (by simpa [List.count_cons] using motive)
          (more.push .proof) ready.2 (handler child.1)
  | natArg _ x _ =>
    simp [projectedArm] at projected
    obtain ⟨rfl,rfl⟩ := projected
    simp [resolve,Option.bind_eq_some_iff] at base
    obtain ⟨_,readX,rfl⟩ := base
    simp [Produces,arguments] at ready
    subst n
    exact apply_hypotheses motive pending readX read handler
  | _ => simp [projectedArm] at projected

theorem motive_result {f t b}
    (pos : Positive k arity a) (base : resolve [] f .nil = some a)
    (projected : projectedArm m (.head k) 2 [] f = some t)
    (read : resolve [.proof,.index,.motive] t .nil = some b)
    (ready : Produces k v (update R k (strengthen R k (unary P))) [.inl n]
      ρ δ (Core.cons P μ) a)
    (handler : holds v R ρ b δ (Core.cons P μ)) : P n :=
  method pos base projected read rfl (by simp [Ready]) ready handler

#print axioms motive_result
end No.IndexPositive

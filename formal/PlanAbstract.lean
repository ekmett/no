import IndexScope

/- A motive abstracts the supplied ambient naturals in declaration order.
   The rightmost argument occupies de Bruijn slot zero. Renaming lifts
   through every inner binder, including types nested in family arguments. -/
namespace No.Pattern
open Index

-- Traverse the formals from the inside out. An unselected variable
-- crosses the entire new telescope and remains an ambient reference.
private def locate : List Nat → Nat → Nat
  | [], i => i
  | j :: js, i => if i = j then 0 else locate js i + 1

def abstractMotive (slots : List Nat) (goal : Ty) : Ty :=
  ren (locate slots.reverse) id goal

-- Instantiating at a renamed tuple acts by that same renaming if
-- unselected variables are fixed. The proof permits repeated slots.
private theorem mapped_lookup (js : List Nat) (f : Nat → Nat) (i : Nat) :
    extend (js.reverse.map (Ix.var ∘ f)) Ix.var (locate js i) =
      .var (if i ∈ js then f i else i) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.reverse_cons,List.map_append,List.map_singleton,extend_snoc,locate]
    split
    · subst_vars; simp [Core.cons]
    · next neq => simpa [Core.cons,neq] using ih

theorem inst_abstract_renamed (xs : List Nat) (p : Ty) {f : Nat → Nat}
    (fixed : ∀ i, i ∉ xs → f i = i) :
    instMany (abstractMotive xs p) ((xs.map f).map Ix.var) = ren f id p := by
  have natural (i : Nat) :
      extend ((xs.map f).map Ix.var) Ix.var (locate xs.reverse i) =
        replace (Ix.var ∘ f) (.var i) := by
    have eq := mapped_lookup xs.reverse f i
    simp only [List.reverse_reverse,List.mem_reverse] at eq
    rw [List.map_map,eq]
    by_cases hit : i ∈ xs
    · simp [hit,replace]
    · simp [hit,replace,fixed i hit]
  have square := mixed_square (σ:=Ix.var) (τ:=Ty.tvar) (τ':=Ty.tvar)
    (μ:=id) (μ':=id) (κ:=id) natural (fun _ => rfl) p
  rw [show mixed Ix.var Ty.tvar p = p from instMany_nil p] at square
  exact square

theorem inst_abstractMotive (slots : List Nat) (goal : Ty) :
    instMany (abstractMotive slots goal) (slots.map Ix.var) = goal := by
  simpa [ren,renAll_id] using inst_abstract_renamed slots goal (f:=id) (fun _ _ => rfl)

#print axioms inst_abstract_renamed

-- Raising an out-of-scope natural never makes it match a selected slot.
-- An unselected name crosses every new binder in either order.
private theorem locate_raise {n : Nat} {js : List Nat} (bound : ∀ i ∈ js, i < n) :
    Scope.raise (n + js.length) ∘ locate js = locate js ∘ Scope.raise n := by
  have fixed {j : Nat} (below : j < n) (i) : Scope.raise n i = j ↔ i = j := by
    clear bound
    induction n generalizing i j with
    | zero => contradiction
    | succ n ih =>
      cases j <;> cases i <;> simp [Scope.raise,Core.liftIndex]
      exact ih (Nat.lt_of_succ_lt_succ below) _
  induction js with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨inside,rest⟩ := List.forall_mem_cons.mp bound
    funext i
    simp only [Function.comp_apply,List.length_cons,Nat.add_succ,Scope.raise,
      locate,fixed inside]
    split
    · rfl
    · exact congrArg Nat.succ (congrFun (ih rest) i)

theorem abstractMotive_fits {p : Ty} {m u n : Nat} (slots : List Nat)
    (ok : p.fitsIn m u n) (bound : ∀ i ∈ slots, i < n) :
    (abstractMotive slots p).fitsIn m u (n + slots.length) := by
  have commute := locate_raise (n:=n) (js:=slots.reverse) (by simpa using bound)
  rw [List.length_reverse] at commute
  apply (Scope.ty_scope ..).mpr
  rw [abstractMotive,ren,renAll_comp,commute]
  change renAll (locate slots.reverse ∘ Scope.raise n) (id ∘ Scope.raise u)
    (id ∘ Scope.raise m) p = _
  rw [← renAll_comp,(Scope.ty_scope ..).mp ok]

-- Replacing a shadowed ambient occurrence with its formal changes a
-- noncanonical body, even though both specialize to the same goal.
def canonical (slots : List Nat) (p : Ty) : Prop :=
  ren (fun i => if i < slots.length then i else locate slots.reverse (i - slots.length)) id p = p

private theorem formal {js : List Nat} (distinct : js.Nodup) {i : Nat} (h : i < js.length) :
    extend js.reverse id i ∈ js ∧ locate js (extend js.reverse id i) = i := by
  induction js generalizing i with
  | nil => contradiction
  | cons j js ih =>
    rw [List.reverse_cons,extend_snoc]
    cases i with
    | zero => simp [Core.cons,locate]
    | succ i =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
      obtain ⟨mem,atIx⟩ := ih rest (Nat.lt_of_succ_lt_succ h)
      have ne : extend js.reverse id i ≠ j := by rintro rfl; exact fresh mem
      exact ⟨List.mem_cons_of_mem _ mem,by rw [Core.cons,locate,if_neg ne,atIx]⟩

private theorem rebind {slots : List Nat} (distinct : slots.Nodup) (i : Nat) :
    locate slots.reverse (extend slots id i) =
      if i < slots.length then i else locate slots.reverse (i - slots.length) := by
  split
  · rename_i lt
    have nd : slots.reverse.Nodup :=
      List.pairwise_reverse.mpr (List.Pairwise.imp (fun h => Ne.symm h) distinct)
    simpa only [List.reverse_reverse] using
      (formal nd (i:=i) (by simpa using lt)).2
  · rename_i ge
    have eq := extend_outer slots id (i - slots.length)
    rw [Nat.sub_add_cancel (Nat.le_of_not_gt ge)] at eq
    rw [eq]; rfl

theorem abstractMotive_inst {slots : List Nat} (distinct : slots.Nodup) (p : Ty) :
    abstractMotive slots (instMany p (slots.map Ix.var)) = p ↔ canonical slots p := by
  let f := locate slots.reverse
  let g := fun i => if i < slots.length then i else f (i - slots.length)
  have undo (t : Ty) : mixed Ix.var Ty.tvar t = t := instMany_nil t
  have square := mixed_square (σ:=extend (slots.map Ix.var) Ix.var) (σ':=Ix.var)
    (τ:=Ty.tvar) (τ':=Ty.tvar) (ν:=g) (ν':=f) (μ:=id) (μ':=id) (κ:=id)
    (fun i => by
      have eq : extend (slots.map Ix.var) Ix.var i = .var (extend slots id i) :=
        congrFun (extend_map Ix.var slots id).symm i
      rw [eq,replace,Function.comp_apply]
      exact congrArg Ix.var (rebind distinct i).symm)
    (fun _ => rfl) p
  rw [undo] at square
  exact iff_of_eq (congrArg (· = p) square.symm)

theorem abstractMotive_eq_iff {slots : List Nat} (distinct : slots.Nodup) (goal p : Ty) :
    abstractMotive slots goal = p ↔
      canonical slots p ∧ instMany p (slots.map Ix.var) = goal := by
  constructor
  · rintro rfl
    exact ⟨(abstractMotive_inst distinct _).mp (by rw [inst_abstractMotive]),
      inst_abstractMotive _ _⟩
  · rintro ⟨ok,rfl⟩
    exact (abstractMotive_inst distinct p).mpr ok

-- Renaming mixed binders transports free variables structurally.
-- A single fresh name tests independence from all the marked names.
def forget (names : List Nat) (fresh i : Nat) := if i ∈ names then fresh else i

theorem independent_iff {names : List Nat} {fresh : Nat} (unused : fresh ∉ names) (p : Ty) :
    ren (forget names fresh) id p = p ↔
      ∀ f : Nat → Nat, (∀ i, i ∉ names → f i = i) → ren f id p = p := by
  constructor
  · intro fixed f same
    have skip : f ∘ forget names fresh = forget names fresh := by
      funext i
      simp only [Function.comp_apply,forget]
      split
      · exact same _ unused
      · next h => exact same _ h
    calc
      ren f id p = ren f id (ren (forget names fresh) id p) := congrArg _ fixed.symm
      _ = ren (forget names fresh) id p := by rw [ren,ren,renAll_comp,skip]; rfl
      _ = p := fixed
  · intro all
    exact all _ fun i h => by simp [forget,h]

private theorem locate_mapped (f : Nat → Nat) (js : List Nat) (i : Nat)
    (same : ∀ j ∈ js, f i = f j ↔ i = j) (outside : i ∉ js → f i = i) :
    locate (js.map f) (f i) = locate js i := by
  induction js with
  | nil => exact outside (by simp)
  | cons j js ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp same
    simp only [List.map_cons,locate,head]
    split
    · rfl
    · next ne => rw [ih tail (fun miss => outside (by simp [ne,miss]))]

-- Renaming the arguments and the result together leaves the
-- abstraction unchanged. The reverse need only recover this
-- particular result and the positions selected by its tuple.
theorem abstractMotive_reindex {xs : List Nat} {p : Ty} {f g : Nat → Nat}
    (outside : ∀ i, i ∉ xs → f i = i)
    (selected : ∀ j ∈ xs, g (f j) = j)
    (recover : ∀ i, f (g (f i)) = f i)
    (restore : ren g id (ren f id p) = p) :
    abstractMotive (xs.map f) (ren f id p) = abstractMotive xs p := by
  have eq : locate (xs.map f).reverse ∘ f = locate xs.reverse ∘ (g ∘ f) := by
    rw [← List.map_reverse]
    funext i
    change locate _ (f i) = locate _ (g (f i))
    refine (congrArg (locate (xs.reverse.map f)) (recover i).symm).trans ?_
    apply locate_mapped
    · intro j mem
      rw [recover]
      constructor
      · exact fun hit => (congrArg g hit).trans (selected j (List.mem_reverse.mp mem))
      · intro hit; rw [← recover i,hit]
    · exact fun miss => outside _ (by simpa using miss)
  calc
    _ = ren (locate (xs.map f).reverse ∘ f) id p := by
      unfold abstractMotive ren
      rw [renAll_comp]; rfl
    _ = ren (locate xs.reverse ∘ (g ∘ f)) id p := by rw [eq]
    _ = abstractMotive xs (ren g id (ren f id p)) := by
      unfold abstractMotive ren
      rw [renAll_comp,renAll_comp]; rfl
    _ = _ := by rw [restore]

#print axioms abstractMotive_reindex

private theorem locate_index (xs : List Nat) (i : Nat) :
    locate xs i = (xs.idxOf? i).getD (i + xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : i = x
    · subst x; simp [locate,List.idxOf?_cons]
    · rw [locate,if_neg eq,ih,List.idxOf?_cons,if_neg (by simpa using Ne.symm eq)]
      cases xs.idxOf? i <;> rfl

-- The rightmost occurrence supplies the formal. A name outside the
-- tuple crosses every binder, so the two arities must agree.
theorem abstractMotive_agree {xs ys names : List Nat} {fresh : Nat} {p : Ty}
    (unused : fresh ∉ names) (fixed : ren (forget names fresh) id p = p)
    (size : xs.length = ys.length)
    (same : ∀ i, i ∉ names → xs.reverse.idxOf? i = ys.reverse.idxOf? i) :
    abstractMotive xs p = abstractMotive ys p := by
  have eq : locate xs.reverse ∘ forget names fresh = locate ys.reverse ∘ forget names fresh := by
    funext i
    have outside : forget names fresh i ∉ names := by unfold forget; split <;> assumption
    simp only [Function.comp_apply,locate_index,List.length_reverse,size,same _ outside]
  rw [← fixed]
  unfold abstractMotive ren
  rw [renAll_comp,renAll_comp,eq]

#print axioms independent_iff
#print axioms abstractMotive_agree

-- A nested binder stays local while an unrelated ambient index crosses
-- both new binders. The first formal is the outer one.
example : abstractMotive [2,0] (.pi .one (.motive 0 [.var 0,.var 3,.var 1,.var 2])) =
    .pi .one (.motive 0 [.var 0,.var 2,.var 1,.var 4]) := rfl

-- Copying the ambient variable instead of using the newly bound index
-- produces the same instance, so testing specialization alone is weak.
example :
    let shadow := Ty.pi .one (.ne (.var 0) (.var 3))
    let localUse := Ty.pi .one (.ne (.var 0) (.var 1))
    instMany shadow [.var 1] = instMany localUse [.var 1] ∧ ¬ canonical [1] shadow :=
  ⟨rfl,by intro h; cases h⟩

-- A repeated slot identifies two different formals even without copies.
example :
    let p := Ty.ne (.var 0) (.var 1)
    canonical [0,0] p ∧ abstractMotive [0,0] (instMany p [.var 0,.var 0]) ≠ p :=
  ⟨rfl,by decide⟩

#print axioms inst_abstractMotive
#print axioms abstractMotive_fits
#print axioms abstractMotive_eq_iff
end No.Pattern

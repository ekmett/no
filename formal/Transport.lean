import Inheritance

/- Changing the representation of a recursive request. An interpretation
   justifies each rewritten entry. Descent and the output family depend
   on syntax, so their columns must be preserved literally. -/
namespace No.Coverage.Schedule
open No.Totality

-- A semantic observation of a field can be used inside a larger spine
-- provided application respects equality of observations.
def Compositional {α : Type} (read : P → α) :=
  ∀ {f g x y}, read f = read g → read x = read y → read (.app f x) = read (.app g y)

structure Rewrite {α : Type} (read : P → α) (changed : List Nat) (xs ys : Row) : Prop where
  length_eq : xs.length = ys.length
  meaning : ∀ i, read (assignment xs i) = read (assignment ys i)
  untouched : ∀ i, i ∉ changed → xs[i]? = ys[i]?

variable {α : Type} {read : P → α} {xs ys zs : Row} {is js : List Nat} {p : Plan}

theorem Rewrite.refl : Rewrite read [] xs xs :=
  ⟨rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem Rewrite.set {i x y} (hit : xs[i]? = some x) (eq : read x = read y) :
    Rewrite read [i] xs (xs.set i y) := by
  refine ⟨List.length_set.symm,?_,?_⟩
  · intro j
    by_cases same : i = j
    · subst j
      simpa only [assignment,hit,List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).1,
        Option.getD_some] using eq
    · simp only [assignment,List.getElem?_set_ne same]
  · intro j away
    exact (List.getElem?_set_ne (fun h => away (by simp [h]))).symm

theorem Rewrite.trans (h : Rewrite read is xs ys) (k : Rewrite read js ys zs) :
    Rewrite read (is ++ js) xs zs := by
  refine ⟨h.length_eq.trans k.length_eq,fun i => (h.meaning i).trans (k.meaning i),?_⟩
  intro i ne
  simp only [List.mem_append,not_or] at ne
  exact (h.untouched i ne.1).trans (k.untouched i ne.2)

theorem Rewrite.part_eq (h : Rewrite read is xs ys) (app : Compositional read) (e : P) :
    read (part xs e) = read (part ys e) := by
  induction e with
  | var i => exact h.meaning i
  | symbol => rfl
  | app _ _ l r => exact app l r

-- The complete telescope is significant, even for arguments with no
-- linear slot. Its outer grade controls whether the body may capture.
def Field.trace (f : Field) (body : Levels.Steps) : Levels.Steps :=
  Levels.argument f.grade (f.args.foldr (fun x t => .lam x.grade t) body)

theorem Rewrite.exec (h : Rewrite read is xs ys) (app : Compositional read)
    (e : P) (observe : α → Levels.Steps) (gs : List Kernel.Grade) :
    Levels.exec gs (observe (read (part xs e))) = Levels.exec gs (observe (read (part ys e))) := by
  rw [h.part_eq app]

def Transport (p : Plan) (read : P → α) (xs ys : Row) :=
  ∃ changed, Rewrite read changed xs ys ∧
    ∀ i ∈ p.order :: vars p.output, i ∉ changed

theorem Transport.refl : Transport p read xs xs :=
  ⟨[],.refl,by simp⟩

theorem Transport.trans (h : Transport p read xs ys) (k : Transport p read ys zs) :
    Transport p read xs zs := by
  obtain ⟨_,r,a⟩ := h
  obtain ⟨_,s,b⟩ := k
  exact ⟨_,r.trans s,fun i hi => by simp [a i hi,b i hi]⟩

theorem Transport.length_eq (h : Transport p read xs ys) : xs.length = ys.length := by
  obtain ⟨_,r,_⟩ := h
  exact r.length_eq

theorem Transport.protected_eq (h : Transport p read xs ys) {i}
    (hit : i ∈ p.order :: vars p.output) : xs[i]? = ys[i]? := by
  obtain ⟨_,r,fix⟩ := h
  exact r.untouched i (fix i hit)

theorem Transport.part_eq (h : Transport p read xs ys) (app : Compositional read) (e : P) :
    read (part xs e) = read (part ys e) := by
  obtain ⟨_,r,_⟩ := h
  exact r.part_eq app e

theorem Transport.field_eq (h : Transport p read xs ys) (app : Compositional read)
    (f : Field) (e : P) (observe : α → Levels.Steps) (gs : List Kernel.Grade) :
    Levels.exec gs (f.trace (observe (read (part xs e)))) =
    Levels.exec gs (f.trace (observe (read (part ys e)))) := by
  obtain ⟨_,r,_⟩ := h
  exact r.exec app e (f.trace ∘ observe) gs

theorem Transport.rank_eq (h : Transport p read xs ys) : rank p xs = rank p ys := by
  rw [rank,rank,h.protected_eq (List.mem_cons_self ..)]

theorem Transport.target_eq (h : Transport p read xs ys) : target p xs = target p ys := by
  apply agree
  intro i known
  rw [assignment,assignment,h.protected_eq (List.mem_cons_of_mem _ known)]

-- Keep the answer itself in the caller's namespace. This transports
-- membership in the result family, without identifying derivation trees.
def Transport.back (h : Transport p read xs ys) (y : Result p ys) : Result p xs :=
  ⟨y.val,y.property.1,by rw [h.target_eq]; exact y.property.2⟩

theorem Transport.back_val (h : Transport p read xs ys) (y : Result p ys) :
    (h.back y).val = y.val := rfl

theorem Transport.back_refl (y : Result p xs) :
    (Transport.refl (read:=read)).back y = y := rfl

theorem Transport.back_trans (h : Transport p read xs ys) (k : Transport p read ys zs)
    (y : Result p zs) : (h.trans k).back y = h.back (k.back y) := rfl

theorem Transport.resume {r root ks c cs s tree}
    (h : Transport p read (request s c.inputs) ys)
    (trace : Follows p r root ks (c::cs) s tree) (ready : Ready (rank p) tree)
    (y : Result p ys) :
    rank p ys < rank p root ∧
    ∃ k t, tree = .call (request s c.inputs) k ∧ Agree s t ks ∧ act t c.result = y.val ∧
      Follows p r root (observed ks c.result) cs t (k (h.back y)) ∧
      Ready (rank p) (k (h.back y)) := by
  cases trace with
  | call _ _ next matchEq follows =>
    cases ready with
    | call smaller after =>
      rw [←h.rank_eq]
      exact ⟨smaller,_,_,rfl,(matchEq (h.back y)).1,(matchEq (h.back y)).2,
        follows (h.back y),after (h.back y)⟩

#print axioms Rewrite.set
#print axioms Transport.trans
#print axioms Transport.field_eq
#print axioms Transport.target_eq
#print axioms Transport.back_trans
#print axioms Transport.resume
end No.Coverage.Schedule

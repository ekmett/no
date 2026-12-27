import LFSequenceRowsSound

/- A whole numeral must come from a strictly earlier declaration.
   An operand may also use its own written goal or an applied
   comparison bound in the type of its visible head. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative (Entry InScope arrayPrefix)
open Explicit (Raw)
open LFRelative.Sequence (Schedule)

namespace Numerals

inductive Tree : Raw → Prop where
  | name (i : Nat) : Tree (.atom (i+3))
  | literal {n : Nat} : n < 2^256 → Tree (.num n)
  | app {f x : Raw} : Tree f → Tree x → Tree (.app f x)

inductive Occurs (n : Nat) : Raw → Prop where
  | here : Occurs n (.num n)
  | body {b} : Occurs n b → Occurs n (.lam b)
  | left {f x : Raw} : Occurs n f → Occurs n (.app f x)
  | right {f x : Raw} : Occurs n x → Occurs n (.app f x)
  | domain {q a b} : Occurs n a → Occurs n (.pi q a b)
  | codomain {q a b} : Occurs n b → Occurs n (.pi q a b)

def Observed (t : Raw) (n : Nat) :=
  (∃ f x, t = .app f x) ∧ Tree t ∧ Occurs n t

private theorem scanned {t : Raw} {acc ns : List Nat} (hit : operands t acc = some ns) :
    Tree t ∧ ∀ n ∈ ns, Occurs n t ∨ n ∈ acc := by
  induction t,acc using operands.induct generalizing ns with
  | case1 i => cases hit; exact ⟨.name i,fun _ h => .inr h⟩
  | case2 n tail bound =>
    simp [operands,bound] at hit
    subst ns
    refine ⟨.literal bound,?_⟩
    intro k h
    rcases List.mem_cons.mp h with rfl|mem
    · exact .inl .here
    exact .inr mem
  | case3 _ _ big => simp [operands,big] at hit
  | case4 f x tail right left =>
    rw [operands] at hit
    obtain ⟨xs,hx,hf⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨a,first⟩ := left xs hf
    obtain ⟨b,last⟩ := right hx
    refine ⟨.app a b,?_⟩
    intro n h
    rcases first n h with seen|rest
    · exact .inl (.left seen)
    exact (last n rest).imp_left Occurs.right
  | case5 _ _ a b c => rw [operands.eq_4 _ _ a b c] at hit; contradiction

theorem source {ds : Array Entry} {n j : Nat} (h : (n,j) ∈ facts ds) :
    ∃ d, ds[j]? = some d ∧ Observed d.ty n := by
  obtain ⟨⟨d,i⟩,row,mem⟩ := List.mem_flatMap.mp h
  dsimp only at mem
  split at mem <;> try contradiction
  rename_i f x eq
  cases seen : operands d.ty [] with
  | none => simp [seen] at mem
  | some ns =>
    obtain ⟨tree,occ⟩ := scanned seen
    simp [seen] at mem
    obtain ⟨_,present,rfl,rfl⟩ := mem
    exact ⟨d,by simpa using List.mem_zipIdx_iff_getElem?.mp row,
      ⟨_,_,eq⟩,tree,(occ _ present).resolve_right (by simp)⟩

private theorem indexed {entries : List (Nat × Nat)} {m : Std.HashMap Nat Nat} {n j : Nat}
    (h : (index entries m)[n]? = some j) : (n,j) ∈ entries ∨ m[n]? = some j := by
  unfold index at h
  induction entries generalizing m with
  | nil => exact .inr h
  | cons p es ih =>
    rcases ih h with rest|inserted
    · exact .inl (List.mem_cons_of_mem _ rest)
    rw [Std.HashMap.getElem?_insertIfNew] at inserted
    split at inserted
    · rename_i fresh
      exact .inl (List.mem_cons.mpr (.inl (Prod.ext (beq_iff_eq.mp fresh.1).symm
        (Option.some.inj inserted).symm)))
    exact .inr inserted

variable {s : Schedule} {i n : Nat}

-- The added arguments are variables, so every numeral beneath the
-- new lambdas already occurred in the original application.
theorem Occurs.expand_iff {t : Raw} {k : Nat} :
    Occurs n (Eta.expand k t) ↔ Occurs n t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [Eta.expand]
    constructor
    · intro h
      cases h with
      | body atBody =>
        cases ih.mp atBody with
        | left h => exact h
        | right h => cases h
    · intro h
      exact .body (ih.mpr (.left h))

#print axioms Occurs.expand_iff

theorem Occurs.accepted {t : Raw} (occ : Occurs n t) {test : Nat → Bool}
    (ok : everyLiteral test t) : test n := by
  induction occ with
  | here => exact ok
  | body _ ih => exact ih ok
  | left _ ih | domain _ ih => exact ih (Bool.and_eq_true_iff.mp ok).1
  | right _ ih | codomain _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2

private theorem scannedGoal {t : Raw} {tail : List Nat} (mem : n ∈ scanGoal t tail) :
    Occurs n t ∨ n ∈ tail := by
  induction t generalizing tail with
  | num v =>
    rw [scanGoal] at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl|rest
      · exact .inl .here
      exact .inr rest
    exact .inr mem
  | app f x hf hx =>
    rcases hf mem with atHead|rest
    · exact .inl (.left atHead)
    exact (hx rest).imp_left Occurs.right
  | pi q a b ha hb =>
    rcases ha mem with atDomain|rest
    · exact .inl (.domain atDomain)
    exact (hb rest).imp_left Occurs.codomain
  | _ => exact .inr mem

-- The comparison must appear after this natural in the same
-- declaration, before the end of the applied prefix.
def BoundAt (ty : Raw) (limit slot n : Nat) : Prop :=
  ∃ q r k h, (Eliminators.telescope ty).1[slot]? = some (q,.nat) ∧
    slot+k+1 < limit ∧
    (Eliminators.telescope ty).1[slot+k+1]? =
      some (r,.app (.app .lt (.var k)) (.num h)) ∧ n < h ∧ h < 2^256

private theorem applied_eq (limit : Nat) (ty : Raw) :
    applied limit ty = (Eliminators.telescope ty).1.take limit := by
  induction limit generalizing ty with
  | zero => simp [applied]
  | succ n ih => cases ty <;> simp [applied,Eliminators.telescope,ih]

private theorem upper_at {slot n limit ty}
    (ok : (upper (applied limit ty) slot).any (n < ·)) :
    BoundAt ty limit slot n := by
  simp only [Option.any_eq_true] at ok
  obtain ⟨h,hit,less⟩ := ok
  unfold upper at hit
  obtain ⟨_,field,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  rename_i q
  obtain ⟨⟨⟨r,t⟩,j⟩,mem,bound⟩ := List.mem_filterMap.mp (List.min?_mem hit)
  have pos := List.mem_zipIdx_iff_getElem?.mp mem
  dsimp only at bound pos
  unfold boundAt at bound
  split at bound <;> try contradiction
  rename_i k value
  split at bound <;> try contradiction
  rename_i seen
  cases bound
  rw [applied_eq,List.getElem?_take] at pos field
  split at pos <;> try contradiction
  split at field <;> try contradiction
  exact ⟨q,r,k,h,field,by omega,by rw [seen.1]; exact pos,of_decide_eq_true less,seen.2⟩

private theorem unroll_eq (t : Raw) (xs : List Raw) :
    unroll t xs = ((Eliminators.spine t).1, (Eliminators.spine t).2 ++ xs) := by
  induction t generalizing xs <;> simp [unroll,Eliminators.spine, *]

private theorem Occurs.present {t : Raw} (h : Occurs n t) : absent n t = false := by
  induction h <;> simp [absent, *]

theorem guarded_ok {ds : Array Entry} {stop n : Nat} {term : Raw}
    (ok : guarded ds stop term n) :
    ∃ i d xs, i < stop ∧ ds[i]? = some d ∧ Eliminators.spine term = (.atom (i+3),xs) ∧
      .num n ∈ xs ∧ ∀ slot x, xs[slot]? = some x → Occurs n x →
        x = .num n ∧ BoundAt d.ty xs.length slot n := by
  unfold guarded at ok
  simp only [unroll_eq,List.append_nil,Id.run] at ok
  split at ok <;> try contradiction
  rename_i i xs pair
  split at ok <;> try contradiction
  rename_i prior
  cases eq : ds[i]? with
  | none => simp [eq] at ok
  | some d =>
    simp [eq,pure,bind] at ok
    refine ⟨i,d,xs,prior,eq,pair,ok.1.2,?_⟩
    intro j x pos occ
    have hit := ok.2 x j (List.mem_zipIdx_iff_getElem?.mpr pos)
    unfold permitted at hit
    split at hit
    · exact ⟨by assumption, upper_at hit⟩
    rw [occ.present] at hit
    contradiction

#print axioms guarded_ok

-- The second premise only tightens the interval once applied.
-- Each intervening product shifts the comparison's reference.
#guard Id.run do
  let lt := fun k h => Raw.app (.app .lt (.var k)) (.num h)
  let inputs : Eliminators.Telescope :=
    [(.zero,.nat),(.zero,.nat),(.many,lt 1 5),(.one,lt 2 3)]
  let ds : Array Entry := #[⟨"a",.universe,[]⟩,
    ⟨"f",Eliminators.products inputs (.atom 3),["pi","pi","arrow","arrow"]⟩]
  let call := fun args => Eliminators.apps (.atom 4) args
  let valid := fun args => guarded ds 2 (call args) 3
  return upper inputs 0 == some 3 && (upper inputs 1).isNone &&
    valid [.num 3,.num 1,.decide] && !valid [.num 3,.num 1] &&
    !valid [.num 3,.num 1,.decide,.decide] && !valid [.num 3,.num 3,.decide] &&
    !valid [.num 1,.num 3,.decide] && !valid [.num 3,.app (.atom 5) (.num 3),.decide] &&
    !guarded ds 1 (call [.num 3,.num 1,.decide]) 3 && !guarded ds 2 (.num 3) 3

-- Passing the guard through as a lambda argument does not justify
-- the numeral. Supplying it before the lambdas does.
#guard Id.run do
  let a := Raw.atom 3
  let premise := Raw.app (.app .lt (.var 0)) (.num 3)
  let ty := Raw.pi .zero .nat (.pi .many premise (.pi .one a (.pi .one a a)))
  let ds : Array Entry := #[⟨"a",.universe,[]⟩,⟨"f",ty,["pi","arrow","arrow","arrow"]⟩]
  let first := Raw.app (.atom 4) (.num 2)
  let full := Eta.expand 2 (.app first .decide)
  return guarded ds 2 (Eta.core full) 2 && !guarded ds 2 (Eta.core (Eta.expand 3 first)) 2 &&
    !everyLiteral (fun n => n != 2) full && everyLiteral (fun n => n == 2) full

def Earlier (s : Schedule) (stop n : Nat) :=
  ∃ j d, j < stop ∧ s.decls[j]? = some d ∧ InScope j d.ty ∧
    (∃ k, (arrayPrefix s.decls.toArray j).formed d.ty = some k) ∧ Observed d.ty n

def Written (s : Schedule) (start i n : Nat) :=
  ∃ g, siteAt s.decls.toArray s.queries.toArray start s.targets.length i = some g ∧
    Occurs n g.ty

-- Independent operands may exchange names. All other arguments
-- retain their exact syntax and slot, including repeated literals.
def SameSlots (xs ys : List Raw) :=
  xs.length = ys.length ∧ ∀ (i : Nat) (x : Raw), (∀ k, x ≠ .atom k) → (xs[i]? = some x ↔ ys[i]? = some x)

def SameSpine (a b : Raw) :=
  (Eliminators.spine a).1 = (Eliminators.spine b).1 ∧
    SameSlots (Eliminators.spine a).2 (Eliminators.spine b).2

-- A nonempty outer spine has no leading lambda. If the spine is
-- empty, the unchanged head is the entire term, including its binders.
private theorem SameSpine.core {a b : Raw} (h : SameSpine a b) :
    SameSpine (Eta.core a) (Eta.core b) := by
  have step (t : Raw) (used : (Eliminators.spine t).2.length ≠ 0) :
      Eta.core t = t := by
    cases t <;> first | contradiction | rfl
  by_cases left : (Eliminators.spine a).2.length = 0
  · have right := h.2.1.symm.trans left
    have eq : a = b := by
      rw [← Eliminators.spine_eq a, ← Eliminators.spine_eq b,
        List.length_eq_zero_iff.mp left, List.length_eq_zero_iff.mp right,h.1]
    rw [eq]
    exact ⟨rfl,rfl,fun _ _ _ => Iff.rfl⟩
  rw [step a left,step b (fun z => left (h.2.1.trans z))]
  exact h

private theorem expand_core (t : Raw) : ∃ k, t = Eta.expand k (Eta.core t) := by
  unfold Eta.core
  cases hit : Eta.peel t with
  | none => exact ⟨0,rfl⟩
  | some p =>
    obtain ⟨k,u⟩ := p
    exact ⟨k,(Eta.peel_ok hit).1⟩

-- Only the original arguments may justify a fresh literal. A later
-- comparison passed through by eta expansion cannot supply a bound.
def EarlierGuard (s : Schedule) (stop n : Nat) (term : Raw) :=
  ∃ j d xs depth, j < stop ∧ s.decls[j]? = some d ∧ InScope j d.ty ∧
    (∃ k, (arrayPrefix s.decls.toArray j).formed d.ty = some k) ∧
    term = Eta.expand depth (Eta.core term) ∧
    Eliminators.spine (Eta.core term) = (.atom (j+3),xs) ∧ .num n ∈ xs ∧
    ∀ slot x, xs[slot]? = some x → Occurs n x →
      x = .num n ∧ BoundAt d.ty xs.length slot n

def SourceAt (s : Schedule) (start i n : Nat) (term : Raw) :=
  let stop := if i < s.targets.length then start+i else s.decls.length
  n < 2^256 ∧ (Earlier s stop n ∨ Written s start i n ∨ EarlierGuard s stop n term)
end Numerals

open Numerals (Earlier Written SourceAt Occurs everyLiteral)
variable {s : Schedule} {i n : Nat} {row : Row} {c : Candidate}

private theorem Problem.checked_literal (p : Problem s)
    (atRow : p.rows[i]? = some row) (mem : c ∈ row)
    {term : Raw} (render : ∀ test, everyLiteral test term = everyLiteral test c.term)
    (same : Numerals.SameSpine term c.term) (occ : Occurs n term) :
    SourceAt s p.start i n term ∧
      (Numerals.wholeLiteral c.term → i < s.targets.length ∧ Earlier s (p.start+i) n) := by
  have observed := List.all_eq_true.mp (List.all_eq_true.mp p.observed (row,i)
    (List.mem_zipIdx_iff_getElem?.mpr atRow)) c mem
  obtain ⟨bounded,read⟩ := Bool.and_eq_true_iff.mp observed
  rw [←render] at read
  have test := occ.accepted read
  simp only [Numerals.available,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    Option.any_eq_true,List.contains_iff,List.size_toArray] at test
  obtain ⟨small,found⟩ := test
  rcases found with (found | written) | guardHit
  · obtain ⟨j,hit,lt⟩ := found
    split at hit
    · have seen := (Numerals.indexed hit).resolve_right (by simp)
      obtain ⟨d,slot,occ⟩ := Numerals.source seen
      rw [List.getElem?_toArray] at slot
      obtain ⟨_,formed⟩ := Option.isSome_iff_exists.mp p.formed
      have checked := LFRelative.all_formed formed slot
      rw [Nat.zero_add] at checked
      refine ⟨⟨small,.inl ⟨j,d,lt,slot,checked.1,checked.2,occ⟩⟩,?_⟩
      intro whole
      have bound : i < s.targets.length := by simpa [whole] using bounded
      rw [if_pos bound] at lt
      exact ⟨bound,j,d,lt,slot,checked.1,checked.2,occ⟩
    · simp at hit
  · split at written
    · contradiction
    rename_i app
    split at written <;> try contradiction
    cases hit : siteAt s.decls.toArray s.queries.toArray p.start s.targets.length i with
    | none => simp [hit] at written
    | some g =>
      simp [hit] at written
      have present := (Numerals.scannedGoal (tail:=[]) (t:=g.ty) written).resolve_right (by simp)
      exact ⟨⟨small,.inr (.inl ⟨g,hit,present⟩)⟩,fun h => False.elim (app h)⟩
  · obtain ⟨j,d,xs,lt,slot,head,has,all⟩ := Numerals.guarded_ok guardHit
    rw [List.getElem?_toArray] at slot
    obtain ⟨_,formed⟩ := Option.isSome_iff_exists.mp p.formed
    have checked := LFRelative.all_formed formed slot
    rw [Nat.zero_add] at checked
    obtain ⟨depth,expanded⟩ := Numerals.expand_core term
    obtain ⟨root,len,positions⟩ := same.core
    rw [head] at root len positions
    refine ⟨⟨small,.inr (.inr ⟨j,d,(Eliminators.spine (Eta.core term)).2,depth,lt,slot,
      checked.1,checked.2,expanded,Prod.ext root rfl,?_,?_⟩)⟩,?_⟩
    · obtain ⟨pos,get⟩ := List.mem_iff_getElem?.mp has
      exact List.mem_of_getElem? ((positions pos (.num n) (by simp)).mpr get)
    · intro i x found occurs
      have named : ∀ k, x ≠ .atom k := by rintro _ rfl; cases occurs
      rw [len]
      exact all i x ((positions i x named).mp found) occurs
    · intro whole
      unfold Numerals.wholeLiteral at whole
      split at whole <;> try contradiction
      rename_i m eq
      simp [eq,show Eta.core (.num m) = .num m from rfl,Eliminators.spine] at head

theorem Problem.operand_source (p : Problem s)
    (atRow : p.rows[i]? = some row) (mem : c ∈ row)
    {term : Raw} (render : ∀ test, everyLiteral test term = everyLiteral test c.term)
    (same : Numerals.SameSpine term c.term) (occ : Occurs n term) : SourceAt s p.start i n term :=
  (p.checked_literal atRow mem render same occ).1

theorem Problem.prior_num (p : Problem s)
    (atRow : p.rows[i]? = some row) (mem : c ∈ row) (eq : c.term = .num n) :
    i < s.targets.length ∧ Earlier s (p.start+i) n :=
  (p.checked_literal atRow mem (term:=.num n) (by rw [eq]; exact fun _ => rfl)
    (by rw [eq]; exact ⟨rfl,rfl,fun _ _ _ => Iff.rfl⟩) .here).2
    (by rw [eq]; rfl)

#print axioms Numerals.source
#print axioms Problem.operand_source
#print axioms Problem.prior_num
end No.LFSequencePlan

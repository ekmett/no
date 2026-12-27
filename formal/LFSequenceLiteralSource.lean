import LFSequenceQueryEndpointSound
import LFSequencePropagationSound
import LFSequenceRowsSound

/- A whole numeral can use a strictly earlier declaration or a
   public bound, query requirement or source check on its own slot.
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

private theorem source_order (ds : Array Entry) :
    (facts ds).Pairwise fun x y => x.2 ≤ y.2 := by
  rw [facts,List.pairwise_flatMap]
  constructor
  · rintro ⟨d,i⟩ _
    dsimp only
    split <;> simp [List.pairwise_iff_getElem]
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    rw [List.getElem_zipIdx,List.getElem_zipIdx]
    dsimp only
    split <;> split <;> simp <;> grind

private theorem first_fact {n j : Nat} {ds : Array Entry} (present : (n,j) ∈ facts ds) :
    ∃ k, (index (facts ds))[n]? = some k ∧ k ≤ j := by
  have keep {m : Std.HashMap Nat Nat} {k : Nat} (old : m[n]? = some k) (xs : List (Nat × Nat)) :
      (index xs m)[n]? = some k := by
    induction xs generalizing m with
    | nil => exact old
    | cons p ps ih =>
      apply ih
      rw [Std.HashMap.getElem?_insertIfNew]
      split
      · rename_i add
        have eq := eq_of_beq add.1
        exact False.elim (add.2 (eq.symm ▸ Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [old])))
      exact old
  have order := source_order ds
  generalize facts ds = xs at *
  suffices ∀ m : Std.HashMap Nat Nat, m[n]? = none →
      ∃ k, (index xs m)[n]? = some k ∧ k ≤ j from this {} (by simp)
  induction xs with
  | nil => contradiction
  | cons p ps ih =>
    intro m absent
    obtain ⟨le,more⟩ := List.pairwise_cons.mp order
    by_cases eq : p.1 = n
    · have hit : (m.insertIfNew p.1 p.2)[n]? = some p.2 := by
        rw [Std.HashMap.getElem?_insertIfNew]
        simp [eq,Std.HashMap.mem_iff_isSome_getElem?,absent]
      refine ⟨_,keep hit ps,?_⟩
      rcases List.mem_cons.mp present with h|h
      · simp [←h]
      exact le _ h
    · exact ih ((List.mem_cons.mp present).resolve_left (fun h => eq (congrArg Prod.fst h.symm)))
        more (m.insertIfNew p.1 p.2) (by simp [Std.HashMap.getElem?_insertIfNew,eq,absent])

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

open LFRelative.Sequence (Query History scope)

-- An interval exists only with a genuine upper bound. Other direct
-- comparisons on this slot can intersect it but never widen it.
def DirectUpper (q : Query) (slot : Nat) :=
  q.arity = 0 ∧ ∃ h, q.goal = .app (.app .lt (.atom (slot+3))) (.num h) ∧ h < 2^256

def Respects (q : Query) (slot n : Nat) :=
  q.arity = 0 →
    (∀ h, q.goal = .app (.app .lt (.atom (slot+3))) (.num h) → h < 2^256 → n < h) ∧
    (∀ l, q.goal = .app (.app .lt (.num l)) (.atom (slot+3)) → l < 2^256 → l < n)

private def inside (w : Window) (n : Nat) :=
  w.lower ≤ n ∧ ∀ h, w.upper = some h → n < h

private theorem step (ws : Windows) (q : Query) (i n : Nat) :
    let old := ws[i]?.getD {}
    let next := (insert ws q)[i]?.getD {}
    (next.upper.isSome ↔ old.upper.isSome ∨ DirectUpper q i) ∧
    (inside next n ↔ inside old n ∧ Respects q i n) := by
  unfold insert
  split
  · rename_i j h eq goal
    by_cases ij : j = i
    · subst j
      by_cases small : h < 2^256
      · cases hi : (ws[i]?.getD {}).upper <;>
          simp [eq,goal,small,DirectUpper,Respects,inside,hi] <;> omega
      · simp [eq,goal,DirectUpper,Respects,inside,small]
    · split <;> simp [eq,goal,DirectUpper,Respects,inside,ij,Std.HashMap.getElem?_insert]
  · rename_i l j eq goal
    by_cases ij : j = i
    · subst j
      by_cases small : l < 2^256 <;>
        simp [eq,goal,DirectUpper,Respects,inside,small,Nat.max_le] <;> grind
    · split <;> simp [eq,goal,DirectUpper,Respects,inside,ij,Std.HashMap.getElem?_insert]
  · rename_i upper lower
    have no : ¬DirectUpper q i := fun ⟨a,h,eq,_⟩ => upper i h a eq
    have valid : Respects q i n := fun a =>
      ⟨fun h eq => False.elim (upper i h a eq),fun l eq => False.elim (lower l i a eq)⟩
    simp [no,valid]

private theorem fold (qs : List Query) (ws : Windows) (i n : Nat) :
    let old := ws[i]?.getD {}
    let next := (qs.foldl insert ws)[i]?.getD {}
    (next.upper.isSome ↔ old.upper.isSome ∨ ∃ q ∈ qs, DirectUpper q i) ∧
    (inside next n ↔ inside old n ∧ ∀ q ∈ qs, Respects q i n) := by
  induction qs generalizing ws with
  | nil => simp
  | cons q qs ih =>
    have ⟨a,b⟩ := step ws q i n
    have ⟨c,d⟩ := ih (insert ws q)
    simp [c,d,a,b,or_assoc,and_assoc]

theorem admitted_iff {qs : List Query} {i n : Nat} :
    admitted (windows qs) i n ↔
      (∃ q ∈ qs, DirectUpper q i) ∧ ∀ q ∈ qs, Respects q i n := by
  have ⟨a,b⟩ := fold qs {} i n
  simp [inside] at a b
  rw [← a,← b]
  unfold admitted Window.accepts windows
  cases (qs.foldl insert {})[i]?.getD {} with
  | mk lo hi => cases hi <;> simp

theorem admitted_upper {qs : List Query} {slot n : Nat}
    (ok : admitted (windows qs) slot n) :
    ∃ q ∈ qs, q.arity = 0 ∧ ∃ hi,
      q.goal = .app (.app .lt (.atom (slot+3))) (.num hi) ∧ n < hi ∧ hi < 2^256 := by
  obtain ⟨⟨q,mem,a,h,eq,small⟩,all⟩ := admitted_iff.mp ok
  exact ⟨q,mem,a,h,eq,(all q mem a).1 h eq small,small⟩

#print axioms admitted_iff
#print axioms admitted_upper

-- The lower bound alone supplies no finite interval. A bound on the next
-- declaration or a query with open positions cannot close this one.
#guard Id.run do
  let lt := fun x y => Raw.app (.app .lt x) y
  let upper := fun i h => (⟨lt (.atom (i+3)) (.num h),"",0⟩ : Query)
  let lower : Query := ⟨lt (.num 1) (.atom 4),"",0⟩
  let first := [lower,upper 2 4,{upper 1 3 with arity := 1},upper 1 (2^256)]
  let all := upper 1 5 :: first ++ [upper 1 3]
  return !admitted (windows first) 1 2 && admitted (windows first) 2 3 &&
    ([0,1,2,3,4].filter (admitted (windows all) 1) == [2]) &&
    ([0,1,2,3,4].filter (admitted (windows all.reverse) 1) == [2])

private theorem typed {ds : List Entry} {slot h : Nat} {d : Entry}
    (hit : ds[slot]? = some d) (ty : d.ty = .nat) (small : h < 2^256) :
    Schema.formed ds.toArray ds.length (.app (.app .lt (.atom (slot+3))) (.num h)) := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have prior : Schema.prior ds.toArray ds.length (slot+3) = some .nat := by
    simp [Schema.prior, arrayPrefix, lt, (List.getElem?_eq_some_iff.mp hit).choose_spec, ty]
  simp [Schema.formed, LFRelative.inScope, Eliminators.refs, Schema.objectWith,
    Schema.residualWith, Eliminators.comparisonType, Schema.namedField, Schema.indexSort,
    prior, small, lt, guard]

-- A public query can bound only the actual natural it names.
-- Its type is valid even before any answers have been installed.
def QueryBound (s : Schedule) (start i n j : Nat) :=
  s.targets[i]? = some (start+i) ∧
  (∃ d, s.decls[start+i]? = some d ∧ d.ty = .nat) ∧
  (∀ q ∈ s.queries, Respects q (start+i) n) ∧
  ∃ q h, s.queries[j]? = some q ∧ q.arity = 0 ∧
    q.goal = .app (.app .lt (.atom (start+i+3))) (.num h) ∧ n < h ∧ h < 2^256 ∧
    InScope s.decls.length q.goal ∧
    ∀ past : History, past.size = s.decls.length →
      (scope s.decls.toArray past).formed q.goal = some .object

-- A derived offer depends on the indicated public binding and a
-- nonempty chain of ground comparisons. It never supplies a query
-- variable or a literal in a different application's argument.
def DerivedBound (s : Schedule) (start i n : Nat) :=
  s.targets[i]? = some (start+i) ∧
  (∃ d, s.decls[start+i]? = some d ∧ d.ty = .nat) ∧
  (∀ q ∈ s.queries, Respects q (start+i) n) ∧
  Path s.decls.toArray start s.targets.length s.queries (start+i) n

-- A gap is relative to the visible inventory of this particular
-- slot. Every skipped number has its own earlier checked declaration.
def Gap (s : Schedule) (start i n : Nat) :=
  s.targets = List.range' start s.targets.length ∧ s.targets[i]? = some (start+i) ∧
  (∃ d, s.decls[start+i]? = some d ∧ d.ty = .nat) ∧
  ∃ lo, Endpoints.Origin s.decls.toArray start s.targets.length s.checks (start+i) lo ∧
    lo ≤ n ∧ n < 2^256 ∧ (∀ j < start+i, (n,j) ∉ facts s.decls.toArray) ∧
    ∀ k, lo ≤ k → k < n → Earlier s (start+i) k

-- A query guard comes from a registered proof at a terminal site.
-- It can suggest a literal even if a different proof is selected.
def QueryGap (s : Schedule) (start i n : Nat) :=
  let ds := s.decls.toArray
  let count := s.targets.length
  s.targets = List.range' start count ∧ s.targets[i]? = some (start+i) ∧
  (∃ d, s.decls[start+i]? = some d ∧ d.ty = .nat) ∧
  ∃ j g c t lo test,
    siteAt ds s.queries.toArray start count (count+j) = some g ∧
    localCheck ds start count g c ∧
    ({g with ty := c.actual} : Site).registeredCandidate ds start count c.term c.spineFuel = some c.base ∧
    t ∈ c.guards ∧ Endpoints.QueryOrigin ds start count s.queries (start+i) lo t test ∧
    lo ≤ n ∧ n < 2^256 ∧ (∀ k < start+i, (n,k) ∉ facts ds) ∧
    ∀ k, lo ≤ k → k < n → Earlier s (start+i) k ∨ Endpoints.Excluded s.queries (start+i) test k

-- An inverse comes from one field of one named proof available at
-- that query, including a proof declared after the binding. Its type
-- is a target for arithmetic, never an earlier premise for the slot.
def Inverted (s : Schedule) (start i n : Nat) :=
  s.targets[i]? = some (start+i) ∧
  ∃ (j : Nat) (q : Query) (k : Nat) (d : Entry), s.queries[j]? = some q ∧ q.arity = 0 ∧ q.arithmetic ∧
    s.decls[k]? = some d ∧ Schema.formed s.decls.toArray s.decls.toArray.size d.ty ∧
    Preimage.Origin s.decls.toArray start s.targets.length q.goal d.ty i n

def Offered (s : Schedule) (start i n : Nat) :=
  (∃ j, QueryBound s start i n j) ∨ (s.targets[i]? = some (start+i) ∧ Fixed.Proposed s (start+i) n) ∨
    DerivedBound s start i n ∨ Gap s start i n ∨ QueryGap s start i n ∨ Inverted s start i n

private theorem derived {start : Nat}
    (target : s.targets[i]? = some (start+i))
    (slot : ∃ d, s.decls[start+i]? = some d ∧ d.ty = .nat)
    (hit : admitted (propagate s.decls.toArray start s.targets.length s.queries) (start+i) n)
    (fresh : ¬admitted (windows s.queries) (start+i) n) :
    DerivedBound s start i n := by
  have respect := ((fold s.queries {} (start+i) n).2.mp (direct_weaker hit)).2
  exact ⟨target,slot,respect,path_of_admitted hit fresh⟩

private theorem SameSpine.whole {a b : Raw} (same : SameSpine a b)
    (whole : wholeLiteral b) (occ : Occurs n a) : a = .num n ∧ b = .num n := by
  unfold wholeLiteral at whole
  split at whole <;> try contradiction
  rename_i k
  have empty : (Eliminators.spine a).2.length = 0 := same.2.1
  have term : a = .num k := by
    rw [← Eliminators.spine_eq a,List.length_eq_zero_iff.mp empty,same.1]
    rfl
  rw [term] at occ
  cases occ
  exact ⟨term,rfl⟩

def SourceAt (s : Schedule) (start i n : Nat) (term : Raw) :=
  let stop := if i < s.targets.length then start+i else s.decls.length
  n < 2^256 ∧ (Earlier s stop n ∨ (term = .num n ∧ Offered s start i n) ∨
    Written s start i n ∨ EarlierGuard s stop n term)
end Numerals

open Numerals (Earlier Written SourceAt Occurs everyLiteral)
variable {s : Schedule} {i n : Nat} {row : Row} {c : Candidate}

theorem Problem.literal_goal (p : Problem s)
    (atRow : p.rows[i]? = some row) (mem : c ∈ row) (eq : c.term = .num n)
    (bound : i < s.targets.length) :
    ∃ d, s.decls[p.start+i]? = some d ∧ d.ty = .nat ∧ c.actual = .nat ∧ n < 2^256 := by
  obtain ⟨d,slot,_,checked⟩ := registered_bind p atRow bound
  rcases registered_or (checked c mem).2 with ok | ok | ok
  · simp [eq,Site.candidate,offer,inferred,result] at ok
  · simp [eq,Site.numeral,guard,Option.bind_eq_some_iff] at ok
    exact ⟨d,slot,ok.1.1,(checked c mem).1.trans ok.1.1,ok.1.2⟩
  · rw [eq] at ok; contradiction

private theorem Numerals.unseen {slot : Nat}
    (fresh : ¬(Numerals.index (Numerals.facts s.decls.toArray))[n]?.any (· < slot)) :
    ∀ j < slot, (n,j) ∉ Numerals.facts s.decls.toArray := by
  intro j before present
  obtain ⟨k,found,le⟩ := Numerals.first_fact present
  exact fresh (by simp [found, Nat.lt_of_le_of_lt le before])

private theorem Problem.earlier_num (p : Problem s) {slot : Nat}
    (hit : ∃ j, (Numerals.index (Numerals.facts s.decls.toArray))[n]? = some j ∧ j < slot) :
    Earlier s slot n := by
  obtain ⟨j,lookup,before⟩ := hit
  have seen := (Numerals.indexed lookup).resolve_right (by simp)
  obtain ⟨decl,atDecl,observed⟩ := Numerals.source seen
  rw [List.getElem?_toArray] at atDecl
  obtain ⟨_,formed⟩ := Option.isSome_iff_exists.mp p.formed
  have checked := LFRelative.all_formed formed atDecl
  rw [Nat.zero_add] at checked
  exact ⟨j,decl,before,atDecl,checked.1,checked.2,observed⟩

private theorem Problem.inverted (p : Problem s)
    (here : s.targets[i]? = some (p.start+i))
    (mem : (i,n) ∈ Numerals.preimages s.targets.length s.queries p.rows) :
    Numerals.Inverted s p.start i n := by
  obtain ⟨⟨q,j⟩,atQuery,found⟩ := List.mem_flatMap.mp mem
  have slot := List.mem_zipIdx_iff_getElem?.mp atQuery
  dsimp only at found
  split at found <;> try contradiction
  rename_i present
  obtain ⟨closed,computed⟩ := present
  rw [List.getElem?_toArray] at found
  have ord := (List.getElem?_eq_some_iff.mp slot).choose
  have get := List.getElem?_eq_getElem (l:=p.rows) (i:=s.targets.length+j) (by rw [p.size]; omega)
  rw [get,Option.getD_some] at found
  obtain ⟨candidate,inRow,req⟩ := List.mem_flatMap.mp found
  obtain ⟨_,g,site,_,checked⟩ := registered_at p get
  simp [siteAt,slot,Nat.not_lt_of_ge (Nat.le_add_right s.targets.length j)] at site
  subst g
  have auth := (checked candidate inRow).1
  simp [localCheck,closed,computed] at auth
  obtain ⟨extra,got⟩ := Option.isSome_iff_exists.mp auth.1
  rw [got,Option.getD_some] at req
  obtain ⟨⟨k,d,_,decl,eq⟩,formed,origin,_⟩ := Preimage.claim_ok (auth.2.trans got)
  rw [List.getElem?_toArray] at decl
  exact ⟨here,j,q,k,d,slot,closed,computed,decl,eq.symm ▸ formed,eq.symm ▸ origin _ req⟩

private theorem Problem.checked_literal (p : Problem s)
    (atRow : p.rows[i]? = some row) (mem : c ∈ row)
    {term : Raw} (render : ∀ test, everyLiteral test term = everyLiteral test c.term)
    (same : Numerals.SameSpine term c.term) (occ : Occurs n term) :
    SourceAt s p.start i n term ∧
      (Numerals.wholeLiteral c.term → i < s.targets.length ∧
        (Earlier s (p.start+i) n ∨ Numerals.Offered s p.start i n)) := by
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
      exact ⟨bound,.inl ⟨j,d,lt,slot,checked.1,checked.2,occ⟩⟩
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
      exact ⟨⟨small,.inr (.inr (.inl ⟨g,hit,present⟩))⟩,fun h => False.elim (app h)⟩
  · split at guardHit
    · rename_i whole
      have bound : i < s.targets.length := by simpa [whole] using bounded
      obtain ⟨actual,original⟩ := same.whole whole occ
      obtain ⟨d,slot,ty,_⟩ := p.literal_goal atRow mem original bound
      have here : s.targets[i]? = some (p.start+i) := by
        rw [p.order,List.getElem?_range' bound,Nat.one_mul]
      have offer : Numerals.Offered s p.start i n := by
        by_cases direct : Numerals.admitted (Numerals.windows s.queries) (p.start+i) n
        · obtain ⟨q,qmem,ground,h,eq,lt,smallH⟩ := Numerals.admitted_upper direct
          obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp qmem
          have formed : Schema.formed s.decls.toArray s.decls.length q.goal := by
            rw [eq]
            exact Numerals.typed slot ty smallH
          exact .inl ⟨j,here,⟨d,slot,ty⟩,(Numerals.admitted_iff.mp direct).2,q,h,get,ground,eq,
            lt,smallH,Schema.formed_scope formed,Schema.formed_ok formed⟩
        right
        simp only [Bool.or_eq_true] at guardHit
        rcases guardHit with ((((inverse | old) | suggested) | linked) | gap) | queryGap
        · exact .inr (.inr (.inr (.inr (p.inverted here (List.contains_iff_mem.mp inverse)))))
        · contradiction
        · exact .inl ⟨here,Fixed.offered (List.contains_iff_mem.mp suggested)⟩
        · exact .inr (.inl (Numerals.derived here ⟨d,slot,ty⟩ linked direct))
        · obtain ⟨lo,origin,le,hi,fresh,skipped⟩ := Endpoints.offered (List.contains_iff_mem.mp gap)
          refine .inr (.inr (.inl ⟨p.order,here,⟨d,slot,ty⟩,lo,origin,le,hi,Numerals.unseen fresh,?_⟩))
          intro k low high
          exact p.earlier_num (skipped k low high)
        · obtain ⟨t,member,lo,test,origin,le,hi,fresh,skipped⟩ :=
            Endpoints.query_offered (List.contains_iff_mem.mp queryGap)
          obtain ⟨r,atRows,found⟩ := List.mem_flatMap.mp member
          obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp atRows
          rw [List.getElem?_drop] at get
          obtain ⟨candidate,inRow,inTests⟩ := List.mem_flatMap.mp found
          obtain ⟨_,g,atSite,_,checked⟩ := registered_at p get
          obtain ⟨localOk,reg⟩ := checked candidate inRow
          refine .inr (.inr (.inr (.inl ⟨p.order,here,⟨d,slot,ty⟩,j,g,candidate,t,lo,test,
            atSite,localOk,reg,inTests,origin,le,hi,Numerals.unseen fresh,?_⟩)))
          intro k low high
          exact (skipped k low high).imp_left p.earlier_num
      exact ⟨⟨small,.inr (.inl ⟨actual,offer⟩)⟩,fun _ => ⟨bound,.inr offer⟩⟩
    rename_i app
    obtain ⟨j,d,xs,lt,slot,head,has,all⟩ := Numerals.guarded_ok guardHit
    rw [List.getElem?_toArray] at slot
    obtain ⟨_,formed⟩ := Option.isSome_iff_exists.mp p.formed
    have checked := LFRelative.all_formed formed slot
    rw [Nat.zero_add] at checked
    obtain ⟨depth,expanded⟩ := Numerals.expand_core term
    obtain ⟨root,len,positions⟩ := same.core
    rw [head] at root len positions
    refine ⟨⟨small,.inr (.inr (.inr ⟨j,d,(Eliminators.spine (Eta.core term)).2,depth,lt,slot,
      checked.1,checked.2,expanded,Prod.ext root rfl,?_,?_⟩))⟩,fun h => False.elim (app h)⟩
    · obtain ⟨pos,get⟩ := List.mem_iff_getElem?.mp has
      exact List.mem_of_getElem? ((positions pos (.num n) (by simp)).mpr get)
    · intro i x found occurs
      have named : ∀ k, x ≠ .atom k := by rintro _ rfl; cases occurs
      rw [len]
      exact all i x ((positions i x named).mp found) occurs

theorem Problem.operand_source (p : Problem s)
    (atRow : p.rows[i]? = some row) (mem : c ∈ row)
    {term : Raw} (render : ∀ test, everyLiteral test term = everyLiteral test c.term)
    (same : Numerals.SameSpine term c.term) (occ : Occurs n term) : SourceAt s p.start i n term :=
  (p.checked_literal atRow mem render same occ).1

theorem Problem.prior_num (p : Problem s)
    (atRow : p.rows[i]? = some row) (mem : c ∈ row) (eq : c.term = .num n) :
    i < s.targets.length ∧
      (Earlier s (p.start+i) n ∨ Numerals.Offered s p.start i n) :=
  (p.checked_literal atRow mem (term:=.num n) (by rw [eq]; exact fun _ => rfl)
    (by rw [eq]; exact ⟨rfl,rfl,fun _ _ _ => Iff.rfl⟩) .here).2
    (by rw [eq]; rfl)

#print axioms Numerals.source
#print axioms Problem.operand_source
#print axioms Problem.literal_goal
#print axioms Problem.prior_num
end No.LFSequencePlan

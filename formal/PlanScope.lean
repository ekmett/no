import IndexedUsage
import UseCount

/- The tape counts all grade-one binders together. A variable in
   evidence instead counts only the binders of its lexical kind. -/
namespace No.PlanTree
open Index
open Kernel (Grade)

private abbrev Var := Kind × Nat

private def shift (k : Kind) (v : Var) : Var :=
  (v.1, if k = v.1 then v.2+1 else v.2)

-- Crossing any binder can change the de Bruijn index. Only a linear
-- binder occupies a tape address.
def locate : Grades → Nat → Option (Kind × Nat)
  | [], _ => none
  | (k,q)::gs, j =>
    if q = .one then
      match j with
      | 0 => some (k,0)
      | j+1 => (locate gs j).map (shift k)
    else (locate gs j).map (shift k)

private theorem shift_iff (k w : Kind) (i : Nat) (a : Option Var) :
    a.map (shift k) = some (w,i) ↔
      (k = w → i ≠ 0) ∧ a = some (w, if k = w then i-1 else i) := by
  cases a with
  | none => simp
  | some v =>
    obtain ⟨u,l⟩ := v
    simp [shift]
    grind

private theorem use_bound {gs k i n m} (h : use k gs i n = .read m) : n ≤ m := by
  induction gs generalizing i n with
  | nil => cases h
  | cons g gs ih =>
    obtain ⟨w,q⟩ := g
    simp only [use] at h
    split at h
    · cases q <;> simp_all
    · exact Nat.le_trans (by split <;> omega) (ih h)

theorem locate_iff (gs : Grades) (k : Kind) (i j n : Nat) :
    locate gs j = some (k,i) ↔ use k gs i n = .read (n+j) := by
  induction gs generalizing i j n with
  | nil => simp [locate,use]
  | cons g gs ih =>
    obtain ⟨w,q⟩ := g
    by_cases hit : w = k ∧ i = 0
    · obtain ⟨rfl,rfl⟩ := hit
      cases q <;> cases j <;> simp [locate,shift,use] <;> grind
    have guard : (decide (w = k) && decide (i = 0)) = false := by simp; grind
    have nz : w = k → i ≠ 0 := by grind
    simp only [locate,use,guard]
    simp only [Bool.false_eq_true,if_false]
    by_cases live : q = .one
    · rw [if_pos live,if_pos live]
      cases j with
      | zero =>
        rw [Nat.add_zero]
        constructor
        · rintro ⟨⟩; exact False.elim (hit ⟨rfl,rfl⟩)
        · intro h; have := use_bound h; omega
      | succ j =>
        change (locate gs j).map (shift w) = _ ↔ _
        rw [Nat.add_comm j 1, ← Nat.add_assoc, ← ih, shift_iff, and_iff_right nz]
    · rw [if_neg live, if_neg live, ← ih, shift_iff, and_iff_right nz]

-- An index variable is checked in the natural namespace. A proof
-- variable must have the corresponding type in the object context.
private def Good (objects : List Ty) (indices : Nat) (a : Ty) : Var → Prop
  | (.proof,i) => objects[i]? = some a
  | (.index,i) => i < indices ∧ a = .base .nat
  | _ => False

private def Ranked (locals objects : List Ty) (gs : Grades) (indices : Nat) : Prop :=
  ∀ j : Nat, Option.Rel (Good objects indices) locals[j]? (locate gs j)

-- Ordinary ports exchange by type. A live natural used as an index
-- must instead keep its identity under every intervening binder.
inductive Label where
  | plain (a : Ty)
  | index (level : Nat)
  deriving DecidableEq

def Label.ty : Label → Ty
  | .plain a => a
  | .index _ => .base .nat

def Label.map (f : Ty → Ty) : Label → Label
  | .plain a => .plain (f a)
  | .index i => .index i

structure Scope where
  locals : List Ty
  objects : List Ty
  globals : List Ty
  -- Later slots are projections of generated products. Only a
  -- checked motive application can use such a slot as a head.
  ordinary : Nat
  grades : Grades
  motives : Nat
  types : Nat
  indices : Nat
  precise : Nat
  rank : Ranked locals objects grades indices

def Scope.context (s : Scope) := s.objects ++ s.globals

def outer (globals : List Ty) (ordinary : Nat) (precise := 0) : Scope :=
  ⟨[],[],globals,ordinary,signature globals,0,0,0,precise,by
    intro j
    have empty : locate (signature globals) j = none := by
      induction globals with
      | nil => rfl
      | cons x xs ih => simp [signature,locate] at *; exact ih
    simp only [empty,List.getElem?_nil]
    exact .none⟩

-- Every new object shifts lexical proof addresses. It shifts linear
-- positions only when that object itself needs one read.
private theorem olderObject (s : Scope) (a : Ty) (j : Nat) :
    Option.Rel (Good (a::s.objects) s.indices) s.locals[j]?
      ((locate s.grades j).map (shift .proof)) := by
  have valid := s.rank j
  generalize s.locals[j]? = t, locate s.grades j = v at valid ⊢
  cases valid with
  | none => exact .none
  | @some t v h =>
    apply Option.Rel.some
    obtain ⟨k,i⟩ := v
    cases k <;> simp_all [shift,Good]

def Scope.obj (s : Scope) (a : Ty) : Scope :=
  ⟨a::s.locals,a::s.objects,s.globals,s.ordinary,(.proof,.one)::s.grades,
    s.motives,s.types,s.indices,s.precise,by
    intro j
    cases j with
    | zero => exact .some rfl
    | succ j => exact olderObject s a j⟩

def Scope.underObject (s : Scope) (q : Grade) (a : Ty) (h : q ≠ .one) : Scope :=
  ⟨s.locals,a::s.objects,s.globals,s.ordinary,(.proof,q)::s.grades,
    s.motives,s.types,s.indices,s.precise,by
    intro j
    simpa only [locate, if_neg h] using olderObject s a j⟩

private theorem under {s : Scope} {k : Kind} (other : k ≠ .proof)
    (f : Ty → Ty) (nat : f (.base .nat) = .base .nat)
    (q : Grade) (n : Nat) (enabled : q = .one → k = .index)
    (indices : n = if k = .index then s.indices+1 else s.indices) :
    Ranked (if q = .one then .base .nat :: s.locals.map f else s.locals.map f)
      (s.objects.map f) ((k,q)::s.grades) n := by
  intro j
  have move (i : Nat) : Option.Rel (Good (s.objects.map f) n)
      (s.locals.map f)[i]? ((locate s.grades i).map (shift k)) := by
    rw [List.getElem?_map]
    have valid := s.rank i
    generalize s.locals[i]? = t, locate s.grades i = v at valid ⊢
    cases valid with
    | none => exact .none
    | @some a v h =>
      apply Option.Rel.some
      obtain ⟨r,l⟩ := v
      cases r <;> simp [Good,shift,other] at h ⊢
      · rw [indices,h.2,nat]
        by_cases eq : k = .index <;> simp [eq,h.1]
      · simp [h]
  by_cases live : q = .one
  · simp only [if_pos live,locate]
    cases j with
    | zero =>
      apply Option.Rel.some
      simp [Good,enabled live,indices]
    | succ j => exact move j
  · simpa [locate,live] using move j

def Scope.underType (s : Scope) : Scope :=
  ⟨s.locals.map weakenTy,s.objects.map weakenTy,s.globals.map weakenTy,s.ordinary,
    (.typeVar,.zero)::s.grades,s.motives,s.types+1,s.indices,s.precise,
    under (s:=s) (k:=.typeVar) (by decide) weakenTy rfl .zero _ (by simp) rfl⟩

def Scope.underMotive (s : Scope) : Scope :=
  ⟨s.locals.map weakenMotive,s.objects.map weakenMotive,s.globals.map weakenMotive,s.ordinary,
    (.motive,.zero)::s.grades,s.motives+1,s.types,s.indices,s.precise,
    under (s:=s) (k:=.motive) (by decide) weakenMotive rfl .zero _ (by simp) rfl⟩

def Scope.underIndex (s : Scope) (q : Grade) : Scope :=
  ⟨if q = .one then .base .nat :: s.locals.map weaken else s.locals.map weaken,
    s.objects.map weaken,s.globals.map weaken,s.ordinary,(.index,q)::s.grades,
    s.motives,s.types,s.indices+1,s.precise,
    under (s:=s) (k:=.index) (by decide) weaken rfl q _ (by simp) rfl⟩

-- The body of a valid port always uses one of the two variable arms.
-- The fallback has no address.
def Scope.read (s : Scope) (j : Nat) : Proof :=
  match locate s.grades j with
  | some (.proof,i) => .localVar i
  | some (.index,i) => .natural (.var i)
  | _ => .decide

def Scope.address (s : Scope) (e : Proof) : Option Nat :=
  match e with
  | .localVar _ | .natural (.var _) =>
    match e.flow s.grades with
    | .read j => some j
    | _ => none
  | _ => none

-- Scan both contexts together. Count every index binder to recover
-- its stable level, but consume a local only for a linear binder.
private def labels (keep : Nat → Bool) : Grades → Nat → List Ty → List Label
  | [],_,xs => xs.map Label.plain
  | _::_,_,[] => []
  | (k,q)::gs,n,a::xs =>
    let older := if k = .index then n-1 else n
    if q = .one then
      (if k = .index ∧ keep older then Label.index older else .plain a) :: labels keep gs older xs
    else labels keep gs older (a::xs)

def Scope.supply (s : Scope) : List Label :=
  labels s.precise.testBit s.grades s.indices s.locals

def Scope.fresh (s : Scope) : Label :=
  if s.precise.testBit s.indices then .index s.indices else .plain (.base .nat)

-- Keep all linear index levels in tape order independently of the
-- precision demanded by this particular expression.
def Scope.liveLevels (s : Scope) : List Nat :=
  (labels (fun _ => true) s.grades s.indices s.locals).filterMap fun
    | .index i => some i
    | .plain _ => none

private theorem labels_map (keep gs n xs) (f : Ty → Ty) :
    labels keep gs n (xs.map f) = (labels keep gs n xs).map (Label.map f) := by
  induction gs generalizing n xs with
  | nil => simp [labels,List.map_map,Function.comp_def,Label.map]
  | cons g gs ih =>
    obtain ⟨k,q⟩ := g
    cases xs with
    | nil => rfl
    | cons a xs =>
      by_cases ok : q = .one
      · by_cases h : k = .index <;> simp [labels,h,ok,Label.map,ih] <;> split <;> rfl
      · simp only [List.map_cons,labels,if_neg ok]
        exact ih _ (a::xs)

theorem Scope.supply_obj (s : Scope) (a : Ty) :
    (s.obj a).supply = .plain a :: s.supply := by
  simp [Scope.supply,Scope.obj,labels]

theorem Scope.supply_index (s : Scope) :
    (s.underIndex .one).supply = s.fresh :: s.supply.map (Label.map weaken) := by
  simp [Scope.supply,Scope.underIndex,Scope.fresh,labels,labels_map]

private theorem labels_skip {k : Kind} {q : Grade} (h : q ≠ .one) (keep gs n xs) :
    labels keep ((k,q)::gs) n xs = labels keep gs (if k = .index then n-1 else n) xs := by
  cases xs with
  | nil => cases gs <;> rfl
  | cons => simp [labels,h]

theorem Scope.supply_underObject (s : Scope) {q : Grade} (a : Ty) (h : q ≠ .one) :
    (s.underObject q a h).supply = s.supply := by
  simp [Scope.supply,Scope.underObject,labels_skip h]

theorem Scope.supply_underIndex (s : Scope) {q : Grade} (h : q ≠ .one) :
    (s.underIndex q).supply = s.supply.map (Label.map weaken) := by
  simp [Scope.supply,Scope.underIndex,h,labels_skip h,labels_map]

-- Family binders shift the names in a captured type. The stable
-- levels of natural variables and the addresses of reads stay fixed.
theorem Scope.supply_underType (s : Scope) :
    s.underType.supply = s.supply.map (Label.map weakenTy) := by
  simp [Scope.supply,Scope.underType,labels_skip (q:=.zero) (by decide),labels_map]

theorem Scope.supply_underMotive (s : Scope) :
    s.underMotive.supply = s.supply.map (Label.map weakenMotive) := by
  simp [Scope.supply,Scope.underMotive,labels_skip (q:=.zero) (by decide),labels_map]

theorem Scope.address_underType (s : Scope) (e : Proof) :
    s.underType.address e = s.address e := by
  cases e <;> try rfl
  case natural x => cases x <;> rfl

theorem Scope.address_underMotive (s : Scope) (e : Proof) :
    s.underMotive.address e = s.address e := by
  cases e <;> try rfl
  case natural x => cases x <;> rfl

-- Characterize the linear scan pointwise by the same lexical lookup
-- that reconstructs the read. An index level counts from the outside.
private def classify (keep : Nat → Bool) (n : Nat) (v : Option Var) (a : Ty) : Label :=
  match v with
  | some (.index,i) => if keep (n-i-1) then .index (n-i-1) else .plain a
  | _ => .plain a

private theorem classify_shift (keep : Nat → Bool) (n : Nat) (k : Kind) (v : Option Var) :
    classify keep n (v.map (shift k)) = classify keep (if k = .index then n-1 else n) v := by
  funext a
  rcases v with _ | ⟨w,i⟩
  · rfl
  · cases w <;> by_cases h : k = .index <;> simp [classify,shift,h]
    rw [show n - (i+1) = n - 1 - i by omega]

private theorem labels_get (keep gs n xs j) :
    (labels keep gs n xs)[j]? = xs[j]?.map (classify keep n (locate gs j)) := by
  induction gs generalizing n xs j with
  | nil => simp [labels,locate]; rfl
  | cons g gs ih =>
    obtain ⟨k,q⟩ := g
    cases xs with
    | nil => rfl
    | cons a xs =>
      by_cases ok : q = .one
      · cases j with
        | zero =>
          cases k <;> simp [labels,ok,classify,locate]
        | succ j =>
          simp only [labels,ok,if_true,List.getElem?_cons_succ,locate,classify_shift]
          exact ih _ _ _
      · simp only [labels,ok,if_false,locate,classify_shift]
        exact ih _ _ _

theorem Scope.supply_ty (s : Scope) : s.supply.map Label.ty = s.locals := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map,Scope.supply,labels_get]
  have valid := s.rank j
  generalize s.locals[j]? = t, locate s.grades j = v at valid ⊢
  cases valid with
  | none => rfl
  | @some t v h =>
    obtain ⟨k,i⟩ := v
    cases k <;> simp_all [Good,classify,Label.ty]
    by_cases kept : s.precise.testBit (s.indices - i - 1) <;> simp [kept]

@[simp] theorem Scope.supply_length (s : Scope) : s.supply.length = s.locals.length := by
  simpa using congrArg List.length s.supply_ty

private theorem labels_index_iff {s : Scope} {keep j level} :
    (labels keep s.grades s.indices s.locals)[j]? = some (.index level) ↔
      keep level = true ∧ level < s.indices ∧ s.read j = .natural (.var (s.indices-level-1)) := by
  rw [labels_get]
  constructor
  · intro hit
    have valid := s.rank j
    generalize pos : locate s.grades j = v, s.locals[j]? = t at valid hit
    cases valid with
    | none => contradiction
    | @some a v proof =>
      obtain ⟨k,i⟩ := v
      cases k <;> simp [classify] at hit
      simp [Good] at proof
      split at hit <;> simp_all [Scope.read] <;> omega
  · rintro ⟨kept,lt,read⟩
    unfold Scope.read at read
    split at read <;> try contradiction
    rename_i i eq
    cases read
    rw [eq]
    have valid := s.rank j
    rw [eq] at valid
    generalize s.locals[j]? = t at valid ⊢
    cases valid
    simp [classify,show s.indices - (s.indices-level-1) - 1 = level by omega,kept]

theorem index_iff {s : Scope} {j level} :
    s.supply[j]? = some (.index level) ↔
      s.precise.testBit level = true ∧ level < s.indices ∧
        s.read j = .natural (.var (s.indices-level-1)) :=
  labels_index_iff (s := s)

theorem index_hit {s : Scope} {j level} (h : s.supply[j]? = some (.index level)) :
    level < s.indices ∧ s.read j = .natural (.var (s.indices-level-1)) :=
  (index_iff.mp h).2

theorem liveLevels_iff {s : Scope} {level} :
    level ∈ s.liveLevels ↔ level < s.indices ∧
      ∃ j, s.read j = .natural (.var (s.indices-level-1)) := by
  rw [Scope.liveLevels,List.mem_filterMap]
  constructor
  · rintro ⟨l,hl,hit⟩
    cases l with
    | plain => contradiction
    | index i =>
      cases hit
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hl
      obtain ⟨_,lt,read⟩ := (labels_index_iff (s := s)).mp hj
      exact ⟨lt,j,read⟩
  · rintro ⟨lt,j,read⟩
    exact ⟨.index level,List.mem_iff_getElem?.mpr
      ⟨j,(labels_index_iff (s := s)).mpr ⟨rfl,lt,read⟩⟩,rfl⟩

theorem index_mem {s : Scope} {level} :
    .index level ∈ s.supply ↔ s.precise.testBit level = true ∧ level ∈ s.liveLevels := by
  simp only [List.mem_iff_getElem? (l:=s.supply),index_iff,liveLevels_iff,exists_and_left]

def Result (s : Scope) (goal : Ty) (e : Proof) (x : UseCount.Pair) :=
  e.fitsIn s.motives s.types s.indices = true ∧ Index.check s.context goal e = true ∧
    UseCount.Cert (e.flow s.grades) x

def Complete (s : Scope) (a : Ty) (e : Proof) :=
  Result s a e ⟨2^s.locals.length-1,s.locals.length⟩

theorem port {s : Scope} {a j} (hit : s.locals[j]? = some a) :
    Result s a (s.read j) ⟨2^j,1⟩ ∧ s.address (s.read j) = some j := by
  have valid := s.rank j
  rw [hit] at valid
  generalize eq : locate s.grades j = v at valid
  cases valid with
  | @some _ v h =>
    obtain ⟨k,i⟩ := v
    have found := (locate_iff _ _ _ _ 0).mp eq
    rw [Nat.zero_add] at found
    cases k <;> simp [Good] at h
    · obtain ⟨inside,rfl⟩ := h
      simp [Result,Scope.read,eq,Scope.address,Proof.fitsIn,Ix.fits,inside,Index.check,
        Proof.flow,Ix.flow,found,UseCount.Cert.read]
    · have inside := (List.getElem?_eq_some_iff.mp h).choose
      have ctx : s.context[i]? = some a := (List.getElem?_append_left inside).trans h
      simp [Result,Scope.read,eq,Scope.address,Proof.fitsIn,Index.check,ctx,Proof.flow,
        found,UseCount.Cert.read]

-- Only a linear proof or natural variable can stand for an address.
-- Reusable globals, erased indices and compound expressions never do.
theorem address_iff {s : Scope} {j : Nat} {e : Proof} :
    s.address e = some j ↔ j < s.locals.length ∧ s.read j = e := by
  constructor
  · intro hit
    have flow : e.flow s.grades = .read j := by
      unfold Scope.address at hit
      split at hit <;> try contradiction
      all_goals split at hit <;> cases hit <;> assumption
    have locate_at {k i} (h : use k s.grades i 0 = .read j) :
        j < s.locals.length ∧ locate s.grades j = some (k,i) := by
      have loc := (locate_iff s.grades k i j 0).mpr (by simpa using h)
      refine ⟨?_,loc⟩
      have valid := s.rank j
      rw [loc] at valid
      by_cases possible : j < s.locals.length
      · exact possible
      rw [List.getElem?_eq_none (by omega)] at valid
      cases valid
    cases e with
    | localVar i =>
      obtain ⟨inside,pos⟩ := locate_at (k:=.proof) (i:=i) flow
      simp [inside,Scope.read,pos]
    | natural x =>
      cases x <;> try contradiction
      rename_i i
      obtain ⟨inside,pos⟩ := locate_at (k:=.index) (i:=i) flow
      simp [inside,Scope.read,pos]
    | _ => contradiction
  · rintro ⟨inside,rfl⟩
    exact (port (s:=s) (List.getElem?_eq_getElem inside)).2

#print axioms Scope.supply_ty
#print axioms Scope.supply_index
#print axioms Scope.supply_obj
#print axioms Scope.supply_underObject
#print axioms Scope.supply_underIndex
#print axioms Scope.supply_underType
#print axioms Scope.supply_underMotive
#print axioms Scope.address_underType
#print axioms Scope.address_underMotive
#print axioms index_iff
#print axioms liveLevels_iff
#print axioms index_mem
#print axioms locate_iff
#print axioms port
#print axioms address_iff

end No.PlanTree

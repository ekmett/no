import Explicit
import Multiplicity

/- Shape of the three products installed by Kernel::close_data. Global
   references are distinct atoms. Work before conversion, retaining the
   mixed de Bruijn telescope and forgetting product visibility as LF does. -/
namespace No.Eliminators
open Explicit (Raw)
open Kernel (Grade)

inductive Ref where
  | global (id : Nat)
  | bound (index : Nat)
  deriving DecidableEq

-- Record *all* free references, including occurrences in erased terms.
def refs (d : Nat) : Raw → List Ref
  | .atom i => [.global i]
  | .var i => if i < d then [] else [.bound (i-d)]
  | .pi _ a b => refs d a ++ refs (d+1) b
  | .lam b => refs (d+1) b
  | .proj _ x | .inj _ x | .neg x => refs d x
  | .app x y | .ann x y | .both x y | .pair x y | .cut x y | .counter x y | .unpack x y =>
    refs d x ++ refs d y
  | .cases s l r => refs d s ++ refs d l ++ refs d r
  | .universe | .nat | .lt | .ne | .add | .mul | .num _ | .decide => []

def lift (n d : Nat) : Raw → Raw
  | .var i => if i < d then .var i else .var (i+n)
  | .pi q a b => .pi q (lift n d a) (lift n (d+1) b)
  | .lam b => .lam (lift n (d+1) b)
  | .proj s x => .proj s (lift n d x)
  | .inj s x => .inj s (lift n d x)
  | .neg x => .neg (lift n d x)
  | .app x y => .app (lift n d x) (lift n d y)
  | .ann x y => .ann (lift n d x) (lift n d y)
  | .both x y => .both (lift n d x) (lift n d y)
  | .pair x y => .pair (lift n d x) (lift n d y)
  | .cut x y => .cut (lift n d x) (lift n d y)
  | .counter x y => .counter (lift n d x) (lift n d y)
  | .unpack x y => .unpack (lift n d x) (lift n d y)
  | .cases s l r => .cases (lift n d s) (lift n d l) (lift n d r)
  | t => t

def shift (n : Nat) : Ref → Ref
  | .global i => .global i
  | .bound i => .bound (i+n)

theorem refs_lift (t : Raw) (n d : Nat) :
    refs d (lift n d t) = (refs d t).map (shift n) := by
  induction t generalizing d with
  | var i =>
    by_cases h : i < d
    · simp [lift,refs,h]
    · have late : ¬i + n < d := by omega
      have eq : i + n - d = i - d + n := by omega
      simp [lift,refs,h,late,eq,shift]
  | _ => simp_all [lift,refs,shift]

-- Index terms may name earlier fields and unrelated globals. In
-- particular no index is allowed to mention the family under definition.
def clean (f d : Nat) (t : Raw) := (refs 0 t).all fun
  | .global i => i != f
  | .bound i => decide (i < d)

def Independent (f d : Nat) (t : Raw) :=
  Ref.global f ∉ refs 0 t ∧ ∀ i, Ref.bound i ∈ refs 0 t → i < d

theorem clean_iff {f d t} : clean f d t = true ↔ Independent f d t := by
  rw [clean,List.all_eq_true]
  constructor
  · exact fun h => ⟨fun bad => by simpa using h (.global f) bad,
        fun i m => of_decide_eq_true (h (.bound i) m)⟩
  · rintro ⟨fresh,scope⟩ (_|i) m
    · simp only [bne_iff_ne]
      exact fun e => fresh (e ▸ m)
    · exact decide_eq_true (scope i m)

theorem independent_lift {f d t} (h : Independent f d t) (k : Nat) :
    Independent f (d+k) (lift k 0 t) := by
  unfold Independent
  rw [refs_lift]
  constructor
  · intro mem
    obtain ⟨(_|i),m,eq⟩ := List.mem_map.mp mem
    · cases eq; exact h.1 m
    · contradiction
  · intro i mem
    obtain ⟨(_|j),m,eq⟩ := List.mem_map.mp mem
    · contradiction
    · cases eq; exact Nat.add_lt_add_right (h.2 j m) k

abbrev Telescope := List (Grade × Raw)

def telescope : Raw → Telescope × Raw
  | .pi q a b => let (bs,r) := telescope b; ((q,a)::bs,r)
  | t => ([],t)

def products (bs : Telescope) (r : Raw) := bs.foldr (fun b x => .pi b.1 b.2 x) r

def spine : Raw → Raw × List Raw
  | .app f x => let (h,xs) := spine f; (h,xs ++ [x])
  | t => (t,[])

def apps (h : Raw) (xs : List Raw) := xs.foldl Raw.app h

theorem spine_eq (t : Raw) : apps (spine t).1 (spine t).2 = t := by
  induction t with
  | app f x ih => simpa [spine,apps] using congrArg (fun g => Raw.app g x) ih
  | _ => rfl

def direct (f : Nat) (a : Raw) : Option (List Raw) :=
  if (spine a).1 = .atom f then some (spine a).2 else none

def indicesOK (f n d : Nat) (xs : List Raw) :=
  decide (xs.length = n) && xs.all (clean f d)

def fieldOK (f n d : Nat) (a : Raw) :=
  match direct f a with
  | some xs => indicesOK f n d xs
  | none => clean f d a

def ctorOK (f n : Nat) (ty : Raw) : Bool :=
  let (bs,r) := telescope ty
  (direct f r).any (indicesOK f n bs.length) &&
  bs.zipIdx.all (fun (b,i) => fieldOK f n i b.2)

def Saturated (f n d : Nat) (a : Raw) :=
  ∃ xs, a = apps (.atom f) xs ∧ xs.length = n ∧ ∀ x ∈ xs, Independent f d x

theorem saturated {f n d a xs} (eq : direct f a = some xs) (ok : indicesOK f n d xs = true) :
    Saturated f n d a := by
  unfold direct at eq
  split at eq
  · rename_i head
    cases eq
    simp only [indicesOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,clean_iff] at ok
    exact ⟨_,by rw [← head,spine_eq],ok⟩
  · contradiction

-- Each field is either entirely independent of the family or the
-- family directly applied to a full list of independent indices.
theorem direct_only {f n ty} (ok : ctorOK f n ty = true) :
    Saturated f n (telescope ty).1.length (telescope ty).2 ∧
    ∀ b ∈ (telescope ty).1.zipIdx,
      Independent f b.2 b.1.2 ∨ Saturated f n b.2 b.1.2 := by
  simp only [ctorOK,Bool.and_eq_true,Option.any_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨_,eq,valid⟩,fields⟩ := ok
  refine ⟨saturated eq valid,?_⟩
  intro b mem
  have h := fields b mem
  unfold fieldOK at h
  cases e : direct f b.1.2 with
  | none => exact .inl (clean_iff.mp (by simpa [e] using h))
  | some xs => exact .inr (saturated e (by simpa [e] using h))

inductive Rule where
  | simple | dependent | induction
  deriving DecidableEq

structure Child where
  level : Nat
  grade : Grade
  indices : List Raw

-- An induction handler receives the original child only in types, and
-- one hypothesis in the child's grade. One-layer cases keep the field.
def splitField (m : Rule) (f : Nat) (b : (Grade × Raw) × Nat) :
    (Grade × Raw) × Option Child :=
  match m,direct f b.1.2 with
  | .induction,some xs => ((.zero,b.1.2),some ⟨b.2,b.1.1,xs⟩)
  | _,_ => (b.1,none)

theorem grade (m f b) :
    Multiplicity.plus (splitField m f b).1.1
      (((splitField m f b).2.map Child.grade).getD .zero) = b.1.1 := by
  rcases b with ⟨⟨q,a⟩,i⟩
  cases m <;> cases h : direct f a <;> cases q <;> simp [splitField,h,Multiplicity.plus]

-- Enter k fields and j earlier hypotheses. A child's indices were
-- scoped before the child was bound, so shift across that field too.
def hypothesis (n k : Nat) (c : Child) (j : Nat) : Grade × Raw :=
  let offset := k+j-c.level
  let p := Raw.var (n+1+k+j)
  (c.grade, .app (apps p (c.indices.map (lift offset 0))) (.var (offset-1)))

theorem spine_apps (h : Raw) (xs : List Raw) :
    spine (apps h xs) = ((spine h).1,(spine h).2 ++ xs) := by
  induction xs generalizing h with
  | nil => simp [apps]
  | cons x xs ih =>
    change spine (apps (.app h x) xs) = _
    rw [ih]
    simp [spine]

theorem child_indices {m f n k b c}
    (ok : fieldOK f n b.2 b.1.2 = true)
    (child : (splitField m f b).2 = some c)
    (inRange : b.2 < k) (j : Nat) :
    let ih := hypothesis n k c j
    let offset := k+j-b.2
    m = .induction ∧ (splitField m f b).1 = (.zero,b.1.2) ∧ ih.1 = b.1.1 ∧
    ∃ xs, b.1.2 = apps (.atom f) xs ∧ xs.length = n ∧
      spine ih.2 = (.var (n+1+k+j),xs.map (lift offset 0) ++ [.var (offset-1)]) ∧
      ∀ x ∈ xs, Independent f (k+j) (lift offset 0 x) ∧
        refs 0 (lift offset 0 x) = (refs 0 x).map (shift offset) := by
  cases m <;> cases e : direct f b.1.2 <;> simp [splitField,e] at child
  rename_i xs
  subst c
  have good : indicesOK f n b.2 xs = true := by simpa [fieldOK,e] using ok
  obtain ⟨len,free⟩ := (show xs.length = n ∧ ∀ x ∈ xs, Independent f b.2 x by
    simpa [indicesOK,List.all_eq_true,clean_iff] using good)
  have eq : b.1.2 = apps (.atom f) xs := by
    unfold direct at e
    split at e
    · rename_i head
      cases e
      rw [← head,spine_eq]
    · contradiction
  refine ⟨rfl,by simp [splitField,e],rfl,xs,eq,len,?_,?_⟩
  · simp [hypothesis,spine,spine_apps]
  · intro x mem
    have h := independent_lift (free x mem) (k+j-b.2)
    rw [show b.2+(k+j-b.2) = k+j by omega] at h
    exact ⟨h,refs_lift ..⟩

def variables (n skip : Nat) := (List.range n).reverse.map (fun i => Raw.var (i+skip))

-- Generate all hypotheses together, independently of the Rust loop
-- that wraps each preceding product around the weakened remainder.
def arm (m : Rule) (f n : Nat) (ctor : Nat × Raw) : Raw :=
  let (bs,r) := telescope ctor.2
  let rows := bs.zipIdx.map (splitField m f)
  let children := rows.filterMap Prod.snd
  let hs := children.zipIdx.map fun (c,j) => hypothesis n bs.length c j
  let p := Raw.var (n+1+bs.length+hs.length)
  let value := apps (.atom ctor.1) (variables bs.length hs.length)
  let endTy := if m = .simple then p else
    .app (apps p ((spine r).2.map (lift hs.length 0))) value
  products (rows.map Prod.fst ++ hs) endTy

structure Family where
  id : Nat
  kind : Raw
  ctors : List (Nat × Raw)

def Family.indices (s : Family) := (telescope s.kind).1
def Family.erased (s : Family) := s.indices.map (fun b => (Grade.zero,b.2))
def Family.subject (s : Family) := apps (.atom s.id) (variables s.indices.length 0)

def motiveArgs (s : Family) (m : Rule) : Telescope :=
  if m = .simple then [] else s.erased ++ [(.zero,s.subject)]

def motive (s : Family) (m : Rule) := products (motiveArgs s m) .universe

def tuple : List Raw → Raw
  | [] => .universe
  | [a] => a
  | a::b::bs => .both a (tuple (b::bs))

def handlers (s : Family) (m : Rule) :=
  tuple (s.ctors.map (arm m s.id s.indices.length))

def handlerGrade (m : Rule) : Grade := if m = .induction then .many else .one

def result (n : Nat) (m : Rule) : Raw :=
  let p := Raw.var (n+2)
  if m = .simple then p else .app (apps p (variables n 2)) (.var 1)

def generated (s : Family) (m : Rule) : Raw :=
  products ([(.zero,motive s m)] ++ s.erased ++
    [(.one,s.subject),(handlerGrade m,handlers s m)]) (result s.indices.length m)

def validate (s : Family) (types : Rule → Raw) : Bool :=
  !s.ctors.isEmpty && decide (s.id :: s.ctors.map Prod.fst).Nodup &&
  clean s.id 0 s.kind && decide ((telescope s.kind).2 = .universe) &&
  s.ctors.all (fun c => ctorOK s.id s.indices.length c.2) &&
  [Rule.simple,.dependent,.induction].all (fun m => decide (types m = generated s m))

private theorem telescope_products (bs : Telescope) (r : Raw) (h : telescope r = ([],r)) :
    telescope (products bs r) = (bs,r) := by
  induction bs with
  | nil => exact h
  | cons b bs ih =>
    change telescope (.pi b.1 b.2 (products bs r)) = _
    simp [telescope,ih]

-- A branch concludes at the constructor's own indices. Those indices
-- are shifted across exactly the hypotheses appended after the fields.
theorem branch_target {f n c} (ok : ctorOK f n c.2 = true) (m) :
    let (bs,r) := telescope c.2
    let rows := bs.zipIdx.map (splitField m f)
    let hs := (rows.filterMap Prod.snd).zipIdx.map fun (child,j) => hypothesis n bs.length child j
    let (params,target) := telescope (arm m f n c)
    params = rows.map Prod.fst ++ hs ∧
    ∃ xs, r = apps (.atom f) xs ∧ xs.length = n ∧
      spine target = (.var (n+1+bs.length+hs.length),
        if m = .simple then [] else
          xs.map (lift hs.length 0) ++ [apps (.atom c.1) (variables bs.length hs.length)]) ∧
      ∀ x ∈ xs, Independent f (bs.length+hs.length) (lift hs.length 0 x) := by
  obtain ⟨xs,eq,len,free⟩ := (direct_only ok).1
  have args : (spine (telescope c.2).2).2 = xs := by rw [eq,spine_apps]; simp [spine]
  simp only [arm]
  rw [telescope_products _ _ (by split <;> rfl)]
  refine ⟨rfl,xs,eq,len,?_,fun x m => independent_lift (free x m) _⟩
  cases m <;> simp [spine,spine_apps,args]

theorem small_motive (s : Family) (m : Rule) :
    telescope (motive s m) = (motiveArgs s m,.universe) ∧
    (motiveArgs s m).length = (if m = .simple then 0 else s.indices.length+1) ∧
    ∀ b ∈ motiveArgs s m, b.1 = .zero := by
  refine ⟨telescope_products _ _ rfl,?_⟩
  cases m <;> simp [motiveArgs,Family.erased] <;> grind

-- A successful comparison gives the exact handler tuple and a
-- conclusion headed by the erased motive. In the dependent cases the
-- final argument is the subject, below the handler binder.
theorem admissible {s types} (ok : validate s types = true) :
    Independent s.id 0 s.kind ∧ (∀ c ∈ s.ctors, ctorOK s.id s.indices.length c.2 = true) ∧
    ∀ m, types m = generated s m ∧
      telescope (types m) = ([(.zero,motive s m)] ++ s.erased ++
        [(.one,s.subject),(handlerGrade m,handlers s m)],result s.indices.length m) ∧
      spine (result s.indices.length m) =
        (.var (s.indices.length+2),
         if m = .simple then [] else variables s.indices.length 2 ++ [.var 1]) := by
  simp only [validate,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  refine ⟨clean_iff.mp ok.1.1.1.2,ok.1.2,?_⟩
  intro m
  have eq := ok.2 m (by cases m <;> simp)
  refine ⟨eq,?_,?_⟩
  · rw [eq,generated]
    exact telescope_products _ _ (by cases m <;> rfl)
  · cases m <;> simp [result,spine,spine_apps]

#print axioms direct_only
#print axioms refs_lift
#print axioms grade
#print axioms child_indices
#print axioms branch_target
#print axioms small_motive
#print axioms admissible
end No.Eliminators

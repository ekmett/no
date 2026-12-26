import ObservationHorizon

/- Search on the tuple of observed inputs. Keep one representative of
   each distinct requested output in the final coordinate block. The
   original samples all constrain the goal, including repeated inputs. -/
namespace No.ProductGeometry
set_option autoImplicit false
open ObservationHorizon (Samples inputs separate mem_inputs tight product_run)
open Std (HashMap)

-- The same consistency test applies to the input relation and to
-- every intermediate tuple paired with its required outputs.
private def assignment (obs : Samples) : Option (Nat → Nat) :=
  let table := HashMap.ofList obs
  let f := fun x => table[x]?.getD 0
  if obs.all (fun p => f p.1 == p.2) then some f else none

structure Geometry where
  bound : Nat
  start : List Nat
  target : List Nat

def Geometry.valid (g : Geometry) (x : List Nat) : Bool :=
  x.length == g.target.length && x.all (· < g.bound) &&
    (assignment (x.zip g.target)).isSome

abbrev update := ObservationHorizon.productStep

private def arrange (n : Nat) (f : Nat → Nat) (ss : List Nat) : Geometry :=
  let (rest,reps) := separate f ss
  let start := rest ++ reps
  ⟨n,start,start.map f⟩

def build (n : Nat) (obs : Samples) : Option Geometry :=
  (assignment obs).map fun f => arrange n f (inputs n obs)

variable {n : Nat} {obs : Samples} {g : Geometry} {xs ys : List Nat}
  {step : Nat → Nat → Nat}

private theorem lookup {f : Nat → Nat} (ok : ∀ p ∈ obs, f p.1 = p.2)
    (x : Nat) (m : HashMap Nat Nat) (haveX : m[x]? = some (f x) ∨ x ∈ obs.map Prod.fst) :
    (m.insertMany obs)[x]? = some (f x) := by
  induction obs generalizing m with
  | nil => simpa using haveX
  | cons p obs ih =>
    obtain ⟨y,z⟩ := p
    obtain ⟨here,later⟩ := List.forall_mem_cons.mp ok
    rw [HashMap.insertMany_cons]
    apply ih later
    by_cases h : y = x
    · subst y
      left
      simp [← show f x = z from here]
    · simpa [HashMap.getElem?_insert,h,Ne.symm h] using haveX

private theorem assignment_ok {f : Nat → Nat} (hit : assignment obs = some f) :
    ∀ p ∈ obs, f p.1 = p.2 := by
  dsimp only [assignment] at hit
  split at hit
  · rename_i ok
    cases hit
    exact fun _ h => beq_iff_eq.mp (List.all_eq_true.mp ok _ h)
  · contradiction

private theorem layout (built : build n obs = some g) :
    ∃ f : Nat → Nat, ∃ rest reps : List Nat,
      (∀ p ∈ obs, f p.1 = p.2) ∧ separate f (inputs n obs) = (rest,reps) ∧
      g = ⟨n,rest ++ reps,(rest ++ reps).map f⟩ := by
  obtain ⟨f,hit,rfl⟩ := Option.map_eq_some_iff.mp built
  generalize parts : separate f (inputs n obs) = pair
  obtain ⟨rest,reps⟩ := pair
  exact ⟨f,rest,reps,assignment_ok hit,parts,by unfold arrange; rw [parts]⟩

-- Check the whole input relation before dropping duplicates. Any
-- deterministic word witnesses consistency, even the empty word.
private theorem assignment_iff : (assignment obs).isSome ↔
    ∃ f : Nat → Nat, ∀ p ∈ obs, f p.1 = p.2 := by
  constructor
  · intro ok
    obtain ⟨g,built⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨g,assignment_ok built⟩
  · rintro ⟨f,reached⟩
    dsimp only [assignment]
    split
    · rfl
    rename_i missed
    apply False.elim
    apply missed
    apply List.all_eq_true.mpr
    intro p hp
    have answer := lookup reached p.1 ∅ (.inr (List.mem_map_of_mem hp))
    rw [← HashMap.ofList_eq_insertMany_empty] at answer
    simp [answer,reached _ hp]

theorem consistent : (build n obs).isSome ↔
    ∃ f : Nat → Nat, ∀ p ∈ obs, f p.1 = p.2 := by
  rw [build,Option.isSome_map,assignment_iff]

theorem conflict (failed : build n obs = none) :
    ¬ ∀ p ∈ obs, xs.foldl step p.1 = p.2 := by
  intro reached
  have := (consistent (n:=n) (obs:=obs)).mpr ⟨(xs.foldl step ·),reached⟩
  simp [failed] at this

theorem width (built : build n obs = some g) : g.start.length ≤ n := by
  obtain ⟨_,_,_,_,parts,rfl⟩ := layout built
  rw [← List.length_range (n:=n)]
  exact Nat.le_trans (Nat.le_of_eq (ObservationHorizon.separate_ok parts).1.length_eq)
    (List.length_filter_le ..)

theorem agrees (built : build n obs = some g) (valid : ∀ p ∈ obs, p.1 < n) :
    xs.foldl (update step) g.start = g.target ↔ ∀ p ∈ obs, xs.foldl step p.1 = p.2 := by
  obtain ⟨f,rest,reps,values,parts,rfl⟩ := layout built
  have perm := (ObservationHorizon.separate_ok parts).1
  simp only [update,product_run,List.map_inj_left]
  constructor
  · intro ok p hp
    have mem := mem_inputs.mpr ⟨valid p hp,List.mem_map_of_mem hp⟩
    exact (ok _ (perm.symm.subset mem)).trans (values p hp)
  · intro reached x hit
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (mem_inputs.mp (perm.subset hit)).2
    exact (reached p hp).trans (values p hp).symm

-- A future deterministic word is one function on the whole tuple.
-- In particular, any two merged coordinates must have the same goal.
theorem valid_iff {x : List Nat} :
    g.valid x = true ↔ (∀ i ∈ x, i < g.bound) ∧ ∃ f : Nat → Nat, x.map f = g.target := by
  simp only [Geometry.valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    decide_eq_true_eq,assignment_iff]
  have equiv (len : x.length = g.target.length) (f : Nat → Nat) :
      x.map f = g.target ↔ ∀ p ∈ x.zip g.target, f p.1 = p.2 := by
    have eq := List.map_inj_left (f:=f ∘ Prod.fst) (g:=Prod.snd) (l:=x.zip g.target)
    rwa [← List.map_map,List.map_fst_zip (Nat.le_of_eq len),
      List.map_snd_zip (Nat.le_of_eq len.symm)] at eq
  constructor
  · rintro ⟨⟨len,h⟩,f,hf⟩
    exact ⟨h,f,(equiv len f).mpr hf⟩
  · rintro ⟨h,f,hf⟩
    have len : x.length = g.target.length := by rw [← hf,List.length_map]
    exact ⟨⟨len,h⟩,f,(equiv len f).mp hf⟩

theorem start_perm (built : build n obs = some g) : g.start.Perm (inputs n obs) := by
  obtain ⟨_,_,_,_,parts,rfl⟩ := layout built
  exact (ObservationHorizon.separate_ok parts).1

-- Both the full and sort-specific pools use the same representative suffix.
theorem admissible (built : build n obs = some g) (valid : ∀ p ∈ obs, p.1 < n)
    {x : List Nat} (hx : g.valid x = true) :
    let d := (inputs n obs).length
    let k := min d (ObservationHorizon.outputs obs).size
    ObservationHorizon.Admissible n (d-k) k x := by
  obtain ⟨_,rest,reps,exactResult,parts,rfl⟩ := layout built
  obtain ⟨p,k⟩ := ObservationHorizon.dimensions valid exactResult parts
  change ObservationHorizon.Admissible _ _ _ _
  rw [p,k]
  obtain ⟨small,f,hf⟩ := valid_iff.mp hx
  refine ⟨?_,small,?_⟩
  · simpa using congrArg List.length hf
  apply List.Pairwise.of_map f (S:=(· ≠ ·)) (fun a b ne (eq : a = b) => ne (by rw [eq]))
  rw [List.map_drop,hf,List.map_append,List.drop_left' (List.length_map _)]
  exact (ObservationHorizon.separate_ok parts).2.1

#print axioms start_perm
#print axioms admissible

theorem finite (built : build n obs = some g) (valid : ∀ p ∈ obs, p.1 < n) :
    ∃ pool : List (List Nat), pool.length = tight n obs ∧
      ∀ x, g.valid x = true → x ∈ pool := by
  let d := (inputs n obs).length
  let k := min d (ObservationHorizon.outputs obs).size
  exact ⟨ObservationHorizon.pool n (d-k) k,ObservationHorizon.pool_size ..,
    fun _ hx => (admissible built valid hx).member⟩

theorem viable (built : build n obs = some g) (valid : ∀ p ∈ obs, p.1 < n)
    (closed : ∀ i, i < n → ∀ a ∈ xs, step i a < n)
    (hit : (xs ++ ys).foldl (update step) g.start = g.target) :
    g.valid (xs.foldl (update step) g.start) = true := by
  have exactResult := (agrees built valid).mp hit
  obtain ⟨f,rest,reps,values,parts,rfl⟩ := layout built
  obtain ⟨perm,nd,_⟩ := ObservationHorizon.separate_ok parts
  apply valid_iff.mpr
  refine ⟨?_,(ys.foldl step ·),?_⟩
  · have ok := ObservationHorizon.prefix_ok (v:=ys) (n:=n) (rest:=rest) (reps:=reps)
      closed (fun _ h => (mem_inputs.mp (perm.subset h)).1)
    apply (ok _).2.1
    suffices reps.map ((xs++ys).foldl step ·) = reps.map f by rwa [this]
    apply List.map_inj_left.mpr
    intro i hi
    have mem := perm.subset (List.mem_append_right rest hi)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (mem_inputs.mp mem).2
    exact (exactResult _ hp).trans (values _ hp).symm
  · rw [List.foldl_append,update,product_run] at hit
    exact hit

-- The target tuple is [1,2,1]. Merging the first coordinate with
-- the third remains legal. Merging it with the second is irreversible.
#guard (build 3 [(2,1),(1,1),(0,2),(1,1)]).any fun g =>
  g.valid g.start && g.valid g.target && g.valid [0,1,0] && !g.valid [0,0,1] &&
  !g.valid [0,1,1] && !g.valid [0,1] && !g.valid [3,1,2]
#guard (build 3 [(2,1),(1,1),(0,2),(1,0)]).isNone

#print axioms consistent
#print axioms conflict
#print axioms agrees
#print axioms width
#print axioms valid_iff
#print axioms finite
#print axioms viable
end No.ProductGeometry

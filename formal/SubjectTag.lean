import SubjectSource

/- A tag is computed by the installed ordinary eliminator. The result
   belongs to the constructor's position, independently of its index.
   The selector occurs only inside the erased motive. -/
namespace No.EventText.Subject.Tag
open Eliminators
open Explicit (Raw)

def branches (d : DataBlock) (labels : List Nat) :=
  (d.family.ctors.zip labels).map fun (c,k) =>
    closeLams (telescope c.2).1.length (.num k)

def selectorCall (d : DataBlock) (labels : List Nat) (args : List Raw) :=
  apps (.atom (objectKey d.caseSlot)) ([.nat] ++ args ++ [bundle (branches d labels)])

def select (d : DataBlock) (labels : List Nat) (is : List Raw) (x : Raw) :=
  selectorCall d labels (is ++ [x])

-- An induction hypothesis uses its own child, even when this child
-- and a different one have the same index. Read its shifted operands
-- from the generated hypothesis, including all earlier hypotheses.
def atChild (h : Header) (d : DataBlock) (labels : List Nat) (a : Kernel.Grade × Raw) :=
  (a.1,Raw.app (.atom (predicateKey h)) (selectorCall d labels (spine a.2).2))

def domains (h : Header) (d : DataBlock) (m : Rule) (labels : List Nat) (c : Nat × Raw) :=
  let bs := (telescope c.2).1
  let rows := bs.zipIdx.map (splitField m d.family.id)
  let ihs := (rows.filterMap Prod.snd).zipIdx.map fun (child,j) =>
    hypothesis d.params.length bs.length child j
  rows.map Prod.fst ++ ihs.map (atChild h d labels)

def methodType (h : Header) (d : DataBlock) (m : Rule) (labels : List Nat)
    (c : Nat × Raw) (tag : Nat) :=
  products (domains h d m labels c) (.app (.atom (predicateKey h)) (.num tag))

def signatures (h : Header) (d : DataBlock) (m : Rule) (labels : List Nat) :=
  (d.family.ctors.zip labels).zipIdx.map fun ((c,k),i) =>
    (methodKey h i,methodType h d m labels c k)

def motive (h : Header) (d : DataBlock) (labels : List Nat) :=
  closeLams (d.params.length+1)
    (.app (.atom (predicateKey h)) (select d labels (variables d.params.length 1) (.var 0)))

open IndexPositive (Address World)
open IndexPositive.Subject (Fields Build member member_iff Methods After)
abbrev Value := IndexPositive.Subject

-- The table is total as a function on syntax. The coverage lemma
-- rules out the default on every member of the declared family.
def compute (d : DataBlock) (labels : List Nat) (_ : Address) : Value → Nat
  | .node _ slot _ => labels[slot - d.first]?.getD 0

def predicate (d : DataBlock) (labels : List Nat) (Q : Nat → Prop) :=
  fun i v => Q (compute d labels i v)

variable {d : DataBlock} {W : World} {labels : List Nat} {m : Rule} {j : Nat} {k : Nat}
  {i : Address} {v : Value} {P : IndexPositive.Subject.Fiber} {Q : Nat → Prop}

theorem compute_node (hit : labels[j]? = some k) (d : DataBlock) (i : Address) (fs : Fields) :
    compute d labels i (.node d.family.id (d.first+j) fs) = k := by
  simp [compute,hit]

private theorem covered {name f} (count : labels.length = d.ctors.length)
    (slot : d.ctors[j]? = some (name,f)) : ∃ k, labels[j]? = some k := by
  apply Option.isSome_iff_exists.mp
  simpa [count] using (List.getElem?_eq_some_iff.mp slot).choose

theorem lookup (count : labels.length = d.ctors.length) (h : member d W i v) :
    ∃ j name f fs, d.ctors[j]? = some (name,f) ∧
      v = .node d.family.id (d.first+j) fs ∧ labels[j]? = some (compute d labels i v) := by
  obtain ⟨j,name,f,_,_,_,_,fs,slot,_,rfl,_⟩ := member_iff.mp h
  obtain ⟨k,entry⟩ := covered count slot
  exact ⟨j,name,f,fs,slot,rfl,by rw [compute_node entry]; exact entry⟩

-- Equivalence with a direct predicate is required on the actual
-- inhabitable constructor instances. Agreement at indices alone does
-- not establish agreement for two different constructors.
theorem agrees_iff (count : labels.length = d.ctors.length) :
    (∀ i v, member d W i v → (P i v ↔ predicate d labels Q i v)) ↔
    ∀ j name f a ρ δ μ i fs k, d.ctors[j]? = some (name,f) → IndexEvents.readTy [] f = some a →
      Build d.family.id W (member d W) i ρ δ μ a fs → labels[j]? = some k →
      (P i (.node d.family.id (d.first+j) fs) ↔ Q k) := by
  constructor
  · intro all j name f a ρ δ μ i fs k slot read build hit
    have h := all i _ (member_iff.mpr ⟨j,name,f,a,ρ,δ,μ,fs,slot,read,rfl,build⟩)
    simpa [predicate,compute_node hit] using h
  · intro arms i v live
    obtain ⟨j,name,f,a,ρ,δ,μ,fs,slot,read,rfl,build⟩ := member_iff.mp live
    obtain ⟨k,entry⟩ := covered count slot
    rw [predicate,compute_node entry]
    exact arms _ _ _ _ _ _ _ _ _ _ slot read build entry

-- A tag can identify several values, including inhabitants of
-- different fibers. Precisely the predicates constant on those live
-- classes can be represented by some predicate on numerals.
theorem factors_iff :
    (∃ Q : Nat → Prop, ∀ i v, member d W i v → (P i v ↔ predicate d labels Q i v)) ↔
    ∀ i v j w, member d W i v → member d W j w →
      compute d labels i v = compute d labels j w → (P i v ↔ P j w) := by
  constructor
  · rintro ⟨Q,agrees⟩ i v j w left right same
    rw [agrees i v left,agrees j w right,predicate,predicate,same]
  · intro same
    refine ⟨fun n => ∃ i v, member d W i v ∧ compute d labels i v = n ∧ P i v,?_⟩
    intro i v live
    refine ⟨fun p => ⟨i,v,live,rfl,p⟩,?_⟩
    rintro ⟨j,w,other,equal,p⟩
    exact (same j w i v other live equal).mp p

#print axioms factors_iff

-- A method concludes the predicate at its own tag after taking the
-- requested child hypotheses with their original graded subjects.
def Method (d : DataBlock) (W : World) (m : Rule) (labels : List Nat)
    (Q : Nat → Prop) (a : Index.Ty) (k : Nat) (ρ δ μ) :=
  IndexPositive.Subject.Telescope d.family.id W (member d W) a ρ δ μ fun _ fs =>
    After (predicate d labels Q) (IndexPositive.Subject.requests m fs) (Q k)

def MethodsAt (d : DataBlock) (W : World) (m : Rule) (labels : List Nat) (Q : Nat → Prop) :=
  ∀ (j : Nat) name f a k, d.ctors[j]? = some (name,f) → IndexEvents.readTy [] f = some a →
    labels[j]? = some k → ∀ ρ δ μ, Method d W m labels Q a k ρ δ μ

theorem methods (count : labels.length = d.ctors.length) :
    MethodsAt d W m labels Q ↔ Methods d W m (predicate d labels Q) := by
  constructor
  · intro arms j name f a slot read ρ δ μ
    obtain ⟨k,hit⟩ := covered count slot
    simpa only [IndexPositive.Subject.Method,Method,predicate,compute_node hit] using
      arms j name f a k slot read hit ρ δ μ
  · intro arms j name f a k slot read hit ρ δ μ
    simpa only [IndexPositive.Subject.Method,Method,predicate,compute_node hit] using
      arms j name f a slot read ρ δ μ

theorem eliminate (count : labels.length = d.ctors.length) (arms : MethodsAt d W m labels Q) :
    ∀ i v, member d W i v → Q (compute d labels i v) :=
  ((methods count).mp arms).eliminate

theorem paired {α β} {as : List α} {bs : List β} {j : Nat} {a b}
    (ha : as[j]? = some a) (hb : bs[j]? = some b) : (as.zip bs)[j]? = some (a,b) := by
  induction j generalizing as bs with
  | zero => cases as <;> cases bs <;> simp_all
  | succ j ih =>
    cases as <;> cases bs <;> simp_all [List.zip_cons_cons]

theorem selected {h : Header} {c xs is}
    (declared : d ∈ h.data) (count : labels.length = d.ctors.length)
    (slot : d.family.ctors[j]? = some c) (label : labels[j]? = some k)
    (arity : List.length xs = (telescope c.2).1.length)
    (same : List.map indexKey is = (indicesAt c xs).map indexKey) :
    ∃ exact, CaseReduction (installed h.data)
      (select d labels is (apps (.atom c.1) xs)) exact (.num k) := by
  let arms := branches d labels
  let op := objectKey d.caseSlot
  obtain ⟨fn,pick,step⟩ := DataBlock.contract slot arity same .simple op .nat (bundle arms)
  obtain ⟨exact,join,reduced⟩ := converted_forward (case_present h.history.order declared) step
  have len : d.family.ctors.length = labels.length := by
    simp [DataBlock.family,dataFamily,count]
  have size : (d.family.ctors.map (arm .simple d.family.id d.family.indices.length)).length =
      arms.length := by simp [arms,branches,List.length_zip,len]
  have tag : arms[j]? = some (closeLams xs.length (.num k)) := by
    rw [arity]
    simp only [arms,branches,List.getElem?_map,paired slot label]
    rfl
  have method := bundle_projection size pick tag (Forward.refl (p:=installed h.data))
  refine ⟨exact,?_,.trans reduced ?_⟩
  · simpa only [select,selectorCall,apps,List.foldl_append,List.foldl_cons,List.foldl_nil] using join
  · rw [show arguments .simple d.family.id op c .nat (bundle arms) xs = xs by
      simp [arguments,simple_children]]
    exact .trans (applied method xs) ((CoreReduct.beta_parallel xs (.num k)).2 _)

#print axioms selected
#print axioms lookup
#print axioms agrees_iff
#print axioms eliminate
#print axioms methods

end No.EventText.Subject.Tag

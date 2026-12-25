import QuadraticProduct

/- Rank in displayed source order. Only the first occurrence of a
   component has to reveal its pivot. Equal pivots determine every
   later field, even when a square loses the sign of its argument. -/
namespace No.QuadraticProduct
open SignedText AffineView
open Rectangle (Key Box)
open ComputedPivots (spine)

variable {d : Application} {c : Deck} {src : String} {all : Bool}

theorem sorted (ok : Checked d c) : Rectangle.Sorted (axes d c) := by
  intro a member
  obtain ⟨k,mem,rfl⟩ := List.mem_map.mp member
  exact (ok.lines k ((ok.tracks k).mp mem)).normal

private theorem digits_mem (ks : List Nat) (c : Deck) (r : Assignment) :
    ks.map r ∈ Rectangle.keys (ks.map fun k => (c k).2) ↔
      ∀ k ∈ ks, r k ∈ RankedRuns.values (c k).2 := by
  induction ks with
  | nil => simp [Rectangle.keys]
  | cons k ks ih =>
    rw [List.map_cons,List.map_cons,Rectangle.keys,List.forall_mem_cons,←ih]
    simp [List.mem_flatMap]

theorem legal_iff (ok : Checked d c) (r : Assignment) :
    (order d).map r ∈ Rectangle.keys (axes d c) ↔ Legal d c r := by
  simp only [axes,digits_mem,ok.tracks,Legal]

private theorem measured (ok : Checked d c) (r : Assignment) :
    (pivots d).map (heap d c r) = (order d).map r := by
  rw [order,List.map_map]
  exact List.map_congr_left fun i h => ok.leading i h _

theorem lex (ok : Checked d c) (r s : Assignment) :
    key d c r < key d c s ↔ (order d).map r < (order d).map s := by
  rw [← measured ok,← measured ok]
  apply Rectangle.pivot_lt _ _ _ _ (fun k => r k = s k)
  · intro i eq
    simp [heap,eq]
  · intro i mem
    simp only [heap,ok.leading _ mem]; exact id

def assignment (d : Application) (digits : Key) := Rectangle.fill (order d) digits

private theorem assigned {digits}
    (hit : digits ∈ Rectangle.keys (axes d c)) :
    (order d).map (assignment d digits) = digits := by
  have width := Rectangle.shape hit
  exact Rectangle.fill_ok (Rectangle.fresh_axes ..).1 (by simpa [axes,order] using width)

private theorem same (scope : d.query.Scoped) (ok : Checked d c) {r s : Assignment}
    (eq : (order d).map r = (order d).map s) : row d c r = row d c s := by
  apply ComputedPivots.same_row
  apply List.map_congr_left
  intro i mem
  have atOrigin := (ok.tracks _).mpr (owned scope mem)
  exact congrArg (SpanCheck.eval (field d c i)) (List.map_inj_left.mp eq _ atOrigin)

def issue (d : Application) (c : Deck) (i : Nat) :=
  (Rectangle.select (axes d c) i).map (row d c ∘ assignment d)

def select (d : Application) (c : Deck) (i : Nat) :=
  (Rectangle.select (axes d c) i).map (key d c ∘ assignment d)

def keys (d : Application) (c : Deck) :=
  (Rectangle.keys (axes d c)).map (key d c ∘ assignment d)

-- Rebuild the complete display after reading the pivot digits. A
-- changed later field, literal or repeated occurrence must fail.
private def locate (decode : Key → Key) (runs : Box)
    (emit : Key → Key) (proposal : Key) : Option Nat := do
  let digits := decode proposal
  guard (emit digits = proposal)
  Rectangle.rank runs digits

def rank (d : Application) (c : Deck) (proposal : Key) : Option Nat :=
  locate (AffinePivots.digits (owners d).owner [] (spine d)) (axes d c) (key d c ∘ assignment d) proposal

def recover (d : Application) (c : Deck) (proposal : Key) :=
  (rank d c proposal).bind (issue d c)

theorem ordered (ok : Checked d c) : (keys d c).Pairwise (· < ·) := by
  rw [keys,List.pairwise_map]
  apply (Rectangle.ordered (sorted ok)).imp_of_mem
  intro x y hx hy lt
  rwa [Function.comp_apply,Function.comp_apply,lex ok,assigned hx,assigned hy]

theorem select_eq (ok : Checked d c) (i : Nat) : select d c i = (keys d c)[i]? := by
  rw [select,keys,Rectangle.select_eq (sorted ok),List.getElem?_map]

theorem rank_iff (ok : Checked d c) (proposal : Key) (i : Nat) :
    rank d c proposal = some i ↔ select d c i = some proposal := by
  simp [rank,locate,guard,select,Option.bind_eq_some_iff,Option.map_eq_some_iff,
    Rectangle.rank_iff (sorted ok)]
  constructor
  · exact fun ⟨eq,hit⟩ => ⟨_,hit,eq⟩
  · rintro ⟨digits,hit,rfl⟩
    have mem := List.mem_of_getElem? ((Rectangle.select_eq (sorted ok) i).symm.trans hit)
    have same := (measured ok (assignment d digits)).trans (assigned mem)
    unfold key
    rw [AffinePivots.digits_display]
    rw [pivots] at same
    rw [same]
    exact ⟨rfl,hit⟩

theorem rank_key (ok : Checked d c) (r : Assignment) :
    rank d c (key d c r) = Rectangle.rank (axes d c) ((order d).map r) := by
  have len : ((order d).map r).length = (order d).length := List.length_map _
  have read : (order d).map (assignment d ((order d).map r)) = (order d).map r :=
    Rectangle.fill_ok (Rectangle.fresh_axes ..).1 len
  have display : key d c (assignment d ((order d).map r)) = key d c r := by
    apply List.le_antisymm <;> rw [←List.not_lt,lex ok,read] <;> exact List.lt_irrefl _
  have digits : AffinePivots.digits (owners d).owner [] (spine d) (key d c r) =
      (order d).map r := by rw [key,AffinePivots.digits_display]; exact measured ok r
  simp [rank,locate,digits,guard,display]

theorem shown (d : Application) (c r) : (d.shown (row d c r)).toList = key d c r :=
  ComputedPivots.shown d _

theorem image_iff (scope : d.query.Scoped) (ok : Checked d c) (vs : Array Int) :
    Image d c vs ↔ ∃ i, issue d c i = some vs := by
  constructor
  · rintro ⟨r,inside,rfl⟩
    have hit := (legal_iff ok r).mpr inside
    obtain ⟨i,atRank⟩ := List.mem_iff_getElem?.mp hit
    refine ⟨i,?_⟩
    rw [issue,Rectangle.select_eq (sorted ok),atRank,Option.map_some,Function.comp_apply]
    exact congrArg some (same scope ok (assigned hit))
  · rintro ⟨i,issued⟩
    obtain ⟨digits,hit,rfl⟩ := Option.map_eq_some_iff.mp issued
    have mem := List.mem_of_getElem? ((Rectangle.select_eq (sorted ok) i).symm.trans hit)
    exact ⟨_,(legal_iff ok _).mp (by rwa [assigned mem]),rfl⟩

theorem displayed {i : Nat} {vs} (hit : issue d c i = some vs) :
    select d c i = some (d.shown vs).toList := by
  obtain ⟨digits,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  simp only [select,found,Option.map_some,Function.comp_apply,shown]

theorem recover_iff (scope : d.query.Scoped) (ok : Checked d c) (k : Key) (vs) :
    recover d c k = some vs ↔ Image d c vs ∧ (d.shown vs).toList = k := by
  rw [recover,Option.bind_eq_some_iff,image_iff scope ok]
  constructor
  · rintro ⟨i,pos,hit⟩
    exact ⟨⟨_,hit⟩,Option.some.inj ((displayed hit).symm.trans ((rank_iff ok _ _).mp pos))⟩
  · rintro ⟨⟨i,hit⟩,rfl⟩
    exact ⟨i,(rank_iff ok _ _).mpr (displayed hit),hit⟩

theorem recovered (parsed : Application.parse src all = some d) (ok : Exact d c) (k : Key) (vs) :
    recover d c k = some vs ↔ d.Realizes vs ∧ (d.shown vs).toList = k := by
  rw [recover_iff (Application.wellScoped (Application.legal parsed).2) ok.toChecked,exact_iff parsed ok]

theorem membership (ok : Checked d c) (k : Key) :
    k ∈ keys d c ↔ ∃ vs, Image d c vs ∧ (d.shown vs).toList = k := by
  rw [keys,List.mem_map]
  constructor
  · rintro ⟨digits,member,rfl⟩
    have legal := (legal_iff ok (assignment d digits)).mp (by rwa [assigned member])
    exact ⟨_,⟨_,legal,rfl⟩,shown ..⟩
  · rintro ⟨_,⟨r,inside,rfl⟩,rfl⟩
    have mem := (legal_iff ok r).mpr inside
    refine ⟨_,mem,?_⟩
    rw [shown,Function.comp_apply]
    apply List.le_antisymm <;> rw [← List.not_lt,lex ok,assigned mem] <;> exact List.lt_irrefl _

theorem canonical (parsed : Application.parse src all = some d) (ok : Exact d c)
    {table : List Key} (sorted : table.Pairwise (· < ·))
    (support : ∀ k, k ∈ table ↔ ∃ vs, d.Realizes vs ∧ (d.shown vs).toList = k) :
    table.length = Rectangle.width (axes d c) ∧ ∀ i, select d c i = table[i]? := by
  have eq : table = keys d c := by
    apply Rectangle.same_sorted sorted (ordered ok.toChecked)
    intro k
    simp only [support,membership ok.toChecked,exact_iff parsed ok]
  rw [eq]
  exact ⟨by simp [keys,Rectangle.length],select_eq ok.toChecked⟩

-- Resolve each coordinate once, before decoding any rows. Missing
-- owners and truncated digit lists have the original zero default.
theorem digit (labels : List Nat) (ds : Key) (k : Nat) :
    ((labels.idxOf? k).bind fun i => ds[i]?).getD 0 = Rectangle.fill labels ds k := by
  induction labels generalizing ds with
  | nil => cases ds <;> rfl
  | cons i labels ih =>
    rw [List.idxOf?_cons]
    cases ds with
    | nil => cases labels.idxOf? k <;> simp [Rectangle.fill]
    | cons x xs =>
      by_cases same : i = k
      · simp [Rectangle.fill,same]
      · simp only [beq_iff_eq,Rectangle.fill,if_neg same,← ih]
        cases labels.idxOf? k <;> simp

private def read (columns : List (Column (Option Nat))) (ds : Key) : Key :=
  let xs := ds.toArray
  columns.map fun
    | .pin x => x
    | .field f pos => SpanCheck.eval f ((pos.bind fun i => xs[i]?).getD 0)

private theorem read_eq (d : Application) (c : Deck) (fields : List Arg) :
    read (fields.map (column (owners d).owner c (fun k _ => (order d).idxOf? k))) =
      fun ds => Rectangle.display fields (heap d c (assignment d ds)) := by
  funext ds
  simp only [read,List.map_map,Rectangle.display]
  apply List.map_congr_left
  intro a _
  cases fixed : a.value <;> simp [column,fixed,digit,heap,field,assignment]

-- The public prefix and complete witness share one layout. Recovering
-- a key still validates all repeated, pinned and nonlinear positions.
def projection (d : Application) (c : Deck) : AnswerSupport.Projection :=
  let owner := (owners d).owner
  let labels := order d
  let runs := labels.map fun k => (c k).2
  let columns := d.args.toList.map (column owner c (fun k _ => labels.idxOf? k))
  let emit := read (columns.take d.arity)
  let issueAt := fun i => (Rectangle.select runs i).map fun ds => (read columns ds).toArray
  let fields := spine d
  let positions := AffinePivots.digits owner [] fields (List.range fields.length)
  let rankAt := locate (AffinePivots.gather positions) runs emit
  ⟨Rectangle.width runs,fun i => ((Rectangle.select runs i).map emit).getD [],
   fun k => ((rankAt k).bind issueAt).map Array.toList⟩

theorem projection_eq (d : Application) (c : Deck) : projection d c =
    ⟨Rectangle.width (axes d c),fun i => (select d c i).getD [],
     fun k => (recover d c k).map Array.toList⟩ := by
  dsimp only [projection]
  rw [← List.map_take,read_eq,read_eq,AffinePivots.gather_eq]
  rfl

theorem projection_keys (ok : Checked d c) : (projection d c).keys = keys d c := by
  apply List.ext_getElem?
  intro i
  rw [← AnswerSupport.Projection.key_eq,AnswerSupport.Projection.key?,projection_eq]
  simp only [select_eq ok]
  have len : (keys d c).length = Rectangle.width (axes d c) := by simp [keys,Rectangle.length]
  split
  · next hi => simp [show i < (keys d c).length by omega]
  · next out => exact (List.getElem?_eq_none (by omega)).symm

def listed (d : Application) (c : Deck) (vs : Array Int) :=
  recover d c (d.shown vs).toList == some vs

theorem listed_iff (scope : d.query.Scoped) (ok : Checked d c) (vs) :
    listed d c vs = true ↔ Image d c vs := by
  simp [listed,beq_iff_eq,recover_iff scope ok]

theorem valid (parsed : Application.parse src all = some d) (ok : Checked d c)
    {allow : Array Int → Bool} (covers : ∀ vs, (d.Realizes vs ∧ allow vs) ↔ Image d c vs) :
    AnswerSupport.Valid d.query (AnswerSupport.display d) allow (projection d c) := by
  have scope := Application.wellScoped (Application.legal parsed).2
  have found (k : Key) (row : Key) :
      (projection d c).witness k = some row ↔
      Statement d.query row.toArray ∧ allow row.toArray ∧
        AnswerSupport.select (AnswerSupport.display d) row = k := by
    rw [Application.realizes_iff parsed,←and_assoc,covers,AnswerSupport.display_eq]
    simp only [projection_eq,Option.map_eq_some_iff,recover_iff scope ok]
    constructor
    · rintro ⟨vs,⟨member,key⟩,rfl⟩
      simpa using And.intro member key
    · rintro ⟨member,key⟩
      exact ⟨_,⟨member,key⟩,by simp⟩
  refine ⟨?_,?_,fun {key row} => (found key row).mp⟩
  · rw [projection_keys ok]
    apply (ordered ok).imp
    rintro _ _ h rfl
    exact List.lt_irrefl _ h
  intro k
  simp only [← found,AnswerSupport.Projection.accepts,Option.isSome_iff_exists,
    List.mem_filter,projection_keys ok,membership ok]
  exact and_iff_right_of_imp fun ⟨row,hit⟩ => by
    rw [projection_eq] at hit
    obtain ⟨vs,record,_⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨vs,(recover_iff scope ok _ _).mp record⟩

theorem supported (parsed : Application.parse src all = some d) (ok : Checked d c) :
    AnswerSupport.Valid d.query (AnswerSupport.display d) (listed d c) (projection d c) := by
  apply valid parsed ok
  intro vs
  rw [listed_iff (Application.wellScoped (Application.legal parsed).2) ok]
  exact ⟨And.right,fun h => ⟨source parsed ok h,h⟩⟩

theorem full (parsed : Application.parse src all = some d) (ok : Exact d c) :
    AnswerSupport.Valid d.query (AnswerSupport.display d) (fun _ => true) (projection d c) := by
  apply valid parsed ok.toChecked
  intro vs
  simp [exact_iff parsed ok]

#print axioms projection_eq
#print axioms ordered
#print axioms rank_iff
#print axioms recover_iff
#print axioms recovered
#print axioms canonical
#print axioms supported
#print axioms full
end No.QuadraticProduct

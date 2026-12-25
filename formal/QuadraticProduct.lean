import QuadraticCertificate
import ComputedPivots

/- Each connected component uses its first unpinned displayed value
   as the coordinate of a polynomial row. Recover the other positions
   from their owner, including interleaved public and private aliases. -/
namespace No.QuadraticProduct
open SignedText AffineView
open SpanRows (Poly)
open SpanCheck (eval)
open Rectangle (Key Axis Box)
open ComputedPivots (spine)
open AnswerSupport.Components

abbrev Deck := Nat → SpanRows.Row × Axis

def owners (d : Application) := partition d.query
def active (d : Application) := keys d.query (owners d)
def pivots (d : Application) := Rectangle.pivots (owners d).owner [] (spine d)
def order (d : Application) := (pivots d).map (owners d).owner
def axes (d : Application) (c : Deck) := (order d).map fun k => (c k).2

def fieldAt (c : Deck) (k i : Nat) : Poly :=
  ((c k).1[i]?).getD (SpanRows.constant 0)

def field (d : Application) (c : Deck) (i : Nat) : Poly :=
  fieldAt c ((owners d).owner i) i

def heap (d : Application) (c : Deck) (r : Assignment) (i : Nat) :=
  eval (field d c i) (r ((owners d).owner i))

def row (d : Application) (c : Deck) (r : Assignment) :=
  ComputedPivots.row d (heap d c r)

def key (d : Application) (c : Deck) (r : Assignment) :=
  Rectangle.display (spine d) (heap d c r)

def initial (c : Deck) (k : Nat) := (RankedRuns.select (c k).2 0).getD 0

def seed (d : Application) (c : Deck) := row d c (initial c)

-- Resolve pins and aliases once per coordinate. For an unpinned field
-- a reader can retain either its trial value or its digit position.
inductive Column (α : Type) where
  | pin (z : Int)
  | field (poly : Poly) (info : α)

def column (owner : Nat → Nat) (c : Deck) (prepare : Nat → Poly → α) (a : Arg) : Column α :=
  match a.value with
  | some z => .pin z
  | none =>
    let k := owner a.origin
    let f := fieldAt c k a.origin
    .field f (prepare k f)

-- Only the chosen owner varies. Each other slot keeps its value
-- in the same rank-zero row across all the checks.
private abbrev Trial := Column (Nat × Poly)

private def columns (owner : Nat → Nat) (c : Deck) (args : Array Arg) : Array Trial :=
  args.map (column owner c (fun k f => (k,SpanRows.constant (eval f (initial c k)))))

private def trial (c : Deck) (fs : Array Trial) (k : Nat) : AffineLine.Line :=
  let fields := fs.map fun
    | .pin z => SpanRows.constant z
    | .field f (i,base) => if i = k then f else base
  ⟨(c k).2,fields,false⟩

def slice (d : Application) (c : Deck) (k : Nat) :=
  trial c (columns (owners d).owner c d.args) k

private def identity (f : Poly) := f.x == 1 && f.y == 0 && f.bias == 0

private def valid (d : Application) (c : Deck) (fs : Array Trial) (k : Nat) :=
  let l := trial c fs k
  (c k).1.size == d.args.size && (RankedRuns.select l.runs 0).isSome &&
    (QuadraticRanks.certify d l.runs l.fields).any fun t => !t.reverse

def check (d : Application) (c : Deck) :=
  let p := owners d
  let ks := AnswerSupport.Components.keys d.query p
  let heads := Rectangle.pivots p.owner [] (spine d)
  let ps := heads.map p.owner
  let fs := columns p.owner c d.args
  !ks.isEmpty && ps.all ks.contains && heads.all (fun i => identity (fieldAt c (p.owner i) i)) &&
    ks.all fun k => ps.contains k && valid d c fs k

structure Checked (d : Application) (c : Deck) : Prop where
  live : active d ≠ []
  tracks : ∀ k, k ∈ order d ↔ k ∈ active d
  leading : ∀ i ∈ pivots d, ∀ x, eval (field d c i) x = x
  width : ∀ k ∈ active d, (c k).1.size = d.args.size
  first : ∀ k ∈ active d, RankedRuns.select (c k).2 0 = some (initial c k)
  lines : ∀ k ∈ active d, QuadraticRanks.Checked d (slice d c k)

variable {d : Application} {c : Deck} {src : String} {all : Bool}

theorem checked (hit : check d c) : Checked d c := by
  simp only [check,valid,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    List.all_eq_true,List.contains_iff_mem,beq_iff_eq,
    Option.isSome_iff_exists,Option.any_eq_true] at hit
  obtain ⟨⟨⟨live,seen⟩,lead⟩,pass⟩ := hit
  refine ⟨live,fun k => ⟨seen k,fun h => (pass k h).1⟩,?_,fun k h => (pass k h).2.1.1,?_,?_⟩
  · intro i mem x
    have eq : identity (field d c i) = true := lead i mem
    simp [identity] at eq
    simp [eval,QuadraticBounds.term,eq.1.1,eq.1.2,eq.2]
  · intro k mem
    obtain ⟨x,value⟩ := (pass k mem).2.1.2
    change RankedRuns.select (c k).2 0 = some x at value
    simp [initial,value]
  · intro k mem
    obtain ⟨p,built,forward⟩ := (pass k mem).2.2
    obtain ⟨runs,fields,ok⟩ := QuadraticRanks.certified built
    have same : p = slice d c k := by
      cases p
      simp [trial] at runs fields forward
      simp [slice,trial,runs,fields,forward]
    rwa [← same]

def Legal (d : Application) (c : Deck) (r : Assignment) :=
  ∀ k ∈ active d, r k ∈ RankedRuns.values (c k).2

def Image (d : Application) (c : Deck) (vs : Array Int) :=
  ∃ r, Legal d c r ∧ row d c r = vs

theorem base (ok : Checked d c) : Legal d c (initial c) := by
  exact fun k mem => List.mem_of_getElem? ((RankedRuns.select_eq _ _).symm.trans (ok.first k mem))

theorem local_row (d c k x) :
    SpanRows.values (slice d c k).fields x =
      row d c (AffinePivots.replace (initial c) (fun _ => x) k) := by
  apply Array.toList_inj.mp
  simp only [slice,trial,columns,Array.map_map,row,ComputedPivots.row,Rectangle.display,SpanRows.values,
    List.toList_toArray,Array.toList_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,column]
  cases pin : a.value with
  | some z => exact SpanRows.eval_constant z x
  | none =>
    by_cases here : (owners d).owner a.origin = k <;>
      simp [here,heap,field,AffinePivots.replace,SpanRows.eval_constant]

theorem row_at {i : Nat} {a} (slot : d.args[i]? = some a) (c r) :
    (row d c r)[i]? = some (a.value.getD (heap d c r a.origin)) :=
  ComputedPivots.at_slot slot _

private theorem combine (scope : d.query.Scoped) (c : Deck) (r : Assignment) :
    assemble d.query (owners d) (fun k => SpanRows.values (slice d c k).fields (r k)) =
      row d c r := by
  apply Array.ext (by simp [assemble,row,ComputedPivots.row,Application.query,Rectangle.display])
  intro i _ right
  have inside : i < d.args.size := by
    simpa [row,ComputedPivots.row,Rectangle.display] using right
  have slot := Array.getElem?_eq_getElem inside
  have same : (owners d).owner i = (owners d).owner d.args[i].origin := owner_origin scope slot
  simp only [assemble,Array.getElem_map,Array.getElem_range,local_row,row_at slot]
  rw [← Option.some.injEq,← Array.getElem?_eq_getElem right,row_at slot]
  simp [heap,AffinePivots.replace,same]

theorem source (parsed : Application.parse src all = some d) (ok : Checked d c)
    {vs} (member : Image d c vs) : d.Realizes vs := by
  obtain ⟨r,inside,rfl⟩ := member
  have scope := Application.wellScoped (Application.legal parsed).2
  rw [← combine scope]
  apply (Application.realizes_iff parsed).mp
  apply assemble_by scope (AnswerSupport.Components.independent scope ok.live)
  intro k mem
  have one := QuadraticRanks.source parsed (ok.lines k mem)
    (vs:=SpanRows.values (slice d c k).fields (r k)) ⟨r k,inside k mem,rfl⟩
  exact restrict ((Application.realizes_iff parsed).mpr one)

-- Failure to construct a finite product is distinct from proving a
-- component empty. A failed or oversized prefix can no longer supply
-- ranks, but a later local contradiction still settles the query.
inductive Plan where
  | empty
  | table (c : Deck)

private abbrev Partial := Option (Deck × Option Nat)

private def extend (prior : Partial) (k : Nat) (piece : Option (SpanRows.Row × Axis)) :
    Partial := do
  let (a,limit) ← prior
  let x ← piece
  let width := RankedRuns.size x.2
  guard (limit.all fun n => decide (0 < width ∧ width ≤ n))
  return (fun i => if i = k then x else a i,limit.map (· / width))

-- Each inspection spends one full-width field row. There is no
-- requirement to fund the entire product just to disprove one factor.
private def gather (q : Query) (p : Partition) : List Nat → Nat → Partial → Option Plan
  | [], _, prior => prior.map fun a => .table a.1
  | _::_, 0, _ => none
  | k::ks, fuel+1, prior =>
    let piece := PolynomialSupport.compile (freeze q p k)
    if piece.any (fun x => RankedRuns.size x.2 == 0) then some .empty
    else gather q p ks fuel (extend prior k piece)

def inspect (d : Application) (limit : Option Nat) : Option Plan :=
  let p := owners d
  let ks := AnswerSupport.Components.keys d.query p
  let initial : Deck := fun _ => (#[],[])
  (gather d.query p ks (limit.getD ks.length) (some (initial,limit))).filter fun
    | .empty => true
    | .table c => check d c

def generate (d : Application) (maxRows : Option Nat := none) : Option Deck :=
  (inspect d maxRows).bind fun
    | .empty => none
    | .table c => some c

theorem generate_iff {limit} : generate d limit = some c ↔ inspect d limit = some (.table c) := by
  rw [generate]
  cases inspect d limit with
  | none => simp
  | some r => cases r <;> simp

private theorem local_compile {q p ks fuel prior}
    (built : gather q p ks fuel prior = some (.table c)) :
    ∃ a limit, prior = some (a,limit) ∧
      ∀ i, if i ∈ ks then PolynomialSupport.compile (freeze q p i) = some (c i)
           else c i = a i := by
  induction ks generalizing prior fuel with
  | nil =>
    simp [gather,Option.map_eq_some_iff] at built
    obtain ⟨a,n,rfl,rfl⟩ := built
    simp
  | cons j ks ih =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      rw [gather] at built
      split at built
      · cases built
      obtain ⟨b,lim,next,rest⟩ := ih built
      simp [extend,guard,Option.bind_eq_some_iff] at next
      obtain ⟨a,room,eq,fields,runs,hit,_,rfl,_⟩ := next
      refine ⟨a,room,eq,?_⟩
      intro i
      have h := rest i
      by_cases seen : i ∈ ks
      · simpa [seen] using h
      · by_cases same : i = j
        · subst i
          simp [seen] at h
          simp [h,hit]
        · simpa [seen,same] using h

private theorem local_empty {q p ks fuel prior}
    (built : gather q p ks fuel prior = some .empty) :
    ∃ k ∈ ks.take fuel, ∃ r rs, PolynomialSupport.compile (freeze q p k) = some (r,rs) ∧
      RankedRuns.size rs = 0 := by
  induction ks generalizing prior fuel with
  | nil => simp [gather,Option.map_eq_some_iff] at built
  | cons j ks ih =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      rw [gather] at built
      split at built
      · rename_i zero
        simp only [Option.any_eq_true] at zero
        obtain ⟨⟨r,rs⟩,hit,eq⟩ := zero
        exact ⟨j,List.mem_cons_self,r,rs,hit,beq_iff_eq.mp eq⟩
      · obtain ⟨k,mem,h⟩ := ih built
        exact ⟨k,List.mem_cons_of_mem _ mem,h⟩

theorem empty {limit} (parsed : Application.parse src all = some d)
    (hit : inspect d limit = some .empty) (vs) : ¬ d.Realizes vs := by
  obtain ⟨k,mem,r,rs,built,zero⟩ := local_empty (Option.filter_eq_some_iff.mp hit).1
  have scope := Application.wellScoped (Application.legal parsed).2
  have first := List.mem_of_mem_take mem
  have separate := AnswerSupport.Components.independent scope (List.ne_nil_of_mem first)
  intro realized
  obtain ⟨row,valid,_⟩ := freeze_ok scope separate k ((Application.realizes_iff parsed).mpr realized)
  obtain ⟨x,inside,_⟩ := ((PolynomialSupport.compile_ok built).2.2.2 row).mp valid
  have h := List.eq_nil_of_length_eq_zero ((RankedRuns.length rs).trans zero)
  simp [h] at inside

theorem owned {i} (scope : d.query.Scoped) (slot : i ∈ ComputedPivots.ids d) :
    (owners d).owner i ∈ active d := by
  obtain ⟨arg,member,_,rfl⟩ := ComputedPivots.free_iff.mp slot
  obtain ⟨_,origin,_⟩ := scope.origin arg member
  exact key_mem (Array.getElem?_eq_some_iff.mp origin).choose

-- The access default in field is unreachable for every live source
-- slot, including an alias whose canonical position occurs elsewhere.
theorem present {i} (scope : d.query.Scoped) (ok : Checked d c)
    (slot : i ∈ ComputedPivots.ids d) :
    (c ((owners d).owner i)).1[i]? = some (field d c i) := by
  have size := ok.width _ (owned scope slot)
  obtain ⟨a,member,_,rfl⟩ := ComputedPivots.free_iff.mp slot
  obtain ⟨_,origin,_⟩ := scope.origin a member
  have inside : a.origin < (c ((owners d).owner a.origin)).1.size := by
    rw [size]
    exact (Array.getElem?_eq_some_iff.mp origin).choose
  simp [field,fieldAt,inside]

structure Exact (d : Application) (c : Deck) : Prop extends Checked d c where
  covers : ∀ vs, d.Realizes vs → Image d c vs

-- Supply comes from the checked equations and recovered inverse
-- windows of each part. No completeness of an opaque filter is needed.
theorem generated {limit : Option Nat} (parsed : Application.parse src all = some d)
    (hit : generate d limit = some c) : Exact d c := by
  obtain ⟨found,ready⟩ := Option.filter_eq_some_iff.mp (generate_iff.mp hit)
  obtain ⟨_,_,_,built⟩ := local_compile found
  have ok : Checked d c := checked ready
  have scope := Application.wellScoped (Application.legal parsed).2
  have independent := AnswerSupport.Components.independent scope ok.live
  refine ⟨ok,?_⟩
  intro vs realized
  have stmt := (Application.realizes_iff parsed).mpr realized
  have localRow (k : Nat) (mem : k ∈ active d) :
      ∃ x ∈ RankedRuns.values (c k).2,
        ∀ i, (owners d).owner i = k → (SpanRows.values (c k).1 x)[i]? = vs[i]? := by
    obtain ⟨b,valid,same⟩ := freeze_ok scope independent k stmt
    have localTable : PolynomialSupport.compile (freeze d.query (owners d) k) = some (c k) := by
      simp only [active] at mem
      simpa only [if_pos mem] using built k
    have rows := (PolynomialSupport.compile_ok localTable).2.2.2
    obtain ⟨x,inside,rfl⟩ := (rows b).mp valid
    exact ⟨x,inside,same⟩
  let r (k : Nat) := if h : k ∈ active d then Classical.choose (localRow k h) else 0
  have bound (k) (mem : k ∈ active d) :
      r k ∈ RankedRuns.values (c k).2 ∧
        ∀ i, (owners d).owner i = k → (SpanRows.values (c k).1 (r k))[i]? = vs[i]? := by
    simpa only [r,dif_pos mem] using Classical.choose_spec (localRow k mem)
  refine ⟨r,fun k h => (bound k h).1,?_⟩
  rw [← ComputedPivots.restore stmt]
  apply ComputedPivots.same_row
  apply List.map_congr_left
  intro i member
  have read := (bound _ (owned scope member)).2 i rfl
  rw [SpanRows.values,Array.getElem?_map,present scope ok member,Option.map_some] at read
  simp only [heap,←read,Option.getD_some]

theorem exact_iff (parsed : Application.parse src all = some d) (ok : Exact d c)
    (vs : Array Int) : Image d c vs ↔ d.Realizes vs :=
  ⟨source parsed ok.toChecked,ok.covers vs⟩

#print axioms present
#print axioms checked
#print axioms source
#print axioms empty
#print axioms generated
#print axioms exact_iff
end No.QuadraticProduct

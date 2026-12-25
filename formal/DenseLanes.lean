import NumericCursor
import SpanRows

/- Certify numeric candidate ranks as actual answer ranks. Private
   endpoint probes propose a formula for each original affine branch.
   Only formulas checked on the entire span can contribute to coverage. -/
namespace No.AffineCover.Dense
open SignedText SpanRows
open AnswerShuffle (Key)
open AnswerOrder.Axis (Point)
variable {n : Nat}

-- A caller-supplied predicate on hidden rows need not be true between
-- endpoints. Keep the input language here to decoded source guards.
structure Alternative where
  query : Query
  mask : List Bool

def Alternative.source (a : Alternative) : Input := ⟨a.query,a.mask,fun _ => true⟩

structure Region (n : Nat) where
  private mk ::
  piece : Piece n
  branch : Branch n
  row : Row

inductive Route (n : Nat) where
  | empty
  | probe
  | direct (regions : List (Region n))

private def endpoint (e : Piece n) (k : Key) : Option Key :=
  match AnswerShuffle.advance e.rows k 0 e.rows.size with
  | .done row => row
  | .blocked _ => none

private def rightEndpoint (e : Piece n) (b : Branch n) (l : Key) :=
  if b.root.low = b.root.high then some l else endpoint e (tuple (b.read b.root.high))

private def propose (e : Piece n) (b : Branch n) : Option (Region n) := do
  let s := b.root
  guard (s.low ≤ s.high)
  let l ← endpoint e (tuple (b.read s.low))
  let r ← rightEndpoint e b l
  let row ← through s l r
  guard (validates s e.source.query row && displays b e.source.mask row)
  return ⟨e,b,row⟩

private def verified (s : Sampler n) :=
  s.pieces.flatMap fun e => e.branches.filterMap (propose e)

-- A failed proposal can overlap another valid branch. Merge the
-- certified runs before comparing widths so overlap counts only once.
private def classify (s : Sampler n) : Route n :=
  if s.candidates.size = 0 then .empty else
  let regions := verified s
  match compile (regions.map Region.branch) with
  | some p => if p.width = s.candidates.size then .direct regions else .probe
  | none => .probe

def analyze (n : Nat) (as : List Alternative) : Option (Sampler n × Route n) := do
  let s ← build n (as.map Alternative.source)
  return (s,classify s)

private theorem analyzed {as s mode} (ok : analyze n as = some (s,mode)) :
    build n (as.map Alternative.source) = some s ∧ classify s = mode := by
  simp [analyze,Option.bind_eq_some_iff] at ok
  obtain ⟨_,built,rfl,done⟩ := ok
  exact ⟨built,done⟩

theorem empty {as s} (ok : analyze n as = some (s,.empty)) :
    s.candidates.size = 0 ∧ ∀ a ∈ as, ∀ k row, ¬ a.source.holds k row := by
  obtain ⟨built,done⟩ := analyzed ok
  have zero : s.candidates.size = 0 := by
    unfold classify at done
    split at done
    · assumption
    dsimp only at done
    split at done <;> try split at done
    all_goals contradiction
  refine ⟨zero,?_⟩
  intro a mem k row hit
  have accepted := (Sampler.exact built k).mpr ⟨_,List.mem_map_of_mem mem,row,hit⟩
  rw [← Sampler.supported built] at accepted
  simp [AnswerSupport.Projection.keys,zero] at accepted

private theorem direct {as s rs} (ok : analyze n as = some (s,.direct rs)) :
    build n (as.map Alternative.source) = some s ∧ rs = verified s ∧
      ∃ p, compile (rs.map Region.branch) = some p ∧ p.width = s.candidates.size := by
  obtain ⟨built,done⟩ := analyzed ok
  unfold classify at done
  split at done
  · contradiction
  dsimp only at done
  split at done
  · split at done
    · cases done; exact ⟨built,rfl,_,by assumption,by assumption⟩
    · contradiction
  · contradiction

-- The evidence names an original clause, a specific branch of that
-- clause and the source representative before any lane merging.
def Valid (as : List Alternative) (s : Sampler n) (r : Region n) (x : Int) :=
  r.piece ∈ s.pieces ∧ r.branch ∈ r.piece.branches ∧ r.branch.root.has x ∧
    r.piece.source ∈ as.map Alternative.source ∧
    r.piece.source.holds (tuple (r.branch.read x)) (values r.row x).toList

theorem region_ok {as s rs r} (ok : analyze n as = some (s,.direct rs))
    (mem : r ∈ rs) :
    r.branch.root.low ≤ r.branch.root.high ∧ (∀ p ∈ r.row, p.y = 0) ∧
      ∀ x, r.branch.root.has x → Valid as s r x := by
  obtain ⟨built,rfl,_⟩ := direct ok
  obtain ⟨e,piece,one⟩ := List.mem_flatMap.mp mem
  obtain ⟨b,branch,made⟩ := List.mem_filterMap.mp one
  simp [propose,guard,Option.bind_eq_some_iff] at made
  obtain ⟨nonempty,_,_,_,_,row,line,⟨holds,seen⟩,rfl⟩ := made
  refine ⟨nonempty,through_affine line,?_⟩
  intro x inside
  have source := ((Sampler.pieces_ok built).2 e piece).1
  refine ⟨piece,branch,inside,source,?_,?_,displays_ok seen inside⟩
  · rw [Array.toArray_toList]
    exact validates_ok holds inside
  · obtain ⟨a,_,same⟩ := List.mem_map.mp source
    change e.source.allow _ = true
    rw [← same]
    rfl

-- Coverage is a comparison of merged widths, not a sum of the sizes
-- of the clauses. Every certified key belongs to the original support.
private theorem covers {as s rs} (ok : analyze n as = some (s,.direct rs))
    (k : Key) (mem : k ∈ s.candidates.keys) :
    ∃ r ∈ rs, ∃ x, r.branch.root.has x ∧ tuple (r.branch.read x) = k := by
  obtain ⟨built,_,p,compiled,size⟩ := direct ok
  have source (key) : key ∈ p.keys.map tuple ↔
      ∃ r ∈ rs, ∃ x, r.branch.root.has x ∧ tuple (r.branch.read x) = key := by
    constructor
    · intro h
      obtain ⟨point,inside,rfl⟩ := List.mem_map.mp h
      obtain ⟨b,hb,x,live,rfl⟩ := (Plan.membership compiled _).mp inside
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
      exact ⟨r,hr,x,live,rfl⟩
    · rintro ⟨r,hr,x,live,rfl⟩
      exact List.mem_map.mpr ⟨_,(Plan.membership compiled _).mpr
        ⟨_,List.mem_map_of_mem hr,x,live,rfl⟩,rfl⟩
  have perm : (p.keys.map tuple).Perm s.candidates.keys := by
    apply AnswerSupport.perm_of_cover
    · rw [List.Nodup,List.pairwise_map]
      exact (Plan.distinct compiled).imp fun ne eq => ne (tuple_injective eq)
    · simp [p.length,size,AnswerSupport.Projection.keys]
    · intro key h
      obtain ⟨r,hr,x,live,rfl⟩ := (source key).mp h
      obtain ⟨_,_,_,owner,witness⟩ := (region_ok ok hr).2.2 x live
      have accepted := (Sampler.exact built _).mpr ⟨_,owner,_,witness⟩
      rw [← Sampler.supported built] at accepted
      exact (List.mem_filter.mp accepted).1
  exact (source k).mp (perm.mem_iff.mpr mem)

theorem dense {as s rs} (ok : analyze n as = some (s,.direct rs)) :
    ∀ k ∈ s.candidates.keys, s.candidates.accepts k = true := by
  intro k member
  have built := (analyzed ok).1
  obtain ⟨r,hr,x,live,rfl⟩ := covers ok k member
  obtain ⟨_,_,_,owner,witness⟩ := (region_ok ok hr).2.2 x live
  have accepted := (Sampler.exact built _).mpr ⟨_,owner,_,witness⟩
  rw [← Sampler.supported built] at accepted
  exact (List.mem_filter.mp accepted).2

theorem ordered {as s rs} (ok : analyze n as = some (s,.direct rs)) :
    ∀ i, s.numeric.key? i =
      ((s.projection.keys.filter s.projection.accepts).mergeSort
        (fun a b => decide (a ≤ b)))[i]? :=
  (Sampler.dense_iff (analyzed ok).1).mpr (dense ok)

private def locate (rs : List (Region n)) (point : AnswerOrder.Axis.Point n) :=
  rs.findSome? fun r => (origins [r.branch] point).head?.map (fun (_,x) => (r,x))

private theorem located {as s rs} (ok : analyze n as = some (s,.direct rs))
    {point} (mem : tuple point ∈ s.candidates.keys) :
    ∃ r x, locate rs point = some (r,x) ∧ r ∈ rs ∧ r.branch.root.has x ∧
      r.branch.read x = point := by
  cases value : locate rs point with
  | none =>
    obtain ⟨r,hr,x,inside,eq⟩ := covers ok _ mem
    have origin := (origin_iff [r.branch] r.branch x point).mpr
      ⟨by simp,inside,tuple_injective eq⟩
    have miss := List.findSome?_eq_none_iff.mp value r hr
    simp at miss
    simp [miss] at origin
  | some result =>
    obtain ⟨r,x⟩ := result
    obtain ⟨before,element,after,split,hit,_⟩ := List.findSome?_eq_some_iff.mp value
    obtain ⟨⟨b,y⟩,first,eq⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have member := List.mem_of_mem_head? first
    obtain ⟨only,live,same⟩ := (origin_iff ..).mp member
    obtain rfl := List.mem_singleton.mp only
    exact ⟨_,_,rfl,by simp [split],live,same⟩

-- A probe result keeps the exact original sampler. It makes no
-- assertion that every rank survives or that an answer exists.
theorem fallback {as s} (ok : analyze n as = some (s,.probe)) :
    build n (as.map Alternative.source) = some s := (analyzed ok).1

-- No private enumeration at lookup time. Return the actual source
-- clause, public key and complete row in original argument order.
def lookup (s : Sampler n) (rs : List (Region n)) (i : Nat) :
    Option (Input × Key × Key) := do
  guard (i < s.candidates.size)
  let point ← Numeric.select s.plan i
  let (r,x) ← locate rs point
  return (r.piece.source,tuple point,(values r.row x).toList)

theorem issued {as s rs i} (ok : analyze n as = some (s,.direct rs))
    (lt : i < s.candidates.size) :
    ∃ r ∈ rs, ∃ x, Valid as s r x ∧
      lookup s rs i = some (r.piece.source,tuple (r.branch.read x),(values r.row x).toList) ∧
      ((s.projection.keys.filter s.projection.accepts).mergeSort
        (fun a b => decide (a ≤ b)))[i]? = some (tuple (r.branch.read x)) := by
  obtain ⟨key,read⟩ := Option.isSome_iff_exists.mp
    (show (s.numeric.key? i).isSome = true by
      rw [AnswerSupport.Projection.key?,if_pos (show i < s.numeric.size from lt)]; rfl)
  have mem := s.numeric_perm.mem_iff.mp
    (List.mem_of_getElem? ((s.numeric.key_eq i).symm.trans read))
  have order := (ordered ok i).symm.trans read
  rw [AnswerSupport.Projection.key_eq,Sampler.numeric_keys] at read
  split at read
  · contradiction
  rw [List.getElem?_map,← Numeric.select_eq] at read
  obtain ⟨point,selected,rfl⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨r,x,found,hr,inside,rfl⟩ := located ok mem
  exact ⟨r,hr,x,(region_ok ok hr).2.2 x inside,by simp [lookup,guard,lt,selected,found],order⟩

theorem lookup_iff {as s rs} (ok : analyze n as = some (s,.direct rs)) (i) :
    (lookup s rs i).isSome = true ↔ i < s.candidates.size := by
  by_cases h : i < s.candidates.size
  · obtain ⟨_,_,_,_,found,_⟩ := issued ok h
    simp [found,h]
  · simp [lookup,guard,h]

-- For one parsed application, reconstruct its private arguments
-- even when the independent integer census would exceed its budget.
def application (d : Application) : Alternative :=
  ⟨AnswerSupport.analysis d,AnswerSupport.display d⟩

theorem source_at {source all d s rs i} (parsed : Application.parse source all = some d)
    (ok : analyze n [application d] = some (s,.direct rs)) (lt : i < s.candidates.size) :
    ∃ row : Key, lookup s rs i =
        some ((application d).source,(d.shown row.toArray).toList,row) ∧
      d.Realizes row.toArray ∧
      s.numeric.key? i = some (d.shown row.toArray).toList ∧
      (d.shown row.toArray).toList ++ (d.hidden row.toArray).toList = row := by
  obtain ⟨r,_,x,⟨_,_,_,owner,valid⟩,found,atRank⟩ := issued ok lt
  have src : r.piece.source = (application d).source := by simpa using owner
  rw [src] at valid found
  obtain ⟨stmt,_,shown⟩ := valid
  let row := (values r.row x).toList
  have visible : (d.shown row.toArray).toList = tuple (r.branch.read x) :=
    (AnswerSupport.display_eq d row).symm.trans shown
  exact ⟨row,by rwa [visible],(Application.realizes_iff parsed).mp
    ((AnswerSupport.analysis_iff d _).mp stmt),by rw [visible,ordered ok,atRank],
    by rw [← Array.toList_append,d.rejoin,List.toList_toArray]⟩

-- Both endpoints satisfy the disequality, but its interior contains
-- a forbidden zero. A duplicated successful clause cannot hide a gap.
-- A redundant failed clause can be covered by a different certificate.
#guard Id.run do
  let read := fun shift extra => SignedText.parse (
    "p : int -> int -> int -> type = x y h => not (lt x 0) & lt x 5 & " ++
    s!"not (ne y ({shift} x 1)) & {extra}. %query p _ _ _.")
  let some left := read "sub" "not (ne h (int_add x x))" | return false
  let some right := read "int_add" "not (ne h (sub 7 x))" | return false
  let some hole := read "sub" "not (ne h 0) & ne (int_mul (sub x 2) (sub x 2)) 0" | return false
  let some square := read "sub" "not (lt h 0) & not (ne x (int_mul h h))" | return false
  let branch := fun q => Alternative.mk q [true,true,false]
  let a := branch left
  let b := branch right
  let missing := branch hole
  let some (_,.empty) := analyze 1 [] | return false
  let some (_,.probe) := analyze 1 [branch square] | return false
  let some (_,.probe) := analyze 1 [b,b,missing] | return false
  let some (s,.direct rs) := analyze 1 [b,b,missing,a] | return false
  unless s.candidates.size == 10 && (lookup s rs 10).isNone do return false
  for i in [:10] do
    let some (src,key,row) := lookup s rs i | return false
    let x : Int := i/2
    let expected := if i%2 == 0 then [x,x-1,2*x] else [x,x+1,7-x]
    unless row == expected && key == row.take 2 && decide (Statement src.query row.toArray) do return false
  return true

#guard Id.run do
  let h : Nat := 2^240
  let some d := Application.parse (
    s!"p : int -> int -> type = x y => lt -{h+1} x & lt x {h+1}. " ++
    "%query p (int_add X 1) (sub 7 X).") | return false
  let some (s,.direct rs) := analyze 1 [application d] | return false
  unless s.candidates.size == 2*h+1 do return false
  for i in [0,h,2*h] do
    let some (_,key,row) := lookup s rs i | return false
    let x := (i : Int)-h
    unless key == [x,8-x] && row == [x,8-x,x-1] do return false
  return true

#print axioms empty
#print axioms region_ok
#print axioms dense
#print axioms ordered
#print axioms fallback
#print axioms issued
#print axioms lookup_iff
#print axioms source_at
end No.AffineCover.Dense

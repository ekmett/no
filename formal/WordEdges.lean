import WordForest
import IntegerInput
import Incidence

/- Recognize the affine links of scalar equations without altering
   the original factor graph. Port numbers are heap positions. In
   particular, subtraction retains its source order. -/
namespace No.WordPool.Edges
open AffineView Centered Links Separator

-- The sort and its checks remain on the source graph. Edge extraction
-- uses exactly the integer equation, also for a natural subtraction.
def holds (e : Producer) (v : Assignment) :=
  match e.op with
  | .add => v e.x + v e.y = v e.z
  | .sub => v e.x - v e.y = v e.z
  | .mul => v e.x * v e.y = v e.z

theorem natural (v : Nat → Nat) (e : Producer) (owner : Bool) :
    holds e (fun i => (v i : Int)) ↔ Incidence.Factor.holds v (.define e owner) := by
  cases op : e.op <;> simp [holds,Incidence.Factor.holds,op,← Int.natCast_mul,← Int.natCast_add] <;> omega

inductive Slot where
  | free
  | fixed (w : Word)
  | other

abbrev Heap := Nat → Slot

def LoadedHeap (s : Store) (heap : Heap) (given : Assignment) :=
  ∀ i w, heap i = .fixed w → Live s w (given i)

def Extends (heap : Heap) (given values : Assignment) :=
  ∀ i w, heap i = .fixed w → values i = given i

inductive Operation where
  | shift
  | reflect
  | scale

structure Choice where
  op : Operation
  x : Nat
  y : Nat
  source : Nat
  value : Word

-- Identify the two free occurrences and the supplying port. A
-- multiplication with a known output does not give a signed link.
def pick (heap : Heap) (e : Producer) : Option Choice :=
  match e.op,heap e.x,heap e.y,heap e.z with
  | .add,.free,.fixed k,.free => some ⟨.shift,e.z,e.x,e.y,k⟩
  | .add,.fixed k,.free,.free => some ⟨.shift,e.z,e.y,e.x,k⟩
  | .add,.free,.free,.fixed k => some ⟨.reflect,e.x,e.y,e.z,k⟩
  | .sub,.free,.fixed k,.free => some ⟨.shift,e.x,e.z,e.y,k⟩
  | .sub,.fixed k,.free,.free => some ⟨.reflect,e.z,e.y,e.x,k⟩
  | .sub,.free,.free,.fixed k => some ⟨.shift,e.x,e.y,e.z,k⟩
  | .mul,.free,.fixed k,.free => some ⟨.scale,e.z,e.x,e.y,k⟩
  | .mul,.fixed k,.free,.free => some ⟨.scale,e.z,e.y,e.x,k⟩
  | _,_,_,_ => none

def Choice.holds (c : Choice) (v : Assignment) :=
  v c.x = match c.op with
    | .shift => v c.y + v c.source
    | .reflect => v c.source - v c.y
    | .scale => v c.source * v c.y

variable {s : Store} {h : Hash} {e : Producer} {heap : Heap} {given : Assignment} {c : Choice}

theorem picked (hit : pick heap e = some c) :
    heap c.x = .free ∧ heap c.y = .free ∧ heap c.source = .fixed c.value ∧
      ∀ v, holds e v ↔ c.holds v := by
  rw [pick] at hit
  split at hit <;> try contradiction
  all_goals
    cases hit
    simp only [holds,Choice.holds]
    grind

def Choice.link (c : Choice) (n : Int) : Option Equation :=
  match c.op with
  | .shift => some ⟨c.x,c.y,⟨false,n⟩⟩
  | .reflect => some ⟨c.x,c.y,⟨true,n⟩⟩
  | .scale =>
    if n = 1 ∨ n = -1 then some ⟨c.x,c.y,⟨decide (n ≠ 1),0⟩⟩ else none

def selected (heap : Heap) (given : Assignment) (e : Producer) :=
  (pick heap e).bind fun q => q.link (given q.source)

theorem selected_iff {eq : Equation} (hit : selected heap given e = some eq)
    {v} (ok : Extends heap given v) :
    heap eq.x = .free ∧ heap eq.y = .free ∧ (holds e v ↔ eq.holds v) := by
  obtain ⟨q,chosen,link⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨a,b,fixed,meaning⟩ := picked chosen
  have value := ok _ _ fixed
  rw [meaning]
  cases op : q.op <;> simp only [Choice.link,op] at link
  · cases link;simp [a,b,Choice.holds,Equation.holds,View.eval,op,value]
  · cases link;simp [a,b,Choice.holds,Equation.holds,View.eval,op,value]
  · split at link <;> try contradiction
    next scale =>
      cases link
      rcases scale with pos|neg
      · simp [a,b,Choice.holds,Equation.holds,View.eval,op,value,pos]
      · simp [a,b,Choice.holds,Equation.holds,View.eval,op,value,neg]

-- Rust obtains -1 by subtracting one from zero. That operation
-- finds the exact cached entry and leaves the entire pool unchanged.
theorem negative_unit (live : History h s) (room : s.values.size < radix)
    (cache : Numeral.Cached s) :
    Arithmetic.sub h s (single 0) (single 1) = some (index 0,s) := by
  obtain ⟨u,x,a,v⟩ := literal s 0
  obtain ⟨w,y,b,k⟩ := literal s 1
  have one : x.value = 0 := congrArg Prod.fst v
  have two : y.value = 1 := congrArg Prod.fst k
  rw [Arithmetic.sub_eq live room u w a b,one,two]
  exact congrArg some (Arithmetic.reuse live room (a:=index 0) rfl cache)

def emit (h : Hash) (s : Store) (c : Choice) : Option (Option Link × Store) := do
  match c.op with
  | .shift => return (some ⟨c.x,c.y,false,c.value⟩,s)
  | .reflect => return (some ⟨c.x,c.y,true,c.value⟩,s)
  | .scale =>
    if c.value = single 1 then return (some ⟨c.x,c.y,false,single 0⟩,s)
    let n ← read s.values c.value false
    unless Arithmetic.negative n do return (none,s)
    let (minus,t) ← Arithmetic.sub h s (single 0) (single 1)
    if c.value = minus then return (some ⟨c.x,c.y,true,single 0⟩,t)
    return (none,t)

def Emitted (s : Store) : Option Link → Option Equation → Prop
  | none,none => True
  | some l,some e => l = encode e l.offset ∧ Live s l.offset e.view.offset
  | _,_ => False

theorem emit_ok (live : History h s) (room : s.values.size < radix) (cache : Numeral.Cached s)
    {n} (value : Live s c.value n) :
    ∃ out, emit h s c = some (out,s) ∧ Emitted s out (c.link n) := by
  cases op : c.op with
  | shift =>
    exact ⟨some ⟨c.x,c.y,false,c.value⟩,by simp [emit,op],
      by rw [Choice.link,op];exact ⟨rfl,value⟩⟩
  | reflect =>
    exact ⟨some ⟨c.x,c.y,true,c.value⟩,by simp [emit,op],
      by rw [Choice.link,op];exact ⟨rfl,value⟩⟩
  | scale =>
    have positive : c.value = single 1 ↔ n = 1 := SharedCalc.Pooled.same live value (literal s 1)
    have stored : Live s (index 0) (-1) := ⟨rfl,_,cache,rfl⟩
    have negative : c.value = index 0 ↔ n = -1 := SharedCalc.Pooled.same live value stored
    have zero : Live s (single 0) 0 := literal _ _
    by_cases plus : n = 1
    · exact ⟨some ⟨c.x,c.y,false,single 0⟩,by simp [emit,op,positive.mpr plus],
        by simp only [Choice.link,op,plus];exact ⟨rfl,zero⟩⟩
    by_cases minus : n = -1
    · refine ⟨some ⟨c.x,c.y,true,single 0⟩,?_,?_⟩
      · have read : WordPool.read s.values (index 0) false = some (field false true (.pooled [1])) :=
          cache
        simp [emit,op,negative.mpr minus,read,Arithmetic.negative,field,negative_unit live room cache,
          show index 0 ≠ single 1 by decide]
      · simp only [Choice.link,op,minus];exact ⟨rfl,zero⟩
    obtain ⟨cell,source,_⟩ := value.2
    refine ⟨none,?_,by simp [Choice.link,op,plus,minus,Emitted]⟩
    simp [emit,op,mt positive.mp plus,mt negative.mp minus,source,
            negative_unit live room cache]

def edge (h : Hash) (s : Store) (heap : Heap) (e : Producer) :=
  match pick heap e with
  | none => some (none,s)
  | some c => emit h s c

theorem edge_ok (live : History h s) (room : s.values.size < radix) (cache : Numeral.Cached s)
    (source : LoadedHeap s heap given) (e : Producer) :
    ∃ out, edge h s heap e = some (out,s) ∧ Emitted s out (selected heap given e) := by
  rw [edge,selected]
  cases chosen : pick heap e with
  | none => exact ⟨none,rfl,trivial⟩
  | some c => exact emit_ok (c:=c) live room cache (source _ _ (picked chosen).2.2.1)

-- Preserve all occurrences, including a second use of a producer or a
-- non-affine equation with the same result slot.
def splitRows (h : Hash) (heap : Heap) :
    Store → List Producer → Option (List Link × List Producer × Store)
  | s,[] => some ([],[],s)
  | s,e::es => do
    let (l,t) ← edge h s heap e
    let (links,remaining,u) ← splitRows h heap t es
    match l with
    | none => return (links,e::remaining,u)
    | some row => return (row::links,remaining,u)

def equations (heap : Heap) (given : Assignment) (rows : List Producer) :=
  rows.filterMap (selected heap given)

def residual (heap : Heap) (given : Assignment) (rows : List Producer) :=
  rows.filter (fun e => (selected heap given e).isNone)

theorem split_ok (live : History h s) (room : s.values.size < radix) (cache : Numeral.Cached s)
    (source : LoadedHeap s heap given) (rows : List Producer) :
    ∃ links, splitRows h heap s rows = some (links,residual heap given rows,s) ∧
      Loaded s links (equations heap given rows) := by
  induction rows with
  | nil => exact ⟨[],rfl,trivial⟩
  | cons e es ih =>
    obtain ⟨links,tail,all⟩ := ih
    obtain ⟨out,first,ok⟩ := edge_ok live room cache source e
    cases out <;> cases found : selected heap given e <;>
      rw [found] at ok <;> try contradiction
    · exact ⟨links,by simp [splitRows,first,tail,residual,found],
        by simpa [equations,found] using all⟩
    · next l eq =>
      exact ⟨l::links,by simp [splitRows,first,tail,residual,found],
        by simp only [equations,List.filterMap_cons,found];exact ⟨ok.1,ok.2,all⟩⟩

theorem obligations {v : Assignment} (fixed : Extends heap given v) (rows : List Producer) :
    (∀ e ∈ rows, holds e v) ↔
      (∀ e ∈ equations heap given rows, e.holds v) ∧ (∀ e ∈ residual heap given rows, holds e v) := by
  constructor
  · intro all
    constructor
    · intro e hit
      obtain ⟨row,mem,found⟩ := List.mem_filterMap.mp hit
      exact (selected_iff found fixed).2.2.mp (all _ mem)
    · exact fun e hit => all e (List.mem_filter.mp hit).1
  · rintro ⟨known,other⟩ row hit
    cases found : selected heap given row with
    | none => exact other _ (List.mem_filter.mpr ⟨hit,by simp [found]⟩)
    | some e =>
      exact (selected_iff found fixed).2.2.mpr
        (known e (List.mem_filterMap.mpr ⟨row,hit,found⟩))

-- Any intervening live arithmetic, including another union, preserves
-- the recognition decision and the physical offset of the chosen link.
theorem stable {t : Store} (live : History h s) (room : s.values.size < radix)
    (cache : Numeral.Cached s) (later : History h t) (space : t.values.size < radix)
    (old : Preserves s.values t.values) (source : LoadedHeap s heap given)
    (e : Producer) :
    ∃ out, edge h s heap e = some (out,s) ∧ edge h t heap e = some (out,t) := by
  obtain ⟨a,left,one⟩ := edge_ok live room cache source e
  have next : LoadedHeap t heap given := fun i w fixed => (source i w fixed).kept old
  obtain ⟨b,right,two⟩ := edge_ok later space (cache.kept old) next e
  have same : a = b := by
    cases a <;> cases b <;> cases hit : selected heap given e <;>
      rw [hit] at one two <;> try contradiction
    next x y q =>
      have eq := (SharedCalc.Pooled.same later (one.2.kept old) two.2).mpr rfl
      change x.offset = y.offset at eq
      exact congrArg some (one.1.trans ((congrArg (encode q) eq).trans two.1.symm))
  exact ⟨a,left,by rw [same];exact right⟩

-- Ascending original IDs, as in the forest's map of nodes.
def positions (eqs : List Equation) :=
  (Std.TreeSet.ofList (eqs.flatMap fun e => [e.x,e.y])).toList

def keys (links : List Link) :=
  (Std.TreeSet.ofList (links.flatMap fun l => [l.x,l.y])).toList

theorem positions_iff (eqs : List Equation) (i : Nat) :
    i ∈ positions eqs ↔ ∃ p ∈ eqs, i = p.x ∨ i = p.y := by
  simp [positions,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList]

theorem positions_distinct (eqs : List Equation) : (positions eqs).Nodup := by
  unfold positions List.Nodup
  refine List.Pairwise.imp ?_ Std.TreeSet.distinct_toList
  intro i j different same
  subst j
  simp at different

private theorem keys_eq {links eqs} (loaded : Loaded s links eqs) :
    keys links = positions eqs := by
  have ports : links.flatMap (fun l => [l.x,l.y]) = eqs.flatMap (fun e => [e.x,e.y]) := by
    induction eqs generalizing links with
    | nil => cases links <;> first | contradiction | rfl
    | cons e es ih =>
      cases links with
      | nil => contradiction
      | cons l ls =>
        obtain ⟨eq,_,rest⟩ := loaded
        simp [ih rest,show l.x = e.x by rw [eq];rfl,show l.y = e.y by rw [eq];rfl]
  rw [keys,positions,ports]

-- Rust interleaves edge recognition with the two finds and the
-- relation update. On a conflict stop immediately, retaining the
-- pool from that update, including all its intermediate words.
def collect (h : Hash) (heap : Heap) (fuel : Nat) :
    Store → Tree → List Producer → Option (Option Tree × Store)
  | s,tree,[] => some (some tree,s)
  | s,tree,e::es => do
    let (link,t) ← edge h s heap e
    match link with
    | none => collect h heap fuel t tree es
    | some l =>
      let (report,fresh,u) ← relate h t tree fuel l
      match report with
      | .error _ => return (none,u)
      | .ok _ => collect h heap fuel u fresh es

private theorem interleaved (live : History h s) (cache : Numeral.Cached s)
    (source : LoadedHeap s heap given) {rows : List Producer} {ids : List Nat}
    {before : List Projection.Step} {tree : Tree} {links : List Link}
    (room : s.values.size + (equations heap given rows).length * allowance ids < radix)
    (prior : Projection.Covers ids before)
    (ok : Describes s ids tree (Projection.build before))
    (known : Known ids (equations heap given rows))
    (loaded : Loaded s links (equations heap given rows)) :
    collect h heap ids.length.log2 s tree rows = Links.run h ids.length.log2 s tree links := by
  induction rows generalizing s before tree links with
  | nil =>
    cases links <;> first | contradiction | rfl
  | cons e rows ih =>
    obtain ⟨result,first,external⟩ := edge_ok live (by omega) cache source e
    rw [collect,first]
    simp only [bind,Option.bind]
    cases result <;> cases hit : selected heap given e <;> rw [hit] at external <;> try contradiction
    · have next : equations heap given (e::rows) = equations heap given rows := by
        simp [equations,hit]
      rw [next] at room known loaded
      exact ih live cache source room prior ok known loaded
    next actual eq =>
      have next : equations heap given (e::rows) = eq::equations heap given rows := by
        simp [equations,hit]
      rw [next] at room known loaded
      rw [List.length_cons,Nat.succ_mul] at room
      cases links with
      | nil => contradiction
      | cons link links =>
        obtain ⟨encoded,held,rest⟩ := loaded
        have same : actual.offset = link.offset :=
          (SharedCalc.Pooled.same live external.2 held).mpr rfl
        have identical : actual = link :=
          external.1.trans ((congrArg (encode eq) same).trans encoded.symm)
        obtain ⟨x,y⟩ := known _ List.mem_cons_self
        obtain ⟨report,fresh,t,called,grow,status⟩ :=
          relate_ok ok (Projection.ready prior).stable live (by omega) x y held
        have call : relate h s tree ids.length.log2 link = some (report,fresh,t) := by
          rw [encoded];exact called
        rw [Links.run,identical]
        simp only [call,bind,Option.bind]
        cases report with
        | error => rfl
        | ok child =>
          let p := induced ids (Projection.build before) eq
          have extend : Projection.Covers ids (before ++ [p]) := by
            intro q mem
            rcases List.mem_append.mp mem with earlier|last
            · exact prior _ earlier
            · obtain rfl := List.mem_singleton.mp last
              exact ⟨x,y⟩
          have add : Projection.build (before ++ [p]) =
              Projection.advance (Projection.build before) p := by
            simp [Projection.build]
          have size := grow.limit
          exact ih grow.live (cache.kept grow.same)
            (fun i w fixed => (source i w fixed).kept grow.same) (by omega)
            extend (by rw [add];exact status.2)
            (fun p hit => known _ (List.mem_cons_of_mem _ hit)) (rest.kept grow.same)

def directions (eqs : List Equation) :=
  Links.chosen (positions eqs) Projection.initial eqs

theorem collect_ok (live : History h s) (cache : Numeral.Cached s)
    (source : LoadedHeap s heap given) (rows : List Producer)
    (room : s.values.size + (equations heap given rows).length *
      allowance (positions (equations heap given rows)) < radix) :
    let eqs := equations heap given rows
    let ids := positions eqs
    ∃ links tree t, splitRows h heap s rows = some (links,residual heap given rows,s) ∧
      keys links = ids ∧ collect h heap ids.length.log2 s Links.empty rows = some (tree,t) ∧
      SharedCalc.Pooled.Growth h s t (eqs.length * allowance ids) ∧
      Finished t ids (Projection.build (directions eqs)) tree := by
  obtain ⟨links,staged,issued⟩ := split_ok live (by omega) cache source rows
  obtain ⟨_,_,tree,t,run,used,result⟩ := Links.execute live (positions_distinct _)
    (Nat.le_of_lt room) (positions_iff _) issued
  have prior : Projection.Covers (positions (equations heap given rows)) [] := by simp [Projection.Covers]
  have fresh : Describes s (positions (equations heap given rows)) Links.empty Projection.initial :=
    ⟨Tracks.initial (positions_distinct _),[],rfl,trivial⟩
  have known : Known (positions (equations heap given rows)) (equations heap given rows) :=
    fun _ hit => ⟨(positions_iff _ _).mpr ⟨_,hit,.inl rfl⟩,(positions_iff _ _).mpr ⟨_,hit,.inr rfl⟩⟩
  exact ⟨links,tree,t,staged,keys_eq issued,
    (interleaved live cache source room prior fresh known issued).trans run,used,result⟩

theorem reconstruct {v : Assignment} (fixed : Extends heap given v)
    (rows : List Producer) (d : Nat → Domain) (remaining : Assignment → Prop) :
    let eqs := equations heap given rows
    let ids := positions eqs
    let state := Projection.build (directions eqs)
    ((∀ e ∈ rows, holds e v) ∧ (∀ i ∈ ids, (d i).allows (v i)) ∧ remaining v) ↔
      ∃ t r, Projection.project false state ids d = some t ∧ Projection.Permits t r ∧
        state.forest.lift r = v ∧
        (∀ e ∈ residual heap given rows, holds e (state.forest.lift r)) ∧ remaining (state.forest.lift r) := by
  let eqs := equations heap given rows
  let ids := positions eqs
  have known : Known ids eqs := by
    intro e hit
    exact ⟨(positions_iff _ _).mpr ⟨e,hit,.inl rfl⟩,(positions_iff _ _).mpr ⟨e,hit,.inr rfl⟩⟩
  have complete := Projection.reconstruct (known.covers Projection.initial) d v
  have all : (∀ p ∈ Links.chosen ids Projection.initial eqs, p.1.holds v) ↔ ∀ e ∈ eqs, e.holds v := by
    have prior := Links.original ids Projection.initial eqs
    change (directions eqs).map Prod.fst = eqs at prior
    exact ⟨fun ok e hit => by
      rw [← prior] at hit
      obtain ⟨p,seen,rfl⟩ := List.mem_map.mp hit
      exact ok _ seen,fun ok p hit => ok p.1 (prior ▸ List.mem_map_of_mem hit)⟩
  rw [all] at complete
  change _ ↔ ∃ t r, Projection.project false (Projection.build (directions eqs)) ids d = some t ∧
    Projection.Permits t r ∧ (Projection.build (directions eqs)).forest.lift r = v at complete
  dsimp only
  rw [obligations fixed]
  constructor
  · rintro ⟨⟨links,others⟩,allowed,rest⟩
    obtain ⟨t,r,checked,valid,equal⟩ := complete.mp ⟨links,allowed⟩
    exact ⟨t,r,checked,valid,equal,by rw [equal];exact others,by rw [equal];exact rest⟩
  · rintro ⟨t,r,checked,valid,equal,others,rest⟩
    obtain ⟨links,allowed⟩ := complete.mpr ⟨t,r,checked,valid,equal⟩
    rw [equal] at others rest
    exact ⟨⟨links,others⟩,allowed,rest⟩

-- Read all original definitions, independent of whether the factor
-- owns the result. Unselected definitions retain their exact owner
-- labels and the remaining comparisons keep their original ports.
def producer : Incidence.Factor → Option Producer
  | .define e _ => some e
  | _ => none

def remaining (heap : Heap) (given : Assignment) (fs : Incidence.Graph) :=
  fs.filter fun fact => ((producer fact).bind (selected heap given)).isNone

theorem incidence {v : Nat → Nat} (fixed : Extends heap given (fun i => v i))
    (fs : Incidence.Graph) :
    (∀ fact ∈ fs, fact.holds v) ↔
      (∀ e ∈ equations heap given (fs.filterMap producer), e.holds (fun i => v i)) ∧
      ∀ fact ∈ remaining heap given fs, fact.holds v := by
  constructor
  · intro ok
    refine ⟨?_,fun _ hit => ok _ (List.mem_filter.mp hit).1⟩
    intro e hit
    obtain ⟨row,member,made⟩ := List.mem_filterMap.mp hit
    obtain ⟨fact,original,owner⟩ := List.mem_filterMap.mp member
    apply (selected_iff made fixed).2.2.mp
    cases fact <;> try contradiction
    next p tag =>
      obtain rfl : p = row := Option.some.inj owner
      exact (natural _ _ tag).mpr (ok _ original)
  · rintro ⟨links,other⟩ fact member
    by_cases keep : ((producer fact).bind (selected heap given)).isNone
    · exact other fact (List.mem_filter.mpr ⟨member,keep⟩)
    cases fact <;> try exact absurd rfl keep
    next row owner =>
      cases found : selected heap given row with
      | none => exact absurd (by simp [producer,found]) keep
      | some e =>
        apply (natural v row owner).mp
        apply (selected_iff found fixed).2.2.mpr
        exact links e (List.mem_filterMap.mpr ⟨row,List.mem_filterMap.mpr ⟨_,member,rfl⟩,found⟩)

#print axioms natural
#print axioms picked
#print axioms selected_iff
#print axioms negative_unit
#print axioms edge_ok
#print axioms split_ok
#print axioms obligations
#print axioms stable
#print axioms collect_ok
#print axioms reconstruct
#print axioms incidence
end No.WordPool.Edges

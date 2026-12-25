import AffineCover
import AnswerProbe

/- An enclosing affine plan for alternatives with the same ordered
   visible fields. Each alternative retains its own original row and
   private search. Only the selected visible key needs a completion. -/
namespace No.AffineCover
open RankedRuns (Span)
open AffineView
open AnswerOrder.Axis (Point)
open AnswerSupport (Group PrivateRows Projection)
open AnswerShuffle (Key)
variable {n : Nat}

-- A compressed interval splits only at a gap boundary. Discard
-- empty pieces immediately, even across many consecutive gaps.
private def splitGap (g : Gap) (s : Span) : List Span :=
  let l : Span := ⟨s.low,min s.high g.left⟩
  let r : Span := ⟨max s.low (g.left+1) + g.width,s.high + g.width⟩
  [l,r].filter fun t => decide (t.low ≤ t.high)

private theorem splitGap_iff (g : Gap) (s : Span) (x : Int) :
    (∃ t ∈ splitGap g s, t.has x) ↔ ∃ r, s.has r ∧ g.decode r = x := by
  simp only [splitGap,List.mem_filter,decide_eq_true_eq,Span.has,Gap.decode]
  constructor
  · rintro ⟨t,⟨ht,_⟩,a,b⟩
    rcases List.mem_cons.mp ht with rfl | rest
    · dsimp only at a b
      exact ⟨x,by omega,by rw [if_pos (by omega)]⟩
    · obtain rfl := List.mem_singleton.mp rest
      dsimp only at a b
      exact ⟨x-g.width,by omega,by rw [if_neg (by omega)]; omega⟩
  · rintro ⟨r,⟨lo,hi⟩,rfl⟩
    split
    · exact ⟨_,⟨List.mem_cons_self,by dsimp; omega⟩,by dsimp; omega⟩
    · exact ⟨_,⟨List.mem_cons_of_mem _ List.mem_cons_self,by dsimp; omega⟩,by dsimp; omega⟩

def spans (gs : Gaps) (s : Span) :=
  gs.foldr (fun g parts => parts.flatMap (splitGap g)) [s]

theorem spans_iff (gs : Gaps) (s : Span) (x : Int) :
    (∃ t ∈ spans gs s, t.has x) ↔ ∃ r, s.has r ∧ gs.decode r = x := by
  induction gs generalizing x with
  | nil => simp [spans,Gaps.decode]
  | cons g gs ih =>
    change (∃ t ∈ (spans gs s).flatMap (splitGap g), t.has x) ↔
      ∃ r, s.has r ∧ g.decode (Gaps.decode gs r) = x
    constructor
    · rintro ⟨t,hit,inside⟩
      obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp hit
      obtain ⟨i,ok,eq⟩ := (splitGap_iff g u x).mp ⟨t,ht,inside⟩
      obtain ⟨r,h,rfl⟩ := (ih i).mp ⟨u,hu,ok⟩
      exact ⟨r,h,eq⟩
    · rintro ⟨r,h,rfl⟩
      obtain ⟨u,hu,ok⟩ := (ih _).mpr ⟨r,h,rfl⟩
      obtain ⟨t,ht,inside⟩ := (splitGap_iff g u _).mpr ⟨_,ok,rfl⟩
      exact ⟨t,List.mem_flatMap.mpr ⟨u,hu,ht⟩,inside⟩

def tuple (key : Point n) : Key := key.1 :: List.ofFn key.2

theorem tuple_injective : Function.Injective (tuple (n:=n)) := by
  intro x y eq
  have hx := List.cons.inj eq
  refine Prod.ext hx.1 (funext fun i => ?_)
  simpa using congrArg (fun xs : List Int => xs[i.val]?) hx.2

structure Input where
  query : SignedText.Query
  mask : List Bool
  allow : Array Int → Bool := fun _ => true

def Input.holds (c : Input) (key row : Key) :=
  SignedText.Statement c.query row.toArray ∧ c.allow row.toArray = true ∧
    AnswerSupport.select c.mask row = key

structure Piece (n : Nat) where
  private mk ::
  source : Input
  branches : List (Branch n)
  rows : PrivateRows

private def prepare (n : Nat) (c : Input) : Option (Piece n) := do
  let g ← AnswerSupport.enclose c.query c.mask
  guard (g.members.length = n)
  let rest := fun i : Fin n => g.members[i.val]?.getD g.anchor
  let intervals := spans g.gaps ⟨g.low,g.high⟩
  let bs := intervals.map fun t => Branch.mk t g.anchor rest
  return ⟨c,bs,← AnswerSupport.privateRows c.query c.mask c.allow⟩

private theorem prepare_ok {c e} (ok : prepare n c = some e) :
    e.source = c ∧ AnswerShuffle.ExactProbe c.query c.mask c.allow e.rows ∧
      ∀ a, SignedText.Statement c.query a →
        ∃ b ∈ e.branches, ∃ r, b.root.has r ∧ tuple (b.read r) = AnswerSupport.select c.mask a.toList := by
  simp [prepare,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨g,cover,len,rows,ready,rfl⟩ := ok
  refine ⟨rfl,AnswerSupport.private_exact ready,?_⟩
  intro a stmt
  obtain ⟨i,lo,hi,eq⟩ := AnswerSupport.enclose_ok cover stmt
  obtain ⟨t,ht,inSpan⟩ :=
    (spans_iff g.gaps ⟨g.low,g.high⟩ _).mpr ⟨i,⟨lo,hi⟩,rfl⟩
  refine ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,_,inSpan,?_⟩
  rw [eq]
  apply congrArg (List.cons _)
  apply List.ext_getElem
  · simp [len]
  · intro j _ bound
    rw [List.length_map] at bound
    simp [Branch.read,bound]

structure Sampler (n : Nat) where
  private mk ::
  plan : Plan n
  pieces : List (Piece n)

def build (n : Nat) (cs : List Input) : Option (Sampler n) := do
  let ps ← cs.mapM (prepare n)
  return ⟨← compile (ps.flatMap Piece.branches),ps⟩

private theorem mapped {cs ps} (ok : List.mapM (prepare n) cs = some ps) :
    (∀ c ∈ cs, ∃ e ∈ ps, prepare n c = some e) ∧
      ∀ e ∈ ps, ∃ c ∈ cs, prepare n c = some e := by
  induction cs generalizing ps with
  | nil => simp at ok; simp [ok]
  | cons c cs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨e,one,es,rest,rfl⟩ := ok
    have h := ih rest
    simp only [List.mem_cons]
    grind

private theorem built {cs p} (ok : build n cs = some p) :
    List.mapM (prepare n) cs = some p.pieces ∧
    compile (p.pieces.flatMap Piece.branches) = some p.plan := by
  simp [build,Option.bind_eq_some_iff] at ok
  obtain ⟨_,setup,_,assembled,rfl⟩ := ok
  exact ⟨setup,assembled⟩

theorem coverage {cs p c} (ok : build n cs = some p) (mem : c ∈ cs)
    {a} (stmt : SignedText.Statement c.query a) :
    AnswerSupport.select c.mask a.toList ∈ p.plan.keys.map tuple := by
  obtain ⟨setup,compiled⟩ := built ok
  obtain ⟨e,he,prepared⟩ := (mapped setup).1 c mem
  obtain ⟨b,hb,r,inside,eq⟩ := (prepare_ok prepared).2.2 a stmt
  apply List.mem_map.mpr
  exact ⟨b.read r,(Plan.membership compiled _).mpr
    ⟨b,List.mem_flatMap.mpr ⟨e,he,hb⟩,r,inside,rfl⟩,eq⟩

#print axioms spans_iff
#print axioms tuple_injective
#print axioms coverage

-- A complete private cursor always reaches a definitive reply. An
-- unavailable completion in one branch leaves the others eligible.
private def answer (rows : PrivateRows) (key : Key) : Option Key :=
  match h : AnswerShuffle.advance rows key 0 rows.size with
  | .done result => result
  | .blocked _ => False.elim (by
    obtain ⟨_,done⟩ := AnswerShuffle.advance_finite rows key 0 rows.size (Nat.le_add_left _ _)
    rw [h] at done
    contradiction)

private theorem finished (rows : PrivateRows) (key : Key) :
    AnswerShuffle.advance rows key 0 rows.size = .done (answer rows key) := by
  obtain ⟨_,done⟩ := AnswerShuffle.advance_finite rows key 0 rows.size (Nat.le_add_left _ _)
  unfold answer
  split <;> grind

private def find (key : Key) : List (Piece n) → Option (Input × Key)
  | [] => none
  | e :: rest =>
    match answer e.rows key with
    | some row => some (e.source,row)
    | none => find key rest

private theorem found {key row c} {ps : List (Piece n)} (ok : find key ps = some (c,row)) :
    ∃ e ∈ ps, e.source = c ∧ answer e.rows key = some row := by
  induction ps with
  | nil => contradiction
  | cons e es ih =>
    rw [find] at ok
    split at ok
    · next hit => cases ok; exact ⟨e,by simp,rfl,hit⟩
    · obtain ⟨p,h,rest⟩ := ih ok
      exact ⟨p,List.mem_cons_of_mem _ h,rest⟩

private theorem absent (ps : List (Piece n)) (key : Key) :
    find key ps = none ↔ ∀ e ∈ ps, answer e.rows key = none := by
  induction ps with
  | nil => simp [find]
  | cons e es ih =>
    rw [find,List.forall_mem_cons]
    cases h : answer e.rows key <;> simp [ih]

namespace Sampler

-- Keep clause provenance through merging. A successful private row
-- must also map back to this clause under the public affine inverse.
theorem pieces_ok {cs s} (ok : build n cs = some s) :
    (∀ c ∈ cs, ∃ e ∈ s.pieces, e.source = c) ∧
    ∀ e ∈ s.pieces, e.source ∈ cs ∧
      AnswerShuffle.ExactProbe e.source.query e.source.mask e.source.allow e.rows ∧
      ∀ key row, e.source.holds (tuple key) row → origins e.branches key ≠ [] := by
  obtain ⟨forward,back⟩ := mapped (built ok).1
  constructor
  · intro c mem
    obtain ⟨e,found,prepared⟩ := forward c mem
    exact ⟨e,found,(prepare_ok prepared).1⟩
  intro e mem
  obtain ⟨c,known,prepared⟩ := back e mem
  obtain ⟨rfl,exact,cover⟩ := prepare_ok prepared
  refine ⟨known,exact,?_⟩
  rintro k row ⟨stmt,_,shown⟩ empty
  obtain ⟨b,member,r,inside,hit⟩ := cover _ stmt
  rw [List.toList_toArray,shown] at hit
  have kept := (origin_iff e.branches b r k).mpr ⟨member,inside,tuple_injective hit⟩
  simp [empty] at kept

#print axioms pieces_ok

def resolve (s : Sampler n) (key : Key) := find key s.pieces

def projection (s : Sampler n) : Projection :=
  ⟨s.plan.width,fun i => ((s.plan.select i).map tuple).getD [],
    fun key => (s.resolve key).map Prod.snd⟩

theorem keys (s : Sampler n) : s.projection.keys = s.plan.keys.map tuple := by
  apply List.ext_getElem?
  intro i
  rw [← AnswerSupport.Projection.key_eq,List.getElem?_map]
  by_cases lt : i < s.plan.width
  · have hi : i < s.plan.keys.length := by rwa [Plan.length]
    simp [projection,AnswerSupport.Projection.key?,Plan.select_eq,lt,hi]
  · have hi : s.plan.keys.length ≤ i := by rw [Plan.length]; omega
    simp [projection,AnswerSupport.Projection.key?,Plan.select_eq,lt,
      List.getElem?_eq_none hi]

theorem key_at (s : Sampler n) (i : Nat) :
    s.projection.key? i = (s.plan.select i).map tuple := by
  rw [AnswerSupport.Projection.key_eq,keys,List.getElem?_map,Plan.select_eq]

theorem rank_iff {cs s} (ok : build n cs = some s) (key : Point n) (i : Nat) :
    s.plan.rank key = some i ↔ s.projection.key? i = some (tuple key) := by
  rw [Plan.rank_iff (built ok).2,key_at,Option.map_eq_some_iff]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ => tuple_injective e ▸ h⟩

theorem distinct {cs s} (ok : build n cs = some s) : s.projection.keys.Nodup := by
  rw [keys,List.Nodup,List.pairwise_map]
  exact (Plan.distinct (built ok).2).imp (fun ne h => ne (tuple_injective h))

theorem witness {cs s key row c} (ok : build n cs = some s)
    (hit : s.resolve key = some (c,row)) : c ∈ cs ∧ c.holds key row := by
  obtain ⟨e,mem,rfl,h⟩ := found hit
  obtain ⟨i,hi,prepared⟩ := (mapped (built ok).1).2 e mem
  obtain ⟨eq,probe,_⟩ := prepare_ok prepared
  rw [eq]
  have done := finished e.rows key
  rw [h] at done
  exact ⟨hi,AnswerShuffle.probe_witness probe done⟩

theorem missing {cs s} (ok : build n cs = some s) (key : Key) :
    s.resolve key = none ↔ ¬∃ c ∈ cs, ∃ row, c.holds key row := by
  constructor
  · rintro no ⟨c,mem,row,hit⟩
    obtain ⟨e,he,prepared⟩ := (mapped (built ok).1).1 c mem
    have done := finished e.rows key
    rw [(absent _ _).mp no e he] at done
    exact AnswerShuffle.probe_absent (prepare_ok prepared).2.1 done ⟨row,hit⟩
  · intro none
    cases h : s.resolve key with
    | none => rfl
    | some pair =>
      obtain ⟨c,row⟩ := pair
      obtain ⟨mem,seen⟩ := witness ok h
      exact (none ⟨c,mem,row,seen⟩).elim

theorem exact {cs s} (ok : build n cs = some s) (key : Key) :
    key ∈ s.projection.keys.filter s.projection.accepts ↔
      ∃ c ∈ cs, ∃ row, c.holds key row := by
  rw [List.mem_filter,keys]
  have yes : s.projection.accepts key = true ↔ ∃ c ∈ cs, ∃ row, c.holds key row := by
    simp [projection,AnswerSupport.Projection.accepts,Option.isSome_iff_ne_none,missing ok]
  rw [yes]
  refine and_iff_right_iff_imp.mpr ?_
  rintro ⟨c,h,row,stmt,_,rfl⟩
  simpa using coverage ok h stmt

theorem single {c s} (ok : build n [c] = some s) :
    AnswerSupport.Valid c.query c.mask c.allow s.projection := by
  refine ⟨distinct ok,fun key => ?_,?_⟩
  · simpa [Input.holds] using exact ok key
  · intro key row found
    obtain ⟨⟨source,input⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨mem,seen⟩ := witness ok hit
    obtain rfl := List.mem_singleton.mp mem
    exact seen

-- If the full box also fits, its ordering and the order of the
-- compressed index can differ. The admitted tuples are the same.
theorem agrees {c s p} (ok : build n [c] = some s)
    (direct : AnswerSupport.visible c.query c.mask c.allow = some p) :
    (s.projection.keys.filter s.projection.accepts).Perm (p.keys.filter p.accepts) :=
  (single ok).perm (AnswerSupport.visible_ok direct)

-- The permutation count uses the actual merged public ranks. A key
-- can have many witnesses in one branch or in several alternatives.
theorem projected {cs s} (ok : build n cs = some s) :
    let p := s.projection
    (p.keys.filter p.accepts).Nodup ∧
    (∀ key, key ∈ p.keys.filter p.accepts ↔ ∃ c ∈ cs, ∃ row, c.holds key row) ∧
    ∀ seen rest, (seen ++ rest).Perm (p.keys.filter p.accepts) →
      AnswerShuffle.ways p seen * AnswerOrder.factorial (p.keys.filter p.accepts).length =
        AnswerOrder.factorial p.keys.length * AnswerOrder.factorial rest.length := by
  have nd := distinct ok
  refine ⟨nd.filter _,exact ok,fun _ _ valid => ?_⟩
  rw [AnswerShuffle.ways_eq nd]
  exact AnswerOrder.prefix_count nd valid

#print axioms keys
#print axioms rank_iff
#print axioms agrees
#print axioms distinct
#print axioms witness
#print axioms missing
#print axioms exact
#print axioms single
#print axioms projected
end Sampler

-- A constant branch overlaps two translated ranges. The other
-- translation owns its own ranks. Reordering the alternatives can
-- change a private completion but cannot duplicate a public rank.
#guard Id.run do
  let read := fun body => SignedText.parse
    ("p : int -> int -> nat -> type = x y h => lt h 2 & " ++ body ++ ". %query p _ _ _.")
  let some l := read "lt -3 x & lt x 4 & not (ne y (int_add x 1)) & ne x 2" | return false
  let some r := read "lt -1 x & lt x 6 & not (ne y (int_add x 1)) & ne x 2" | return false
  let some t := read "lt -1 x & lt x 3 & not (ne y (sub x 1))" | return false
  let some c := SignedText.parse "p : int -> int -> nat -> type = x y h => lt h 2. %query p 0 1 0."
    | return false
  let group := fun q => Input.mk q [true,true,false] (fun _ => true)
  let left := {group l with allow := fun a => a[2]? == some 1}
  let some a := build 1 [left,group r,group c,group t] | return false
  let some b := build 1 [group t,group r,group c,left] | return false
  let p := a.projection
  let expected := [[0,-1],[1,0],[2,1]] ++ ([-2,-1,0,1,2,3,4,5] : List Int).map fun i => [i,i+1]
  return p.keys == expected && b.projection.keys == expected &&
    p.witness [0,1] == some [0,1,1] && b.projection.witness [0,1] == some [0,1,0] &&
    p.keys.filter p.accepts == expected.erase [2,3] && (p.key? p.size).isNone &&
    a.plan.rank (0,fun _ => 1) == some 5 && (a.plan.rank (0,fun _ => 7)).isNone

-- No operation below visits the interior of the broad interval.
#guard Id.run do
  let hi : Nat := 2^240
  let some q := SignedText.parse
    s!"p : int -> int -> type = x y => lt -{hi+1} x & lt x {hi+1} & not (ne (add x y) 1). %query p _ _."
    | return false
  let some p := build 1 [⟨q,[true,true],fun _ => true⟩] | return false
  let last : Int := hi
  return p.plan.width == 2*hi+1 && p.plan.rank (0,fun _ => 1) == some hi &&
    p.projection.key? (2*hi) == some [last,1-last] &&
    p.projection.witness [-last,1+last] == some [-last,1+last] &&
    (p.projection.key? (2*hi+1)).isNone

-- A compressed gap also gives two separated runs after projection.
#guard Id.run do
  let hi : Int := 2^270+1
  let some q := SignedText.parse
    s!"p : int -> type = x => not (ne (int_mul x (sub x {hi})) 0). %query p _."
    | return false
  let some p := build 0 [⟨q,[true],fun _ => true⟩] | return false
  return p.plan.width == 2 && p.projection.key? 0 == some [0] &&
    p.projection.key? 1 == some [hi] && (p.plan.rank (1,fun _ => 0)).isNone

-- A translation and reflection cannot share one offset convention.
-- A missing public endpoint cannot be replaced by a guessed interval.
#guard Id.run do
  let choose := fun formula => SignedText.parse
    ("p : int -> int -> type = x y => " ++ formula ++ ". %query p _ _.")
  let some a := choose "lt -1 x & lt x 5 & not (ne x y)" | return false
  let some b := choose "lt -1 x & lt x 5 & not (ne (add x y) 4)" | return false
  let some c := choose "lt x 5 & not (ne x y)" | return false
  let group := fun q => Input.mk q [true,true] (fun _ => true)
  return (build 1 [group a,group b]).isNone && (build 1 [group c]).isNone

end No.AffineCover

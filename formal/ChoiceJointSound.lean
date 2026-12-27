import ChoiceJoint
import ChoiceBlocksSound

namespace No.ChoiceRelation.Joint
set_option autoImplicit false
open ChoiceTape (Within pack unpack count)

variable {p q : Partial.Reduction} {ns js old full : List Nat} {mask : List Bool}
    {i k aux : Nat}

private theorem width_aux {n : Nat} (pos : 0 < i) (bound : i ≤ 4095) :
    width ns i = some n ↔ n = i * count ns ∧ 0 < n ∧ n ≤ 4095 := by
  induction ns generalizing i with
  | nil => simp [width,count,eq_comm]; grind
  | cons k ks ih =>
    rw [width,count,← Nat.mul_assoc]
    by_cases take : 0 < k ∧ i*k ≤ 4095
    · simpa [guard,take] using ih (Nat.mul_pos pos take.1) take.2
    simp only [guard,take,if_false,failure,Option.bind_eq_bind,Option.bind_none]
    constructor
    · intro bad; contradiction
    rintro ⟨rfl,positive,small⟩
    have p := Nat.pos_of_mul_pos_right positive
    exact False.elim <| take ⟨Nat.pos_of_mul_pos_left p,
      Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left positive)) small⟩

theorem width_iff {n : Nat} :
    width ns 1 = some n ↔ n = count ns ∧ 0 < n ∧ n ≤ 4095 := by
  simpa using width_aux (ns:=ns) (n:=n) (i:=1) (by decide) (by decide)

theorem width_eq {n : Nat} (hit : width ns 1 = some n) : n = count ns :=
  (width_iff.mp hit).1

private theorem prefix_bounds {sizes : List Nat} (pre : sizes.take ns.length = ns)
    (ok : Within sizes js) : Within ns (js.take ns.length) := by
  suffices all : ∀ n, Within (sizes.take n) (js.take n) by simpa only [pre] using all ns.length
  clear pre
  intro n
  induction ok generalizing n with
  | nil => simp; constructor
  | cons lt _ ih =>
    cases n with
    | zero => exact .nil
    | succ n => exact .cons lt (ih n)

private theorem forced (ok : Within ns js) (ones : ns.all (· == 1)) :
    pack ns js = 0 := by
  induction ok with
  | nil => rfl
  | cons lt _ ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at ones
    rw [pack,ih ones.2]
    omega

private theorem single_lookup (ok : Within ns js) (atRow : single ns = some i) :
    js[i]? = some (pack ns js) := by
  induction ok generalizing i with
  | nil => contradiction
  | @cons j n ns js lt _ ih =>
    rw [single] at atRow
    split at atRow
    · rename_i first
      obtain ⟨k,found,rfl⟩ := Option.map_eq_some_iff.mp atRow
      have hj : j = 0 := by omega
      simp [pack,hj,first.1,ih found]
    · split at atRow <;> try contradiction
      rename_i ones
      cases atRow
      simp [pack,forced (by assumption) ones]

theorem test_at (found : full[i]? = some k) :
    (test i mask).Agrees full ↔ mask[k]? = some true := by
  simp [test,Observation.Agrees,Endpoint.lookup,found,List.getElem?_replicate]
  grind

-- Each endpoint reads an original digit or the projected column of
-- the common rank. A forced digit contributes nothing to either side.
private theorem links_at {rs : List Nat} {t : Nat} (ok : Within ns js)
    (seen : ∀ j < js.length, full[i+j]? = js[j]?) (last : full[aux]? = some k)
    (rank : rs[k]? = some t) :
    (∀ e ∈ links aux ns i rs, e.Agrees full) ↔ unpack ns t = js := by
  simpa only [Blocks.digits_empty ok] using
    (Blocks.links_at (cs := #[]) ok seen last rank)

private theorem exact_segment {sizes : List Nat} (pre : sizes.take ns.length = ns)
    (size : mask.length = count ns) :
    (segment sizes.length ns mask).Exact sizes sizes.length (Accepted ns mask) := by
  refine ⟨fun _ => rfl,?_⟩
  intro js pad xs tail ok offset len
  have digits := prefix_bounds pre ok
  obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from len)
  let all := js ++ pad ++ [k] ++ tail
  have last : all[sizes.length]? = some k := by
    dsimp only [all]
    rw [List.append_assoc, List.getElem?_append_right (by simp [offset])]
    simp [offset]
  have seen (j : Nat) (small : j < (js.take ns.length).length) :
      all[0+j]? = (js.take ns.length)[j]? := by
    simp only [List.length_take] at small
    simp [all,List.getElem?_append_left,show j < ns.length by omega,show j < js.length by omega]
  simp only [segment,List.forall_mem_cons,List.cons.injEq,and_true]
  rw [test_at last]
  constructor
  · rintro ⟨fit,accepted,tests⟩
    have lt : k < mask.length := by cases fit; assumption
    have eq := (links_at digits seen last (List.getElem?_range lt)).mp tests
    have rank := (ChoiceTape.pack_unpack (sizes:=ns) (size ▸ lt)).2
    rw [eq] at rank
    exact ⟨by rw [Accepted,rank]; exact accepted,rank.symm⟩
  · rintro ⟨accepted,rfl⟩
    obtain ⟨bound,same⟩ := ChoiceTape.unpack_pack digits
    rw [← size] at bound
    exact ⟨.cons bound .nil,accepted,(links_at digits seen last (List.getElem?_range bound)).mpr same⟩

private theorem blocks_length (n m : Nat) (bs : List Bool) :
    (blocks n m bs).length = m := by
  induction m generalizing bs with
  | zero => rfl
  | succ m ih => simp [blocks,ih]

private theorem block_at {m n j : Nat} (digit : j < n) (suffix : k < m) :
    ∃ row, (blocks n m mask)[k]? = some row ∧ row[j]? = mask[j+n*k]? := by
  induction m generalizing mask k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => exact ⟨_,rfl,by simp [digit]⟩
    | succ k =>
      obtain ⟨row,hit,point⟩ := ih (mask:=mask.drop n) (k:=k) (by omega)
      refine ⟨row,hit,?_⟩
      rw [point,List.getElem?_drop,Nat.mul_succ]
      congr 1
      omega

private theorem live_at {b : List Bool} {j : Nat} (hit : b[j]? = some true) : live b := by
  exact List.any_eq_true.mpr ⟨_,List.mem_of_getElem? hit,rfl⟩

private theorem constrain_iff {j n : Nat} {row : List Bool} {more : List Observation}
    (found : full[i]? = some j) (lt : j < n) :
    (∀ e ∈ constrain i n row more, e.Agrees full) ↔
      row[j]? = some true ∧ ∀ e ∈ more, e.Agrees full := by
  unfold constrain
  split
  · rename_i h
    rw [beq_iff_eq.mp h]
    simp [lt]
  · rw [List.forall_mem_cons,test_at found]

private theorem factor_exact {ts : List Observation} (ok : Within ns js)
    (seen : ∀ j < js.length, full[i+j]? = js[j]?) (size : mask.length = count ns)
    (hit : factor ns i mask = some ts) :
    (∀ e ∈ ts, e.Agrees full) ↔ mask[pack ns js]? = some true := by
  induction ok generalizing mask i ts with
  | nil =>
    simp [factor] at hit
    obtain ⟨accept,rfl⟩ := hit
    simp [pack,accept]
  | @cons j n ns js lt bounds ih =>
    have head : full[i]? = some j := by simpa using seen 0 (by simp)
    have tail (r : Nat) (h : r < js.length) : full[i+1+r]? = js[r]? := by
      rw [show i+1+r = i+(r+1) by omega]
      exact seen (r+1) (by simpa using h)
    rw [factor] at hit
    split at hit
    · subst n
      simpa [pack,show j = 0 by omega] using ih tail
        (by simpa [count] using size) (by simpa using hit)
    have len : mask.length / n = count ns := by
      rw [size,count,Nat.mul_div_cancel_left _ (by omega)]
    simp only [len] at hit
    obtain ⟨b,atBlock,lookup⟩ := block_at (mask:=mask) lt (ChoiceTape.unpack_pack bounds).1
    rw [pack,←lookup]
    split at hit
    · rename_i row pivot
      simp only [pure_bind] at hit
      obtain ⟨_,guarded,step⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨more,rec,done⟩ := Option.bind_eq_some_iff.mp step
      cases done
      rw [constrain_iff head lt,ih tail (by simp [blocks_length]) rec,List.getElem?_map,atBlock]
      simp [guard,List.all_eq_true] at guarded
      have same : live b → b = row := by
        specialize guarded b (List.mem_of_getElem? atBlock)
        grind
      simp only [Option.map_some,Option.some.injEq]
      exact ⟨fun ⟨a,l⟩ => by rw [same l]; exact a,
        fun h => ⟨(same (live_at h)) ▸ h, live_at h⟩⟩
    · rename_i empty
      cases hit
      have missAll : (blocks n (count ns) mask).find? live = none := by
        cases eq : (blocks n (count ns) mask).find? live with
        | none => rfl
        | some x => exact (empty _ eq).elim
      have no := List.find?_eq_none.mp missAll b (List.mem_of_getElem? atBlock)
      have miss : b[j]? ≠ some true := fun h => no (live_at h)
      simp [test_at head,lt,miss]


private theorem tested {sizes : List Nat} {ts : List Observation}
    (pre : sizes.take ns.length = ns) (size : mask.length = count ns)
    (out : filters ns mask = some ts) :
    Valid sizes (ts ++ p.tests) full ↔
      Valid sizes p.tests full ∧ Accepted ns mask full := by
  have iff (fit : Within sizes full) :
      (∀ e ∈ ts, e.Agrees full) ↔ Accepted ns mask full := by
    have digits := prefix_bounds pre fit
    unfold filters at out
    cases row : single ns with
    | some i =>
      rw [row] at out
      cases out
      have hit := single_lookup digits row
      rw [List.getElem?_take] at hit
      split at hit <;> try contradiction
      rw [List.forall_mem_singleton]
      exact test_at hit
    | none =>
      rw [row] at out
      exact factor_exact digits (by
        intro j lt
        simp only [List.length_take] at lt
        simp [show j < ns.length by omega]) size out
  simp only [Valid,List.forall_mem_append]
  exact ⟨fun ⟨fit,tests,rest⟩ => ⟨⟨fit,rest⟩,(iff fit).mp tests⟩,
    fun ⟨⟨fit,rest⟩,yes⟩ => ⟨fit,(iff fit).mpr yes,rest⟩⟩

private theorem expanded {e : Ordered.Segment}
    (pre : p.sizes.take ns.length = ns) (size : mask.length = count ns)
    (hit : expansion p ns mask = some e) :
    e.Exact p.sizes p.sizes.length (Accepted ns mask) := by
  have fallback : Blocks.compact p ns mask = some e →
      e.Exact p.sizes p.sizes.length (Accepted ns mask) :=
    Blocks.compact_exact (fun _ => prefix_bounds pre) size
  simp only [expansion] at hit
  split at hit
  · split at hit
    · cases hit
      exact exact_segment pre size
    · exact fallback hit
  · exact fallback hit

private theorem lowered (hit : lower p ns mask = some q) :
    preflight p.sizes p.tests ∧ p.sizes.take ns.length = ns ∧
    mask.length = count ns ∧ preflight q.sizes q.tests ∧
    (filters ns mask = none → (expansion p ns mask).isSome) ∧
    q = (match filters ns mask with
      | some ts => {p with tests := ts ++ p.tests}
      | none => Ordered.join p (expansion p ns mask).toList) := by
  unfold lower at hit
  obtain ⟨_,a,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,b,hit⟩ := Option.bind_eq_some_iff.mp hit
  simp [guard] at a b
  refine ⟨a,b.1,width_eq b.2,?_⟩
  cases e : filters ns mask with
  | some ts => simp [e,guard,Option.bind_eq_some_iff] at hit ⊢; grind
  | none =>
    cases x : expansion p ns mask <;>
      simp [x,e,guard,Option.bind_eq_some_iff] at hit ⊢ <;> grind

theorem lower_count (hit : lower p ns mask = some q) : ns.length ≤ p.sizes.length := by
  have eq := congrArg List.length (lowered hit).2.1
  simp only [List.length_take] at eq
  omega

theorem lower_preflight (hit : lower p ns mask = some q) : preflight q.sizes q.tests :=
  (lowered hit).2.2.2.1

theorem lower_lift (hit : lower p ns mask = some q) (js : List Nat) :
    q.lift js = extend p ns mask (p.lift js) := by
  rw [(lowered hit).2.2.2.2.2,extend]
  cases filters ns mask <;> rfl

theorem lower_prefix (hit : lower p ns mask = some q) {n : Nat}
    (same : (p.lift js).take n = js) (len : js.length = n) : (q.lift js).take n = js := by
  rw [lower_lift hit,extend]
  split
  · exact same
  · have bound := congrArg List.length same
    rw [List.length_take,len] at bound
    rw [Ordered.finish,List.take_append_of_le_length (by omega),same]

theorem lower_exact (hit : lower p ns mask = some q) :
    Valid q.sizes q.tests full ↔
      let old := full.take p.sizes.length
      Valid p.sizes p.tests old ∧ Accepted ns mask old ∧ extend p ns mask old = full := by
  obtain ⟨paid,pre,size,_,found,rfl⟩ := lowered hit
  cases e : filters ns mask with
  | some i =>
    simp only [extend,e]
    rw [tested pre size e]
    constructor
    · rintro ⟨valid,yes⟩
      rw [List.take_of_length_le (Nat.le_of_eq valid.1.length_eq)]
      exact ⟨valid,yes,rfl⟩
    · rintro ⟨valid,yes,eq⟩
      exact eq ▸ And.intro valid yes
  | none =>
    obtain ⟨part,ok⟩ := Option.isSome_iff_exists.mp (found e)
    have batch : Ordered.Batch p.sizes p.sizes.length [part] [Accepted ns mask] :=
      .cons (expanded pre size ok) .nil
    simpa [extend,e,ok] using (Ordered.join_exact (full:=full) paid batch)

theorem lower_complete (hit : lower p ns mask = some q)
    (ok : Valid p.sizes p.tests old) (met : Accepted ns mask old) :
    Valid q.sizes q.tests (extend p ns mask old) ∧ (extend p ns mask old).take p.sizes.length = old := by
  have take : (extend p ns mask old).take p.sizes.length = old := by
    unfold extend
    split
    · exact List.take_of_length_le (Nat.le_of_eq ok.1.length_eq)
    · exact List.take_left' ok.1.length_eq
  refine ⟨(lower_exact hit).mpr ?_, take⟩
  rw [take]
  exact ⟨ok,met,rfl⟩

-- Rows following the checked prefix remain independent. Two permitted
-- ranks cannot be exchanged between different original choices.
#guard Id.run do
  let p : Partial.Reduction := ⟨[2,1,3,2,4],[test 3 [false,true]],fun js => js ++ [3]⟩
  let some q := lower p [2,1,3] [false,true,false,false,true,false] | return false
  let some tape := build q.sizes q.tests | return false
  let fits := fun js => (tape.encode js).isSome
  return q.sizes == p.sizes ++ [6] && q.lift [0,0,2,1] == [0,0,2,1,3,4] &&
    fits (q.lift [0,0,2,1]) && fits (q.lift [1,0,0,1]) &&
    !fits [0,0,2,1,3,1] && !fits (q.lift [1,0,2,1]) && !fits (q.lift [0,0,2,0])

-- A single varying position needs no auxiliary row. An empty prefix
-- has just one possible rank, whose mask may still reject it.
#guard Id.run do
  let p : Partial.Reduction := ⟨[1,3,1,2],[],id⟩
  let some q := lower p [1,3,1] [false,true,false] | return false
  let some t := build q.sizes q.tests | return false
  let some r := lower p [] [false] | return false
  let some u := build r.sizes r.tests | return false
  return q.sizes == p.sizes && (t.encode [0,1,0,0]).isSome && (t.encode [0,0,0,0]).isNone &&
    (u.encode (r.lift [0,1,0,0])).isNone && (lower p [1,2] [true,true]).isNone &&
    (lower p [1,3] [true,true]).isNone && (width [7,0] 1).isNone && (width [64,64] 1).isNone

-- The first and last rows both have repeated slices. A forced
-- intermediate row remains in place. Equal signatures may reuse the
-- auxiliary digit, but the two original records must stay distinct.
#guard Id.run do
  let ns := [8,1,8,16]
  let mask := (List.range 1024).map fun j => (j + j/8 + j/64) % 2 == 0
  let p : Partial.Reduction := ⟨ns,[],id⟩
  let some q := lower p ns mask | return false
  let some t := build q.sizes q.tests | return false
  let a := q.lift [0,0,1,1]
  let b := q.lift [2,0,3,5]
  let c := q.lift [1,0,0,1]
  let some x := t.encode a | return false
  let some y := t.encode b | return false
  return x != y && a.drop 4 == b.drop 4 && (t.encode c).isSome &&
    (t.encode (a.take 4 ++ c.drop 4)).isNone && (t.encode (q.lift [0,0,1,0])).isNone

-- Merging positions with unequal sections would change the mask.
#guard !Blocks.verify #[#[0,0],#[]] [2,2] [true,false,false,true] [true,false,false,false]

#print axioms width_iff
#print axioms width_eq
#print axioms lower_count
#print axioms lower_preflight
#print axioms lower_lift
#print axioms lower_prefix
#print axioms lower_exact
#print axioms lower_complete

-- A rectangular table has one independent set of permitted positions
-- for each input row. This expansion is only a proof specification.
private def tile (row : List Bool) : Bool → List Bool
  | true => row
  | false => List.replicate row.length false

noncomputable def rectangle : List (List Bool) → List Bool
  | [] => [true]
  | r::rs => (rectangle rs).flatMap (tile r)

private theorem tile_length (row : List Bool) (a : Bool) : (tile row a).length = row.length := by
  cases a <;> simp [tile]

private theorem split_tiles (row bs : List Bool) :
    blocks row.length bs.length (bs.flatMap (tile row)) = bs.map (tile row) := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    rw [List.length_cons,blocks,List.flatMap_cons,List.map_cons,← tile_length row a]
    rw [List.take_left,List.drop_left,tile_length,ih]

private theorem no_live (n : Nat) : live (List.replicate n false) = false := by
  simp [live]

-- Every nonempty product of row masks is recognized. At each split
-- the observed live blocks are exactly the remaining suffix mask.
theorem recognize {rs : List (List Bool)} (yes : live (rectangle rs)) :
    (factor (rs.map List.length) i (rectangle rs)).isSome := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    let tail := rectangle rs
    have both : live r ∧ live tail := by
      rw [rectangle,live,List.any_flatMap,List.any_eq_true] at yes
      obtain ⟨a,mem,ok⟩ := yes
      cases a with
      | false => exact False.elim (Bool.false_ne_true ((no_live _).symm.trans ok))
      | true => exact ⟨ok,List.any_eq_true.mpr ⟨_,mem,rfl⟩⟩
    obtain ⟨out,more⟩ := Option.isSome_iff_exists.mp (ih (i:=i+1) both.2)
    rw [List.map_cons,rectangle,factor]
    split
    · rename_i one
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp one
      cases a
      · simp [live] at both
      have ident (xs : List Bool) : xs.flatMap (tile [true]) = xs := by
        induction xs with
        | nil => rfl
        | cons b bs step => cases b <;> simp [tile,step]
      simp [ident,more]
    · have pos : 0 < r.length := by
        obtain ⟨a,mem,_⟩ := List.any_eq_true.mp both.1
        exact List.length_pos_of_mem mem
      have len : (tail.flatMap (tile r)).length / r.length = tail.length := by
        have eq (bs : List Bool) : (bs.flatMap (tile r)).length = r.length * bs.length := by
          induction bs with
          | nil => simp
          | cons b rest h => simp [tile_length,h,Nat.mul_succ,Nat.add_comm]
        rw [eq, Nat.mul_div_cancel_left _ pos]
      have pivot : (tail.map (tile r)).find? live = some r := by
        obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp
          (List.find?_isSome.mpr (show ∃ t ∈ tail.map (tile r), live t from
            ⟨r,List.mem_map.mpr ⟨true,by simpa [live,List.any_eq_true] using both.2,rfl⟩,both.1⟩))
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
        cases a
        · have h := List.find?_some hit
          simp [tile,no_live] at h
        · exact hit
      have same : (tail.map (tile r)).all (fun b => !live b || b == r) := by
        rw [List.all_eq_true]
        intro b mem
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
        cases a <;> simp [tile,no_live]
      have mapped : (tail.map (tile r)).map live = tail := by
        have each : live ∘ tile r = id := by
          funext b
          cases b <;> simp [tile,no_live,both.1]
        rw [List.map_map,each,List.map_id]
      unfold tail at *
      simp only [len,split_tiles,pivot,mapped,same,more,guard]
      rfl

private theorem no_blocks {n m : Nat} (dead : true ∉ mask) :
    (blocks n m mask).find? live = none := by
  apply List.find?_eq_none.mpr
  induction m generalizing mask with
  | zero => simp [blocks]
  | succ m ih =>
    rw [blocks,List.forall_mem_cons]
    constructor
    · intro pos
      obtain ⟨a,mem,ok⟩ := List.any_eq_true.mp pos
      exact dead (ok ▸ List.mem_of_mem_take mem)
    · exact ih (fun h => dead (List.mem_of_mem_drop h))

private theorem factor_empty (present : ns ≠ []) (many : single ns = none)
    (dead : true ∉ mask) : (factor ns i mask).isSome := by
  induction ns generalizing i with
  | nil => contradiction
  | cons n ns ih =>
    rw [factor]
    split
    · subst n
      have more : ns ≠ [] := by rintro rfl; contradiction
      rw [single,if_pos (by simp [more])] at many
      simpa using ih (i:=i+1) more (by simpa using many)
    · simp only [no_blocks dead]
      rfl

theorem filters_rectangle (rs : List (List Bool)) :
    (filters (rs.map List.length) (rectangle rs)).isSome := by
  unfold filters
  split
  · rfl
  · rename_i many
    by_cases pos : live (rectangle rs)
    · exact recognize pos
    · have ne : rs ≠ [] := by rintro rfl; exact pos rfl
      exact factor_empty (by simpa using ne) many (fun h => pos (List.any_eq_true.mpr ⟨_,h,rfl⟩))

theorem lower_empty (hit : lower p ns mask = some q) (dead : true ∉ mask) :
    ¬ Valid q.sizes q.tests full := by
  intro ok
  exact dead (List.mem_of_getElem? ((lower_exact hit).mp ok).2.1)

-- At most twelve visits per mask bit at each nontrivial split.
-- Each such split halves the remaining size or better.
def visits : List Nat → Nat → Nat
  | [],_ => 0
  | n::ns,w => 1 + (if n = 1 then visits ns w else 12*w + visits ns (w/n))

private theorem visits_bound (sizes : List Nat) (w : Nat) :
    visits sizes w ≤ sizes.length + 24*w := by
  induction sizes generalizing w with
  | nil => simp [visits]
  | cons n ns ih =>
    rw [visits,List.length_cons]
    split
    · have := ih w
      omega
    · have := ih (w/n)
      have halve : w/n ≤ w/2 := by
        by_cases z : n = 0
        · simp [z]
        exact Nat.div_le_div_left (by omega) (by decide)
      omega

theorem fee_bound (many : single ns = none) (w : Nat) :
    ns.length + visits ns w ≤ factorFee ns w := by
  simp [factorFee,many]
  have := visits_bound ns w
  omega

#print axioms recognize
#print axioms filters_rectangle
#print axioms lower_empty
#print axioms fee_bound

-- Exactly the first and third positions of the second row survive,
-- together with both positions of the first. The prior tests remain.
#guard Id.run do
  let p : Partial.Reduction := ⟨[2,3,2],[test 2 [true,false]],id⟩
  let some q := lower p [2,3] [true,true,false,false,true,true] | return false
  let some tape := build q.sizes q.tests | return false
  let some empty := lower p [2,3] (List.replicate 6 false) | return false
  let some deny := build empty.sizes empty.tests | return false
  let some all := lower p [2,3] (List.replicate 6 true) | return false
  return q.sizes == p.sizes && q.tests.length == p.tests.length+1 &&
    (tape.encode [0,0,0]).isSome && (tape.encode [1,2,0]).isSome &&
    (tape.encode [0,1,0]).isNone && (tape.encode [1,2,1]).isNone &&
    empty.sizes == p.sizes && (deny.encode [0,0,0]).isNone && all.tests.length == p.tests.length

theorem atRow_exact (hit : atRow p i mask = some q) :
    Valid q.sizes q.tests full ↔ Valid p.sizes p.tests full ∧ AtRow i mask full := by
  simp [atRow,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,rfl⟩ := hit
  have same : (test i mask).Agrees full ↔ AtRow i mask full := by
    cases h : full[i]? with
    | none => simp [test,Observation.Agrees,Endpoint.lookup,h,AtRow]
    | some k => rw [test_at h]; simp [AtRow,h]
  simp only [Valid,List.forall_mem_cons,same]
  exact ⟨fun ⟨fit,yes,rest⟩ => ⟨⟨fit,rest⟩,yes⟩,
    fun ⟨⟨fit,rest⟩,yes⟩ => ⟨fit,yes,rest⟩⟩

theorem atRow_lift (hit : atRow p i mask = some q) : q.lift = p.lift := by
  simp [atRow,guard,Option.bind_eq_some_iff] at hit
  rw [← hit.2.2]

theorem atRow_count (hit : atRow p i mask = some q) : i < p.sizes.length := by
  simp [atRow,guard,Option.bind_eq_some_iff] at hit
  exact (List.getElem?_eq_some_iff.mp hit.1.1).choose

theorem atRow_take {n : Nat} (lt : i < n) :
    AtRow i mask (js.take n) ↔ AtRow i mask js := by simp [AtRow,lt]

theorem atRow_prefix (hit : atRow p i mask = some q) {n : Nat}
    (same : (p.lift js).take n = js) : (q.lift js).take n = js := by
  rw [atRow_lift hit,same]

theorem atRow_complete (hit : atRow p i mask = some q)
    (ok : Valid p.sizes p.tests old) (met : AtRow i mask old) :
    Valid q.sizes q.tests old := (atRow_exact hit).mpr ⟨ok,met⟩

#print axioms atRow_exact
#print axioms atRow_lift
#print axioms atRow_count
#print axioms atRow_take
#print axioms atRow_prefix
#print axioms atRow_complete

#guard Id.run do
  let p : Partial.Reduction := ⟨[3,2,4],[],id⟩
  let some q := atRow p 1 [false,true] | return false
  let some tape := build q.sizes q.tests | return false
  return (tape.encode [0,1,3]).isSome && (tape.encode [2,0,2]).isNone &&
    (atRow p 0 [false,true]).isNone && (atRow p 3 [true]).isNone

end No.ChoiceRelation.Joint

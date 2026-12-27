import PermutationLayoutSound

/- Exact acceptance for a public list of rows and comparisons.
   Compiling the statement has no premise about a solution. -/
namespace No.PermutationRelation
set_option autoImplicit false
open Record (values prepare)
open PermutationTape (payload)

variable {α : Type} {rs : List (Row α)} {ts : List Observation}
  {js : List (List Nat)} {p : Layout} {q : Tape} {v : Values} {post ws cells : List Nat}

def Fits (rs : List (Row α)) (ts : List Observation) :=
  ∀ t ∈ ts, t.left.Fits rs ∧ t.right.Fits rs

theorem fits_iff (e : Endpoint) :
    e.fits (widths rs).toArray ↔ e.Fits rs := by
  simp only [Endpoint.fits,widths,List.getElem?_toArray,List.getElem?_map,
    Endpoint.Fits,beq_iff_eq,decide_eq_true_eq,Bool.and_eq_true]
  cases rs[e.row]? <;> simp [eq_comm]

theorem preflight_iff :
    preflight rs ts ↔ rs.length ≤ 4096 ∧ ts.length ≤ 16384 ∧ (widths rs).sum ≤ 4096 ∧
      (∀ r ∈ rs, r.supply.length ≤ 256) ∧ budget rs ts ≤ 32768 ∧ Fits rs ts := by
  simp only [preflight,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    fits_iff,Fits,and_assoc]

theorem joins_length (ok : Fits rs ts) (ws : Ports) :
    (joins ws ts).length = (ts.map (fun t =>
      if compatible t.left.labels t.right.labels then t.left.labels.length else 1)).sum := by
  rw [joins,List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  obtain ⟨_,_,_,nd⟩ := (ok t ht).2
  exact links_length nd

theorem joins_inside (ok : Fits rs ts) (near : Local rs p 0) :
    ∀ g ∈ joins p.wires ts, ∀ j ∈ g.reads, j < p.slots.length := by
  have side (e : Endpoint) (h : e.Fits rs) :
      ∀ j < e.labels.length, port p.wires.toArray e.row j < p.slots.length := by
    obtain ⟨r,atRow,len,_⟩ := h
    simpa only [len,Nat.zero_add] using near e.row r atRow
  rw [joins,List.forall_mem_flatMap]
  intro t ht
  exact links_inside (side t.left (ok t ht).1) (side t.right (ok t ht).2)

theorem joins_iff (ok : Fits rs ts) (exposed : Powered rs p v) :
    Accept (joins p.wires ts) v ↔ ∀ t ∈ ts, t.Agrees (p.decode v) := by
  rw [Accept,joins,List.forall_mem_flatMap]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  obtain ⟨⟨s,atS,len,_⟩,⟨u,atU,width,nd⟩⟩ := ok t ht
  obtain ⟨x,hx,left,la⟩ := exposed _ s atS
  obtain ⟨y,hy,right,rb⟩ := exposed _ u atU
  simp [Observation.Agrees,hx,hy]
  exact links_iff left.1 right.1 len width nd la rb

variable [DecidableEq α]

theorem built (hit : build rs ts = some q) :
    Fits rs ts ∧ ∃ p, place 0 rs = some p ∧ (p.gates ++ joins p.wires ts).length ≤ 16384 ∧
      q = tape rs ts p (p.gates ++ joins p.wires ts) := by
  simp [build,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨pre,p,h,len,rfl⟩ := hit
  exact ⟨(preflight_iff.mp pre).2.2.2.2.2,p,h,by rwa [List.length_append],rfl⟩

theorem build_iff :
    (build rs ts).isSome ↔ preflight rs ts ∧ (∀ r ∈ rs, r.WellFormed) ∧
      (rs.map Row.cost).sum ≤ 4096 ∧
      ∀ p, place 0 rs = some p → p.gates.length + (joins p.wires ts).length ≤ 16384 := by
  have placed := place_iff (rs:=rs) (i:=0) (by decide)
  rw [Nat.zero_add] at placed
  rw [← and_assoc (a:=(∀ r ∈ rs, r.WellFormed)),← placed]
  cases h : place 0 rs <;> simp [build,guard,h,Option.isSome_iff_exists,Option.bind_eq_some_iff]

theorem limits (hit : build rs ts = some q) :
    q.plan.width = 256 ∧ q.plan.slots.length ≤ 4096 ∧ q.plan.gates.length ≤ 16384 ∧
      ∀ g ∈ q.plan.gates, ∀ j ∈ g.reads, j < q.plan.slots.length := by
  obtain ⟨ok,p,h,maxGates,rfl⟩ := built hit
  obtain ⟨limit,_,inside,near⟩ := place_limits h (by decide)
  rw [Nat.zero_add] at limit inside
  refine ⟨rfl,limit,maxGates,?_⟩
  exact List.forall_mem_append.mpr
    ⟨fun g hg j hj => (inside g hg j hj).2,joins_inside ok near⟩

theorem encode_iff (hit : build rs ts = some q) : (q.encode js).isSome ↔ Valid rs ts js := by
  obtain ⟨_,p,h,_,rfl⟩ := built hit
  simp [tape,guard,Option.isSome_iff_exists,Option.bind_eq_some_iff,check_iff]
  intro valid
  obtain ⟨w,_,enc,_⟩ := place_complete h valid.1
  exact ⟨w,enc⟩

#print axioms build_iff
#print axioms limits
#print axioms encode_iff

theorem canonical (hit : build rs ts = some q)
    (fixed : Fixed v 0 q.plan.slots) (pass : Accept q.plan.gates v) :
    Valid rs ts (q.decode v) ∧ q.encode (q.decode v) = some (payload v 0 q.plan.slots) := by
  obtain ⟨ok,p,h,_,rfl⟩ := built hit
  obtain ⟨rows,tests⟩ := (independent ..).mp pass
  obtain ⟨allowed,exactInputs,exposed⟩ := place_sound h fixed rows
  have valid : Valid rs ts (p.decode v) := ⟨allowed,(joins_iff ok exposed).mp tests⟩
  exact ⟨valid,by simp [tape,guard,check_iff.mpr valid,exactInputs]⟩

theorem framed_sound (hit : build rs ts = some q)
    (ready : prepare (framed q post) ws = some cells)
    (ok : Record.check (framed q post) ws = true) :
    Valid rs ts (q.decode (values cells)) ∧ q.encode (q.decode (values cells)) = some ws := by
  obtain ⟨_,bind,_,pass⟩ := Record.check_iff.mp ok
  cases bind.unique (Record.prepare_iff.mp ready).1
  have fixed : Fixed (values cells) 0 (framed q post).slots :=
    fun j _ pin => by rw [Nat.zero_add]; exact bind.literal pin
  have same := PermutationTape.bound_words (v:=values cells) (start:=0)
    bind (fun i x h => by simp [values,h])
  simp only [framed,PermutationTape.payload_append,PermutationTape.public_payload,
    List.append_nil] at same
  simpa only [same] using canonical hit (PermutationTape.split_fixed fixed).1 pass

theorem framed_complete (hit : build rs ts = some q) (small : ∀ k ∈ post, k < 2^256)
    (valid : Valid rs ts js) :
    ∃ ws cells, q.encode js = some ws ∧ prepare (framed q post) ws = some cells ∧
      Record.check (framed q post) ws = true ∧ q.decode (values cells) = js := by
  have bounded := (limits hit).2.2.2
  obtain ⟨ok,p,h,_,rfl⟩ := built hit
  let t := tape rs ts p (p.gates ++ joins p.wires ts)
  obtain ⟨data,xs,enc,bind,tiny,all⟩ := place_complete h valid.1
  have binding : Record.Binds (framed t post).slots data (xs ++ post) := by
    simpa only [List.append_nil,framed,t,tape] using
      PermutationTape.bind_append bind (PermutationTape.public_bind post)
  have fits : Record.InRange (framed t post) (xs ++ post) := by
    refine ⟨List.forall_mem_append.mpr ⟨tiny,small⟩,?_⟩
    rw [List.length_append,bind.width]
    exact fun g hg i hi => Nat.lt_of_lt_of_le (bounded g hg i hi) (Nat.le_add_right ..)
  let v := values (xs ++ post)
  obtain ⟨rows,eq⟩ := all v (PermutationTape.stored [] xs post)
  have fixed : Fixed v 0 (framed t post).slots :=
    fun j _ pin => by rw [Nat.zero_add]; exact binding.literal pin
  have ports := (place_sound h (PermutationTape.split_fixed fixed).1 rows).2.2
  have pass : Accept (framed t post).gates v :=
    (independent ..).mpr ⟨rows,(joins_iff ok ports).mpr (eq.symm ▸ valid.2)⟩
  exact ⟨data,xs ++ post,by simp [tape,guard,check_iff.mpr valid,enc],
    Record.prepare_iff.mpr ⟨binding,fits⟩,Record.check_iff.mpr ⟨_,binding,fits,pass⟩,eq⟩

theorem framed_exact_iff (hit : build rs ts = some q) (small : ∀ k ∈ post, k < 2^256) :
    q.encode js = some ws ↔ ∃ cells,
      prepare (framed q post) ws = some cells ∧
      Record.check (framed q post) ws = true ∧ q.decode (values cells) = js := by
  constructor
  · intro enc
    have valid := (encode_iff hit).mp (Option.isSome_iff_exists.mpr ⟨_,enc⟩)
    obtain ⟨_,xs,known,ready,checked,read⟩ := framed_complete hit small valid
    cases Option.some.inj (known.symm.trans enc)
    exact ⟨_,ready,checked,read⟩
  · rintro ⟨_,ready,checked,rfl⟩
    exact (framed_sound hit ready checked).2

theorem exact_iff (hit : build rs ts = some q) :
    q.encode js = some ws ↔ ∃ cells, prepare q.plan ws = some cells ∧
      Record.check q.plan ws = true ∧ q.decode (values cells) = js := by
  simpa [framed] using framed_exact_iff (js:=js) (ws:=ws) (post:=[]) hit (by simp)

theorem sound (hit : build rs ts = some q) (ready : prepare q.plan ws = some cells)
    (ok : Record.check q.plan ws = true) :
    Valid rs ts (q.decode (values cells)) ∧ q.encode (q.decode (values cells)) = some ws := by
  exact framed_sound (post:=[]) hit (by simpa [framed] using ready) (by simpa [framed] using ok)

-- Readers need no successful proposal, including for inconsistent cycles.
theorem framed_exists_iff (hit : build rs ts = some q) (small : ∀ k ∈ post, k < 2^256) :
    (∃ words, Record.check (framed q post) words = true) ↔ ∃ orders, Valid rs ts orders := by
  constructor
  · rintro ⟨words,checked⟩
    obtain ⟨cells,bind,range,_⟩ := Record.check_iff.mp checked
    exact ⟨_,(framed_sound hit (Record.prepare_iff.mpr ⟨bind,range⟩) checked).1⟩
  · rintro ⟨orders,valid⟩
    obtain ⟨words,_,_,_,checked,_⟩ := framed_complete hit small valid
    exact ⟨words,checked⟩

#print axioms framed_exists_iff
#print axioms canonical
#print axioms framed_sound
#print axioms framed_complete
#print axioms framed_exact_iff
#print axioms exact_iff
#print axioms sound
end No.PermutationRelation

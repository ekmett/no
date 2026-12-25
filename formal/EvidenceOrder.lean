import RangeEvidence
import SlotBits

/- The live deck removes keys. The saved proofs retain their original
   arrival indices throughout the permutation. Only the bench observer
   looks up a proof at every emission. -/
namespace No.WeightedTable
open AnswerShuffle AnswerSupport Exposure SignedText BitTape

structure Delivery (α : Type) where
  key : Key
  slot : Nat
  proof : α

namespace Evidence
variable {α : Type} {s : Evidence α} {rows : List (Delivery α)} {t u : Tape}

def lookup (s : Evidence α) (k : Key) : Option (Delivery α) := do
  let i ← s.classes[k]?
  return ⟨k,i,← s.saved[i]?⟩

def Holds (s : Evidence α) (r : Delivery α) :=
  s.classes[r.key]? = some r.slot ∧ s.saved[r.slot]? = some r.proof

def permute (s : Evidence α) (t : Tape) := do
  let (slots,u) ← BitTape.draw s.classes.size t
  let keys ← SwapRemove.draw s.classes.keys.toArray slots
  return (← keys.mapM s.lookup,u)

private theorem looked {ks} (hit : ks.mapM s.lookup = some rows) :
    rows.map Delivery.key = ks ∧ ∀ r ∈ rows, s.Holds r := by
  induction ks generalizing rows with
  | nil => cases hit; simp
  | cons k ks ih =>
    rw [List.mapM_cons] at hit
    obtain ⟨r,one,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨rs,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨i,atKey,saved⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨a,atSlot,eq⟩ := Option.bind_eq_some_iff.mp saved
    cases eq
    obtain ⟨back,all⟩ := ih tail
    simp only [List.map_cons,back,List.forall_mem_cons]
    exact ⟨trivial,⟨atKey,atSlot⟩,all⟩

-- All saved slots occur, and there are as many slots as emitted keys.
theorem consumed {key : α → Key} (ok : s.Valid key)
    (order : (rows.map Delivery.key).Perm s.classes.keys)
    (all : ∀ r ∈ rows, s.Holds r) :
    (rows.map Delivery.slot).Perm (List.range s.saved.size) := by
  apply List.Perm.symm
  apply perm_of_cover List.nodup_range
  · simpa [ok.size] using order.length_eq.symm
  intro i hi
  have lt := List.mem_range.mp hi
  have loc := ok.back i _ (Array.getElem?_eq_getElem lt)
  have mem : key s.saved[i] ∈ s.classes.keys := by
    rw [Std.TreeMap.mem_keys,Std.TreeMap.mem_iff_isSome_getElem?,loc]
    rfl
  obtain ⟨r,there,eq⟩ := List.mem_map.mp (order.mem_iff.mpr mem)
  rw [←eq] at loc
  exact List.mem_map.mpr ⟨r,there,Option.some.inj ((all r there).1.symm.trans loc)⟩

theorem permutation {p : Projection} {key : α → Key} (ok : s.Valid key)
    (deck : s.classes.keys = p.keys) (bits : t.Valid)
    (hit : s.permute t = some (rows,u)) :
    (∃ slots, BitTape.draw p.size t = some (slots,u) ∧
      BitTape.Reads p.size slots (stream t) (stream u) ∧
      SwapRemove.draw p.keys.toArray slots = some (rows.map Delivery.key)) ∧
    (rows.map Delivery.key).Perm p.keys ∧
    (rows.map Delivery.slot).Perm (List.range s.saved.size) ∧
    ∀ r ∈ rows, s.Holds r := by
  obtain ⟨⟨slots,v⟩,draw,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ks,order,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rs,saved,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨rfl,all⟩ := looked saved
  have size : s.classes.size = p.size := by
    rw [← Std.TreeMap.length_keys,deck,Projection.keys,List.length_map,List.length_range]
  rw [size] at draw
  rw [deck] at order
  have read := (drawn bits draw).2
  refine ⟨⟨slots,draw,read,order⟩,?_⟩
  have nd : p.keys.Nodup := deck ▸ Std.TreeMap.nodup_keys
  rw [SwapRemove.census] at order
  have inside := (all_orders nd).mem_iff.mp (List.mem_map.mpr ⟨slots,read.valid,order⟩)
  obtain ⟨ks,legal,eq⟩ := List.mem_map.mp inside
  cases eq
  have same := ((AnswerOrder.permutations nd).2 _).mp legal
  exact ⟨same,consumed ok (by rwa [deck]) all,all⟩

-- Reading the payloads never needs extra public bits. A complete
-- packet stream suffices even when a private proof has many arrivals.
theorem available {p : Projection} {key : α → Key} (ok : s.Valid key)
    (deck : s.classes.keys = p.keys) (bits : t.Valid)
    (hit : BitTape.draw p.size t = some (slots,u)) :
    ∃ rs, s.permute t = some (rs,u) := by
  have nd : p.keys.Nodup := deck ▸ Std.TreeMap.nodup_keys
  have valid := (drawn bits hit).2.valid
  have inside := (all_orders nd).mem_iff.mp (List.mem_map.mpr ⟨slots,valid,rfl⟩)
  obtain ⟨ks,legal,eq⟩ := List.mem_map.mp inside
  have same := ((AnswerOrder.permutations nd).2 _).mp legal
  have enough : ∀ xs : List Key, xs ⊆ s.classes.keys → ∃ rs, xs.mapM s.lookup = some rs := by
    intro xs
    induction xs with
    | nil => exact fun _ => ⟨[],rfl⟩
    | cons k xs ih =>
      intro sub
      obtain ⟨rs,tail⟩ := ih (List.subset_of_cons_subset sub)
      have mem := Std.TreeMap.mem_keys.mp (sub List.mem_cons_self)
      obtain ⟨i,loc⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp mem)
      obtain ⟨a,kept,_⟩ := ok.forward k i loc
      exact ⟨⟨k,i,a⟩::rs,by rw [List.mapM_cons,tail]; simp [lookup,loc,kept]⟩
  obtain ⟨rs,saved⟩ := enough ks (by rw [deck]; exact same.subset)
  have size : s.classes.size = p.size := by
    rw [← Std.TreeMap.length_keys,deck,Projection.keys,List.length_map,List.length_range]
  exact ⟨rs,by simp [permute,deck,size,hit,SwapRemove.census,←eq,saved]⟩

end Evidence

namespace GraphEvidence
open RangeBound

def permuteRange (d : Application) (traces : List (Trace String)) (t : Tape) :=
  withRange d traces (·.permute t)

variable {d : Application} {traces : List (Trace String)} {t u : Tape}
    {rs : List (Delivery Proof)} {r : Delivery Proof}

-- A separate one-rank packet suffices to replay the exact same proof
-- alone. This is an independent check, never a restart of the stream
-- in published_order. It lets every member use the single-graph laws.
theorem isolated (hit : permuteRange d traces t = some (rs,u)) (mem : r ∈ rs) :
    ∃ w z, w.Valid ∧ drawRange d traces w = some (r.key,r.proof,z) := by
  simp [permuteRange,withRange,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨ts,decoded,cs,got,s,built,⟨verified,matched⟩,out⟩ := hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,saved,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have hold := (Evidence.looked saved).2 _ mem
  let a := evidence d Proof.assignment (events cs)
  have loc : r.key ∈ a.classes.keys := by
    rw [Std.TreeMap.mem_keys,Std.TreeMap.mem_iff_isSome_getElem?,hold.1]
    rfl
  obtain ⟨rank,site⟩ := List.mem_iff_getElem?.mp loc
  have lt : rank < a.classes.size := by
    rw [←Std.TreeMap.length_keys]
    exact (List.getElem?_eq_some_iff.mp site).choose
  let w : Tape := ⟨(packet a.classes.size [] rank).toArray,0,0,0,[]⟩
  have valid : w.Valid := by simp [w,Tape.Valid]
  obtain ⟨z,selected,_⟩ := (below_iff (n:=a.classes.size) (i:=rank) (tail:=[]) valid).mpr
    ⟨lt,[],by simp [Rejected],by simp [stream,w,unread]⟩
  have one : a.draw w = some (r.key,r.proof,z) :=
    Evidence.draw_iff.mpr ⟨⟨rank,selected,site⟩,Option.bind_eq_some_iff.mpr ⟨_,hold⟩⟩
  exact ⟨w,z,valid,by simp [drawRange,withRange,decoded,got,built,verified,matched];exact one⟩

-- Publication uses a single continuous stream, including all rejected
-- chunks. Every delivery still refers to its original terminal.
theorem published_order {source all} (parsed : Application.parse source all = some d)
    (bits : t.Valid) (hit : permuteRange d traces t = some (rs,u)) :
    ∃ ts cs slots,
      let xs := events cs
      let p := publicDeck d Proof.assignment xs
      let s := evidence d Proof.assignment xs
      traces.mapM (annotate d) = some ts ∧ ts.mapM receive = some cs ∧
      complete d Proof.assignment (depth cs) xs ∧
      BitTape.draw p.size t = some (slots,u) ∧
      BitTape.Reads p.size slots (stream t) (stream u) ∧
      SwapRemove.draw p.keys.toArray slots = some (rs.map Delivery.key) ∧
      (rs.map Delivery.key).Perm p.keys ∧
      (rs.map Delivery.slot).Perm (List.range s.saved.size) ∧
      ∀ r ∈ rs, s.Holds r ∧ r.key = r.proof.visible.toList ∧
        d.Realizes r.proof.assignment.toArray ∧
        ∃ i e, xs[i]? = some e ∧ AtTrace traces (depth cs) i e ∧
          (bucket d Proof.assignment xs r.key).head? = some e ∧ e.answer = some r.proof ∧
          SignedGraph.coordinates d r.proof.text = some (r.proof.visible,r.proof.inputs) := by
  have run := hit
  simp [permuteRange,withRange,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨ts,decoded,cs,got,s,built,⟨verified,matched⟩,out⟩ := hit
  obtain ⟨_,state,ready⟩ := stored cs
  cases Option.some.inj (state.symm.trans built)
  have valid : complete d Proof.assignment (depth cs) (events cs) := by
    rw [← complete_range got ready,Bool.and_eq_true]
    exact ⟨verified,matched⟩
  obtain ⟨⟨slots,steps,read,keys⟩,order,each,held⟩ :=
    Evidence.permutation (WeightedTable.valid ..) (ranks parsed valid) bits out
  refine ⟨ts,cs,slots,decoded,got,valid,steps,read,keys,order,each,?_⟩
  intro r mem
  obtain ⟨atKey,saved⟩ := held r mem
  have found : (evidence d Proof.assignment (events cs)).get r.key = some r.proof :=
    by simp [Evidence.get,atKey,saved]
  rw [first] at found
  obtain ⟨e,head,answer⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp (bucket_iff.mp (List.mem_of_head? head)).1
  obtain ⟨_,_,_,single⟩ := isolated run mem
  rw [draw_eq decoded got] at single
  obtain ⟨key,real,_⟩ := draw_ok parsed single
  exact ⟨held r mem,key,real,i,e,pos,((ordered decoded got).2 i e pos).1,head,answer,
    draw_coordinates parsed single⟩

theorem opening {width source wire raw body claim} {problem : Problem}
    (src : SignedText.problem width source = some problem)
    (hit : permuteRange problem.call traces t = some (rs,u)) (mem : r ∈ rs)
    (accepted : SignedOpening.link width source wire raw r.proof.text = some (body,claim)) :
    r.key = r.proof.visible.toList ∧
    problem.call.hidden r.proof.assignment.toArray = r.proof.inputs ∧
    claim = certificate problem r.proof.assignment.toArray ∧
    ∃ text full, String.fromUTF8? raw = some text ∧
      SignedOpening.Association problem text body r.proof.assignment.toArray ∧
      SignedGraph.graphValues width source r.proof.text = some full ∧
      Boundary.record problem.ring text = some full ∧
      Accepted problem r.proof.assignment.toArray full := by
  obtain ⟨_,_,_,one⟩ := isolated hit mem
  obtain ⟨_,_,_,_,text,full,_,_,_,key,hidden,out,rest⟩ := opened_trace src one accepted
  exact ⟨key,hidden,out,text,full,rest⟩

#print axioms Evidence.available
#print axioms Evidence.permutation
#print axioms published_order
#print axioms isolated
#print axioms opening
end GraphEvidence
end No.WeightedTable

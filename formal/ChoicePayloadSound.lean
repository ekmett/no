import ChoicePayloadLocal

namespace No.ChoiceRelation.Payload
set_option autoImplicit false
open Compare (Stores)
open Record (Binds values)
open PermutationTape (bind_append public_bind variableCells payload)
variable {s : Spec} {a : Assignment} {v : Values} {post words cells : List Nat}
  {b : ChoiceRelation.Tape} {t : Tape}

private structure Ready (s : Spec) (post : List Nat) (b : ChoiceRelation.Tape) : Prop where
  bank : ChoiceRelation.build s.widths [] = some b
  fit : ∀ q ∈ jobs s, Fits s.count q
  small : Small post
  scope : ∀ g ∈ (plan s b (jobs s) post).gates, ∀ i ∈ g.reads,
    i < (plan s b (jobs s) post).slots.length

private theorem built (hit : build s post = some t) :
    ∃ b, Ready s post b ∧ t = tape s b (jobs s) post := by
  simp [build,guard,Option.bind_eq_some_iff,List.all_eq_true] at hit
  obtain ⟨_,b,bank,fit,_,small,scope,rfl⟩ := hit
  exact ⟨b,⟨bank,fun q h => (fit q h).2,small,scope⟩,rfl⟩

theorem layout (hit : build s post = some t) :
    ∃ front, t.plan.slots = front ++ post.map some := by
  obtain ⟨_,_,rfl⟩ := built hit
  exact ⟨_,rfl⟩

private theorem enabled :
    (∀ q ∈ jobs s, q.Enabled a) ↔
      ∀ (i : Nat) (row : List (List Test)) (j : Nat) (ts : List Test),
        s.menus[i]? = some row → a.choices[i]? = some j →
        row[j]? = some ts → ∀ t ∈ ts, Test.Holds a.values t := by
  constructor
  · intro pass i row j ts found chosen read t mem
    exact pass _
      (List.mem_flatMap.mpr ⟨(row,i),List.mk_mem_zipIdx_iff_getElem?.mpr found,
        List.mem_flatMap.mpr ⟨(ts,j),List.mk_mem_zipIdx_iff_getElem?.mpr read,
          List.mem_map.mpr ⟨t,mem,rfl⟩⟩⟩) chosen
  · intro pass q mem
    obtain ⟨⟨row,i⟩,found,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨ts,j⟩,read,m⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
    intro chosen
    exact pass i row j ts (List.mk_mem_zipIdx_iff_getElem?.mp found) chosen
      (List.mk_mem_zipIdx_iff_getElem?.mp read) t ht

private theorem selected (bank : ChoiceRelation.build s.widths [] = some b) (unit : v 0 = 1)
    (gates : Accept b.plan.gates v) (choice : b.decode v = a.choices) :
    ∀ q ∈ jobs s, Selected v a q := by
  obtain ⟨_,_,_,_,rfl⟩ := ChoiceRelation.built bank
  simp only [ChoiceRelation.tape,independent,UnitFlow.emit_iff,Nat.zero_add] at gates choice
  obtain ⟨bounds,held⟩ := (rows_iff unit).mp ⟨gates.1.1.1,choice⟩
  intro q mem
  obtain ⟨⟨row,i⟩,found,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨⟨ts,j⟩,read,m⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  have hit := List.mk_mem_zipIdx_iff_getElem?.mp found
  have lt := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp read)).choose
  have size : s.widths[i]? = some row.length := by simp [Spec.widths,hit]
  obtain ⟨start,k,offset,pick,small,atBit⟩ := active bounds held size
  simp [Selected,Job.selected,offset,pick]
  by_cases single : row.length = 1
  · simp [single,show j = k by omega,unit]
  · simp only [if_neg single,atBit j lt]
    by_cases same : j = k
    · simp [same]
    · simp [same,beq_eq_false_iff_ne.mpr (Ne.symm same)]


private theorem encoding :
    (tape s b (jobs s) post).encode a = some words ↔
    a.values.length = s.count ∧ Small a.values ∧ ∃ head, b.encode a.choices = some head ∧
    (∀ q ∈ jobs s, q.Enabled a) ∧ head ++ a.values ++ (jobs s).flatMap (Job.words a) = words := by
  simp [tape,guard,Option.bind_eq_some_iff,List.all_eq_true,holds_iff,Small,Job.Enabled,Job.selected,
    show Job.words a = Job.scratch a.choices.toArray a.values.toArray from rfl,and_assoc]

theorem encode_iff (hit : build s post = some t) :
    (t.encode a).isSome ↔ Valid s a := by
  obtain ⟨b,h,rfl⟩ := built hit
  simp only [Option.isSome_iff_exists,encoding,enabled,Valid]
  constructor
  · rintro ⟨_,len,small,_,enc,all,_⟩
    exact ⟨len,small,((ChoiceRelation.encode_iff h.bank).mp
      (Option.isSome_iff_exists.mpr ⟨_,enc⟩)).1,all⟩
  · rintro ⟨len,small,picks,all⟩
    obtain ⟨_,enc⟩ := Option.isSome_iff_exists.mp ((ChoiceRelation.encode_iff h.bank).mpr
      ⟨picks,by simp⟩)
    exact ⟨_,len,small,_,enc,all,rfl⟩

private theorem inputs (store : Stores v b.plan.slots.length a.values)
    (len : a.values.length = s.count) (same : b.decode v = a.choices) :
    (tape s b (jobs s) post).decode v = a := by
  have eq : (List.range s.count).map (fun i => v (b.plan.slots.length+i)) = a.values := by
    apply List.ext_getElem
    · simp [len]
    · intro i _ inside
      simpa using (Compare.stores_values ..).mp store i inside
  simp [tape,eq,same]


theorem encoded (hit : build s post = some t) (enc : t.encode a = some words) :
    ∃ cells, Record.prepare t.plan words = some cells ∧ Record.check t.plan words ∧
      t.decode (values cells) = a := by
  obtain ⟨b,h,rfl⟩ := built hit
  obtain ⟨len,small,head,write,all,rfl⟩ := encoding.mp enc
  have valid := (ChoiceRelation.encode_iff h.bank).mp (Option.isSome_iff_exists.mpr ⟨_,write⟩)
  obtain ⟨xs,same,headBind,tiny,real⟩ := ChoiceRelation.realize h.bank valid
  cases Option.some.inj (same.symm.trans write)
  have fit : ∀ q ∈ jobs s, Fits a.values.length q := len.symm ▸ h.fit
  obtain ⟨bodyBind,bodySmall⟩ := bound fit small
  have vars := variableCells a.values
  rw [len] at vars
  let cells := (1::head) ++ a.values ++ (jobs s).flatMap (Job.cells a) ++ post
  let ws := head ++ a.values ++ (jobs s).flatMap (Job.words a)
  let p := plan s b (jobs s) post
  have bind : Binds p.slots ws cells := by
    simpa only [List.append_nil] using bind_append
      (bind_append (bind_append headBind vars) bodyBind) (public_bind post)
  have room : Record.InRange p cells := by
    refine ⟨?_,bind.width.symm ▸ h.scope⟩
    change ∀ x ∈ cells, x < 2^256
    unfold cells
    rw [List.forall_mem_append,List.forall_mem_append,List.forall_mem_append]
    exact ⟨⟨⟨List.forall_mem_cons.mpr ⟨by decide,fun x m => Nat.lt_of_le_of_lt (tiny x m)
      (by decide)⟩,small⟩,bodySmall⟩,h.small⟩
  let v := values cells
  have stored : Stores v 0 cells := by simpa using PermutationTape.stored [] cells []
  have pinnedAll := pinned bind stored
  simp only [cells,Compare.stores_append,List.length_append,headBind.width,len,Nat.zero_add] at stored
  obtain ⟨gates,decoded⟩ := real v stored.1.1.1
  have unit : v 0 = 1 := stored.1.1.1.1
  have pin := (pins_append.mp (pins_append.mp pinnedAll).1).2
  rw [List.length_append,List.length_replicate,Nat.zero_add] at pin
  have pass : Accept p.gates v := (independent ..).mpr ⟨gates,
    (emit_iff unit fit small stored.1.1.2 (selected h.bank unit gates decoded) pin).mpr
      ⟨all,stored.1.2⟩⟩
  exact ⟨_,Record.prepare_iff.mpr ⟨bind,room⟩,Record.check_iff.mpr ⟨_,bind,room,pass⟩,
    inputs stored.1.1.2 len decoded⟩

theorem complete (hit : build s post = some t) (ok : Valid s a) :
    ∃ words cells, t.encode a = some words ∧ Record.prepare t.plan words = some cells ∧
      Record.check t.plan words ∧ t.decode (values cells) = a := by
  obtain ⟨words,e⟩ := Option.isSome_iff_exists.mp ((encode_iff hit).mpr ok)
  obtain ⟨cells,h⟩ := encoded hit e
  exact ⟨words,cells,e,h⟩


private theorem payload_eq {slots : Record.Slots} {xs : List Nat} {i : Nat}
    (bind : Binds slots words xs) (stored : Stores v i xs) : payload v i slots = words := by
  apply PermutationTape.bound_words bind
  intro j x hit
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  exact (Compare.stores_values ..).mp stored j lt

private theorem canonical (h : Ready s post b)
    (bind : Binds (plan s b (jobs s) post).slots words cells)
    (range : Record.InRange (plan s b (jobs s) post) cells)
    (ok : Accept (plan s b (jobs s) post).gates (values cells)) :
    let t := tape s b (jobs s) post
    t.encode (t.decode (values cells)) = some words := by
  let v := values cells
  let a := (tape s b (jobs s) post).decode v
  have all : Stores v 0 cells := by simpa using PermutationTape.stored [] cells []
  have exactWords := payload_eq bind all
  have pin := (pins_append.mp (pins_append.mp (pinned bind all)).1)
  have unit : v 0 = 1 := by
    have head : b.plan.slots[0]? = some (some 1) := by
      obtain ⟨_,_,_,_,rfl⟩ := ChoiceRelation.built h.bank
      rfl
    exact (pins_append.mp pin.1).1 _ _ head
  have gates : Accept b.plan.gates v ∧ Accept (emit b.plan.slots.length
      (b.plan.slots.length+s.count) (jobs s)) v := (independent ..).mp ok
  have head := (ChoiceRelation.canonical h.bank unit gates.1).2
  have len : a.values.length = s.count := by simp [a,tape]
  have size : b.plan.slots.length + s.count ≤ cells.length := by
    rw [bind.width,plan]
    simp only [List.length_append,List.length_replicate]
    omega
  have stored : Stores v b.plan.slots.length a.values := by
    rw [Compare.stores_values]
    intro i hi
    simp [a,tape]
  have small : Small a.values := by
    intro x mem
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp read
    rw [← (Compare.stores_values ..).mp stored i lt]
    have within : b.plan.slots.length+i < cells.length := by omega
    simpa [v,values,within,plan] using range.1 _ (List.getElem_mem within)
  have fit : ∀ q ∈ jobs s, Fits a.values.length q := len.symm ▸ h.fit
  have constants := pin.2
  rw [List.length_append,List.length_replicate,Nat.zero_add] at constants
  obtain ⟨enabled,jobsHeld⟩ :=
    (emit_iff unit fit small stored (selected h.bank unit gates.1 rfl) constants).mp gates.2
  have readVars := payload_eq (variableCells a.values) stored
  rw [len] at readVars
  have readJobs := payload_eq (bound fit small).1 jobsHeld
  simp only [plan,PermutationTape.payload_append,PermutationTape.public_payload,
    List.append_nil,List.length_append,List.length_replicate,Nat.zero_add,readVars,readJobs] at exactWords
  exact encoding.mpr ⟨len,small,_,head,enabled,exactWords⟩

theorem sound (hit : build s post = some t)
    (ready : Record.prepare t.plan words = some cells) (ok : Record.check t.plan words) :
    Valid s (t.decode (values cells)) ∧ t.encode (t.decode (values cells)) = some words := by
  obtain ⟨_,h,rfl⟩ := built hit
  obtain ⟨_,bind,range,pass⟩ := Record.check_iff.mp ok
  cases bind.unique (Record.prepare_iff.mp ready).1
  have enc := canonical h bind range pass
  exact ⟨(encode_iff hit).mp (Option.isSome_iff_exists.mpr ⟨_,enc⟩),enc⟩

theorem exact_iff (hit : build s post = some t) :
    t.encode a = some words ↔ ∃ cells, Record.prepare t.plan words = some cells ∧
      Record.check t.plan words ∧ t.decode (values cells) = a := by
  constructor
  · exact encoded hit
  · rintro ⟨_,ready,ok,rfl⟩
    exact (sound hit ready ok).2

#print axioms layout
#print axioms encode_iff
#print axioms encoded
#print axioms complete
#print axioms sound
#print axioms exact_iff

-- Two equal values still have distinct literal and alias records.
-- The last comparison accepts by decision or by a pinned hypothesis.
#guard Id.run do
  let top := 2^256-1
  let s : Spec := ⟨2,[[[]],[[],[.eq (.cell 1) (.cell 0)]],
    [[.ne (.cell 0) (.lit 0)],[.eq (.cell 0) (.lit top)]],
    [[.lt (.lit 0) (.cell 1)]]]⟩
  let some t := build s [15] | return false
  let mut found : List (List Nat) := []
  for tag in [:2] do
    for proof in [:2] do
      let a := Assignment.mk [top,top] [0,tag,proof,0]
      let some ws := t.encode a | return false
      let some xs := Record.prepare t.plan ws | return false
      if found.contains ws || !Record.check t.plan ws || t.decode (values xs) != a then return false
      found := ws :: found
  return (t.encode ⟨[top,1],[0,1,0,0]⟩).isNone && (t.encode ⟨[1,1],[0,0,1,0]⟩).isNone &&
    (t.encode ⟨[0,1],[0,0,0,0]⟩).isNone && (t.encode ⟨[2^256,1],[0,0,0,0]⟩).isNone

-- Fitting is checked on inactive arms too.
#guard (build ⟨1,[[[],[.eq (.cell 1) (.lit 0)]]]⟩ []).isNone
#guard (build ⟨1,[[[],[.lt (.cell 0) (.lit (2^256))]]]⟩ []).isNone

-- A named hypothesis can supply a false comparison. Its argument
-- must still equal the written maximum. The inactive decision has
-- exactly one scratch suffix even when both operands are maximal.
#guard Id.run do
  let top := 2^256-1
  for test in [Test.lt (.cell 0) (.cell 0), Test.ne (.cell 0) (.cell 0)] do
    let s : Spec := ⟨1,[[[.eq (.cell 0) (.lit top)],[test]]]⟩
    let some t := build s [15] | return false
    let some ws := t.encode ⟨[top],[0]⟩ | return false
    if !Record.check t.plan ws || (t.encode ⟨[top-1],[0]⟩).isSome then return false
    -- Switch the two selector bits while preserving their sum.
    if Record.check t.plan (0::1::ws.drop 2) then return false
    -- The false decision could still compare 0 with 2. Its final
    -- wire must equal the inactive complement, exactly 1.
    if Record.check t.plan (ws.reverse.set 0 2).reverse then return false
  return true

end No.ChoiceRelation.Payload

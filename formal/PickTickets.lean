import PickRoute

/- Compare variable-length successful prefixes at a common depth.
   Unused padding belongs to the next read. It is never consumed
   by the current successful proposal. -/
namespace No.FrontierPick
open BitTape

abbrev Bits := List Bool

def completions (xs : Bits) (n : Nat) :=
  (List.range (2^n)).map fun x => xs ++ encode n x

theorem completion_count (xs n) :
    (completions xs n).Nodup ∧ (completions xs n).length = 2^n := by
  refine ⟨?_,by simp [completions]⟩
  rw [completions,List.Nodup,List.pairwise_map]
  apply List.nodup_range.imp_of_mem
  intro i j left right ne eq
  have same := congrArg number (List.append_cancel_left eq)
  rw [decode (List.mem_range.mp left),decode (List.mem_range.mp right)] at same
  exact ne same

theorem completes {x xs n} : x ∈ completions xs n ↔ ∃ bs : Bits, bs.length = n ∧ xs ++ bs = x := by
  constructor
  · intro hit
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    exact ⟨_,encode_length ..,rfl⟩
  · rintro ⟨bs,rfl,rfl⟩
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr (canonical bs).1,
      congrArg (xs ++ ·) (canonical bs).2⟩

def tickets (ns : Rows) (D r d i : Nat) :=
  let (slot,turns) := route ns d i
  (packets (seats ns) r slot).flatMap fun packet => completions (packet ++ turns) (D-d)

def factor (ns : Rows) (r : Nat) := (2^width (seats ns) - seats ns)^r

variable {ns : Rows} {D r d i : Nat} {raw before : Bits}

theorem ticket_iff : raw ∈ tickets ns D r d i ↔
    ∃ xs bs, xs.length = r ∧ Rejected (seats ns) xs ∧ bs.length = D-d ∧
      packet (seats ns) xs (route ns d i).1 ++ (route ns d i).2 ++ bs = raw := by
  constructor
  · intro hit
    obtain ⟨head,mem,rest⟩ := List.mem_flatMap.mp hit
    obtain ⟨xs,len,bad,rfl⟩ := packets_iff.mp mem
    obtain ⟨bs,size,eq⟩ := completes.mp rest
    exact ⟨xs,bs,len,bad,size,eq⟩
  · rintro ⟨xs,bs,len,bad,size,rfl⟩
    exact List.mem_flatMap.mpr ⟨_,packets_iff.mpr ⟨xs,len,bad,rfl⟩,completes.mpr ⟨bs,size,rfl⟩⟩

theorem number_tickets (ok : legal ns d i) (D r) :
    (tickets ns D r d i).Nodup ∧
      (tickets ns D r d i).length = factor ns r * 2^(D-d) := by
  obtain ⟨diff,total,packet_ok⟩ := equally_many (route_ok ok).2.1 r
  rw [tickets]
  refine ⟨?_,?_⟩
  · rw [List.Nodup,List.pairwise_flatMap]
    refine ⟨fun _ _ => (completion_count ..).1,?_⟩
    apply diff.imp_of_mem
    intro a b left right ne x hx y hy same
    obtain ⟨u,_,rfl⟩ := completes.mp hx
    obtain ⟨v,_,rfl⟩ := completes.mp hy
    rw [List.append_assoc,List.append_assoc] at same
    exact ne (List.append_inj_left same ((packet_ok _ left).1.trans (packet_ok _ right).1.symm))
  · simp only [List.length_flatMap,completions,List.length_map,List.length_range,
      List.map_const',List.sum_replicate_nat,total,factor]

-- Fix any actual history of unpaired rejections and the number of
-- rejected candidates in the final call to below. Every ticket then
-- has the same length regardless of the leaf. Its unused bits remain
-- at the front of the returned tape.
theorem ticket (ok : legal ns d i) (deep : d ≤ D)
    (noise : Noise ns before) (mem : raw ∈ tickets ns D r d i) :
    raw.length = (r+1) * width (seats ns) + D ∧
      ∀ s : Tape, s.Valid → ∀ tail, stream s = before ++ raw ++ tail →
        ∃ t, pick ns s = some ((d,i),t) ∧
          stream t = raw.drop ((r+1)*width (seats ns)+d) ++ tail := by
  obtain ⟨xs,bs,len,bad,size,rfl⟩ := ticket_iff.mp mem
  have used : (packet (seats ns) xs (route ns d i).1 ++ (route ns d i).2).length =
      (r+1)*width (seats ns)+d := by
    rw [List.length_append,packet_length,len,(route_ok ok).2.2]
  refine ⟨by rw [List.length_append,used,size];omega,?_⟩
  intro s valid tail found
  rw [←used,List.drop_left]
  apply (pick_iff valid).mpr
  exact ⟨ok,before,noise,xs,bad,by simpa only [List.append_assoc] using found⟩

-- Accepted addresses cannot name two different physical positions.
theorem exclusive {e j} (a : legal ns d i) (b : legal ns e j)
    (deep : d ≤ D) (more : e ≤ D)
    (left : raw ∈ tickets ns D r d i) (right : raw ∈ tickets ns D r e j) :
    d = e ∧ i = j := by
  let s : Tape := ⟨raw.toArray,0,0,0,[]⟩
  have good : s.Valid := by simp [s,Tape.Valid]
  have supplied : stream s = [] ++ raw ++ [] := by simp [stream,s,unread]
  obtain ⟨_,first,_⟩ := (ticket a deep .nil left).2 s good [] supplied
  obtain ⟨_,second,_⟩ := (ticket b more .nil right).2 s good [] supplied
  simpa using congrArg Prod.fst (Option.some.inj (first.symm.trans second))

-- Every successful read can be compared at any sufficient depth by
-- extending its observed suffix. No supplied extension changes the hit.
theorem accounted {s t : Tape} (valid : s.Valid) (hit : pick ns s = some ((d,i),t))
    (D : Nat) {extra} (long : D-d ≤ (stream t ++ extra).length) :
    legal ns d i ∧ ∃ history r raw, Noise ns history ∧ raw ∈ tickets ns D r d i ∧
      stream s ++ extra = history ++ raw ++ (stream t ++ extra).drop (D-d) := by
  obtain ⟨ok,history,missed,rejects,bad,words⟩ := (pick_iff valid).mp ⟨_,hit,rfl⟩
  let more := stream t ++ extra
  let bs := more.take (D-d)
  have size : bs.length = D-d := List.length_take_of_le long
  refine ⟨ok,history,rejects.length,_,missed,
    ticket_iff.mpr ⟨rejects,bs,rfl,bad,size,rfl⟩,?_⟩
  simp only [bs,more,words,List.append_assoc,List.take_append_drop]

#print axioms accounted
#print axioms completion_count
#print axioms completes
#print axioms ticket_iff
#print axioms number_tickets
#print axioms ticket
#print axioms exclusive
end No.FrontierPick

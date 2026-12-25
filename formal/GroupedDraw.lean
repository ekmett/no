import DrawSemantics
import GroupedProbe

/- Draw a grouped table under a single inspection budget per call.
   Each public rank owns its actual unfiltered array of source witnesses.
   A checker fault leaves the same original witness pending. -/
namespace No.DrawCursor.Grouped
open AnswerSupport SignedText
open AnswerShuffle (Key LocalOrder transcripts sample)

abbrev Order := Key → Nat → Nat
abbrev Fault := Key → Key → Bool

-- Cache both the key and its private array by numerical public rank.
-- The checker sees an original row, with hidden fields still attached.
def plan (t : RowTable) (allow : Array Int → Bool) (order : Order) (fault : Fault) : Plan :=
  let byRank := t.keys.map fun k => (k,t.group k)
  let widths := byRank.map fun e => #[e.2.size]
  ⟨fun i => widths[i]?.getD #[],fun c =>
    match byRank[c.rank]? with
    | none => .error
    | some (k,group) =>
      match group[order k c.row]? with
      | none => .error
      | some row =>
        if allow row.toArray then (if fault k row then .error else .hit) else .miss⟩

def witness (t : RowTable) (allow : Array Int → Bool) (order : Order) : Witness :=
  fun c key => ∃ row, (t.group key)[order key c.row]? = some row ∧ allow row.toArray = true

variable {t : RowTable} {allow : Array Int → Bool} {order : Order} {fault : Fault}
    {k : Key} {c : Cursor} {i : Nat}

private theorem at_rank (read : (t.project allow).key? i = some k) :
    t.keys[i]? = some k := by
  simpa only [Projection.key_eq,RowTable.project,Projection.keys_index,Array.getElem?_toList] using read

theorem widths (read : (t.project allow).key? i = some k) :
    (plan t allow order fault).widths i = #[(t.group k).size] := by
  simp [plan,at_rank read]

private theorem inside (read : (t.project allow).key? c.rank = some k) :
    Inside (plan t allow order fault) c ↔ c.branch = 0 ∧ c.row < (t.group k).size := by
  rw [Inside,widths read]
  cases c.branch <;> simp

theorem checked (t : RowTable) (allow) (order) (fault)
    (perm : LocalOrder (t.privateRows allow) order) :
    Checked (plan t allow order fault) (t.project allow) (witness t allow order) := by
  constructor
  · intro i k read
    have orderOk : ((List.range (t.group k).size).map (order k)).Perm
        (List.range (t.group k).size) := perm k
    change ((t.group k).find? (allow ∘ List.toArray)).isSome = true ↔ _
    rw [Array.find?_isSome]
    constructor
    · rintro ⟨row,mem,ok⟩
      obtain ⟨j,slot⟩ := Array.mem_iff_getElem?.mp mem
      obtain ⟨pos,lt,eq⟩ := List.mem_map.mp (orderOk.mem_iff.mpr
        (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp slot).choose))
      exact ⟨0,pos,(inside read).mpr ⟨rfl,List.mem_range.mp lt⟩,row,eq.symm ▸ slot,ok⟩
    · rintro ⟨_,_,_,row,slot,pass⟩
      exact ⟨row,Array.mem_of_getElem? slot,pass⟩
  · intro c k live read
    simp only [plan,Array.getElem?_map,at_rank read,Option.map_some]
    cases slot : (t.group k)[order k c.row]? with
    | none => trivial
    | some row =>
      cases accept : allow row.toArray with
      | false => simp [witness,slot,accept]
      | true =>
        cases err : fault k row <;> simp [witness,slot,accept,err]

variable {d : Application} {full : List Key}

private theorem table_read (t : RowTable) (allow) {i} (lt : i < t.keys.size) :
    (t.project allow).key? i = some t.keys[i] := by
  rw [Projection.key_eq,RowTable.project,Projection.keys_index,Array.getElem?_toList,
    Array.getElem?_eq_getElem lt]

-- Even a group with no accepted witness has a positive source width.
-- Missing keys occur at no valid rank.
theorem positive (d full allow order fault) :
    Positive (plan (tabulate d full) allow order fault) (index d full allow).size := by
  intro i lt
  let table := tabulate d full
  have bound : i < table.keys.size := lt
  have used := table_read table allow bound
  have member : table.keys[i] ∈ (index d full (fun _ => true)).keys :=
    List.mem_iff_getElem?.mpr ⟨i,((index d full (fun _ => true)).key_eq i).symm.trans
      (table_read table (fun _ => true) bound)⟩
  have hit := List.filter_eq_self.mp (index_all d full) _ member
  change ((table.group table.keys[i]).find? (fun _ => true)).isSome = true at hit
  obtain ⟨_,known,_⟩ := Array.find?_isSome.mp hit
  have nonempty := Array.size_pos_of_mem known
  change Ready (plan table allow order fault) i
  simp [Ready,Plan.extent,widths used,nonempty]

theorem total (d full allow order fault) :
    (plan (tabulate d full) allow order fault).total (index d full allow).size = full.length := by
  rw [←AnswerShuffle.group_total d full allow]
  apply congrArg List.sum
  let table := tabulate d full
  change ((List.range table.keys.size).map (plan table allow order fault).extent) =
    ((table.project allow).keys.map (table.privateRows allow).size)
  rw [RowTable.project,Projection.keys_index]
  apply List.ext_getElem
  · simp
  · intro i lt _
    have bound : i < table.keys.size := by simpa using lt
    simp [Plan.extent,widths (table_read table allow bound),
      RowTable.privateRows,KeyedRows.size]

-- A successful recorded inspection identifies its actual private
-- offset even if the order is partial or never used for another key.
def recover (t : RowTable) (order : Order) (c : Cursor) : Option (Key × Key) := do
  guard (c.branch = 0)
  let key ← t.keys[c.rank]?
  let entries := t.group key
  guard (c.row < entries.size)
  return (key,←entries[order key c.row]?)

theorem found_witness {state fuel}
    (hit : (next (plan t allow order fault) state fuel).status = .found c) :
    ∃ key, (t.project allow).key? c.rank = some key ∧
      (c.branch = 0 ∧ c.row < (t.group key).size) ∧ witness t allow order c key := by
  obtain ⟨_,_,_,status⟩ := accounted (plan t allow order fault) state fuel
  rw [hit] at status
  obtain ⟨_,_,reply,live⟩ := status
  cases read : t.keys[c.rank]? with
  | none => simp [plan,read] at reply
  | some key =>
    have keyAt : (t.project allow).key? c.rank = some key := by
      simpa only [Projection.key_eq,RowTable.project,Projection.keys_index,
        Array.getElem?_toList] using read
    refine ⟨key,keyAt,(inside keyAt).mp live,?_⟩
    cases cell : (t.group key)[order key c.row]? with
    | none => simp [plan,read,cell] at reply
    | some row =>
      refine ⟨row,cell,?_⟩
      cases pass : allow row.toArray
      · simp [plan,read,cell,pass] at reply
      · rfl

theorem recovered {row}
    (read : (t.project allow).key? c.rank = some k)
    (live : c.branch = 0 ∧ c.row < (t.group k).size)
    (cell : (t.group k)[order k c.row]? = some row) :
    recover t order c = some (k,row) := by
  simp [recover,live.1,live.2,guard,at_rank read,cell]

#print axioms found_witness
#print axioms recovered

-- The checker receives exactly the original complete row at the
-- scheduled private offset, with the displayed key as its prefix.
def Original (d : Application) (full : List Key) (allow : Array Int → Bool)
    (order : Order) : Witness := fun c key =>
  ∃ row, (preimages d full key)[order key c.row]? = some row ∧
    d.Realizes row.toArray ∧ allow row.toArray = true ∧
    key ++ (d.hidden row.toArray).toList = row

theorem original {source all} (read : Application.parse source all = some d)
    (built : computed d = some full ∨ LateChoice.rows d.query = some full) (allow order) :
    witness (tabulate d full) allow order = Original d full allow order := by
  funext c key
  apply propext
  simp only [witness,Original,tabulate_group,List.getElem?_toArray]
  constructor
  · rintro ⟨row,cell,pass⟩
    have valid : ∀ r, r ∈ preimages d full key ↔
        d.Realizes r.toArray ∧ (d.shown r.toArray).toList = key := by
      rcases built with direct | late
      · simpa only [Application.realizes_iff read] using (preimages_exact direct key).2
      · exact ((LateChoice.private_inputs read late).2 key).2
    obtain ⟨real,shown⟩ := (valid row).mp (List.mem_of_getElem? cell)
    exact ⟨row,cell,real,pass,by rw [←shown,←Array.toList_append,d.rejoin,List.toList_toArray]⟩
  · rintro ⟨row,cell,_,pass,_⟩
    exact ⟨row,cell,pass⟩

-- A global call may cross any number of different group sizes. A
-- hit consumes the head of the sampled order. Pause and checker error
-- carry the whole outstanding order forward in the saved state.
theorem sampled {source all slots} (read : Application.parse source all = some d)
    (built : computed d = some full ∨ LateChoice.rows d.query = some full)
    (perm : LocalOrder ((tabulate d full).privateRows allow) order)
    (choices : slots ∈ transcripts (index d full allow).size) (fault fuel) :
    let p := plan (tabulate d full) allow order fault
    let q := index d full allow
    let out := next p (start q.size slots) fuel
    ∃ keys, sample q slots = some keys ∧ keys.Nodup ∧
      keys.Perm (q.keys.filter q.accepts) ∧ Live p out.state ∧
      Observed p q (Original d full allow order) keys out ∧
      (out.status = .pause → fuel < full.length) := by
  intro p q out
  have ok : Checked p q (Original d full allow order) := by
    rw [←original read built]
    exact checked _ _ _ _ perm
  have shape := positive d full allow order fault
  have unique := (index_order d full allow).1
  obtain ⟨keys,path,permission,live,seen⟩ := draw ok shape unique choices fuel
  refine ⟨keys,path,permission.symm.nodup (unique.filter _),permission,live,seen,?_⟩
  intro pending
  by_cases large : full.length ≤ fuel
  · exact False.elim (sufficient shape (slots:=slots) (by rwa [total]) pending)
  · omega

-- With a valid order, in-range errors must refer to a real member of
-- the selected group. Clearing a fault revisits that precise position
-- without taking another public slot or advancing a sibling.
theorem retry_cleared {s c keys}
    (perm : LocalOrder (t.privateRows allow) order)
    (failure : Failed (plan t allow order fault) s c)
    {valid} (saved : Future (plan t allow order fault) (t.project allow) valid s keys)
    (extra : Nat) :
    (∃ key row, (t.project allow).key? c.rank = some key ∧
      (t.group key)[order key c.row]? = some row ∧ allow row.toArray = true ∧ fault key row = true) ∧
    next (plan t allow order (fun _ _ => false)) s (extra+1) =
      ⟨.found c,{s with pending := none,events := (c,.hit)::s.events}⟩ := by
  obtain ⟨held,reply,range⟩ := failure
  obtain ⟨_,_,kept⟩ := saved
  rw [held] at kept
  obtain ⟨key,read,_,_⟩ := kept
  obtain ⟨branch,lt⟩ := (inside read).mp range
  have ordered : order key c.row < (t.group key).size :=
    List.mem_range.mp ((perm key).mem_iff.mp (List.mem_map_of_mem (List.mem_range.mpr lt)))
  let row := (t.group key)[order key c.row]
  have entry : (t.group key)[order key c.row]? = some row := Array.getElem?_eq_getElem ordered
  have verdict : allow row.toArray = true ∧ fault key row = true := by
    simp [plan,at_rank read,entry] at reply
    split at reply <;> try contradiction
    split at reply <;> simp_all
  refine ⟨⟨key,row,read,entry,verdict⟩,?_⟩
  have width := widths (order:=order) (fault:=fun _ _ => false) read
  have stage : ((plan t allow order (fun _ _ => false)).widths c.rank)[c.branch]? =
      some (t.group key).size := by rw [width,branch]; rfl
  have hit : (plan t allow order (fun _ _ => false)).inspect c = .hit := by
    simp [plan,at_rank read,entry,verdict.1]
  simp [next,finished,select,held,inspect,stage,lt,hit]

-- Across calls the checker may fail repeatedly at the same position.
-- Each such failure appears as an extra paid inspection. The row
-- itself remains in the suffix until a definitive response arrives.
theorem history (d full allow order slots) (calls : List (Fault × Nat)) :
    let t := tabulate d full
    let p := plan t allow order (fun _ _ => false)
    let s := calls.foldl (fun s job => (next (plan t allow order job.1) s job.2).state)
      (start t.keys.size slots)
    budget p s + s.events.length + skipped p s = full.length + faults s := by
  intro t p s
  let run := fun state (job : Fault × Nat) => (next (plan t allow order job.1) state job.2).state
  have conserved (initial : State) : Balanced p initial (calls.foldl run initial) := by
    induction calls generalizing initial with
    | nil => rfl
    | cons job tail ih =>
      rw [List.foldl_cons]
      exact ((balance (plan t allow order job.1) initial job.2).replan rfl).trans (ih _)
  have paid := conserved (start t.keys.size slots)
  have initial : budget p (start t.keys.size slots) = full.length :=
    (budget_start ..).trans (total d full allow order (fun _ _ => false))
  unfold Balanced at paid
  rw [initial] at paid
  simpa only [start,skipped,faults,List.length_nil,List.map_nil,List.sum_nil,List.countP_nil,
    Nat.add_zero] using paid

#print axioms history

-- Public sums 0, 1, 2 have one, two and three completions.
-- The failed checker visit is charged but leaves that very row live.
#guard Id.run do
  let some d := Application.parse "p : nat -> type = z => lt z 3. %query p (X+Y)."
    | return false
  let some full := computed d | return false
  let t := tabulate d full
  let allow := fun a : Array Int => a[1]? == some 1
  let order := fun _ : Key => id
  let plain := plan t allow order (fun _ _ => false)
  let broken := plan t allow order (fun _ _ => true)
  let init := start t.keys.size [0,1,0]
  unless t.keys == #[[0],[1],[2]] && budget plain init == 6 && (plain.widths 3).isEmpty do return false
  let wait := next plain init 2
  let c := Cursor.mk 1 0 1
  unless wait.status == .pause && wait.state.pending == some c &&
      wait.state.slots == [0] && budget plain wait.state == 4 do return false
  let fail := next broken wait.state 1
  let again := next broken fail.state 1
  unless fail.status == .error c && again.status == .error c &&
      again.state.events.length == 4 && again.state.slots == [0] do return false
  let hit := next plain again.state 1
  unless hit.status == .found c && hit.state.pending.isNone &&
      hit.state.slots == [0] && budget plain hit.state == 3 do return false
  let last := next plain hit.state 2
  unless last.status == .found ⟨2,0,1⟩ && finished last.state do return false
  unless faults last.state == 2 && skipped plain last.state == 1 &&
      last.state.events.length == 7 do return false
  let reverse := plan t allow (fun k j => (t.group k).size-1-j) (fun _ _ => false)
  let early := next reverse init 2
  unless early.status == .found ⟨1,0,0⟩ && early.state.slots == [0] do return false
  let deny := plan t (fun _ => false) order (fun _ _ => false)
  let endOfDeck := next deny init 6
  return endOfDeck.status == .done && endOfDeck.state.events.length == 6

#print axioms widths
#print axioms checked
#print axioms positive
#print axioms total
#print axioms original
#print axioms sampled
#print axioms retry_cleared
end No.DrawCursor.Grouped

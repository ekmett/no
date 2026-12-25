import AffineSampler
import DrawSemantics

/- Reuse the original private coordinates and the inverse of each
   affine branch. The public rank belongs to the merged plan. -/
namespace No.AffineCover.Sampler
open AnswerShuffle (Key)
open AnswerSupport (Projection)
open DrawCursor (Cursor Reply Inside Checked)
variable {n : Nat}

-- An empty private product has no row to inspect. If all alternatives
-- have empty products, the cursor starts with an empty public deck.
def active (s : Sampler n) := s.pieces.filter fun e => 0 < e.rows.size

def candidates (s : Sampler n) : Projection :=
  if s.active.isEmpty then Projection.index #[] (fun _ => none) else s.projection

private def inspect (s : Sampler n) (branches : Array (Piece n)) (c : Cursor) : Reply :=
  match branches[c.branch]?,s.plan.select c.rank with
  | some e,some point =>
    if (origins e.branches point).isEmpty then .mismatch
    else if (e.rows.inspect (tuple point) c.row).isSome then .hit else .miss
  | _,_ => .error

def cursor (s : Sampler n) : DrawCursor.Plan :=
  DrawCursor.Plan.fixed (s.active.map fun e => e.rows.size).toArray (inspect s s.active.toArray)

-- A hit carries both its source clause and its private input row.
-- Other clauses may reach this same tuple with different witnesses.
def Witness (s : Sampler n) (cs : List Input) (c : Cursor) (key : Key) :=
  ∃ e row, s.active[c.branch]? = some e ∧ c.row < e.rows.size ∧
    e.rows.inspect key c.row = some row ∧ e.source ∈ cs ∧ e.source.holds key row

def recover (s : Sampler n) (c : Cursor) : Option (Input × Key) := do
  let key ← s.candidates.key? c.rank
  let e ← s.active[c.branch]?
  guard (c.row < e.rows.size)
  return (e.source,← e.rows.inspect key c.row)

theorem recovered {s : Sampler n} {c key cs} (read : s.candidates.key? c.rank = some key)
    (hit : s.Witness cs c key) :
    ∃ src row, s.recover c = some (src,row) ∧ src ∈ cs ∧ src.holds key row := by
  obtain ⟨e,row,atBranch,lt,found,mem,valid⟩ := hit
  exact ⟨e.source,row,by simp [recover,read,atBranch,guard,lt,found],mem,valid⟩

private theorem occurrence {s : Sampler n} {cs i key}
    (ok : build n cs = some s) (rank : s.projection.key? i = some key) :
    s.projection.accepts key = true ↔
      ∃ b j, Inside s.cursor ⟨i,b,j⟩ ∧ s.Witness cs ⟨i,b,j⟩ key := by
  have mem := List.mem_iff_getElem?.mpr ⟨i,(s.projection.key_eq i).symm.trans rank⟩
  have allowed := Sampler.exact ok key
  rw [List.mem_filter,and_iff_right mem] at allowed
  rw [allowed]
  constructor
  · rintro ⟨src,h,row,claim⟩
    obtain ⟨e,present,rfl⟩ := (pieces_ok ok).1 src h
    obtain ⟨j,lt,read⟩ := ((pieces_ok ok).2 e present).2.1 key row |>.mpr claim
    have inActive : e ∈ s.active := List.mem_filter.mpr ⟨present,decide_eq_true (Nat.lt_of_le_of_lt (Nat.zero_le j) lt)⟩
    obtain ⟨b,atBranch⟩ := List.mem_iff_getElem?.mp inActive
    refine ⟨b,j,⟨e.rows.size,?_,lt⟩,e,row,atBranch,lt,read,h,claim⟩
    simp [cursor,DrawCursor.Plan.fixed,atBranch]
  · rintro ⟨_,_,_,e,row,_,_,_,mem,claim⟩
    exact ⟨_,mem,row,claim⟩

theorem supported {s : Sampler n} {cs} (ok : build n cs = some s) :
    s.candidates.keys.filter s.candidates.accepts = s.projection.keys.filter s.projection.accepts := by
  unfold candidates
  split
  · next empty =>
    simp only [AnswerSupport.Projection.keys_index,List.filter_nil]
    symm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro key hit
    obtain ⟨mem,yes⟩ := List.mem_filter.mp hit
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨b,_,_,_,_,found,_⟩ := (occurrence ok ((s.projection.key_eq i).trans read)).mp yes
    simp [List.isEmpty_iff.mp empty] at found
  · rfl

private theorem selected {s : Sampler n} {i key} (read : s.candidates.key? i = some key) :
    s.projection.key? i = some key ∧ s.candidates = s.projection := by
  unfold candidates at *
  split at read
  · simp [Projection.key_eq] at read
  · rw [if_neg (by assumption)]
    exact ⟨read,rfl⟩

private theorem access {s : Sampler n} {c : Cursor} (inside : Inside s.cursor c) :
    ∃ e, s.active[c.branch]? = some e ∧ c.row < e.rows.size ∧ e ∈ s.pieces := by
  obtain ⟨w,present,lt⟩ := inside
  simp [cursor,DrawCursor.Plan.fixed] at present
  obtain ⟨e,found,rfl⟩ := present
  exact ⟨e,found,lt,(List.mem_filter.mp (List.mem_iff_getElem?.mpr ⟨_,found⟩)).1⟩

theorem checked {s : Sampler n} {cs} (ok : build n cs = some s) :
    Checked s.cursor s.candidates (s.Witness cs) := by
  constructor
  · intro i key read
    obtain ⟨rank,eq⟩ := selected read
    rw [eq]
    exact occurrence ok rank
  · intro c key inside read
    obtain ⟨e,branch,lt,mem⟩ := access inside
    have rank := (selected read).1
    rw [key_at] at rank
    obtain ⟨point,pick,rfl⟩ := Option.map_eq_some_iff.mp rank
    obtain ⟨src,probe,bound⟩ := (pieces_ok ok).2 e mem
    simp only [cursor,DrawCursor.Plan.fixed,inspect,List.getElem?_toArray,branch,pick]
    by_cases excluded : (origins e.branches point).isEmpty = true
    · rw [if_pos excluded]
      rintro j _ _ ⟨other,row,pos,_,_,_,valid⟩
      obtain rfl := Option.some.inj (pos.symm.trans branch)
      exact bound point row valid (List.isEmpty_iff.mp excluded)
    rw [if_neg excluded]
    by_cases hit : (e.rows.inspect (tuple point) c.row).isSome = true
    · rw [if_pos hit]
      obtain ⟨row,found⟩ := Option.isSome_iff_exists.mp hit
      exact ⟨e,row,branch,lt,found,src,(probe _ _).mp ⟨_,lt,found⟩⟩
    · rw [if_neg hit]
      rintro ⟨other,row,pos,_,found,_⟩
      obtain rfl := Option.some.inj (pos.symm.trans branch)
      exact hit (Option.isSome_iff_exists.mpr ⟨row,found⟩)

-- A hit needs no knowledge of later choices. Even when the caller
-- supplied only a prefix, the cursor identifies a checked source row.
theorem found_witness {s : Sampler n} {cs state fuel c} (ok : build n cs = some s)
    (hit : (DrawCursor.next s.cursor state fuel).status = .found c) :
    ∃ k, s.candidates.key? c.rank = some k ∧ s.Witness cs c k := by
  obtain ⟨_,_,_,status⟩ := DrawCursor.accounted s.cursor state fuel
  rw [hit] at status
  obtain ⟨_,_,reply,inside⟩ := status
  obtain ⟨e,atBranch,_⟩ := access inside
  have ne : s.active ≠ [] := by intro nil; simp [nil] at atBranch
  cases picked : s.plan.select c.rank with
  | none => simp [cursor,DrawCursor.Plan.fixed,inspect,atBranch,picked] at reply
  | some point =>
    have rank : s.candidates.key? c.rank = some (tuple point) := by
      simp [candidates,ne,key_at,picked]
    have valid := (checked ok).inspect c _ inside rank
    rw [reply] at valid
    exact ⟨_,rank,valid⟩

theorem no_error {s : Sampler n} {c : Cursor} {k} (inside : Inside s.cursor c)
    (read : s.candidates.key? c.rank = some k) : s.cursor.inspect c ≠ .error := by
  obtain ⟨e,atBranch,_⟩ := access inside
  have rank := (selected read).1
  rw [key_at] at rank
  obtain ⟨point,pick,rfl⟩ := Option.map_eq_some_iff.mp rank
  simp [cursor,DrawCursor.Plan.fixed,inspect,atBranch,pick]
  split
  · simp
  split <;> simp

theorem shape (s : Sampler n) : DrawCursor.Positive s.cursor s.candidates.size := by
  intro rank live
  have positive : ∀ w ∈ (s.cursor.widths rank).toList, 0 < w := by
    simp [cursor,DrawCursor.Plan.fixed,active]
    grind
  cases h : s.active with
  | nil => simp [candidates,h,Projection.index] at live
  | cons e es =>
    have pos : 0 < e.rows.size := positive _ (by simp [cursor,DrawCursor.Plan.fixed,h])
    exact ⟨by simp [DrawCursor.Plan.extent,cursor,DrawCursor.Plan.fixed,h]; omega,positive⟩

theorem candidate_distinct {s : Sampler n} {cs} (ok : build n cs = some s) :
    s.candidates.keys.Nodup := by
  unfold candidates
  split
  · simp
  · exact distinct ok

-- No additional row-coverage, pruning or checker premise for these
-- generated alternatives. A hit gives the exact source and row even
-- when other branches supply the same displayed tuple.
theorem first_draw {s : Sampler n} {cs ts fuel} (ok : build n cs = some s)
    (choices : ts ∈ AnswerShuffle.transcripts s.candidates.size)
    (enough : s.candidates.size * (s.active.map fun e => e.rows.size).sum ≤ fuel) :
    let start := DrawCursor.start s.candidates.size ts
    let out := DrawCursor.next s.cursor start fuel
    ∃ keys, AnswerShuffle.sample s.candidates ts = some keys ∧
      keys.Perm (s.projection.keys.filter s.projection.accepts) ∧
      DrawCursor.Live s.cursor out.state ∧
      ((out.status = .done ∧ keys = []) ∨
       ∃ c k tail, out.status = .found c ∧ s.candidates.key? c.rank = some k ∧
         s.Witness cs c k ∧ keys = k :: tail ∧
         DrawCursor.Future s.cursor s.candidates (s.Witness cs) out.state tail) := by
  obtain ⟨keys,read,perm,live,seen⟩ :=
    DrawCursor.draw (checked ok) (shape s) (candidate_distinct ok) choices fuel
  rw [supported ok] at perm
  refine ⟨keys,read,perm,live,?_⟩
  dsimp only
  have paid : s.cursor.total s.candidates.size ≤ fuel := by
    simpa only [cursor,DrawCursor.Plan.total_fixed,List.toList_toArray] using enough
  obtain ⟨_,finished⟩ := DrawCursor.outcome (shape s) choices paid
  unfold DrawCursor.Observed at seen
  rcases finished with stop | ⟨c,found | error⟩
  · rw [stop] at seen
    exact .inl ⟨stop,seen⟩
  · rw [found] at seen
    obtain ⟨k,tail,rest⟩ := seen
    exact .inr ⟨c,k,tail,found,rest⟩
  · rw [error] at seen
    have bill := DrawCursor.accounted s.cursor (DrawCursor.start s.candidates.size ts) fuel
    obtain ⟨_,_,_,status⟩ := bill
    rw [error] at status
    obtain ⟨_,held,failed,inRange⟩ := status
    obtain ⟨_,_,pending⟩ := seen
    rw [held] at pending
    obtain ⟨_,key,_⟩ := pending
    exact (no_error inRange key failed).elim

-- The compressed affine lanes need not be in numeric tuple order.
-- The computed census gives the same keys and includes every row
-- issued by this private cursor, not only a chosen representative.
def input (d : SignedText.Application) (allow : Array Int → Bool) : Input :=
  ⟨AnswerSupport.analysis d,AnswerSupport.display d,allow⟩

theorem computed {s : Sampler n} {d allow rows p}
    (ok : build n [input d allow] = some s)
    (support : AnswerSupport.support d allow = some p)
    (table : AnswerSupport.computed d = some rows) :
    (s.candidates.keys.filter s.candidates.accepts).Perm (p.keys.filter p.accepts) ∧
      ∀ c k, s.Witness [input d allow] c k →
        ∃ e row, s.active[c.branch]? = some e ∧ e.rows.inspect k c.row = some row ∧
          row ∈ AnswerSupport.preimages d rows k ∧ allow row.toArray = true := by
  rw [supported ok]
  refine ⟨(single ok).perm (AnswerShuffle.analysis_valid support),?_⟩
  rintro c k ⟨e,row,site,_,hit,member,valid⟩
  rw [List.mem_singleton] at member
  rw [member] at valid
  obtain ⟨stmt,pass,visible⟩ := valid
  refine ⟨e,row,site,hit,(AnswerSupport.preimages_exact table k).2 row |>.mpr
    ⟨(AnswerSupport.analysis_iff ..).mp stmt,?_⟩,pass⟩
  simpa [input,AnswerSupport.display_eq] using visible

-- An impossible alternative contributes no cursor. Two others reach
-- zero with different private rows. Reverse their order and replay
-- every small public draw in single-inspection slices.
#guard Id.run do
  let read := fun body args => SignedText.parse
    s!"p : nat -> nat -> type = x h => {body}. %query p {args}."
  let some noneLeft := read "lt h 0" "0 _" | return false
  let some point := read "lt h 3" "0 _" | return false
  let some range := read "lt x 3 & lt h 2 & ne x 1" "_ _" | return false
  let missing := Input.mk noneLeft [true,false] (fun _ => true)
  let one := Input.mk point [true,false] (fun row => row[1]? == some 1)
  let many := Input.mk range [true,false] (fun row => row[1]? == some 0)
  let some empty := build 0 [missing] | return false
  unless empty.candidates.size == 0 && (empty.cursor.widths 0).isEmpty do return false
  let some a := build 0 [one,missing,many] | return false
  let some b := build 0 [many,one] | return false
  for (s,h) in [(a,1),(b,0)] do
    let q := s.candidates
    unless q.keys.filter q.accepts == [[0],[2]] do return false
    for ts in AnswerShuffle.transcripts q.size do
      let mut state := DrawCursor.start q.size ts
      let mut seen := []
      for _ in [:DrawCursor.budget s.cursor state + 1] do
        let out := DrawCursor.next s.cursor state 1
        state := out.state
        match out.status with
        | .found c =>
          let some key := q.key? c.rank | return false
          let some (_,row) := s.recover c | return false
          if key == [0] && row != [0,h] then return false
          seen := key :: seen
        | .pause => pure ()
        | .done => break
        | _ => return false
      unless DrawCursor.finished state && AnswerShuffle.sample q ts == some seen.reverse do return false
      if h == 1 && !state.events.any (·.2 == .mismatch) then return false
  return true

#print axioms recovered
#print axioms supported
#print axioms checked
#print axioms found_witness
#print axioms no_error
#print axioms shape
#print axioms candidate_distinct
#print axioms first_draw
#print axioms computed
end No.AffineCover.Sampler

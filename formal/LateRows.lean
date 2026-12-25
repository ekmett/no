import LateWriters

/- Enumerate finite original coordinates and recover all other fields
   from checked signed equalities. An unresolved branch never publishes
   a partial list of answers. -/
namespace No.LateChoice
open SignedText AnswerSupport.Components
open AnswerSupport (cellLimit setup)
open Writers

variable {q : Query} {ids : List Nat}

private theorem assigned (ids : List Nat) (f : Nat → Int) (i) (mem : i ∈ ids) :
    Rectangle.fill ids (ids.map f) i = f i := by
  induction ids with
  | nil => contradiction
  | cons j js ih =>
    rw [List.map_cons,Rectangle.fill]
    split
    · next eq => rw [eq]
    · next ne => exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm ne))

private def digits (vs : Array Int) (axes : List Axis) :=
  (axes.map Axis.slot).map fun i => vs[i]?.getD 0

variable {axes : List Axis} {g : Query}

private theorem inside (stmt : Statement q v) (ok : ∀ a ∈ axes, Covered q g a) :
    digits v axes ∈ Rectangle.keys (axes.map Axis.runs) := by
  induction axes with
  | nil => exact List.mem_cons_self
  | cons a tail ih =>
    obtain ⟨live,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨x,mem,slot,_⟩ := live.complete _ stmt
    simp only [digits,List.map_cons,Rectangle.keys,slot,Option.getD_some]
    exact List.mem_flatMap.mpr ⟨x,mem,List.mem_map.mpr ⟨_,ih rest,rfl⟩⟩

-- Primary visits fit in the original row width. Only actual attempts
-- after a compatible zero consume extra cells, shared by all rows.
private def collect (p : Program q ids) :
    Nat → List Rectangle.Key → List (List Int) → Attempt (List (List Int))
  | _,[],acc => .ok acc.reverse
  | fuel,ds::rest,acc => do
    let (left,row) ← p.run fuel (Rectangle.fill ids ds)
    collect p left rest (row.toList ++ acc)

private theorem collected {fuel xs acc rows} {p : Program q (axes.map Axis.slot)}
    (scope : q.Scoped) (ok : collect p fuel xs acc = .ok rows) :
    rows.length ≤ acc.length + xs.length ∧
    (∀ row ∈ rows, row ∈ acc ∨ Statement q row.toArray) ∧
    (∀ row ∈ acc, row ∈ rows) ∧
    ∀ v, Statement q v → digits v axes ∈ xs → v.toList ∈ rows := by
  induction xs generalizing fuel acc with
  | nil =>
    cases ok
    simp
    exact fun _ mem => Or.inl mem
  | cons ds xs ih =>
    rw [collect] at ok
    obtain ⟨⟨left,row⟩,run,rest⟩ := bind_ok.mp ok
    obtain ⟨size,sound,kept,full⟩ := ih rest
    obtain ⟨accepted,complete⟩ := p.run_ok scope run
    refine ⟨?_,?_,fun r mem => kept _ (List.mem_append_right _ mem),?_⟩
    · cases row <;> simp at size ⊢ <;> omega
    · intro r inside
      rcases sound r inside with yes | yes
      · rcases List.mem_append.mp yes with head | tail
        · right
          exact accepted _ (by simpa using head)
        · exact .inl tail
      · exact .inr yes
    · intro v stmt found
      rcases List.mem_cons.mp found with first | later
      · subst ds
        have value := complete v stmt (fun i seen => assigned _ _ i seen)
        apply kept
        simp [value]
      · exact full v stmt later

-- Arbitrary finite axes may overlap. Soundness only needs each axis
-- to cover every genuine row. Count the whole box before expanding it.
private def batch (q : Query) (axes : List Axis) (budget : Nat)
    (issued : Option (Program q (axes.map Axis.slot))) : Attempt (List (List Int)) := do
  let _ ← requireSome (guard (0 < q.args.size))
  let box := axes.map Axis.runs
  if axes.any (fun a => RankedRuns.size a.runs == 0) then return []
  let _ ← requireSome (guard (q.args.size * Rectangle.width box ≤ budget))
  let quota := budget - q.args.size * Rectangle.width box
  let p ← requireSome issued
  collect p quota (Rectangle.keys box) []

private theorem batch_ok {budget rows issued} (scope : q.Scoped)
    (covered : ∀ a ∈ axes, Covered q g a)
    (ok : batch q axes budget issued = .ok rows) :
    q.args.size * rows.length ≤ budget ∧
      ∀ row, row ∈ rows ↔ Statement q row.toArray := by
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  dsimp only at ok
  split at ok
  · next none =>
    obtain ⟨a,mem,empty⟩ := List.any_eq_true.mp none
    cases ok
    exact ⟨by simp,fun row => iff_of_false (by simp) ((covered a mem).empty (beq_iff_eq.mp empty))⟩
  · obtain ⟨_,_,next⟩ := bind_ok.mp ok
    obtain ⟨_,paid,rest⟩ := bind_ok.mp next
    obtain ⟨p,_,rest⟩ := bind_ok.mp rest
    obtain ⟨length,sound,_,full⟩ := collected scope rest
    simp only [Rectangle.length,List.length_nil,Nat.zero_add] at length
    refine ⟨Nat.le_trans (Nat.mul_le_mul_left _ length) (by simpa [required,guard] using paid),
      fun row => ⟨fun mem => (sound _ mem).resolve_left (by simp),fun stmt => ?_⟩⟩
    simpa only [List.toList_toArray] using full _ stmt (inside stmt covered)

private theorem collect_paid {p : Program q ids} {quota xs acc left}
    (done : collect p quota xs acc = .error (.compatible left)) : left ≤ quota := by
  induction xs generalizing quota acc with
  | nil => contradiction
  | cons ds xs ih =>
    rw [collect] at done
    have paid := p.run_paid quota (Rectangle.fill ids ds)
    cases got : p.run quota (Rectangle.fill ids ds) with
    | error stop =>
      rw [got] at paid done
      cases done
      exact paid
    | ok p =>
      obtain ⟨next,row⟩ := p
      rw [got] at paid done
      exact Nat.le_trans (ih done) paid

private theorem batch_paid {budget left issued}
    (done : batch q axes budget issued = .error (.compatible left)) :
    q.args.size * Rectangle.width (axes.map Axis.runs) + left ≤ budget := by
  by_cases pos : 0 < q.args.size
  · by_cases empty : axes.any (fun a => RankedRuns.size a.runs == 0)
    · simp [batch,guard,pos,empty,Pure.pure,Except.pure,Bind.bind,Except.bind,requireSome] at done
    by_cases paid : q.args.size * Rectangle.width (axes.map Axis.runs) ≤ budget
    · cases issued <;>
        simp [batch,guard,pos,empty,paid,Pure.pure,Except.pure,Bind.bind,Except.bind,requireSome] at done
      have := collect_paid done
      omega
    · simp [batch,guard,pos,empty,paid,Pure.pure,Except.pure,Bind.bind,Except.bind,requireSome] at done
  · simp [batch,guard,pos,Bind.bind,Except.bind,requireSome] at done

-- Keep unary factors whose signed residual lowers at their original
-- coordinate. Leave every other comparison for the final check.
private inductive Factor where
  | keep
  | defer (slot : Nat)
  | shared

private def factor (q : Query) (t : Atom) : Factor :=
  match ports q t with
  | [] => .keep
  | j::js =>
    if !js.all (· == j) then .shared
    else if (PolynomialFields.lowerAt q j (.bin .sub t.left t.right)).any PolynomialFields.within
      then .keep else .defer j

private def retain (fs : Array Factor) (i : Nat) :=
  match fs[i]? with
  | some .keep => true
  | _ => false

private def seeds (q : Query) (fs : Array Factor) : List Axis :=
  let g := retained q (retain fs)
  let p := partition g
  (Rectangle.coordinates [] q.args.toList).filterMap (project g p)

-- A newly projected run may be much wider than the inputs already
-- determining that field. Preserve a complete schedule before admitting
-- extra axes. An empty projected run settles the whole product.
private def choose (fs : Array Factor) (axes : List Axis) :=
  let delayed := fs.toList.filterMap fun f =>
    match f with
    | .defer j => some j
    | _ => none
  if delayed.isEmpty || axes.any (fun a => RankedRuns.size a.runs == 0) then axes else
  axes.filter fun a => !delayed.contains a.slot

-- If all available writers agree with a constant but leave the field
-- undetermined, the delayed finite axes can supply all completions.
-- Retry the whole table with the unspent balance, never a partial list.
def completeRows (q : Query) (small : List Axis) (full : List Axis := small) :=
  let first := Writers.compile q (small.map Axis.slot)
  let finish := fun n => (batch q full n (Writers.compile q (full.map Axis.slot))).toOption
  if small.length < full.length && first.isNone then finish cellLimit else
  match batch q small cellLimit first with
  | .ok out => some out
  | .error .declined => none
  | .error (.compatible left) =>
    if small.length < full.length then finish left else none

theorem completeRows_ok {small full out} (scope : q.Scoped)
    (covered : ∀ a ∈ small ++ full, Covered q g a)
    (ok : completeRows q small full = some out) :
    q.args.size * out.length ≤ cellLimit ∧
      ∀ row, row ∈ out ↔ Statement q row.toArray := by
  obtain ⟨prior,all⟩ := List.forall_mem_append.mp covered
  simp only [completeRows] at ok
  split at ok
  · exact batch_ok scope all (finished_ok.mp ok)
  split at ok
  · next rows hit =>
    cases ok
    exact batch_ok scope prior hit
  · contradiction
  · next left retry =>
    split at ok <;> try contradiction
    have := batch_paid retry
    obtain ⟨paid,valid⟩ := batch_ok scope all (finished_ok.mp ok)
    exact ⟨by omega,valid⟩

def rows (q : Query) : Option (List (List Int)) := do
  guard (q.args.size * setup q ≤ cellLimit)
  let fs := q.atoms.map (factor q)
  let all := seeds q fs
  completeRows q (choose fs all) all

theorem rows_ok {out} (scope : q.Scoped) (ok : rows q = some out) :
    q.args.size * out.length ≤ cellLimit ∧
      ∀ row, row ∈ out ↔ Statement q row.toArray := by
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ok
  let fs := q.atoms.map (factor q)
  apply completeRows_ok (g:=retained q (retain fs)) scope _ done
  intro axis found
  have inside : axis ∈ seeds q fs := by
    rcases List.mem_append.mp found with mem | mem
    · change axis ∈ choose fs (seeds q fs) at mem
      simp only [choose] at mem
      split at mem
      · exact mem
      · exact (List.mem_filter.mp mem).1
    · exact mem
  obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp inside
  exact (projected scope hit).2

-- Recover a candidate's digits by reading the original row, never
-- the grouped public key or the values of newly derived fields.
def originalDigits (ids : List Nat) (row : List Int) :=
  ids.map fun i => row[i]?.getD 0

private theorem collected_order {fuel xs acc rows} {p : Program q ids}
    (nd : ids.Nodup) (live : ∀ i ∈ ids, Live q i)
    (len : ∀ ds ∈ xs, ds.length = ids.length)
    (ok : collect p fuel xs acc = .ok rows) :
    ∃ tail, rows = acc.reverse ++ tail ∧ (tail.map (originalDigits ids)).Sublist xs := by
  induction xs generalizing fuel acc with
  | nil =>
    cases ok
    exact ⟨[],by simp,List.Sublist.refl _⟩
  | cons ds xs ih =>
    rw [collect] at ok
    obtain ⟨⟨left,row⟩,run,rest⟩ := bind_ok.mp ok
    obtain ⟨size,more⟩ := List.forall_mem_cons.mp len
    obtain ⟨tail,eq,sub⟩ := ih more rest
    cases row with
    | none => exact ⟨_,by simpa using eq,sub.cons _⟩
    | some r =>
      have same : originalDigits ids r = ds := by
        apply Eq.trans _ (Rectangle.fill_ok nd size)
        apply List.map_congr_left
        intro i mem
        simp [p.seed (live _ mem) mem run]
      exact ⟨r::tail,by simpa using eq,by simpa [same] using sub.cons₂ (originalDigits ids r)⟩

private theorem batch_order {budget issued rows} (nd : (axes.map Axis.slot).Nodup)
    (live : ∀ i ∈ axes.map Axis.slot, Live q i)
    (ok : batch q axes budget issued = .ok rows) :
    (rows.map (originalDigits (axes.map Axis.slot))).Sublist (Rectangle.keys (axes.map Axis.runs)) := by
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  dsimp only at ok
  split at ok
  · cases ok; simp
  · obtain ⟨_,_,next⟩ := bind_ok.mp ok
    obtain ⟨_,_,rest⟩ := bind_ok.mp next
    obtain ⟨p,_,rest⟩ := bind_ok.mp rest
    obtain ⟨_,eq,sub⟩ := collected_order nd live
      (fun ds mem => by simpa using Rectangle.shape mem) rest
    simpa [eq] using sub

private theorem projected_slots (scope : q.Scoped) (keep : Nat → Bool) (slots : List Nat) :
    let g := retained q keep
    ((slots.filterMap (project g (partition g))).map Axis.slot).Sublist slots := by
  induction slots with
  | nil => exact List.Sublist.refl _
  | cons i tail ih =>
    dsimp only
    cases found : project (retained q keep) (partition (retained q keep)) i with
    | none => rw [List.filterMap_cons_none found]; exact ih.cons i
    | some a =>
      rw [List.filterMap_cons_some found,List.map_cons,(projected scope found).1]
      exact ih.cons₂ i

private theorem coordinate_live (scope : q.Scoped) {i}
    (mem : i ∈ Rectangle.coordinates [] q.args.toList) : Live q i := by
  have fromSlot (seen spine) (hit : i ∈ Rectangle.pivots id seen spine) :
      ∃ a ∈ spine, a.value = none ∧ a.origin = i := by
    induction spine generalizing seen with
    | nil => contradiction
    | cons a as ih =>
      rw [Rectangle.pivots] at hit
      split at hit
      · obtain ⟨b,slot,info⟩ := ih _ hit
        exact ⟨b,List.mem_cons_of_mem _ slot,info⟩
      · next use =>
        rcases List.mem_cons.mp hit with eq|later
        · exact ⟨a,List.mem_cons_self,by simp at use; exact use.1,eq.symm⟩
        · obtain ⟨b,slot,info⟩ := ih _ later
          exact ⟨b,List.mem_cons_of_mem _ slot,info⟩
  obtain ⟨a,slot,pin,rfl⟩ := fromSlot _ _ mem
  obtain ⟨k,pos⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp slot)
  apply live_origin (i:=k) scope
  rw [origin,pos,Option.bind_some]
  change (if a.value.isSome then none else some a.origin) = _
  simp [pin]

-- The result of a retry is ordered by its own complete box. No prefix
-- from an abandoned attempt occurs in front of it.
theorem rows_order {out} (scope : q.Scoped) (ok : rows q = some out) :
    ∃ axes : List Axis, (axes.map Axis.slot).Sublist (Rectangle.coordinates [] q.args.toList) ∧
      Rectangle.Sorted (axes.map Axis.runs) ∧
      (out.map (originalDigits (axes.map Axis.slot))).Sublist (Rectangle.keys (axes.map Axis.runs)) := by
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ok
  let fs := q.atoms.map (factor q)
  let full := seeds q fs
  let small := choose fs full
  have ordered {as : List Axis} {budget issued} (subset : as.Sublist full)
      (hit : batch q as budget issued = .ok out) :
      (as.map Axis.slot).Sublist (Rectangle.coordinates [] q.args.toList) ∧
      Rectangle.Sorted (as.map Axis.runs) ∧
      (out.map (originalDigits (as.map Axis.slot))).Sublist (Rectangle.keys (as.map Axis.runs)) := by
    have pos := (subset.map Axis.slot).trans (projected_slots scope (retain fs) _)
    have unique : (Rectangle.coordinates [] q.args.toList).Nodup := by
      simpa [Rectangle.coordinates] using (Rectangle.fresh_axes id [] q.args.toList).1
    refine ⟨pos,?_,batch_order (unique.sublist pos)
      (fun _ mem => coordinate_live scope (pos.subset mem)) hit⟩
    intro runs mem
    obtain ⟨a,member,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,read⟩ := List.mem_filterMap.mp (subset.subset member)
    exact (projected scope read).2.normal
  have fewer : small.Sublist full := by
    simp only [small,choose]
    split
    · exact List.Sublist.refl _
    · exact List.filter_sublist
  change completeRows q small full = some out at done
  simp only [completeRows] at done
  split at done
  · exact ⟨_,ordered (List.Sublist.refl _) (finished_ok.mp done)⟩
  split at done
  · next rs hit => cases done; exact ⟨_,ordered fewer hit⟩
  · contradiction
  · split at done <;> try contradiction
    exact ⟨_,ordered (List.Sublist.refl _) (finished_ok.mp done)⟩

theorem rows_distinct {out} (scope : q.Scoped) (ok : rows q = some out) : out.Nodup := by
  obtain ⟨axes,_,normal,sub⟩ := rows_order scope ok
  have distinct := (Rectangle.distinct normal).sublist sub
  unfold List.Nodup at *
  rw [List.pairwise_map] at distinct
  exact distinct.imp fun neq eq => neq (congrArg _ eq)

open AnswerSupport (index preimages)

theorem private_inputs {source all d out} (parsed : Application.parse source all = some d)
    (ok : rows d.query = some out) :
    ((index d out (fun _ => true)).keys.flatMap (preimages d out)).Perm out ∧
    ∀ key, let group := preimages d out key
      (group.map fun row => (d.hidden row.toArray).toList).Nodup ∧
      ∀ row, row ∈ group ↔ d.Realizes row.toArray ∧ (d.shown row.toArray).toList = key := by
  have scope := Application.wellScoped (Application.legal parsed).2
  refine ⟨AnswerSupport.gather_preimages ..,fun key => ?_⟩
  obtain ⟨nd,mem⟩ := AnswerSupport.preimages_rows (d:=d)
    (rows_distinct scope ok) (rows_ok scope ok).2 key
  have join (row) (seen : row ∈ preimages d out key) :
      key ++ (d.hidden row.toArray).toList = row := by
    rw [←((mem row).mp seen).2,←Array.toList_append,d.rejoin,List.toList_toArray]
  constructor
  · rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nd
    intro a b left right diff eq
    exact diff ((join _ left).symm.trans ((congrArg (key ++ ·) eq).trans (join _ right)))
  · intro row
    exact (mem row).trans (and_congr_left fun _ => Application.realizes_iff parsed)

#print axioms rows_order
#print axioms rows_distinct
#print axioms private_inputs
-- At x = z = 0, y needs its own axis. Both choices of the erased
-- argument survive for each key, including those found before retry.
#guard Id.run do
  let some d := Application.parse ("p : int -> int -> int -> int -> type = x y z h => " ++
    "lt (int_mul x x) 2 & lt (int_mul y y) 2 & lt (int_mul z z) 2 & " ++
    "ne (int_mul (int_mul y y) y) 0 & not (ne (int_mul x y) z) & not (ne h 0). " ++
    "%query p _ _ _ (int_mul 0 (of_nat (1-X))).") | return false
  let some out := rows d.query | return false
  let expected := ([-1,0,1] : List Int).flatMap fun x =>
    ([-1,1] : List Int).flatMap fun y => [0,1].map fun t => [x,y,x*y,0,t]
  return out == expected && preimages d out [0,1,0,0] == [[0,1,0,0,0],[0,1,0,0,1]]

-- The last displayed slot aliases the second private input.
#guard Id.run do
  let some d := Application.parse ("p : int -> int -> int -> type = x y c => " ++
    "lt (int_mul (int_add x x) (int_add x 2)) 30 & " ++
    "not (ne (int_mul 2 x) (int_mul 3 y)). %query p (sub 1 X) (int_add Y 2) Y.")
    | return false
  let some out := rows d.query | return false
  return out.Perm [[-3,-2,-4,4,-4],[0,0,-2,1,-2]]

#print axioms completeRows_ok
#print axioms rows_ok
end No.LateChoice

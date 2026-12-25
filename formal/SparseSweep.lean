import CurrentSweep

/- Replay only the old affine prefix that feeds the changing integer
   product cuts. Operands refer to checked colors, with no ownership tags
   in the scratch array. Notes use original gate indices, so comparisons
   leave gaps even though they have no ring event. -/
namespace No.SparseSweep
open AffineTape (Def)
open ResidualSweep SlotSweep Record Wiring CurrentSweep
variable {F : Type}

abbrev Note (F : Type) := Nat × FusedSweep.Line F

-- The prefix length and write log are observations of the model. The
-- reverse computation keeps only notes, in chronological order.
structure Trace (F : Type) where
  spent : Nat
  writes : List (Write F)
  notes : List (Note F)

def changed (prev now : Values) (t : Event) :=
  t.product.any fun d => prev d.z != now d.z

def remaining (p : Plan) (prev now : List Nat) :=
  let supplied := (Boundary.mask p.slots (Boundary.definitions .opening p)).count none
  ((prev.drop supplied).zip (now.drop supplied)).countP fun pair => pair.1 != pair.2

section Replay
variable [OfNat F 0] [Add F] [Mul F] [Sub F] [DecidableEq F]

def note (u v : Nat → F) (a : Nat × Event) : Option (Note F) :=
  (a.2.product.bind (FusedSweep.record u v)).map (a.1, ·)

def load (ds : List Def) (c : Colors) (cast : Nat → F) (prev now : Values)
    (v : Nat → F) (buf : Array F) (i : Nat) : F :=
  if i ∈ ds.map Def.z then buf[c.slot i]?.getD 0
  else if prev i = now i then v i else cast (prev i)

def affine (u v : Nat → F) (d : Def) : F :=
  if u d.x = v d.x ∧ u d.y = v d.y then v d.z else d.result u

abbrev Resume (F : Type) := Nat → Array F → Trace F

def stop : Resume F := fun _ _ => ⟨0,[],[]⟩

def visit (ds : List Def) (c : Colors) (cast : Nat → F) (prev now : Values)
    (a : Nat × Event) (v : Nat → F) (next : Resume F) : Resume F
  | 0, _ => ⟨0,[],[]⟩
  | n+1, buf =>
    let u := load ds c cast prev now v buf
    let x := write c (affine u v) a
    let hit := changed prev now a.2
    let rest := next (if hit then n else n+1) (store buf x)
    let m := if hit then note u v a else none
    ⟨rest.spent + 1, x.toList ++ rest.writes, m.toList ++ rest.notes⟩

-- Both arguments are tape buffers made by checked compact reconstruction.
-- Observe the current slots immediately after each forward step.
def replay (p : Plan) (c : Colors) (cast : Nat → F) (prev now : List Nat)
    (j : Extraction.Slot) : Option (Trace F) := do
  let old ← Boundary.tapeSeed p prev
  let new ← Boundary.tapeSeed p now
  let ds := Boundary.definitions .affine p
  let es := timeline p.slots.toArray j p.gates ∅ []
  let empty := Array.replicate c.peak 0
  let observe := visit ds c cast (values old) (values new)
  let resume := run c (cast ∘ values new) observe stop empty ((indices p.gates).zip es)
  return resume (remaining p prev now) empty

end Replay

variable [Lean.Grind.Field F] [DecidableEq F]

private theorem confined {c : Colors} {cast : Nat → F} {prev now ds u v t i}
    (rule : Rule ds u v t) {w} (same : ∀ j ∈ t.reads, w j = v j) :
    visit ds c cast prev now (i,t) w = visit ds c cast prev now (i,t) v := by
  funext next n buf
  let old := fun a => load ds c cast prev now a buf
  have atRead (j) (hj : j ∈ t.reads) : old w j = old v j := by
    simp only [old,load,same j hj]
  have stored : write c (affine (old w) w) (i,t) = write c (affine (old v) v) (i,t) := by
    cases h : t.action.defn with
    | none => simp [write,h]
    | some d =>
      obtain ⟨x,y,z,_⟩ := rule.defn d h
      simp [write,h,affine,Def.result,same _ x,same _ y,same _ z,atRead _ x,atRead _ y]
  have emitted : note (old w) w (i,t) = note (old v) v (i,t) := by
    cases h : t.product with
    | none => simp [note,h]
    | some d =>
      obtain ⟨_,x,y,z,_⟩ := rule.cut d h
      simp [note,h,FusedSweep.record,same _ x,same _ y,same _ z,atRead _ x,atRead _ y,atRead _ z]
  cases n with
  | zero => rfl
  | succ n =>
    unfold old at stored emitted
    simp only [visit,stored,emitted]

-- At a fresh product the field test is both necessary and sufficient
-- for storing a line. Its operands have the order in the original gate.
theorem retained {slots j gs seen live t d} (u v : Nat → F) (i : Nat)
    (mem : t ∈ timeline slots j gs seen live) (cut : t.product = some d) :
    d.op = .mul ∧ t.action.defn = none ∧
      ((note u v (i,t)).isSome ↔ u d.z ≠ v d.z) := by
  obtain ⟨g,_,row,pre,prior,_,rfl⟩ := occurrence mem
  cases h : Boundary.select .affine slots pre g with
  | some a => simp [event,h] at cut
  | none =>
    simp [event,h] at cut
    have op := Boundary.product_op cut h
    simp [event,note,cut,FusedSweep.record,op]

private theorem observe {ds c before after t buf i} {cast : Nat → F} {prev now x y}
    (boundary : AffineTape.Boundary ds prev x) (current : AffineTape.Boundary ds now y)
    (rule : Rule ds (cast ∘ x) (cast ∘ y) t)
    (ok : reserve c (access t) after = some before)
    (valid : Valid ds c (cast ∘ x) before buf false) :
    let u := load ds c cast prev now (cast ∘ y) buf
    let v := cast ∘ y
    write c (affine u v) (i,t) = write c (fun d => cast (x d.z)) (i,t) ∧
    changed prev now t = changed x y t ∧
    (if changed prev now t then note u v (i,t) else none) = note (cast ∘ x) v (i,t) := by
  let u := load ds c cast prev now (cast ∘ y) buf
  let v := cast ∘ y
  have input (k) (bound : k ∉ ds.map Def.z) : u k = cast (x k) := by
    simp only [u,load,if_neg bound,boundary k bound,current k bound,Function.comp_apply]
    split <;> simp_all only
  have read (k) (here : k ∈ t.reads) (off : ∀ d, t.action.defn = some d → k ≠ d.z) :
      u k = cast (x k) := by
    by_cases aff : k ∈ ds.map Def.z
    · have ready := (frame (i:=i) rule ok valid (cast ∘ x) (by simp)).1 k here (.inr aff) off
      simp [u,load,aff,show buf[c.slot k]? = _ from ready,-List.mem_map]
    exact input k aff
  constructor
  · cases h : t.action.defn with
    | none => simp [write,h]
    | some d =>
      obtain ⟨hx,hy,_,dx,dy,old,latest⟩ := rule.defn d h
      have rx := read _ hx (by simp [h,dx])
      have ry := read _ hy (by simp [h,dy])
      have result : affine u v d = cast (x d.z) := by
        unfold affine
        rw [rx,ry]
        change _ = (cast ∘ x) d.z
        rw [old]
        split
        · rename_i same
          change (cast ∘ y) d.z = _
          rw [latest]
          simp [Def.result,show cast (x d.x) = cast (y d.x) from same.1,
            show cast (x d.y) = cast (y d.y) from same.2]
        · simp [Def.result,rx,ry]
      simp [write,h,show affine (load ds c cast prev now (cast ∘ y) buf) (cast ∘ y) d = _ from result]
  · cases h : t.product with
    | none => simp [note,changed,h]
    | some d =>
      obtain ⟨none,hx,hy,_,hz⟩ := rule.cut d h
      have rx := read _ hx (by simp [none])
      have ry := read _ hy (by simp [none])
      have rz := input _ hz
      have same : FusedSweep.record u v d = FusedSweep.record (cast ∘ x) v d := by
        simp [FusedSweep.record,rx,ry,rz]
      by_cases eq : x d.z = y d.z
      · simp [changed,note,h,← boundary d.z hz,← current d.z hz,FusedSweep.record,eq]
      · simp [changed,note,h,← boundary d.z hz,← current d.z hz,eq,
          show FusedSweep.record (load ds c cast prev now (cast ∘ y) buf) (cast ∘ y) d = _ from same,v]

-- spent is the least number of ring events after which there are no
-- changed integer products left. An integer change can still project to
-- the same field value, in which case no reverse note survives.
def Correct (c : Colors) (cast : Nat → F) (x y : Values) (ids : List Nat) (es : List Event)
    (a : Trace F) :=
  (∀ n, a.spent ≤ n ↔ (es.drop n).countP (changed x y) = 0) ∧
  a.writes = ((ids.zip es).take a.spent).filterMap (write c (fun d => cast (x d.z))) ∧
  a.notes = (ids.zip es).filterMap (note (cast ∘ x) (cast ∘ y))

private theorem quiet {x y es} (cast : Nat → F) (ids : List Nat)
    (empty : List.countP (changed x y) es = 0) :
    (ids.zip es).filterMap (note (cast ∘ x) (cast ∘ y)) = [] := by
  induction es generalizing ids with
  | nil => simp
  | cons t es ih =>
    cases ids with
    | nil => rfl
    | cons i ids =>
      obtain ⟨same,rest⟩ := List.forall_mem_cons.mp (List.countP_eq_zero.mp empty)
      have no : note (cast ∘ x) (cast ∘ y) (i,t) = none := by
        cases h : t.product with
        | none => simp [note,h]
        | some d =>
          simp [changed,h] at same
          simp [note,h,FusedSweep.record,same]
      rw [List.zip_cons_cons,List.filterMap_cons,no]
      exact ih ids (List.countP_eq_zero.mpr rest)

private theorem history {ds c before buf} {cast : Nat → F} {prev now x y es ids}
    (boundary : AffineTape.Boundary ds prev x) (current : AffineTape.Boundary ds now y)
    (laws : ∀ t ∈ es, Rule ds (cast ∘ x) (cast ∘ y) t)
    (safe : validate c (es.map access) = some before)
    (valid : Valid ds c (cast ∘ x) before buf false)
    (len : List.length ids = es.length) :
    Correct c cast x y ids es
      (((ids.zip es).foldr (fun a => visit ds c cast prev now a (cast ∘ y)) stop)
        (es.countP (changed x y)) buf) := by
  induction es generalizing ids before buf with
  | nil => simp [Correct,stop]
  | cons t es ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      rw [List.length_cons,List.length_cons,Nat.succ.injEq] at len
      cases count : List.countP (changed x y) (t :: es) with
      | zero =>
        rw [List.zip_cons_cons,List.foldr_cons,visit]
        refine ⟨fun n => ?_,by simp,?_⟩
        · exact iff_of_true (Nat.zero_le _) (List.countP_eq_zero.mpr fun d hd =>
            List.countP_eq_zero.mp count d ((List.drop_sublist n _).subset hd))
        · exact (quiet cast (i::ids) count).symm
      | succ n =>
        obtain ⟨first,later⟩ := List.forall_mem_cons.mp laws
        rw [List.map_cons,validate,List.foldrM_cons] at safe
        obtain ⟨after,tail,ok⟩ := Option.bind_eq_some_iff.mp safe
        obtain ⟨value,hit,stored⟩ := observe (i:=i) boundary current first ok valid
        have nextBuf := (frame (i:=i) first ok valid (cast ∘ x) (by simp)).2.1
        simp only [stage,Bool.false_eq_true,if_false] at nextBuf
        obtain ⟨stop,writes,notes⟩ := ih later tail nextBuf len
        simp only [Function.comp_apply] at stop writes notes
        have next : (if changed prev now t then n else n+1) = es.countP (changed x y) := by
          rw [hit]
          rw [List.countP_cons] at count
          cases h : changed x y t <;> simp [h] at count ⊢ <;> omega
        unfold Correct
        rw [List.zip_cons_cons,List.foldr_cons,visit]
        dsimp only
        rw [value,next,stored]
        constructor
        · rintro (_|k)
          · simp [count]
          · rw [List.drop_succ_cons,Nat.succ_le_succ_iff,stop]
        constructor
        · rw [writes,List.take_succ_cons,List.filterMap_cons]
          cases write c (fun d => cast (x d.z)) (i,t) <;> rfl
        · rw [notes,List.filterMap_cons]
          cases note (cast ∘ x) (cast ∘ y) (i,t) <;> rfl

-- No old affine value is supplied to replay. tapeSeed gives only
-- literals, supplied words, and the product suffix. Agreement with
-- the two checked records follows from their respective fills.
theorem prefix_replay {p c q left right xs ys} (e : Air.Encoding F q)
    (safe : SlotSweep.check p c = true)
    (old : prepare p left = some xs) (new : prepare p right = some ys)
    (ok₀ : Record.check p left = true) (ok₁ : Record.check p right = true)
    (j : Extraction.Slot) :
    let prev := Boundary.tapeInputs p (Boundary.pack p xs) xs
    let now := Boundary.tapeInputs p (Boundary.pack p ys) ys
    ∃ a, replay p c e.cast prev now j = some a ∧
      Correct c e.cast (values xs) (values ys) (indices p.gates)
        (timeline p.slots.toArray j p.gates ∅ []) a := by
  obtain ⟨tx,init₀,agree₀,hx,lim⟩ := inputs old ok₀
  obtain ⟨ty,init₁,agree₁,hy,_⟩ := inputs new ok₁
  have ax := (prepare_iff.mp old).1.width
  have ay := (prepare_iff.mp new).1.width
  have n := Boundary.changed_count ax ay j
  simp only [Boundary.pack_length ax,Boundary.pack_length ay] at n
  obtain ⟨o,ok,empty⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp safe).2
  rw [← uniform _ _ _ _ j] at ok
  have laws := rules (j:=j) e lim hx hy
  have same := run_eq (ids:=indices p.gates) (input:=e.cast ∘ values ty)
    laws ok (initial ok empty _ _ true) (fun i hi => congrArg e.cast (agree₁ i hi).symm)
    (visit _ c e.cast (values tx) (values ty)) stop (fun _ _ h _ eq => confined h eq)
  simp only [replay,init₀,init₁,bind,Option.bind,Option.pure_def,remaining,n,same]
  exact ⟨_,rfl,history agree₀ agree₁ laws ok (initial ok empty _ _ false) (positions ..).1⟩

-- Consume the latest record only at its own occurrence. Earlier notes
-- remain pending while we cross any number of ordinary rows.
def pop (i : Nat) : List (Note F) → Option (FusedSweep.Line F) × List (Note F)
  | [] => (none,[])
  | (k,m) :: ms => if i = k then (some m,ms) else (none,(k,m)::ms)

def reverse (c : Colors) (mode : Mode) (width : Nat) (v : Nat → F)
    (rows : List (Nat × Event × F)) (stack : List (Note F)) :=
  rows.foldr (fun (i,t) (s,ms) =>
    let (m,tail) := pop i ms
    let pass := Pass.fused mode v (fun _ => m)
    (place c (access t.1) (pass.apply width t) s,tail))
    (⟨0, Array.replicate c.peak 0⟩,stack)

def indexed (lines : Def → Option (FusedSweep.Line F)) (a : Nat × Event) : Option (Note F) :=
  (a.2.product.bind lines).map (a.1, ·)

omit [Lean.Grind.Field F] [DecidableEq F] in
private theorem pop_here (lines : Def → Option (FusedSweep.Line F)) (i : Nat) (t : Event) {prior : List (Note F)}
    (earlier : ∀ m ∈ prior, m.1 < i) :
    pop i ((indexed lines (i,t)).toList ++ prior) =
      (t.product.bind lines,prior) := by
  unfold indexed
  cases h : t.product.bind lines with
  | some m => simp [pop]
  | none =>
    cases prior with
    | nil => simp [pop]
    | cons m ms =>
      have ne := Nat.ne_of_gt (earlier m List.mem_cons_self)
      simp [pop,ne]

omit [DecidableEq F] in
private theorem apply_here (c : Colors) (mode : Mode) (width : Nat) (v : Nat → F) (lines : Def → Option (FusedSweep.Line F))
    (t : Event × F) (s : SlotSweep.State F) :
    let m := t.1.product.bind lines
    place c (access t.1) ((Pass.fused mode v (fun _ => m)).apply width t) s =
      place c (access t.1) ((Pass.fused mode v lines).apply width t) s := by
  cases h : t.1.product <;> simp [place,Pass.apply,FusedSweep.apply,FusedSweep.insert,h]

omit [DecidableEq F] in
theorem consume (c : Colors) (mode : Mode) (width : Nat) (v : Nat → F) (lines : Def → Option (FusedSweep.Line F))
    {ids : List Nat} {ts : List (Event × F)} {prior : List (Note F)}
    (len : ids.length = ts.length) (order : ids.Pairwise (· < ·))
    (early : ∀ i ∈ ids, ∀ m ∈ prior, m.1 < i) :
    let emitted := (ids.zip (ts.map Prod.fst)).filterMap (indexed lines)
    reverse c mode width v (ids.zip ts) (emitted.reverse ++ prior) =
      (physical c (.fused mode v lines) width ts,prior) := by
  induction ts generalizing ids prior with
  | nil => simp [reverse,physical]
  | cons t ts ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨lt,rest⟩ := List.pairwise_cons.mp order
      obtain ⟨earlier,later⟩ := List.forall_mem_cons.mp early
      let m := indexed lines (i,t.1)
      have new : ∀ j ∈ ids, ∀ n ∈ m.toList ++ prior, n.1 < j := by
        intro j hj n hn
        rcases List.mem_append.mp hn with here|old
        · have hit := Option.mem_toList.mp here
          obtain ⟨line,_,rfl⟩ := Option.map_eq_some_iff.mp hit
          exact lt _ hj
        exact later _ hj _ old
      have tail := ih (by simpa using len) rest new
      have map : ((i::ids).zip ((t::ts).map Prod.fst)).filterMap (indexed lines) =
          m.toList ++ (ids.zip (ts.map Prod.fst)).filterMap (indexed lines) := by
        rw [List.map_cons,List.zip_cons_cons,List.filterMap_cons]
        unfold m
        cases indexed lines (i,t.1) <;> rfl
      have rev : m.toList.reverse = m.toList := by cases m <;> rfl
      dsimp only
      rw [map,List.reverse_append,rev,List.append_assoc,List.zip_cons_cons]
      unfold reverse physical at tail ⊢
      rw [List.foldr_cons,tail,List.foldr_cons]
      dsimp only
      rw [pop_here lines i t.1 earlier,apply_here]

-- A single change log serves all five columns. Only the choice of
-- sources and weights depends on the requested column or layout.
omit [Lean.Grind.Field F] [DecidableEq F] in
theorem shared_lines (lines : Def → Option (FusedSweep.Line F)) (slots j gs seen live ids) :
    (List.zip ids (timeline slots j gs seen live)).filterMap (indexed lines) =
    (List.zip ids (timeline slots .x gs seen live)).filterMap (indexed lines) := by
  induction gs generalizing ids seen live with
  | nil => rfl
  | cons g gs ih =>
    rw [timeline,timeline]
    cases h : layout g with
    | none => exact ih ..
    | some row =>
      cases ids with
      | nil => rfl
      | cons i ids =>
        simp only [List.zip_cons_cons,List.filterMap_cons,ih]
        rfl

theorem cursor (c : Colors) (mode : Mode) (width : Nat) (u v : Nat → F)
    {ids : List Nat} {ts : List (Event × F)} {prior : List (Note F)}
    (len : ids.length = ts.length) (order : ids.Pairwise (· < ·))
    (early : ∀ i ∈ ids, ∀ m ∈ prior, m.1 < i) :
    let emitted := (ids.zip (ts.map Prod.fst)).filterMap (note u v)
    reverse c mode width v (ids.zip ts) (emitted.reverse ++ prior) =
      (physical c (.fused mode v (FusedSweep.record u v)) width ts,prior) := by
  exact consume c mode width v (FusedSweep.record u v) len order early

theorem checked {p c q scratch prev now xs ys} (e : Air.Encoding F q)
    (safe : SlotSweep.check p c = true)
    (exactOk : ExactSweep.validate p scratch = true)
    (prior : ExactSweep.replayExact p scratch prev = some xs)
    (current : ExactSweep.replayExact p scratch now = some ys) :
    let ids := indices p.gates
    let es := fun j => timeline p.slots.toArray j p.gates ∅ []
    let v := e.cast ∘ values ys
    ∃ a, replay p c e.cast (Boundary.tapeInputs p prev xs) (Boundary.tapeInputs p now ys) .x =
        some a ∧ Correct c e.cast (values xs) (values ys) ids (es .x) a ∧
      ∀ mode j ws ts, FusedSweep.pair mode (es j) ws = some ts →
        let done := reverse c mode p.slots.length v (ids.zip ts) a.notes.reverse
        done.2 = [] ∧ done.1.data = Array.replicate c.peak 0 ∧
          done.1.bias = FusedSweep.direct mode p j v ws := by
  obtain ⟨_,decoded₀,old,ok₀⟩ := (ExactSweep.replay_iff exactOk).mp prior
  obtain ⟨_,decoded₁,new,ok₁⟩ := (ExactSweep.replay_iff exactOk).mp current
  rw [(Boundary.unique_payload old ok₀ _).mp decoded₀,
      (Boundary.unique_payload new ok₁ _).mp decoded₁]
  obtain ⟨a,hit,correct⟩ := prefix_replay e safe old new ok₀ ok₁ .x
  refine ⟨a,hit,correct,?_⟩
  intro mode j ws ts pairs
  dsimp only at pairs
  obtain ⟨len,order,_⟩ := positions p.slots.toArray j p.gates ∅ [] 0
  have eq := FusedSweep.paired pairs
  rw [← eq,List.length_map] at len
  have done := cursor c mode p.slots.length (e.cast ∘ values xs) (e.cast ∘ values ys)
    (prior := []) len order (by simp)
  dsimp only at done ⊢
  have tagged (u v : Nat → F) : note u v = indexed (FusedSweep.record u v) := rfl
  rw [eq,tagged,shared_lines,List.append_nil,← tagged,← correct.2.2] at done
  rw [done]
  exact ⟨rfl,SlotSweep.fused_value mode e safe old new ok₀ ok₁ pairs⟩

#print axioms retained
#print axioms prefix_replay
#print axioms consume
#print axioms cursor
#print axioms checked
end No.SparseSweep

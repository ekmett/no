import SlotSweep
import ChangeCount
import ExactSweep

/- Replay only the old affine prefix that feeds the changing integer
   product cuts. Operands refer to checked colors, with no ownership tags
   in the scratch array. Notes use original gate indices, so comparisons
   leave gaps even though they have no ring event. -/
namespace No.SparseSweep
open AffineTape ResidualSweep SlotSweep Record Wiring
variable {F : Type}

abbrev Note (F : Type) := Nat × FusedSweep.Line F
abbrev Write (F : Type) := Nat × Nat × F

-- The prefix length and write log are observations of the model. The
-- reverse computation keeps only notes, in chronological order.
structure Trace (F : Type) where
  spent : Nat
  writes : List (Write F)
  notes : List (Note F)

def indices (gs : List Gate) (start := 0) :=
  (gs.zipIdx start).filterMap fun (g,i) => (layout g).map fun _ => i

private theorem positions (slots j gs seen live start) :
    (indices gs start).length = (timeline slots j gs seen live).length ∧
    (indices gs start).Pairwise (· < ·) ∧ ∀ i ∈ indices gs start, start ≤ i := by
  induction gs generalizing seen live start with
  | nil => simp [indices,timeline]
  | cons g gs ih =>
    rw [timeline,indices,List.zipIdx_cons,List.filterMap_cons]
    dsimp only
    cases h : layout g with
    | none =>
      obtain ⟨l,s,lo⟩ := ih (seen.insertMany g.reads) live (start+1)
      exact ⟨l,s,fun i hi => Nat.le_of_succ_le (lo i hi)⟩
    | some r =>
      obtain ⟨l,s,lo⟩ := ih (seen.insertMany g.reads) (g.reads ++ live) (start+1)
      exact ⟨congrArg Nat.succ l,List.pairwise_cons.mpr ⟨lo,s⟩,List.forall_mem_cons.mpr
        ⟨Nat.le_refl _,fun i hi => Nat.le_of_succ_le (lo i hi)⟩⟩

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
    (buf : Array F) (i : Nat) : F :=
  if i ∈ ds.map Def.z then buf[c.slot i]?.getD 0
  else if prev i = now i then cast (now i) else cast (prev i)

def affine (u v : Nat → F) (d : Def) : F :=
  if u d.x = v d.x ∧ u d.y = v d.y then v d.z else d.result u

def write (c : Colors) (value : Def → F) (a : Nat × Event) : Option (Write F) :=
  a.2.action.defn.map fun d => (a.1,c.slot d.z,value d)

def store (buf : Array F) (x : Option (Write F)) :=
  match x with
  | some (_,k,z) => buf.setIfInBounds k z
  | none => buf

def walk (ds : List Def) (c : Colors) (cast : Nat → F) (prev now : Values) :
    Nat → Array F → List (Nat × Event) → Trace F
  | 0, _, _ | _, _, [] => ⟨0,[],[]⟩
  | n+1, buf, a :: as =>
    let u := load ds c cast prev now buf
    let v := cast ∘ now
    let x := write c (affine u v) a
    let hit := changed prev now a.2
    let rest := walk ds c cast prev now (if hit then n else n+1) (store buf x) as
    let m := if hit then note u v a else none
    ⟨rest.spent + 1, x.toList ++ rest.writes, m.toList ++ rest.notes⟩

-- Both arguments are tape buffers made by checked compact reconstruction.
-- The current assignment is reconstructed independently of the old prefix.
def replay (p : Plan) (c : Colors) (cast : Nat → F) (prev now : List Nat)
    (j : Extraction.Slot) : Option (Trace F) := do
  let old ← Boundary.tapeSeed p prev
  let new ← Boundary.tapeSeed p now
  let ds := Boundary.definitions .affine p
  let es := timeline p.slots.toArray j p.gates ∅ []
  return walk ds c cast (values old) (AffineTape.replay ds (values new))
    (remaining p prev now) (Array.replicate c.peak 0) ((indices p.gates).zip es)

end Replay

-- Only an owned affine address is promised by scratch. In particular
-- equal colors outside a common live range impose no constraint.
private structure Valid (ds : List Def) (c : Colors) (u : Nat → F) (o : Owners)
    (buf : Array F) : Prop where
  size : buf.size = o.size
  live : ∀ i ∈ ds.map Def.z, o[c.slot i]? = some (some i) → buf[c.slot i]? = some (u i)

private structure Rule [Add F] [Mul F] (ds : List Def) (u v : Nat → F) (t : Event) : Prop where
  valid : t.action.Valid ds
  defn : ∀ d, t.action.defn = some d →
    d.x ∈ t.reads ∧ d.y ∈ t.reads ∧ d.z ∈ t.reads ∧ d.x ≠ d.z ∧ d.y ≠ d.z ∧
      u d.z = d.result u ∧ v d.z = d.result v
  cut : ∀ d, t.product = some d →
    t.action.defn = none ∧ d.x ∈ t.reads ∧ d.y ∈ t.reads ∧ d.z ∉ ds.map Def.z

private theorem open_slot [Add F] [Mul F] {ds u v t i} (rule : Rule (F := F) ds u v t)
    (aff : i ∈ ds.map Def.z) (ne : ∀ d, t.action.defn = some d → i ≠ d.z) :
    (access t).close i = false := by
  have unretired : t.action.retire i = false :=
    Bool.eq_false_iff.mpr fun hit => rule.valid.2 _ hit aff
  cases defn : t.action.defn with
  | none => simp [access,unretired,defn]
  | some d => simp [access,unretired,defn,Ne.symm (ne d defn)]

private theorem preserve [Add F] [Mul F] {ds u v c t before after buf i}
    (rule : Rule (F := F) ds u v t) (ok : reserve c (access t) after = some before)
    (valid : Valid ds c u before buf) :
    Valid ds c u after (store buf (write c (fun d => u d.z) (i,t))) := by
  obtain ⟨size,scope,retained⟩ := SlotSweep.forward ok
  have width := valid.size.trans size
  cases defn : t.action.defn with
  | none =>
    refine ⟨by simpa [store,write,defn] using width,?_⟩
    intro j hj owner
    have kept := retained j (open_slot rule hj (by simp [defn])) (.inr owner)
    simpa [store,write,defn] using valid.live j hj kept
  | some d =>
    obtain ⟨bound,apart⟩ := scope d.z (rule.defn d defn).2.2.1
    refine ⟨by simp [write,store,defn,width],?_⟩
    intro j hj owner
    simp only [write,defn,Option.map_some,store,Array.getElem?_setIfInBounds]
    split
    · rename_i eq
      obtain rfl := apart j (.inr owner) eq
      simp [width,bound]
    · rename_i miss
      exact valid.live j hj (retained j (open_slot rule hj (by
        simp [defn]; exact fun h => miss (congrArg c.slot h.symm))) (.inr owner))

private theorem occurrence {slots j gs seen live t}
    (mem : t ∈ timeline slots j gs seen live) :
    ∃ g ∈ gs, ∃ row pre prior,
      t = event j g row (Boundary.select .affine slots pre g)
        (Boundary.select .opening slots pre g) prior := by
  induction gs generalizing seen live with
  | nil => contradiction
  | cons g gs ih =>
    rw [timeline] at mem
    cases h : layout g with
    | none =>
      rw [h] at mem
      obtain ⟨a,m,eq⟩ := ih mem
      exact ⟨a,List.mem_cons_of_mem _ m,eq⟩
    | some r =>
      rw [h] at mem
      rcases List.mem_cons.mp mem with here|later
      · exact ⟨g,List.mem_cons_self,r,seen,live,here⟩
      obtain ⟨a,m,eq⟩ := ih later
      exact ⟨a,List.mem_cons_of_mem _ m,eq⟩

variable [Lean.Grind.Field F]

private theorem rules {p : Plan} {x y j q} (e : Air.Encoding F q)
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length)
    (old : Accept p.gates x) (now : Accept p.gates y) :
    ∀ t ∈ timeline p.slots.toArray j p.gates ∅ [],
      Rule (Boundary.definitions .affine p) (e.cast ∘ x) (e.cast ∘ y) t := by
  intro t mem
  obtain ⟨g,m,row,pre,prior,rfl⟩ := occurrence mem
  refine ⟨valid_action scope mem,?_,?_⟩
  · intro d hit
    change Boundary.select .affine p.slots.toArray pre g = some d at hit
    have gate := (Boundary.selected hit).1
    obtain ⟨hx,hy,hz⟩ := operands gate
    have value (w) (yes : Accept p.gates w) :
        e.cast (w d.z) = d.result (e.cast ∘ w) := by
      rw [(d.holds _).mp (yes _ (gate ▸ m))]
      cases op : d.op <;> simp [Def.result,op,e.add,e.mul]
    simp [Boundary.select,guard,Option.bind_eq_some_iff] at hit
    exact ⟨hx,hy,hz,hit.2.2.2.1,hit.2.2.2.2,value _ old,value _ now⟩
  · intro d hit
    obtain ⟨hx,hy,_⟩ := operands (FusedSweep.origin hit)
    refine ⟨?_,hx,hy,Boundary.product_not_affine mem hit⟩
    cases pick : Boundary.select .affine p.slots.toArray pre g <;> simp [event,pick] at hit ⊢

variable [DecidableEq F]

-- At a fresh product the field test is both necessary and sufficient
-- for storing a line. Its operands have the order in the original gate.
theorem retained {slots j gs seen live t d} (u v : Nat → F) (i : Nat)
    (mem : t ∈ timeline slots j gs seen live) (cut : t.product = some d) :
    d.op = .mul ∧ t.action.defn = none ∧
      ((note u v (i,t)).isSome ↔ u d.z ≠ v d.z) := by
  obtain ⟨g,_,row,pre,prior,rfl⟩ := occurrence mem
  cases h : Boundary.select .affine slots pre g with
  | some a => simp [event,h] at cut
  | none =>
    simp [event,h] at cut
    have op := Boundary.product_op cut h
    simp [event,note,cut,FusedSweep.record,op]

private theorem observe {ds c before after t buf i} {cast : Nat → F} {prev x y}
    (boundary : AffineTape.Boundary ds prev x)
    (rule : Rule ds (cast ∘ x) (cast ∘ y) t)
    (ok : reserve c (access t) after = some before)
    (valid : Valid ds c (cast ∘ x) before buf) :
    let u := load ds c cast prev y buf
    let v := cast ∘ y
    write c (affine u v) (i,t) = write c (fun d => cast (x d.z)) (i,t) ∧
    changed prev y t = changed x y t ∧
    (if changed prev y t then note u v (i,t) else none) = note (cast ∘ x) v (i,t) := by
  let u := load ds c cast prev y buf
  let v := cast ∘ y
  have input (k) (bound : k ∉ ds.map Def.z) : u k = cast (x k) := by
    simp only [u,load,if_neg bound,boundary k bound]
    split <;> simp_all only
  have read (k) (here : k ∈ t.reads) (off : ∀ d, t.action.defn = some d → k ≠ d.z) :
      u k = cast (x k) := by
    by_cases aff : k ∈ ds.map Def.z
    · have owner := (SlotSweep.forward ok).2.2 k (open_slot rule aff off) (.inl here)
      simp [u,load,aff,valid.live k aff owner,-List.mem_map]
    exact input k aff
  constructor
  · cases h : t.action.defn with
    | none => simp [write,h]
    | some d =>
      obtain ⟨hx,hy,_,dx,dy,old,now⟩ := rule.defn d h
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
          rw [now]
          simp [Def.result,show cast (x d.x) = cast (y d.x) from same.1,
            show cast (x d.y) = cast (y d.y) from same.2]
        · simp [Def.result,rx,ry]
      simp [write,h,show affine (load ds c cast prev y buf) (cast ∘ y) d = _ from result]
  · cases h : t.product with
    | none => simp [note,changed,h]
    | some d =>
      obtain ⟨none,hx,hy,hz⟩ := rule.cut d h
      have rx := read _ hx (by simp [none])
      have ry := read _ hy (by simp [none])
      have rz := input _ hz
      have same : FusedSweep.record u v d = FusedSweep.record (cast ∘ x) v d := by
        simp [FusedSweep.record,rx,ry,rz]
      by_cases eq : x d.z = y d.z
      · simp [changed,note,h,← boundary d.z hz,FusedSweep.record,eq]
      · simp [changed,note,h,← boundary d.z hz,eq,
          show FusedSweep.record (load ds c cast prev y buf) (cast ∘ y) d = _ from same,v]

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

private theorem history {ds c before buf} {cast : Nat → F} {prev x y es ids}
    (boundary : AffineTape.Boundary ds prev x)
    (laws : ∀ t ∈ es, Rule ds (cast ∘ x) (cast ∘ y) t)
    (safe : validate c (es.map access) = some before)
    (valid : Valid ds c (cast ∘ x) before buf)
    (len : List.length ids = es.length) :
    Correct c cast x y ids es
      (walk ds c cast prev y (es.countP (changed x y)) buf (ids.zip es)) := by
  induction es generalizing ids before buf with
  | nil => simp [Correct,walk]
  | cons t es ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      rw [List.length_cons,List.length_cons,Nat.succ.injEq] at len
      cases count : List.countP (changed x y) (t :: es) with
      | zero =>
        refine ⟨fun n => ?_,by simp [walk],?_⟩
        · exact iff_of_true (Nat.zero_le _) (List.countP_eq_zero.mpr fun d hd =>
            List.countP_eq_zero.mp count d ((List.drop_sublist n _).subset hd))
        · exact (quiet cast (i::ids) count).symm
      | succ n =>
        obtain ⟨first,later⟩ := List.forall_mem_cons.mp laws
        rw [List.map_cons,validate,List.foldrM_cons] at safe
        obtain ⟨after,tail,ok⟩ := Option.bind_eq_some_iff.mp safe
        obtain ⟨value,hit,stored⟩ := observe (i:=i) boundary first ok valid
        obtain ⟨stop,writes,notes⟩ := ih later tail (preserve (i:=i) first ok valid) len
        simp only [Function.comp_apply] at stop writes notes
        have next : (if changed prev y t then n else n+1) = es.countP (changed x y) := by
          rw [hit]
          rw [List.countP_cons] at count
          cases h : changed x y t <;> simp [h] at count ⊢ <;> omega
        unfold Correct
        rw [List.zip_cons_cons,walk]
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
  obtain ⟨bx,scope⟩ := prepare_iff.mp old
  obtain ⟨by',_⟩ := prepare_iff.mp new
  obtain ⟨_,x,_,hx⟩ := check_iff.mp ok₀
  obtain ⟨_,y,_,hy⟩ := check_iff.mp ok₁
  rw [← bx.unique x] at hx
  rw [← by'.unique y] at hy
  obtain ⟨tx,init₀,agree₀⟩ := Boundary.seed_exists .affine bx
  obtain ⟨ty,init₁,agree₁⟩ := Boundary.seed_exists .affine by'
  have current := (AffineTape.replay_iff (Boundary.ordered .affine p) (values ty) (values ys)).mp
    ⟨agree₁,fun g mem => hy g (Boundary.included .affine p g mem)⟩
  have n := Boundary.changed_count bx.width by'.width j
  simp only [Boundary.pack_length bx.width,Boundary.pack_length by'.width] at n
  obtain ⟨o,ok,empty⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp safe).2
  rw [← uniform _ _ _ _ j] at ok
  have initial : Valid (Boundary.definitions .affine p) c (e.cast ∘ values xs) o
      (Array.replicate c.peak 0) := by
    refine ⟨by simp [owner_size ok],?_⟩
    intro i _ owned
    obtain ⟨bound,hit⟩ := Array.getElem?_eq_some_iff.mp owned
    have free := Array.all_eq_true.mp empty _ bound
    simp [hit] at free
  have lim : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length := by
    rw [← bx.width]
    exact scope.2
  simp only [replay,Boundary.tape_fill bx.width,Boundary.tape_fill by'.width,
    fill_iff.mpr init₀,fill_iff.mpr init₁,bind,Option.bind,Option.pure_def,
    ← current,remaining,n]
  exact ⟨_,rfl,history agree₀ (rules e lim hx hy) ok initial (positions ..).1⟩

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

private theorem pop_here (u v : Nat → F) (i : Nat) (t : Event) {prior : List (Note F)}
    (earlier : ∀ m ∈ prior, m.1 < i) :
    pop i ((note u v (i,t)).toList ++ prior) =
      (t.product.bind (FusedSweep.record u v),prior) := by
  unfold note
  cases h : t.product.bind (FusedSweep.record u v) with
  | some m => simp [pop]
  | none =>
    cases prior with
    | nil => simp [pop]
    | cons m ms =>
      have ne := Nat.ne_of_gt (earlier m List.mem_cons_self)
      simp [pop,ne]

private theorem apply_here (c : Colors) (mode : Mode) (width : Nat) (u v : Nat → F)
    (t : Event × F) (s : SlotSweep.State F) :
    let m := t.1.product.bind (FusedSweep.record u v)
    place c (access t.1) ((Pass.fused mode v (fun _ => m)).apply width t) s =
      place c (access t.1) ((Pass.fused mode v (FusedSweep.record u v)).apply width t) s := by
  cases h : t.1.product <;> simp [place,Pass.apply,FusedSweep.apply,FusedSweep.insert,h]

theorem cursor (c : Colors) (mode : Mode) (width : Nat) (u v : Nat → F)
    {ids : List Nat} {ts : List (Event × F)} {prior : List (Note F)}
    (len : ids.length = ts.length) (order : ids.Pairwise (· < ·))
    (early : ∀ i ∈ ids, ∀ m ∈ prior, m.1 < i) :
    let emitted := (ids.zip (ts.map Prod.fst)).filterMap (note u v)
    reverse c mode width v (ids.zip ts) (emitted.reverse ++ prior) =
      (physical c (.fused mode v (FusedSweep.record u v)) width ts,prior) := by
  induction ts generalizing ids prior with
  | nil => simp [reverse,physical]
  | cons t ts ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨lt,rest⟩ := List.pairwise_cons.mp order
      obtain ⟨earlier,later⟩ := List.forall_mem_cons.mp early
      let m := note u v (i,t.1)
      have new : ∀ j ∈ ids, ∀ n ∈ m.toList ++ prior, n.1 < j := by
        intro j hj n hn
        rcases List.mem_append.mp hn with here|old
        · have hit := Option.mem_toList.mp here
          obtain ⟨line,_,rfl⟩ := Option.map_eq_some_iff.mp hit
          exact lt _ hj
        exact later _ hj _ old
      have tail := ih (by simpa using len) rest new
      have map : ((i::ids).zip ((t::ts).map Prod.fst)).filterMap (note u v) =
          m.toList ++ (ids.zip (ts.map Prod.fst)).filterMap (note u v) := by
        rw [List.map_cons,List.zip_cons_cons,List.filterMap_cons]
        unfold m
        cases note u v (i,t.1) <;> rfl
      have rev : m.toList.reverse = m.toList := by cases m <;> rfl
      dsimp only
      rw [map,List.reverse_append,rev,List.append_assoc,List.zip_cons_cons]
      unfold reverse physical at tail ⊢
      rw [List.foldr_cons,tail,List.foldr_cons]
      dsimp only
      rw [pop_here u v i t.1 earlier,apply_here]

-- A single change log serves all five columns. Only the choice of
-- sources and weights depends on the requested column or layout.
private theorem shared (u v : Nat → F) (slots j gs seen live ids) :
    (List.zip ids (timeline slots j gs seen live)).filterMap (note u v) =
    (List.zip ids (timeline slots .x gs seen live)).filterMap (note u v) := by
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
  rw [eq,shared,List.append_nil,← correct.2.2] at done
  rw [done]
  exact ⟨rfl,SlotSweep.fused_value mode e safe old new ok₀ ok₁ pairs⟩

#print axioms retained
#print axioms prefix_replay
#print axioms cursor
#print axioms checked
end No.SparseSweep

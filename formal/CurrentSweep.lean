import SlotSweep
import ChangeCount
import ExactSweep

/- The forward cache uses the same colors and first reads as the
   backwards pass. At each step, project new compact inputs, compute
   the affine destination (if any), then expose the row's live slots.
   This includes affine rows omitted from the residual table. -/
namespace No.CurrentSweep
open AffineTape ResidualSweep SlotSweep Record Wiring
variable {F : Type}

abbrev Write (F : Type) := Nat × Nat × F

def indices (gs : List Gate) (start := 0) :=
  (gs.zipIdx start).filterMap fun (g,i) => (layout g).map fun _ => i

theorem positions (slots j gs seen live start) :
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

def write (c : Colors) (value : Def → F) (a : Nat × Event) : Option (Write F) :=
  a.2.action.defn.map fun d => (a.1,c.slot d.z,value d)

def store (buf : Array F) (x : Option (Write F)) :=
  match x with
  | some (_,k,z) => buf.setIfInBounds k z
  | none => buf

def projection : Mode → Event → Option Source
  | .expanded, t => some t.full
  | .residual, t => t.seed

structure Rule [Add F] [Mul F] (ds : List Def) (u v : Nat → F) (t : Event) : Prop where
  valid : t.action.Valid ds
  retire : ∀ i, t.action.retire i → i ∈ t.reads
  wire : ∀ m i, projection m t = some (.wire i) → i ∈ t.reads
  defn : ∀ d, t.action.defn = some d →
    d.x ∈ t.reads ∧ d.y ∈ t.reads ∧ d.z ∈ t.reads ∧ d.x ≠ d.z ∧ d.y ≠ d.z ∧
      u d.z = d.result u ∧ v d.z = d.result v
  cut : ∀ d, t.product = some d →
    t.action.defn = none ∧ d.x ∈ t.reads ∧ d.y ∈ t.reads ∧ d.z ∈ t.reads ∧ d.z ∉ ds.map Def.z

theorem occurrence {slots j gs seen live t}
    (mem : t ∈ timeline slots j gs seen live) :
    ∃ g ∈ gs, ∃ row pre prior, layout g = some row ∧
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
      · exact ⟨g,List.mem_cons_self,r,seen,live,h,here⟩
      obtain ⟨a,m,eq⟩ := ih later
      exact ⟨a,List.mem_cons_of_mem _ m,eq⟩

section
variable [Lean.Grind.Field F]

theorem rules {p : Plan} {x y j q} (e : Air.Encoding F q)
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length)
    (old : Accept p.gates x) (now : Accept p.gates y) :
    ∀ t ∈ timeline p.slots.toArray j p.gates ∅ [],
      Rule (Boundary.definitions .affine p) (e.cast ∘ x) (e.cast ∘ y) t := by
  intro t mem
  obtain ⟨g,m,row,pre,prior,layoutOk,rfl⟩ := occurrence mem
  refine ⟨valid_action scope mem,by simp [event]; grind,?_,?_,?_⟩
  · intro mode i hit
    apply operand j layoutOk
    cases mode <;> cases a : Boundary.select .affine p.slots.toArray pre g <;>
      simp [event,projection,a] at hit <;> exact hit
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
    obtain ⟨hx,hy,hz⟩ := operands (FusedSweep.origin hit)
    refine ⟨?_,hx,hy,hz,Boundary.product_not_affine mem hit⟩
    cases pick : Boundary.select .affine p.slots.toArray pre g <;> simp [event,pick] at hit ⊢

end

-- The current buffer tracks all owned slots. The smaller historical
-- obligation tracks only affine destinations. A single row transfer
-- covers both using the same ownership witness.
def Tracked (ds : List Def) (full : Bool) (i : Nat) := full ∨ i ∈ ds.map Def.z

structure Valid (ds : List Def) (c : Colors) (u : Nat → F) (o : Owners)
    (buf : Array F) (full : Bool) : Prop where
  size : buf.size = o.size
  live : ∀ i, Tracked ds full i → o[c.slot i]? = some (some i) → buf[c.slot i]? = some (u i)

def stage (c : Colors) (t : Event) (full : Bool) (input : Nat → F) (buf : Array F) :=
  if full then prefill c (access t) t.action.retire input buf else buf

def read [OfNat F 0] (c : Colors) (buf : Array F) (i : Nat) := buf[c.slot i]?.getD 0

def advance [OfNat F 0] [Add F] [Mul F] (c : Colors) (input : Nat → F)
    (buf : Array F) (a : Nat × Event) :=
  let base := stage c a.2 true input buf
  store base (write c (fun d => d.result (read c base)) a)

theorem initial [OfNat F 0] {c o es} (ok : validate c es = some o)
    (empty : o.all Option.isNone = true) (ds : List Def) (u : Nat → F) (full : Bool) :
    Valid ds c u o (Array.replicate c.peak 0) full := by
  refine ⟨by simp [owner_size ok],?_⟩
  intro i _ owned
  obtain ⟨bound,hit⟩ := Array.getElem?_eq_some_iff.mp owned
  have free := Array.all_eq_true.mp empty _ bound
  simp [hit] at free

section Transfer
variable [Add F] [Mul F]

theorem frame {ds u v c t before after buf full i}
    (rule : Rule (F := F) ds u v t) (ok : reserve c (access t) after = some before)
    (valid : Valid ds c u before buf full)
    (input : Nat → F) (compact : ∀ j, j ∉ ds.map Def.z → input j = u j) :
    let base := stage c t full input buf
    let out := store base (write c (fun d => u d.z) (i,t))
    (∀ j ∈ t.reads, Tracked ds full j → (∀ d, t.action.defn = some d → j ≠ d.z) →
      base[c.slot j]? = some (u j)) ∧ Valid ds c u after out full ∧
      ∀ j ∈ t.reads, Tracked ds full j → out[c.slot j]? = some (u j) := by
  obtain ⟨size,scope,retained⟩ := SlotSweep.forward ok
  let base := stage c t full input buf
  let keep := fun j => j ∈ t.reads ∨ after[c.slot j]? = some (some j)
  have width : base.size = after.size := by
    cases full
    · exact valid.size.trans size
    · exact (prefill_eq ok valid.size t.action.retire input).1
  have seeded (j) (hj : keep j) (watch : Tracked ds full j)
      (off : ∀ d, t.action.defn = some d → j ≠ d.z) : base[c.slot j]? = some (u j) := by
    have prior (quiet : t.action.retire j = false) : buf[c.slot j]? = some (u j) := by
      apply valid.live j watch
      apply retained j _ hj
      cases defn : t.action.defn with
      | none => simp [access,quiet,defn]
      | some d => simp [access,quiet,defn,Ne.symm (off d defn)]
    cases full with
    | false =>
      exact prior (Bool.eq_false_iff.mpr fun hit => rule.valid.2 _ hit (watch.resolve_left (by decide)))
    | true =>
      rw [show base = prefill c (access t) t.action.retire input buf from rfl,
        (prefill_eq ok valid.size t.action.retire input).2 _ hj]
      split
      · rename_i fresh
        rw [compact _ (rule.valid.2 _ fresh.2)]
      · rename_i stale
        apply prior
        apply Bool.eq_false_iff.mpr
        intro hit
        exact stale ⟨rule.retire j hit,hit⟩
  let out := store base (write c (fun d => u d.z) (i,t))
  have correct (j) (hj : keep j) (tracked : Tracked ds full j) :
      out[c.slot j]? = some (u j) := by
    cases defn : t.action.defn with
    | none => simpa [out,store,write,defn] using seeded j hj tracked (by simp [defn])
    | some d =>
      obtain ⟨bound,apart⟩ := scope d.z (rule.defn d defn).2.2.1
      simp only [out,write,defn,Option.map_some,store,Array.getElem?_setIfInBounds]
      split
      · rename_i eq
        obtain rfl := apart j hj eq
        simp [width,bound]
      · rename_i miss
        exact seeded j hj tracked (by simp [defn]; exact fun h => miss (congrArg c.slot h.symm))
  refine ⟨fun j hj => seeded j (.inl hj),⟨?_,fun j h own => correct j (.inr own) h⟩,
    fun j hj => correct j (.inl hj)⟩
  change out.size = _
  cases defn : t.action.defn <;> simp [out,write,store,defn,width]

end Transfer

variable [OfNat F 0] [Add F] [Mul F]

theorem advance_eq {ds u v c t before after buf i} {input : Nat → F}
    (rule : Rule ds u v t) (ok : reserve c (access t) after = some before)
    (valid : Valid ds c v before buf true)
    (compact : ∀ j, j ∉ ds.map Def.z → input j = v j) :
    let out := advance c input buf (i,t)
    Valid ds c v after out true ∧ ∀ j ∈ t.reads, read c out j = v j := by
  have flipped : Rule ds v u t := by
    refine ⟨rule.valid,rule.retire,rule.wire,?_,rule.cut⟩
    intro d hit
    obtain ⟨x,y,z,a,b,left,right⟩ := rule.defn d hit
    exact ⟨x,y,z,a,b,right,left⟩
  obtain ⟨ready,next,known⟩ := frame (i:=i) flipped ok valid input compact
  let base := stage c t true input buf
  have value : write c (fun d => d.result (read c base)) (i,t) =
      write c (fun d => v d.z) (i,t) := by
    cases h : t.action.defn with
    | none => simp [write,h]
    | some d =>
      obtain ⟨x,y,_,a,b,_,eq⟩ := rule.defn d h
      have hx := ready _ x (.inl rfl) (by simp [h,a])
      have hy := ready _ y (.inl rfl) (by simp [h,b])
      have same : d.result (read c base) = v d.z := by
        rw [eq]
        simp [Def.result,read,base,hx,hy]
      simp [write,h,same]
  change Valid _ _ _ _ (store base _) true ∧ _
  simp only [advance]
  rw [show write c (fun d => d.result (read c (stage c t true input buf))) _ = _ from value]
  exact ⟨next,fun j hj => by simp [read,known j hj (.inl rfl)]⟩

-- A right fold lets an observer request another row with updated
-- state or ignore the suffix. Values are local to the current step.
def run (c : Colors) (input : Nat → F) (observe : Nat × Event → (Nat → F) → α → α)
    (finish : α) : Array F → List (Nat × Event) → α
  | _, [] => finish
  | buf, a::as =>
    let next := advance c input buf a
    observe a (read c next) (run c input observe finish next as)

theorem run_eq {ds u v c before buf es ids} {input : Nat → F}
    (laws : ∀ t ∈ es, Rule ds u v t)
    (safe : validate c (es.map access) = some before)
    (valid : Valid ds c v before buf true)
    (compact : ∀ j, j ∉ ds.map Def.z → input j = v j)
    (observe : Nat × Event → (Nat → F) → α → α) (finish : α)
    (scope : ∀ i t, Rule ds u v t → ∀ w, (∀ j ∈ t.reads, w j = v j) →
      observe (i,t) w = observe (i,t) v) :
    run c input observe finish buf (List.zip ids es) =
      (ids.zip es).foldr (fun t => observe t v) finish := by
  induction es generalizing ids before buf with
  | nil => simp [run]
  | cons t es ih =>
    cases ids with
    | nil => rfl
    | cons i ids =>
      obtain ⟨first,later⟩ := List.forall_mem_cons.mp laws
      rw [List.map_cons,validate,List.foldrM_cons] at safe
      obtain ⟨after,tail,ok⟩ := Option.bind_eq_some_iff.mp safe
      obtain ⟨next,known⟩ := advance_eq (i:=i) first ok valid compact
      rw [List.zip_cons_cons,run,List.foldr_cons,scope i t first _ known,ih later tail next]

def reads (a : Nat × Event) (v : Nat → F) (rest : List (Nat × List F)) :=
  (a.1,a.2.reads.map v)::rest

def fold (p : Plan) (c : Colors) (cast : Nat → F) (data : List Nat) (j : Extraction.Slot)
    (emit : Nat × Event → (Nat → F) → α → α) (finish : α) : Option α := do
  let now ← Boundary.tapeSeed p data
  let es := timeline p.slots.toArray j p.gates ∅ []
  return run c (cast ∘ values now) emit finish (Array.replicate c.peak 0) ((indices p.gates).zip es)

theorem inputs {p xs full} (ready : Record.prepare p full = some xs)
    (valid : Record.check p full = true) :
    ∃ seed, Boundary.tapeSeed p (Boundary.tapeInputs p (Boundary.pack p xs) xs) = some seed ∧
      AffineTape.Boundary (Boundary.definitions .affine p) (values seed) (values xs) ∧
      Accept p.gates (values xs) ∧ (∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) := by
  obtain ⟨bx,scope⟩ := prepare_iff.mp ready
  obtain ⟨_,y,_,hy⟩ := check_iff.mp valid
  rw [← bx.unique y] at hy
  obtain ⟨seed,init,agree⟩ := Boundary.seed_exists .affine bx
  refine ⟨seed,?_,agree,hy,?_⟩
  · rw [Boundary.tape_fill bx.width,fill_iff]
    exact init
  · rw [← bx.width]
    exact scope.2

variable {K : Type} [Lean.Grind.Field K]

-- Lift a local row consumer through both the compact and field schedules.
theorem fold_eq {p c scratch data xs q} (e : Air.Encoding K q)
    (safe : SlotSweep.check p c = true) (exactOk : ExactSweep.validate p scratch = true)
    (ok : ExactSweep.replayExact p scratch data = some xs) (j : Extraction.Slot)
    (emit : Nat × Event → (Nat → K) → α → α) (finish : α)
    (scope : ∀ i t, Rule (Boundary.definitions .affine p)
        (e.cast ∘ values xs) (e.cast ∘ values xs) t →
      ∀ w, (∀ k ∈ t.reads, w k = e.cast (values xs k)) →
        emit (i,t) w = emit (i,t) (e.cast ∘ values xs)) :
    let es := timeline p.slots.toArray j p.gates ∅ []
    fold p c e.cast (Boundary.tapeInputs p data xs) j emit finish =
      some (((indices p.gates).zip es).foldr (fun a => emit a (e.cast ∘ values xs)) finish) := by
  obtain ⟨_,decoded,ready,valid⟩ := (ExactSweep.replay_iff exactOk).mp ok
  obtain ⟨seed,start,base,accepted,lim⟩ := inputs ready valid
  obtain ⟨o,check,empty⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp safe).2
  rw [← uniform _ _ _ _ j] at check
  rw [(Boundary.unique_payload ready valid data).mp decoded]
  simp only [fold,start,bind,Option.bind,Option.pure_def]
  exact congrArg some (run_eq (rules e lim accepted accepted) check (initial check empty _ _ true)
    (fun i hi => congrArg e.cast (base i hi).symm) emit finish scope)

theorem captured {p c scratch data xs q} (e : Air.Encoding K q)
    (safe : SlotSweep.check p c = true) (exactOk : ExactSweep.validate p scratch = true)
    (ok : ExactSweep.replayExact p scratch data = some xs) :
    let es := timeline p.slots.toArray .x p.gates ∅ []
    fold p c e.cast (Boundary.tapeInputs p data xs) .x reads [] =
      some (((indices p.gates).zip es).map fun (i,t) => (i,t.reads.map (e.cast ∘ values xs))) := by
  rw [fold_eq e safe exactOk ok _ _ _ (by
    intro i t _ v same
    funext rest
    simp [reads,List.map_congr_left same,Function.comp_def])]
  dsimp only
  generalize (indices p.gates).zip _ = rows
  induction rows with
  | nil => rfl
  | cons a as ih => simp [reads] at ih ⊢; exact ih

def emit (mode : Mode) (a : Nat × Event) (v : Nat → K) (rest : List K) :=
  match projection mode a.2 with
  | some s => Wiring.read v s :: rest
  | none => rest

theorem columns {p c scratch data xs q} (e : Air.Encoding K q)
    (safe : SlotSweep.check p c = true) (exactOk : ExactSweep.validate p scratch = true)
    (ok : ExactSweep.replayExact p scratch data = some xs) (mode : Mode) (j : Extraction.Slot) :
    let gs := if mode = .expanded then p.gates else Boundary.residuals p
    fold p c e.cast (Boundary.tapeInputs p data xs) j (emit mode) [] =
      some (((gs.filterMap layout).map (column j)).map (Wiring.read (e.cast ∘ values xs))) := by
  rw [fold_eq e safe exactOk ok _ _ _ (by
    intro i t rule v same
    funext rest
    unfold emit
    cases h : projection mode t with
    | none => rfl
    | some s =>
      cases s with
      | wire k => simp [Wiring.read,same k (rule.wire _ _ h)]
      | _ => rfl)]
  let es := timeline p.slots.toArray j p.gates ∅ []
  let ids := indices p.gates
  have len : ids.length = es.length := (positions ..).1
  have project : es.filterMap (projection mode) =
      (((if mode = Mode.expanded then p.gates else Boundary.residuals p).filterMap layout).map
        (column j)) := by
    cases mode with
    | expanded =>
      rw [if_pos rfl,← full_columns p.slots.toArray j p.gates ∅ []]
      change es.filterMap (fun t => some t.full) = es.map Event.full
      simp
    | residual => exact seeds _ _ _ _ _
  dsimp only
  rw [← project]
  change some ((ids.zip es).foldr _ _) = _
  clear project
  clear_value ids es
  induction es generalizing ids with
  | nil => simp
  | cons t ts ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      have eq := Option.some.inj (ih ids (by simpa using len))
      cases h : projection mode t <;>
        simp only [List.zip_cons_cons,List.foldr_cons,eq,List.filterMap_cons,h,emit,List.map_cons]

#print axioms frame
#print axioms advance_eq
#print axioms run_eq
#print axioms captured
#print axioms columns
end No.CurrentSweep

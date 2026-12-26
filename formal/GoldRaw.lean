import GoldOrigin
import NativeIdeal

/- Compile an arbitrary finite, adaptive byte observer to a stream
   cache. Nothing about a typed verifier role is assumed at the
   first exposure. The observer still sees its exact requested widths. -/
namespace No.GoldRaw
open Classical GoldJournal GoldReferences GoldWatch
open NativeCalls (Entry Program Request)
open NativeJoint (Engine stream)
open NativeRaw (Support)
open NativeWorld (Tape hashes pool xof)
open GoldProtocol (Mode)
open Encoding (Bytes)
open MerklePrefix (Event)

variable {A : Type} {m : Mode} {P : Record.Plan} {ω : Tape}
  {q : Request} {used support : Support} {cache : Reply}
  {obs : Program A} {D : Nat}

abbrev Key := Engine × Bytes

def key (q : Request) : Key := (q.engine,q.input)
def read (r : Reply) (q : Request) := r q.engine q.input q.width

noncomputable def insert (cache : Reply) (k : Key) (a : Reply) : Reply :=
  fun g m n => if (g,m) = k then a g m n else cache g m n

def Kept (ω : Tape) (used : Support) (cache : Reply) :=
  ∀ g msg, (g,msg) ∈ used → ∀ n, cache g msg n = stream (hashes ω) g msg n

def empty : Reply := fun _ _ _ => []

noncomputable def group (m : Mode) (P : Record.Plan) (q : Request) : GoldTyped.Request m P :=
  .observeOnly [key q]

noncomputable def normalize (m : Mode) (P : Record.Plan) (files : A → List Bytes) :
    Program A → Support → Reply → GoldTyped.Plan m P
  | .done x,_,_ => .send (files x)
  | .ask q next,used,cache =>
    if key q ∈ used then
      normalize m P files (next (read cache q)) used cache
    else
      .issue (group m P q) [] fun a =>
        normalize m P files (next (read a q)) (key q :: used) (insert cache (key q) a)

noncomputable def openAt (ω : Tape) (q : Request) := observe hashes [key q] ω

theorem opening (ω : Tape) (q : Request) :
    read (openAt ω q) q = q.answer (hashes ω) := by
  simp [read,openAt,observe,key,Request.answer]

theorem Kept.add (saved : Kept ω used cache) (q : Request) :
    Kept ω (key q :: used) (insert cache (key q) (openAt ω q)) := by
  intro g msg mem n
  unfold insert
  split
  · rename_i eq
    exact if_pos (show (g,msg) ∈ [key q] by simp [eq])
  · rename_i ne
    exact saved _ _ ((List.mem_cons.mp mem).resolve_left ne) n

theorem Kept.read_eq (saved : Kept ω used cache) (mem : key q ∈ used) :
    read cache q = q.answer (hashes ω) := saved _ _ mem _

variable (m : Mode) (P : Record.Plan) (files : A → List Bytes)

theorem offers (saved : Kept ω used cache) :
    GoldTyped.offers ω (normalize m P files obs used cache) = files (obs.value (hashes ω)) := by
  induction obs generalizing used cache with
  | done => rfl
  | ask q next ih =>
    rw [normalize]
    split
    · rename_i old
      rw [saved.read_eq old]
      exact ih _ saved
    · change GoldTyped.offers ω (normalize m P files (next (read (openAt ω q) q)) _
        (insert cache (key q) (openAt ω q))) = _
      rw [opening]
      exact ih _ (saved.add q)

theorem ready (saved : Kept ω used cache)
    (included : ∀ e ∈ (obs.run (hashes ω)).1, key e.query ∈ support)
    (limit : (obs.run (hashes ω)).1.length ≤ D) :
    Raw 0 support ω (normalize m P files obs used cache) used D 0 [] := by
  induction obs generalizing used cache D with
  | done => trivial
  | ask q next ih =>
    let a := q.answer (hashes ω)
    have len : ((next a).run (hashes ω)).1.length < D := limit
    have own : key q ∈ support := included _ List.mem_cons_self
    have rest : ∀ e ∈ ((next a).run (hashes ω)).1, key e.query ∈ support :=
      fun e h => included e (List.mem_cons_of_mem _ h)
    rw [normalize]
    split
    · rename_i old
      rw [saved.read_eq old]
      exact ih a saved rest (Nat.le_of_lt len)
    · rename_i new
      have one : prefixes [key q] ≤ 1 := by unfold key; cases q.engine <;> simp [prefixes]
      refine ⟨?_,?_,?_,Nat.le_trans one (by omega),trivial,List.Perm.refl [],?_⟩
      · exact fun _ h => (List.mem_singleton.mp h).symm ▸ own
      · intro k hit
        rwa [List.mem_singleton.mp hit]
      · simp [group,GoldTyped.inputs]
      · change Raw 0 support ω (normalize m P files (next (read (openAt ω q) q)) _
          (insert cache (key q) (openAt ω q))) _ (D-prefixes [key q]) 0 []
        rw [opening]
        exact ih a (saved.add q) rest (by omega)

theorem no_roots (saved : Kept ω used cache) :
    chargedRoots (normalize m P files obs used cache) [] ω = 0 := by
  induction obs generalizing used cache with
  | done => rfl
  | ask q next ih =>
    rw [normalize]
    split
    · exact ih _ saved
    · rw [chargedRoots,GoldPolicy.script,GoldRegistry.registered,List.map_cons,List.sum_cons,
        show (GoldTyped.roots (group m P q)).length = 0 from rfl,Nat.zero_add]
      exact ih (read (openAt ω q) q) (saved.add q)

-- For a narrow call the observer is given only the requested
-- prefix. The internal journal reserves the first 32 bytes.
def wide (q : Request) : Request := {q with width := max 32 q.width}

def expand (hash : NativeFri.Suite) (e : Entry) : Entry :=
  ⟨wide e.query,(wide e.query).answer hash⟩

def widen : Program A → Program A
  | .done x => .done x
  | .ask q next => .ask (wide q) fun bs => widen (next (bs.take q.width))

theorem preserve (hash : NativeFri.Suite) (law : NativeJoint.Xof hash) (obs : Program A) :
    (widen obs).run hash = ((obs.run hash).1.map (expand hash), (obs.run hash).2) := by
  induction obs with
  | done => rfl
  | ask q next ih =>
    have agree : ((wide q).answer hash).take q.width = q.answer hash :=
      law.coherent _ _ _ _ (Nat.le_max_right ..)
    rw [widen,Program.run,Program.run,agree,ih]
    rfl

noncomputable def record (e : Entry) (tree : Tree) : Tree :=
  match e.query.engine with
  | .blake => .digest e.query.input (NativeMerkle.pin (e.reply.take 32)) ::
      ((watch e.query.input).map Event.declare ++ tree)
  | .shake => tree

noncomputable def ledger : List Entry → Support → Tree → Tree
  | [],_,tree => tree
  | e::es,used,tree =>
    if key e.query ∈ used then ledger es used tree
    else ledger es (key e.query :: used) (record e tree)

variable {tree : Tree}

theorem record_eq (q : Request) (tree : Tree) (ω : Tape) :
    record (expand (hashes ω) ⟨q,q.answer (hashes ω)⟩) tree =
      prepare watch ω (group m P q) tree := by
  obtain ⟨g,msg,width⟩ := q
  have keep := (xof ω).coherent g msg 32 _ (Nat.le_max_left 32 width)
  cases g with
  | shake => simp [record,expand,wide,prepare,group,GoldTyped.inputs,pins,GoldTyped.roots,
      references,key,extend]
  | blake =>
    simp only [record,expand,wide,Request.answer,keep]
    simp [prepare,group,GoldTyped.inputs,pins,GoldTyped.roots,references,key,extend,
      observe,NativeJoint.stream]

theorem recorded (saved : Kept ω used cache) :
    history watch ω (normalize m P files obs used cache) [] tree =
      ledger ((obs.run (hashes ω)).1.map (expand (hashes ω))) used tree := by
  induction obs generalizing tree used cache with
  | done => rfl
  | ask q next ih =>
    rw [normalize,Program.run]
    dsimp only [List.map_cons]
    rw [ledger]
    change _ = if key q ∈ used then _ else _
    split
    · rename_i old
      rw [saved.read_eq old]
      exact ih _ saved
    · rw [step,record_eq m P]
      simp only [GoldTyped.inputs,group]
      have hit : read (observe hashes [key q] ω) q = q.answer (hashes ω) := opening ω q
      rw [hit]
      exact ih _ (saved.add q)

def Asked (es : List Entry) (k : Key) :=
  ∃ e ∈ es, key e.query = k

theorem first {before after : List Entry} {e : Entry} (saved : Kept ω used cache)
    (cut : (obs.run (hashes ω)).1 = before ++ e :: after)
    (fresh : key e.query ∉ used) (new : ¬Asked before (key e.query)) :
    (group m P e.query,ledger (before.map (expand (hashes ω))) used tree) ∈
      issues watch ω (normalize m P files obs used cache) tree := by
  induction obs generalizing tree before used cache with
  | done => simp [Program.run] at cut
  | ask q next ih =>
    cases before with
    | nil =>
      obtain he := (List.cons.inj cut).1
      subst e
      rw [normalize,if_neg fresh]
      exact List.mem_cons_self
    | cons f fs =>
      obtain ⟨rfl,more⟩ := List.cons.inj cut
      have ne : key e.query ≠ key q := fun eq => new ⟨_,List.mem_cons_self,eq.symm⟩
      have tail : ¬Asked fs (key e.query) := fun ⟨v,hit,eq⟩ =>
        new ⟨v,List.mem_cons_of_mem _ hit,eq⟩
      rw [normalize,List.map_cons,ledger]
      change (_,if key q ∈ used then _ else _) ∈ _
      split
      · rename_i old
        rw [saved.read_eq old]
        exact ih _ saved more fresh tail
      · rw [record_eq m P,issues]
        apply List.mem_cons_of_mem
        change _ ∈ issues watch ω (normalize m P files (next (read (openAt ω q) q)) _
          (insert cache (key q) (openAt ω q))) _
        rw [opening]
        exact ih _ (saved.add q) more (by simp [ne,fresh]) tail

private theorem grows (entries : List Entry) (used : Support) (tree : Tree) :
    tree ⊆ ledger entries used tree := by
  induction entries generalizing used tree with
  | nil => exact List.Subset.refl _
  | cons e es ih =>
    rw [ledger]
    split
    · apply ih
    intro event hit
    apply ih
    unfold record
    cases e.query.engine <;> simp [hit]

theorem digest {es : List Entry} {b : Bytes} (asked : Asked es (.blake,b))
    (new : (.blake,b) ∉ used) :
    Event.digest b (NativeJoint.digest xof b ω) ∈
      ledger (es.map (expand (hashes ω))) used tree := by
  induction es generalizing used tree with
  | nil => simp [Asked] at asked
  | cons e es ih =>
    obtain ⟨q,v⟩ := e
    rw [List.map_cons,ledger]
    change _ ∈ if key q ∈ used then _ else _
    by_cases same : key q = (.blake,b)
    · rw [if_neg (show key q ∉ used by rw [same]; exact new)]
      apply grows
      obtain ⟨g,x,width⟩ := q
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      have keep := (xof ω).coherent .blake x 32 _ (Nat.le_max_left 32 width)
      simp only [record,expand,wide,Request.answer,keep]
      have len : ((hashes ω).b3 x 32).length = 32 := (xof ω).size .blake _ _
      simp [NativeJoint.stream,NativeMerkle.pin,len,NativeJoint.digest,NativeMerkle.digest]
    · obtain ⟨a,hit,k⟩ := asked
      have old : Asked es (.blake,b) :=
        ⟨a,(List.mem_cons.mp hit).resolve_left fun eq => same (by subst a; exact k),k⟩
      split
      · exact ih old new
      · exact ih old (fun hit => (List.mem_cons.mp hit).elim (Ne.symm same) new)

variable {m : Mode} {P : Record.Plan} {source : String} {fuel : Nat}
    {proof : Bytes} {v : GoldLink.View}

-- These are only raw input occurrences, in any order and at any
-- width. No prefix ordering, semantic query or root equality is
-- supplied here.
def Wrappers (m : Mode) (P : Record.Plan) (source : String) (ω : Tape)
    (v : GoldLink.View) (es : List Entry) :=
  (∀ r ∈ GoldOuterReplay.calls (NativeJoint.proper xof ω) m P source v,
    Asked es (.blake,r.bytes)) ∧
  Asked es (.blake,GoldMix.seed v.run.late.context v.keys ++ "fri".toUTF8.data.toList)

theorem logged {es : List Entry} (seen : Wrappers m P source ω v es) :
    GoldPriorBytes.Logged (NativeJoint.proper xof ω) m P source v
      (ledger (es.map (expand (hashes ω))) [] []) := by
  constructor
  · intro e mem
    obtain ⟨r,hit,rfl⟩ := List.mem_map.mp mem
    exact digest (seen.1 r hit) (by simp)
  · let msg := GoldMix.seed v.run.late.context v.keys ++ "fri".toUTF8.data.toList
    have eq : GoldEarlyRole.digest (hashes ω) v.run.late.context v.keys =
        NativeJoint.digest xof msg ω := by
      have len : ((hashes ω).b3 msg 32).length = 32 := (xof ω).size .blake _ _
      change NativeMerkle.pin ((hashes ω).b3 msg 32) = _
      simp [NativeMerkle.pin,len,NativeJoint.digest,NativeMerkle.digest]
    unfold GoldEarlyRole.Published
    rw [eq]
    exact digest seen.2 (by simp)

def Correct (m : Mode) (P : Record.Plan) (ω : Tape) (es : List Entry) :=
  ∀ (source : String) fuel proof v, ∀ parsed : TextRecord.decodePlan source = some P,
    ∀ read : GoldLink.Decoded (hashes ω) fuel m source proof v,
    Wrappers m P source ω v es →
    ∀ id ∈ GoldZero.requests parsed read, ∀ (before : List Entry) (e : Entry) after,
      es = before ++ e::after → ¬Asked before (key e.query) → e.query.engine = .blake →
      key e.query ∈ GoldTyped.inputs id →
      GoldOrigin.resolve (ledger (before.map (expand (hashes ω))) [] []) e.query.input =
        some (GoldOrigin.frame m v)

-- Use the finite manifest chosen before the experiment. It covers
-- every actual message on every branch and every requested width.
noncomputable def tapes (obs : Program A) :=
  NativeIdeal.tapes obs 256

variable {Q : Nat}

-- The same argument covers postselection of the plan and profile.
-- A single monitor suffices because the scanner uses only raw bytes.
theorem supported (obs : Program A) (budget : NativeIdeal.Budget obs Q)
    {horizon : Nat} (room : 256 ≤ horizon)
    (included : ∀ hash, NativeJoint.Xof hash →
      ∀ e ∈ (obs.run hash).1, key e.query ∈ support) :
    2^256 * Distance.count (pool support horizon) (fun ω => ¬∀ m P, Correct m P ω (obs.run (hashes ω)).1) ≤
      (Q*(5*Q) + 3*(Q*(Q-1)/2)) * (pool support horizon).length := by
  let dummy : Record.Plan := ⟨1,[],[]⟩
  let cmd := normalize .plain dummy (fun _ => []) obs [] empty
  have saved (ω) : Kept ω [] empty := by simp [Kept]
  have fits (ω) (_ : ω ∈ pool support horizon) : Raw 0 support ω cmd [] Q 0 [] :=
    ready .plain dummy _ (saved ω)
      (included _ (xof ω)) (budget _ (xof ω))
  have none (ω) (hit : ω ∈ pool support horizon) : cost watch ω cmd ≤ 5*Q := by
    have le := cost_bound watch (fun b => (reserved b).1) (fits ω hit)
    change _ ≤ chargedRoots cmd [] ω + _ at le
    rwa [show chargedRoots cmd [] ω = 0 from no_roots _ _ _ (saved ω),Nat.zero_add] at le
  have danger := unavailable watch (horizon:=horizon) (by omega) room fits none
  simp only [Nat.zero_add] at danger
  apply Nat.le_trans _ danger
  apply Nat.mul_le_mul_left
  apply Distance.mono
  intro ω _ bad ok
  apply bad
  intro m P src fuel proof v parsed read seen id request before e after cut new blake input
  have firstRead := first (tree:=[]) .plain dummy (fun _ => []) (saved ω) cut (by simp) new
  have calls := logged seen
  rw [← recorded (tree:=[]) .plain dummy (fun _ => []) (saved ω)] at calls
  have eq : key e.query = (.blake,e.query.input) := Prod.ext blake rfl
  rw [eq] at input
  exact GoldOrigin.from_prefix _ parsed read calls request input
    (ok _ _ firstRead e.query.input
      (show (.blake,e.query.input) ∈ [key e.query] from List.mem_singleton.mpr eq.symm))

theorem all_origins (obs : Program A) (budget : NativeIdeal.Budget obs Q) :
    2^256 * Distance.count (tapes obs) (fun ω => ¬∀ m P, Correct m P ω (obs.run (hashes ω)).1) ≤
      (Q*(5*Q) + 3*(Q*(Q-1)/2)) * (tapes obs).length :=
  supported obs budget (Nat.le_max_left ..)
    (fun hash valid e mem => (((NativeManifest.plan obs).covered.2 hash valid).2 e mem).1)

theorem every_program (obs : Program A) :
    let world := tapes obs
    let calls := (NativeManifest.plan obs).queries
    0 < world.length ∧
      (∀ ω, (widen obs).run (hashes ω) =
        ((obs.run (hashes ω)).1.map (expand (hashes ω)),obs.value (hashes ω))) ∧
      2^256 * Distance.count world (fun ω => ¬∀ m P, Correct m P ω (obs.run (hashes ω)).1) ≤
        (calls*(5*calls) + 3*(calls*(calls-1)/2)) * world.length :=
  ⟨NativeIdeal.live obs 256,fun ω => preserve _ (xof ω) obs,
    all_origins obs (NativeIdeal.automatic obs)⟩

#print axioms offers
#print axioms ready
#print axioms preserve
#print axioms recorded
#print axioms first
#print axioms logged
#print axioms supported
#print axioms all_origins
#print axioms every_program
end No.GoldRaw

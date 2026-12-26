import GoldCell

/- A conservative monitor for arbitrary adaptive byte programs.
   Reserve every 32-byte window before the first digest on its
   BLAKE3 stream. The program still receives its requested widths. -/
namespace No.GoldRawWindows
open Encoding (Bytes)
open NativeRaw (Support)
open NativeWorld (Tape hashes pool xof)
open NativeCalls (Program Request Entry)
open GoldJournal (Tree Reply)
open GoldPublication (windows)
open GoldRaw (Key key Asked)
open MerklePrefix (Event Pin)
noncomputable section

private def visit (ω : Tape) (tree : Tree) : Key → Tree
  | (.shake,_) => tree
  | (.blake,b) =>
    .digest b (NativeJoint.digest xof b ω) :: ((windows b).map Event.declare ++ tree)

private def log (ω : Tape) : List Entry → Support → Tree → Tree
  | [], _, tree => tree
  | e::es, used, tree =>
    let k := key e.query
    if k ∈ used then log ω es used tree
    else log ω es (k::used) (visit ω tree k)

def history (ω : Tape) (es : List Entry) := log ω es [] []

variable {A : Type} {prog : Program A} {x y ω : Tape}
    {es pre : List Entry} {tree : Tree} {used group : Support} {b : Bytes}

private theorem later (ω : Tape) (es : List Entry) (used : Support) (tree : Tree) :
    ∃ tail, log ω es used tree = tail ++ tree := by
  induction es generalizing used tree with
  | nil => exact ⟨[],rfl⟩
  | cons e es ih =>
    rw [log]
    split
    · exact ih _ _
    · obtain ⟨tail,hit⟩ := ih (key e.query :: used) (visit ω tree (key e.query))
      rw [hit]
      unfold key
      cases e.query.engine with
      | shake => exact ⟨tail,rfl⟩
      | blake =>
        exact ⟨tail ++ (.digest e.query.input (NativeJoint.digest xof e.query.input ω) ::
          (windows e.query.input).map Event.declare),by simp [visit]⟩

private theorem push (ω : Tape) (es : List Entry) (used : Support) (tree : Tree)
    (seen : Asked es (.blake,b)) (new : (.blake,b) ∉ used) :
    Event.digest b (NativeJoint.digest xof b ω) ∈ log ω es used tree := by
  induction es generalizing used tree with
  | nil => simp [Asked] at seen
  | cons e es ih =>
    rw [log]
    by_cases here : key e.query = (.blake,b)
    · rw [here,if_neg new]
      obtain ⟨_,eq⟩ := later ω es ((.blake,b)::used) (visit ω tree (.blake,b))
      rw [eq]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨q,mem,matchKey⟩ := seen
    have tail : Asked es (.blake,b) :=
      ⟨q,(List.mem_cons.mp mem).resolve_left (by rintro rfl; contradiction),matchKey⟩
    split
    · exact ih _ _ tail new
    · exact ih _ _ tail (by simp [Ne.symm here,new])

theorem digest (seen : Asked es (.blake,b)) :
    Event.digest b (NativeJoint.digest xof b ω) ∈ history ω es :=
  push ω es [] [] seen (by simp)

private theorem keep (ω : Tape) (es : List Entry) (used : Support) (tree : Tree)
    (good : GoldWatch.Guarded windows tree) : GoldWatch.Guarded windows (log ω es used tree) := by
  induction es generalizing used tree with
  | nil => exact good
  | cons e es ih =>
    rw [log]
    split
    · exact ih _ _ good
    · apply ih
      unfold key
      cases e.query.engine with
      | shake => exact good
      | blake =>
        refine ⟨fun _ h => List.mem_append_left _ (List.mem_map_of_mem h),?_⟩
        generalize windows e.query.input = ds
        induction ds with
        | nil => exact good
        | cons _ _ rest => exact rest

theorem guarded (ω : Tape) (es : List Entry) :
    GoldWatch.Guarded windows (history ω es) := keep ω es [] [] trivial

theorem declared {d : Pin} (seen : Asked es (.blake,b)) (mem : d ∈ windows b) :
    Event.declare d ∈ history ω es :=
  GoldWatch.Guarded.seen windows (guarded ω es) (digest seen) mem

private theorem cut {e : Entry} (named : key e.query = (.blake,b))
    (new : (.blake,b) ∉ used) (earlier : ∀ a ∈ pre, key a.query ≠ (.blake,b)) :
    ∃ rest, log ω (pre ++ e::es) used tree =
      rest ++ (windows b).map Event.declare ++ log ω pre used tree := by
  induction pre generalizing used tree with
  | nil =>
    rw [List.nil_append,log,log,named,if_neg new]
    obtain ⟨after,eq⟩ := later ω es ((.blake,b)::used) (visit ω tree (.blake,b))
    exact ⟨after ++ [.digest b (NativeJoint.digest xof b ω)],by
      rw [eq]; simp [List.append_assoc,visit]⟩
  | cons h pre ih =>
    obtain ⟨ne,tail⟩ := List.forall_mem_cons.mp earlier
    rw [List.cons_append,log,log]
    split
    · exact ih new tail
    · exact ih (by simp [Ne.symm ne,new]) tail

theorem first {i : Nat} (atPos : GoldCell.First prog ω i (.blake,b) group pre)
    (member : (.blake,b) ∈ group) :
    ∃ rest, history ω (prog.run (hashes ω)).1 =
      rest ++ (windows b).map Event.declare ++ history ω pre := by
  obtain ⟨e,es,eq,_,named,prior⟩ := atPos
  rw [eq]
  exact cut named (by simp) (fun a hit ne => prior a hit (ne.symm ▸ member))

private theorem unchanged (apart : GoldCell.Apart group (hashes x) (hashes y))
    (prior : ∀ e ∈ pre, key e.query ∉ group) :
    log x pre used tree = log y pre used tree := by
  induction pre generalizing used tree with
  | nil => rfl
  | cons e pre ih =>
    obtain ⟨free,tail⟩ := List.forall_mem_cons.mp prior
    have fixed : visit x tree (key e.query) = visit y tree (key e.query) := by
      obtain ⟨⟨g,b,_⟩,_⟩ := e
      cases g with
      | shake => rfl
      | blake =>
        have eq : NativeJoint.digest xof b x = NativeJoint.digest xof b y :=
          Subtype.ext (apart .blake b free 32)
        simp only [key,visit,eq]
    rw [log,log,fixed]
    split <;> exact ih tail

theorem same (apart : GoldCell.Apart group (hashes x) (hashes y))
    (prior : ∀ e ∈ pre, key e.query ∉ group) :
    history x pre = history y pre := unchanged apart prior

theorem logged {m : GoldProtocol.Mode} {P : Record.Plan} {source : String} {v : GoldLink.View}
    (seen : GoldRaw.Wrappers m P source ω v es) :
    GoldPriorBytes.Logged (NativeJoint.proper xof ω) m P source v (history ω es) := by
  constructor
  · intro e mem
    obtain ⟨r,hit,rfl⟩ := List.mem_map.mp mem
    exact digest (seen.1 r hit)
  · let msg := GoldMix.seed v.run.late.context v.keys ++ "fri".toUTF8.data.toList
    have eq : GoldEarlyRole.digest (hashes ω) v.run.late.context v.keys =
        NativeJoint.digest xof msg ω := by
      have len : ((hashes ω).b3 msg 32).length = 32 := (xof ω).size .blake _ _
      change NativeMerkle.pin ((hashes ω).b3 msg 32) = _
      simp [NativeMerkle.pin,len,NativeJoint.digest,NativeMerkle.digest]
    unfold GoldEarlyRole.Published
    rw [eq]
    exact digest seen.2

-- A simple public bound counts all calls, including repeats. The
-- monitor itself charges the digest and its declarations only once.
def charge (es : List Entry) :=
  (es.map fun e => match e.query.engine with
    | .blake => (windows e.query.input).length
    | .shake => 0).sum

open GoldRaw (normalize openAt Kept)
open GoldWatch (cost)
variable (m : GoldProtocol.Mode) (P : Record.Plan) (files : A → List Bytes)

private theorem prepared (ω : Tape) (q : Request) (tree : Tree) :
    GoldWatch.prepare windows ω (GoldRaw.group m P q) tree = visit ω tree (key q) := by
  obtain ⟨g,b,_⟩ := q
  have len : ((hashes ω).b3 b 32).length = 32 := (xof ω).size .blake _ _
  cases g <;> simp [GoldWatch.prepare,GoldRaw.group,GoldTyped.inputs,GoldWatch.pins,
    GoldTyped.roots,GoldWatch.references,key,GoldJournal.extend,visit,GoldJournal.observe,
    NativeJoint.stream,NativeJoint.digest,NativeMerkle.digest,NativeMerkle.pin,len]

private theorem logged_cost {cache : Reply} (kept : Kept ω used cache) :
    let cmd := normalize m P files prog used cache
    let calls := (prog.run (hashes ω)).1
    GoldWatch.history windows ω cmd [] tree = log ω calls used tree ∧
      cost windows ω cmd ≤ charge calls := by
  induction prog generalizing tree used cache with
  | done => exact ⟨rfl,Nat.le_refl _⟩
  | ask q next ih =>
    dsimp only
    rw [normalize,Program.run,log]
    dsimp only [charge,List.map_cons,List.sum_cons]
    split
    · rename_i old
      rw [kept.read_eq old]
      have tail := ih (q.answer (hashes ω)) (tree:=tree) kept
      exact ⟨tail.1,Nat.le_trans tail.2 (Nat.le_add_left ..)⟩
    · rw [GoldWatch.step,prepared m P,cost]
      have tail := ih (q.answer (hashes ω)) (tree:=visit ω tree (key q)) (kept.add q)
      have eq : GoldRaw.read
          (GoldJournal.observe hashes (GoldTyped.inputs (GoldRaw.group m P q)) ω) q =
          q.answer (hashes ω) := GoldRaw.opening ω q
      rw [eq]
      refine ⟨tail.1,Nat.add_le_add ?_ tail.2⟩
      obtain ⟨g,b,_⟩ := q
      cases g <;> simp [GoldWatch.pins,GoldRaw.group,GoldTyped.roots,GoldWatch.references,
        GoldTyped.inputs,key]

theorem budget (prog : Program A) {support : Support} {horizon Q G : Nat}
    (room : 256 ≤ horizon)
    (cover : ∀ ω ∈ pool support horizon, ∀ e ∈ (prog.run (hashes ω)).1, key e.query ∈ support)
    (limit : NativeIdeal.Budget prog Q)
    (spent : ∀ ω ∈ pool support horizon, charge (prog.run (hashes ω)).1 ≤ G) :
    let tapes := pool support horizon
    2^256 * Distance.count tapes (fun ω => ¬MerklePrefix.Safe (history ω (prog.run (hashes ω)).1)) ≤
      (Q*G + 3*(Q*(Q-1)/2))*tapes.length := by
  let dummy : Record.Plan := ⟨1,[],[]⟩
  let files : A → List Bytes := fun _ => []
  let cmd := normalize .plain dummy files prog [] GoldRaw.empty
  have initial (ω) : Kept ω [] GoldRaw.empty := by simp [Kept]
  have raw (ω) (mem : ω ∈ pool support horizon) :
      GoldWatch.Raw 0 support ω cmd [] Q 0 [] :=
    GoldRaw.ready .plain dummy files (initial ω) (cover ω mem) (limit _ (xof ω))
  have monitored (ω) := logged_cost (tree:=[]) (prog:=prog) .plain dummy files (initial ω)
  have charges (ω) (mem : ω ∈ pool support horizon) : cost windows ω cmd ≤ G :=
    Nat.le_trans (monitored ω).2 (spent ω mem)
  have bound := GoldWatch.unsafe_history windows (Nat.zero_le _) room raw charges
  simp only [Nat.zero_add] at bound
  apply Nat.le_trans _ bound
  apply Nat.mul_le_mul_left
  apply Distance.mono
  intro ω _ bad safe
  apply bad
  unfold history
  rw [← (monitored ω).1]
  exact safe

theorem manifest (prog : Program A) {Q G : Nat} (limit : NativeIdeal.Budget prog Q)
    (spent : ∀ ω ∈ GoldRaw.tapes prog, charge (prog.run (hashes ω)).1 ≤ G) :
    let tapes := GoldRaw.tapes prog
    2^256 * Distance.count tapes (fun ω => ¬MerklePrefix.Safe (history ω (prog.run (hashes ω)).1)) ≤
      (Q*G + 3*(Q*(Q-1)/2))*tapes.length :=
  budget prog (Nat.le_max_left ..)
    (fun ω _ e hit => (((NativeManifest.plan prog).covered.2 _ (xof ω)).2 e hit).1)
    limit spent

#print axioms logged
#print axioms first
#print axioms guarded
#print axioms same
#print axioms budget
#print axioms manifest
end
end No.GoldRawWindows

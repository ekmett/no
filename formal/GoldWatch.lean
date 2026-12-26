import GoldZero
import GoldPublication

/- Reserve digest references before the first exposure of a group.
   The reservations affect the Merkle accounting and the committed
   oracle prefixes, but never the observed bytes or emitted files. -/
namespace No.GoldWatch
open GoldTyped GoldJournal GoldRegistry GoldScript GoldPolicy
open NativeRaw (Support)
open NativeWorld (Tape pool hashes xof)
open GoldProtocol (Mode)
open Encoding (Bytes)
open MerklePrefix (Pin Event)
open LinkedRetry (Stage)
variable {m : Mode} {P : Record.Plan} {cmd : Plan m P} {source : String}
  {ω : Tape} {fuel D R horizon G : Nat} {z : List Stage}
  {support used : Support} {decl : List Pin} {tree : Tree}

abbrev Watch := Bytes → List Pin

def mark : List Pin → Plan m P → Plan m P
  | [],next => next
  | d::ds,next => mark ds (.declare d next)

def references (watch : Watch) (id : Request m P) :=
  (inputs id).flatMap fun (g,b) => match g with
    | .shake => []
    | .blake => watch b

def pins (watch : Watch) (id : Request m P) := roots id ++ references watch id

def monitor (watch : Watch) : Plan m P → Plan m P
  | .send proofs => .send proofs
  | .declare root next => .declare root (monitor watch next)
  | .issue id rest next => mark (pins watch id) (.issue id rest (fun a => monitor watch (next a)))

variable (watch : Watch)

private theorem offers_mark (ds : List Pin) (cmd : Plan m P) (ω : Tape) :
    offers ω (mark ds cmd) = offers ω cmd := by
  induction ds generalizing cmd with
  | nil => rfl
  | cons d ds ih => exact ih (.declare d cmd)

theorem same_files (ω : Tape) (cmd : Plan m P) :
    offers ω (monitor watch cmd) = offers ω cmd := by
  induction cmd with
  | send => rfl
  | declare _ _ ih => exact ih
  | issue id rest next ih =>
    rw [monitor,offers_mark]
    exact ih _

noncomputable def cost (ω : Tape) : Plan m P → Nat
  | .send _ => 0
  | .declare _ next => cost ω next
  | .issue id _ next =>
    (pins watch id).length + cost ω (next (observe hashes (inputs id) ω))

-- Ready without prior root declarations. The instrumented schedule
-- declares all the necessary roots itself.
def Raw (fuel : Nat) (support : Support) (ω : Tape) :
    Plan m P → Support → Nat → Nat → List Stage → Prop
  | .send _,_,_,_,_ => True
  | .declare _ next,used,D,R,z => 0 < R ∧ Raw fuel support ω next used D (R-1) z
  | .issue id rest next,used,D,R,z =>
    let keys := inputs id
    let a := observe hashes keys ω
    keys ⊆ support ∧ (∀ k ∈ keys, k ∉ used) ∧ keys.Nodup ∧ prefixes keys ≤ D ∧
    GoldTyped.Valid fuel id ∧ z.Perm (budget id rest) ∧
    Raw fuel support ω (next a) (keys ++ used) (D-prefixes keys) R (left id z rest a)

private theorem ready_mark (ds : List Pin)
    (ok : Ready (rules m P) fuel support ω cmd used (ds ++ decl) D R z) :
    Ready (rules m P) fuel support ω (mark ds cmd) used decl D (R+ds.length) z := by
  induction ds generalizing cmd R with
  | nil => exact ok
  | cons root ds ih =>
    rw [mark,List.length_cons,show R+(ds.length+1)=R+1+ds.length by omega]
    apply ih
    exact ⟨by omega,ok⟩

theorem ready (ok : Raw fuel support ω cmd used D R z) (enough : cost watch ω cmd ≤ G) :
    Ready (rules m P) fuel support ω (monitor watch cmd) used decl D (R+G) z := by
  induction cmd generalizing used D R z decl G with
  | send => trivial
  | declare root next ih =>
    obtain ⟨pos,sub⟩ := ok
    rw [monitor,Ready,show R+G-1 = R-1+G by omega]
    exact ⟨by omega,ih sub enough⟩
  | issue id rest next ih =>
    obtain ⟨allow,new,distinct,room,valid,spent,more⟩ := ok
    rw [cost] at enough
    rw [monitor,show R+G=R+(G-(pins watch id).length)+(pins watch id).length by omega]
    apply ready_mark
    refine ⟨allow,new,distinct,room,?_,valid,spent,?_⟩
    · exact fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
    · exact ih _ more (Nat.le_sub_of_add_le' enough)

noncomputable def history (ω : Tape) (cmd : Plan m P) (z : List Stage) (tree : Tree) :=
  events (registry m P) ω (script (rules m P) (monitor watch cmd) z) tree

private theorem mark_tree (ω : Tape) (cmd : Plan m P) (z : List Stage)
    (ds : List Pin) (tree : Tree) :
    events (registry m P) ω (script (rules m P) (mark ds cmd) z) tree =
    events (registry m P) ω (script (rules m P) cmd z) (ds.map Event.declare ++ tree) := by
  induction ds generalizing cmd with
  | nil => rfl
  | cons root ds ih =>
    rw [mark,ih]
    rfl

noncomputable def prepare (ω : Tape) (id : Request m P) (tree : Tree) :=
  extend (observe hashes (inputs id) ω) (inputs id) ((pins watch id).map Event.declare ++ tree)

theorem step (ω : Tape) (id : Request m P) (rest z : List Stage)
    (next : Reply → Plan m P) (tree : Tree) :
    let a := observe hashes (inputs id) ω
    history watch ω (.issue id rest next) z tree =
      history watch ω (next a) (left id z rest a) (prepare watch ω id tree) := by
  intro a
  rw [history,monitor,mark_tree]
  rfl

theorem suffix (ω : Tape) (cmd : Plan m P) (z : List Stage) (tree : Tree) :
    ∃ later, history watch ω cmd z tree = later ++ tree := by
  induction cmd generalizing z tree with
  | send => exact ⟨[],rfl⟩
  | declare root next ih =>
    obtain ⟨later,eq⟩ := ih z (.declare root::tree)
    exact ⟨later ++ [.declare root],by rw [List.append_assoc]; exact eq⟩
  | issue id rest next ih =>
    let a := observe hashes (inputs id) ω
    rw [step]
    obtain ⟨later,eq⟩ := ih a (left id z rest a) (prepare watch ω id tree)
    obtain ⟨mid,part⟩ := grows (inputs id) a ((pins watch id).map Event.declare ++ tree)
    refine ⟨later ++ mid ++ (pins watch id).map Event.declare,?_⟩
    rw [eq,prepare]
    rw [part,List.append_assoc,List.append_assoc]

-- Each member of a group sees all its references reserved before
-- its digest. This invariant holds also on every earlier suffix.
def Guarded : Tree → Prop
  | [] => True
  | .declare _ :: tail => Guarded tail
  | .digest b _ :: tail =>
    (∀ d ∈ watch b, Event.declare d ∈ tail) ∧ Guarded tail

private theorem marked (ds : List Pin) (good : Guarded watch tree) :
    Guarded watch (ds.map Event.declare ++ tree) := by
  induction ds with
  | nil => exact good
  | cons _ _ ih => exact ih

private theorem group (a : Reply) (ks : Support) (good : Guarded watch tree)
    (seen : ∀ b, (NativeJoint.Engine.blake,b) ∈ ks → ∀ d ∈ watch b, Event.declare d ∈ tree) :
    Guarded watch (extend a ks tree) := by
  induction ks generalizing tree with
  | nil => exact good
  | cons k ks ih =>
    obtain ⟨g,msg⟩ := k
    have tail := fun b h => seen b (List.mem_cons_of_mem _ h)
    cases g with
    | shake => exact ih good tail
    | blake =>
      rw [extend]
      apply ih
      · exact ⟨seen _ List.mem_cons_self,good⟩
      exact fun b h d m => List.mem_cons_of_mem _ (tail b h d m)

theorem guarded (ω : Tape) (cmd : Plan m P) (z : List Stage) (good : Guarded watch tree) :
    Guarded watch (history watch ω cmd z tree) := by
  induction cmd generalizing z tree with
  | send => exact good
  | declare root _ ih => exact ih z (tree:=.declare root::tree) good
  | issue id rest next ih =>
    rw [step]
    apply ih
    apply group _ _ _ (marked _ _ good)
    intro b mem d hit
    apply List.mem_append_left
    apply List.mem_map_of_mem
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(.blake,b),mem,hit⟩)

variable {hist earlier later : Tree} {ds : List Pin} {d k : Pin} {msg : Bytes}

theorem Guarded.prior (good : Guarded watch (later ++ earlier)) : Guarded watch earlier := by
  induction later with
  | nil => exact good
  | cons e _ ih =>
    cases e with
    | digest => exact ih good.2
    | declare => exact ih good

theorem Guarded.seen (good : Guarded watch tree) (hit : Event.digest msg d ∈ tree)
    (ref : k ∈ watch msg) : Event.declare k ∈ tree := by
  induction tree with
  | nil => contradiction
  | cons e _ ih =>
    cases e with
    | declare =>
      exact List.mem_cons_of_mem _ (ih good ((List.mem_cons.mp hit).resolve_left (by simp)))
    | digest b p =>
      rcases List.mem_cons.mp hit with eq | tail
      · cases eq; exact List.mem_cons_of_mem _ (good.1 _ ref)
      · exact List.mem_cons_of_mem _ (ih good.2 tail)

-- Follow only honest logged links. There is no conclusion for a
-- reference for which the experiment never queries a preimage.
inductive Depends (hist : Tree) (origin : Pin) : Pin → Prop where
  | root : Depends hist origin origin
  | step {d k msg} (earlier : Depends hist origin d)
      (known : Event.digest msg d ∈ hist) (ref : k ∈ watch msg) :
      Depends hist origin k

theorem prior (safe : MerklePrefix.Safe hist) (good : Guarded watch hist)
    (cut : hist = later ++ ds.map Event.declare ++ earlier) (marked : d ∈ ds)
    (chain : Depends watch hist d k) (logged : Event.digest msg k ∈ hist) :
    Event.digest msg k ∈ earlier := by
  have prev : Guarded watch earlier := Guarded.prior watch
    (later:=later ++ ds.map Event.declare) (cut ▸ good)
  induction chain generalizing msg with
  | root => exact GoldPublication.before safe cut marked logged
  | step _ known ref ih =>
    have seen := Guarded.seen _ prev (ih known) ref
    exact safe.prior cut ⟨_,seen,List.mem_cons_self⟩ logged

theorem resolve (safe : MerklePrefix.Safe hist) (good : Guarded watch hist)
    (cut : hist = later ++ ds.map Event.declare ++ earlier) (marked : d ∈ ds)
    (chain : Depends watch hist d k) (logged : Event.digest msg k ∈ hist) :
    GoldPublication.find earlier k = some msg :=
  GoldPublication.lookup safe (by rw [cut]; exact fun _ h => List.mem_append_right _ h)
    (prior watch safe good cut marked chain logged)

-- The snapshot is the actual prefix before reservations for this
-- group. It contains no digest or XOF reply from the group itself.
noncomputable def issues (ω : Tape) : Plan m P → Tree → List (Request m P × Tree)
  | .send _,_ => []
  | .declare root next,t => issues ω next (.declare root :: t)
  | .issue id _ next,t =>
    (id,t) :: issues ω (next (observe hashes (inputs id) ω)) (prepare watch ω id t)

theorem cut {id : Request m P} (hit : (id,earlier) ∈ issues watch ω cmd tree) (z : List Stage) :
    ∃ later, history watch ω cmd z tree =
      later ++ (pins watch id).map Event.declare ++ earlier := by
  induction cmd generalizing tree z with
  | send => contradiction
  | declare root next ih => exact ih (tree:=.declare root :: tree) hit z
  | issue d rest next ih =>
    let a := observe hashes (inputs d) ω
    rw [step]
    rcases List.mem_cons.mp hit with eq | prev
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨later,eq⟩ := suffix watch ω (next a) (left id z rest a) (prepare watch ω id earlier)
      obtain ⟨mid,part⟩ := grows (inputs id) a ((pins watch id).map Event.declare ++ earlier)
      refine ⟨later ++ mid,?_⟩
      rw [eq,prepare,part,List.append_assoc,List.append_assoc]
    · exact ih a prev _

def Available (cmd : Plan m P) (ω : Tape) (z : List Stage) :=
  let final := history watch ω cmd z []
  ∀ id pre, (id,pre) ∈ issues watch ω cmd [] →
    ∀ b, (NativeJoint.Engine.blake,b) ∈ inputs id →
    ∀ d ∈ watch b, ∀ k, Depends watch final d k →
    ∀ msg, Event.digest msg k ∈ final → GoldPublication.find pre k = some msg

theorem available (safe : MerklePrefix.Safe (history watch ω cmd z [])) :
    Available watch cmd ω z := by
  intro id pre hit b inside d marked k chain msg logged
  obtain ⟨later,eq⟩ := cut watch hit z
  exact resolve watch safe (guarded watch _ _ _ trivial) eq
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(.blake,b),inside,marked⟩)) chain logged

private theorem same_mark (ds : List Pin) (cmd : Plan m P) (ω : Tape) (z : List Stage) :
    registered (registry m P) ω (script (rules m P) (mark ds cmd) z) =
    registered (registry m P) ω (script (rules m P) cmd z) := by
  induction ds generalizing cmd with
  | nil => rfl
  | cons root _ ih => exact ih (.declare root cmd)

theorem same_requests (cmd : Plan m P) (ω : Tape) (z : List Stage) :
    registered (registry m P) ω (script (rules m P) (monitor watch cmd) z) =
    registered (registry m P) ω (script (rules m P) cmd z) := by
  induction cmd generalizing z with
  | send => rfl
  | declare _ _ ih => exact ih z
  | issue id rest next ih =>
    rw [monitor,same_mark,script,script,registered,registered]
    exact congrArg (id :: ·) (ih _ _)

-- On tapes with all the referenced preimages available, a raw
-- interpreter still has to match byte traffic and the remaining
-- descriptors. No candidate tag or semantic equality is required.
def Supplied (parsed : TextRecord.decodePlan source = some P)
    (cmd : Plan m P) (fuel : Nat) (z : List Stage) (ω : Tape) :=
  ∀ b ∈ offers ω cmd, ∀ v, ∀ read : GoldLink.Decoded (hashes ω) fuel m source b v,
    GoldRelease.traffic (NativeJoint.proper xof ω) m v ⊆ history watch ω cmd z [] ∧
    GoldZero.requests parsed read.general ⊆ registered (registry m P) ω (script (rules m P) cmd z)

theorem supplied (parsed : TextRecord.decodePlan source = some P)
    (ok : Available watch cmd ω z → Supplied watch parsed cmd fuel z ω)
    (safe : MerklePrefix.Safe (history watch ω cmd z [])) :
    GoldZero.Registered parsed (monitor watch cmd) fuel z ω := by
  intro b sent v read
  rw [same_files] at sent
  obtain ⟨traffic,requests⟩ := ok (available watch safe) b sent v read
  exact ⟨traffic,by rw [same_requests]; exact requests⟩

theorem sound (parsed : TextRecord.decodePlan source = some P)
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (raw : ∀ ω ∈ pool support horizon, Raw fuel support ω cmd [] D R z)
    (limit : ∀ ω ∈ pool support horizon, cost watch ω cmd ≤ G)
    (ok : ∀ ω ∈ pool support horizon,
      Available watch cmd ω z → Supplied watch parsed cmd fuel z ω) :
    GoldFiles.Bound hashes fuel m P source (offers · cmd)
      (state (program (monitor watch cmd) z)) (pool support horizon) D (R+G) z := by
  rw [show (offers · cmd) = (offers · (monitor watch cmd)) from
    funext fun a => (same_files watch a cmd).symm]
  exact GoldZero.sound parsed fit room (fun a mem => ready watch (raw a mem) (limit a mem))
    (fun a mem => supplied watch parsed (ok a mem))

theorem cost_bound {k : Nat} (limit : ∀ b, (watch b).length ≤ k)
    (ok : Raw fuel support ω cmd used D R z) :
    cost watch ω cmd ≤
      ((registered (registry m P) ω (script (rules m P) cmd z)).map
        fun d => (roots d).length).sum + k*D := by
  have per (id : Request m P) : (references watch id).length ≤ k * prefixes (inputs id) := by
    unfold references
    induction inputs id with
    | nil => simp [prefixes]
    | cons x ks ih =>
      obtain ⟨g,msg⟩ := x
      cases g with
      | shake => simpa only [List.flatMap_cons,List.nil_append,prefixes] using ih
      | blake =>
        simp only [List.flatMap_cons,List.length_append,prefixes,Nat.mul_succ]
        exact Nat.le_trans (Nat.add_le_add (limit _) ih) (Nat.le_of_eq (Nat.add_comm ..))
  induction cmd generalizing used D R z with
  | send => exact Nat.zero_le _
  | declare _ _ ih => exact ih ok.2
  | issue id rest next ih =>
    obtain ⟨_,_,_,fits,_,_,more⟩ := ok
    let a := observe hashes (inputs id) ω
    have le := ih a more
    have balance := congrArg (k * ·) (Nat.sub_add_cancel fits)
    simp only [Nat.mul_add] at balance
    rw [cost,pins,List.length_append,script,registered,List.map_cons,List.sum_cons]
    have eq : response (registry m P) ω id = a := rfl
    simp only [eq, show (rules m P).left = left from rfl] at *
    have small := per id
    unfold a at le ⊢
    omega

-- This bound applies without any conditions on final submissions.
-- It is the very same Merkle term already included by sound.
theorem unsafe_history (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (raw : ∀ ω ∈ pool support horizon, Raw fuel support ω cmd [] D R z)
    (limit : ∀ ω ∈ pool support horizon, cost watch ω cmd ≤ G) :
    let tapes := pool support horizon
    2^256 * Distance.count tapes (fun ω => ¬MerklePrefix.Safe (history watch ω cmd z [])) ≤
      (D*(R+G) + 3*(D*(D-1)/2)) * tapes.length := by
  intro tapes
  let prog := program (monitor watch cmd) z
  have known (a) (mem : a ∈ tapes) := GoldPolicy.schedule (rules m P)
    (x:=start _) (decl:=[]) fit room rfl mem (by simp [Owns,start]) (by simp)
    (ready watch (raw a mem) (limit a mem))
  have trace := GoldScript.realize (final:=state prog) (release:=fun _ _ => True)
    prog (GoldBlind.Scoped.start hashes tapes)
    (fun a mem => GoldReaders.legal fit room rfl (known a mem).1)
    (fun _ _ => rfl) (fun _ _ => trivial)
  have roots := (histories (native support horizon) trace).1
  apply Nat.le_trans _ (MerklePrefix.bound roots)
  apply Nat.mul_le_mul_left
  apply Distance.mono
  intro a mem bad safe
  have eq : (state prog a).tree = history watch a cmd z [] :=
    (persistent _ (x:=start _) (known a mem).2).1
  apply bad
  rw [← eq]; exact safe

theorem unavailable (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (raw : ∀ ω ∈ pool support horizon, Raw fuel support ω cmd [] D R z)
    (limit : ∀ ω ∈ pool support horizon, cost watch ω cmd ≤ G) :
    let tapes := pool support horizon
    2^256 * Distance.count tapes (fun ω => ¬Available watch cmd ω z) ≤
      (D*(R+G) + 3*(D*(D-1)/2)) * tapes.length := by
  intro tapes
  apply Nat.le_trans _ (unsafe_history watch fit room raw limit)
  apply Nat.mul_le_mul_left
  exact Distance.mono fun _ _ bad safe => bad (available watch safe)

#print axioms ready
#print axioms guarded
#print axioms resolve
#print axioms cut
#print axioms available
#print axioms same_files
#print axioms same_requests
#print axioms sound
#print axioms cost_bound
#print axioms unsafe_history
#print axioms unavailable
end No.GoldWatch

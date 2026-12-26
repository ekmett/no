import GoldEarlyRole
import GoldPublication

/- Read the descriptor name from a successful verifier execution.
   The late statement and early bit root are not serialized again.
   Rebuilding a semantic descriptor uses that fixed prior context. -/
namespace No.GoldEarlyRole
open Encoding GoldEarlyRegistry
open MerklePrefix (Pin)
open GoldFri (Layer)
open GoldCubic (E)
open GoldMerkle (enc cubic)
open GoldTables (Packet Roots)
open EarlyGeometry (depth outer)
open GoldEarlyAgenda (finish start weightInput)
open LinkedRetry (Parameters Stage)
variable {p : Parameters}

def seed (ctx : Bytes) (r : Roots) : Seed := ⟨NativeMerkle.pin ctx,r.last,r.mask⟩

def message : Descriptor p → Bytes
  | .weight m _ | .fold m .. | .paths m .. => m

theorem inputs_eq (d : Descriptor p) :
    inputs d = [(.blake,message d)] := by cases d <;> rfl

def stage : Role → Option Stage
  | .weights .. => some (.weight .early)
  | .context .. => none
  | .fold .. => some (.fold .early)
  | .paths .. => some (.paths .early)

def issue : Descriptor p → Stage
  | .weight .. => .weight .early
  | .fold .. => .fold .early
  | .paths .. => .paths .early

def square (g : E) : Nat → E
  | 0 => g
  | i+1 => square g i * square g i

-- Only the prior public data and prior weight replies are needed
-- in addition to the decoded role. The dependency is empty for folds.
def resolve (b : Base) (ws : List E) (r : Role) : Option (Descriptor p) :=
  match r with
  | .weights _ => some (.weight (bytes r) b)
  | .context _ => none
  | .fold _ d past root => some (.fold (bytes r) (d-(past.length+1)) root
      (square (GoldFri.generator d) past.length) (square GoldFri.shift past.length))
  | .paths _ _ ls y => some (.paths (bytes r) b ws ls y)

def Origin (s : Seed) (ctx : Pin) (d : Nat) : Role → Prop
  | .weights v => v = s
  | .context _ => False
  | .fold c k .. | .paths c k .. => c = ctx ∧ k = d

def Recovered (s : Seed) (ctx : Pin) (b : Base) (ws : List E) (d : Descriptor p) :=
  ∃ r, parse (message d) = some r ∧ Origin s ctx (depth b.w+1) r ∧
    stage r = some (issue d) ∧ resolve b ws r = some d

private theorem advance (head : Bytes) (past : List Layer) (x : Layer) :
    finish head (past ++ [x]) =
      GoldEarlyAgenda.foldInput (finish head past) x.1 ++ cubic.emit x.2 := by
  simp [finish_eq,GoldEarlyAgenda.foldInput,blocks,List.flatMap_append,List.append_assoc]

private theorem recoverFold (s : Seed) (c : Pin) (b : Base) (ws : List E)
    (lo : 9 ≤ depth b.w+1) (past ls : List Layer)
    (len : past.length + ls.length = depth b.w+1) :
    ∀ d ∈ foldRequests p (finish (header c (depth b.w+1)) past)
      (square (outer enc b.w) past.length) (square GoldFri.shift past.length) ls,
      Recovered s c b ws d := by
  induction ls generalizing past with
  | nil => simp [foldRequests]
  | cons head tail ih =>
    obtain ⟨root,beta⟩ := head
    rw [List.length_cons] at len
    rw [foldRequests,List.forall_mem_cons]
    constructor
    · have fit := b.fit
      refine ⟨.fold c (depth b.w+1) past root,roundtrip (r:=.fold c (depth b.w+1) past root) ⟨lo,by omega,by omega⟩,
        ⟨rfl,rfl⟩,rfl,?_⟩
      rw [resolve,GoldFri.generator_eq,
        show depth b.w+1-(past.length+1) = tail.length by omega]
      rfl
    · have next := ih (past ++ [(root,beta)]) (by simp; omega)
      rw [advance,List.length_append,List.length_singleton,square,square] at next
      exact next

variable {ctx opening : Bytes} {r : Roots} {reserve : Nat} {st : GoldMix.Spec}
  {pkt : Packet} {hash : NativeFri.Suite}

def digest (hash : NativeFri.Suite) (ctx : Bytes) (r : Roots) :=
  NativeMerkle.pin (GoldMix.context hash.b3 ctx r)

theorem seed_eq (len : ctx.length = 32) (r : Roots) :
    (seed ctx r).base = GoldMix.seed ctx r := by
  simp only [seed,Seed.base,NativeMerkle.pin,dif_pos len]
  rfl

theorem sizes (read : GoldMix.readChecked hash.b3 reserve st ctx r opening = some pkt) :
    ctx.length = 32 ∧ (GoldMix.context hash.b3 ctx r).length = 32 := by
  obtain ⟨⟨c,f⟩,setup,_⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,len,next⟩ := Option.bind_eq_some_iff.mp setup
  obtain ⟨_,clen,_⟩ := Option.bind_eq_some_iff.mp next
  simp [guard] at len clen
  exact ⟨len.1,clen⟩

theorem recovered (read : GoldMix.readChecked hash.b3 reserve st ctx r opening = some pkt)
    {d : Descriptor p} (mem : d ∈ requests p hash r pkt ctx reserve st) :
    let w := GoldMix.width reserve st
    ∃ fit : depth w ≤ 30,
      Recovered (seed ctx r) (digest hash ctx r)
        ⟨w,fit,publicData st,r⟩ ((GoldMix.weights hash.b3 ctx r).getD []) d := by
  obtain ⟨fit,_,len,_⟩ := GoldEarlyAgenda.inputs read
  obtain ⟨size,csize⟩ := sizes read
  intro w
  have lo : 9 ≤ depth w+1 := by
    have := EarlyGeometry.padded w
    apply Classical.byContradiction
    intro tiny
    have small := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : depth w ≤ 7)
    omega
  refine ⟨fit,?_⟩
  let c := digest hash ctx r
  have init : start hash w ctx r = header c (depth w+1) := by
    simp only [start,header,c,digest,NativeMerkle.pin,dif_pos csize,Nat.add_sub_cancel]
  unfold requests at mem
  dsimp only at mem
  rw [dif_pos fit] at mem
  rcases List.mem_cons.mp mem with rfl|more
  · have eq : weightInput ctx r = bytes (.weights (seed ctx r)) := by
      rw [bytes,seed_eq size]; rfl
    refine ⟨.weights (seed ctx r),?_,rfl,rfl,?_⟩
    · exact parse_iff.mpr ⟨trivial,eq.symm⟩
    · rw [resolve,← eq]
  rcases List.mem_append.mp more with fold | path
  · rw [init] at fold
    exact recoverFold _ _ _ _ lo [] _ (by simpa using len) _ fold
  · obtain rfl := List.mem_singleton.mp path
    let role := Role.paths c (depth w+1) pkt.fri.commitments pkt.fri.terminal
    have eq : GoldEarlyAgenda.pathInput (start hash w ctx r) pkt = bytes role := by
      rw [init]; rfl
    have valid : Valid role := ⟨lo,Nat.succ_le_succ fit,len⟩
    refine ⟨role,parse_iff.mpr ⟨valid,eq.symm⟩,⟨rfl,rfl⟩,rfl,?_⟩
    unfold role
    rw [resolve]
    rw [← eq]

open MerklePrefix (History Safe Event)

-- At a fold or query address only the digest of the agreement context
-- is visible. The same window is the late-packet context for a weight.
theorem parent_window (r : Role) : parent r ∈ GoldPublication.windows (bytes r) := by
  let b := bytes r
  have eq : (b.take (tag r).length ++ (parent r).val) ++
      ((b.drop (tag r).length).drop 32) = b := by
    rw [← parent_at,List.append_assoc]
    exact (congrArg (b.take (tag r).length ++ ·)
      (List.take_append_drop 32 (b.drop (tag r).length))).trans (List.take_append_drop ..)
  change parent r ∈ GoldPublication.windows b
  rw [← eq]
  exact GoldPublication.contains _ _ (parent r)

def seedBefore (prior : History) (r : Role) : Option Seed :=
  match r with
  | .weights s | .context s => some s
  | .fold .. | .paths .. => do
    let msg ← GoldPublication.find prior (parent r)
    let .context s ← parse msg | failure
    return s

def Published (hist : History) (hash : NativeFri.Suite) (ctx : Bytes) (r : Roots) :=
  Event.digest (GoldMix.seed ctx r ++ "fri".toUTF8.data.toList) (digest hash ctx r) ∈ hist

theorem earlier {hist prior later : History} {pins : List Pin} {d : Descriptor p} {role : Role}
    (read : GoldMix.readChecked hash.b3 reserve st ctx r opening = some pkt)
    (mem : d ∈ requests p hash r pkt ctx reserve st)
    (name : parse (message d) = some role)
    (safe : Safe hist) (pub : Published hist hash ctx r)
    (cut : hist = later ++ pins.map Event.declare ++ prior)
    (marked : parent role ∈ pins) :
    seedBefore prior role = some (seed ctx r) := by
  obtain ⟨_,a,found,origin,_⟩ := recovered read mem
  obtain rfl := Option.some.inj (found.symm.trans name)
  have lookup (eq : parent a = digest hash ctx r) :
      GoldPublication.find prior (parent a) = some (bytes (.context (seed ctx r))) := by
    apply GoldPublication.resolved safe cut marked
    rw [eq,bytes,seed_eq (sizes read).1]
    exact pub
  have valid : Valid (.context (seed ctx r)) := trivial
  cases a with
  | weights => exact congrArg some origin
  | context => contradiction
  | fold | paths =>
    rw [seedBefore,lookup origin.1]
    simp only [Option.bind_eq_bind,Option.bind_some,roundtrip valid]
    rfl

theorem recovered_input {d : Descriptor p}
    (read : GoldMix.readChecked hash.b3 reserve st ctx r opening = some pkt)
    (mem : d ∈ requests p hash r pkt ctx reserve st) :
    GoldRoleSeparation.Issued .early (message d) := by
  obtain ⟨_,a,found,_⟩ := recovered read mem
  rw [← (parse_iff.mp found).2]
  exact (starts a).early

private theorem same_seed {s t : Seed} {a b : Pin} {m n : Nat} {role : Role}
    (left : Origin s a m role) (right : Origin t b n role)
    (unique : a = b → bytes (.context s) = bytes (.context t)) : s = t := by
  cases role with
  | weights => exact left.symm.trans right
  | context => contradiction
  | fold | paths =>
    have eq := unique (left.1.symm.trans right.1)
    have hit := injective (a:=.context s) (b:=.context t) trivial trivial eq
    exact Role.context.inj hit

-- Different submissions may have different packets and weight lists.
-- Common serialized input fixes the role and everything carried in
-- the agreement seed under the stated digest log. It does not by
-- itself name the earlier bit root or the unencoded statement.
theorem same {hist : History}
    {ctx' opening' : Bytes} {r' : Roots} {reserve' : Nat} {st' : GoldMix.Spec}
    {pkt' : Packet} {hash' : NativeFri.Suite}
    {d : Descriptor p} {q : Parameters} {e : Descriptor q}
    (read : GoldMix.readChecked hash.b3 reserve st ctx r opening = some pkt)
    (read' : GoldMix.readChecked hash'.b3 reserve' st' ctx' r' opening' = some pkt')
    (mem : d ∈ requests p hash r pkt ctx reserve st)
    (mem' : e ∈ requests q hash' r' pkt' ctx' reserve' st')
    (safe : Safe hist) (pub : Published hist hash ctx r) (pub' : Published hist hash' ctx' r')
    (eq : message d = message e) :
    issue d = issue e ∧ ctx = ctx' ∧ r.last = r'.last ∧ r.mask = r'.mask := by
  obtain ⟨_,a,h₁,o₁,j₁,_⟩ := recovered read mem
  obtain ⟨_,b,h₂,o₂,j₂,_⟩ := recovered read' mem'
  rw [eq] at h₁
  obtain rfl := Option.some.inj (h₁.symm.trans h₂)
  have orig := same_seed o₁ o₂ (by
    intro equal
    unfold Published at pub pub'
    rw [equal] at pub
    rw [bytes,bytes,seed_eq (sizes read).1,seed_eq (sizes read').1]
    exact safe.unique pub pub')
  have late := congrArg (fun s => s.late.val) orig
  simp only [seed,NativeMerkle.pin,dif_pos (sizes read).1,dif_pos (sizes read').1] at late
  exact ⟨Option.some.inj (j₁.symm.trans j₂),late,congrArg Seed.helper orig,congrArg Seed.mask orig⟩

#print axioms recovered
#print axioms earlier
#print axioms recovered_input
#print axioms same
end No.GoldEarlyRole

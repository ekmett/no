import GoldLateHistory
import GoldRotatedHistory
import MerkleCalls

/- Replay the two late readers with the authenticated indices derived
   by their own Fiat-Shamir transcripts. Declarations and digest calls
   are separate lists so an enclosing history can interleave challenges.
   These membership theorems alone do not impose the timing of draws. -/
namespace No
open Encoding MerklePrefix Merkle.Batch PrimeField
open NativeMerkle (Proper Calls LogLayers)
variable {hash : NativeFri.Suite} {hist : History} {packet : GoldLate.Packet}
    {fuel active h bytes : Nat} {sourceDigest compiledDigest pin : Bytes}

namespace GoldLateReplay

def batch {A : Type} (proper : Proper hash) (fmt : Schema A) (ids : List Nat)
    (opening : BatchBytes.Batch A) : History :=
  (MerkleCalls.collect fmt (NativeMerkle.digest proper) .raw ids opening).1

def layers (proper : Proper hash) (s : NativeProjection.Selection) (ids : List Nat) :
    BatchBytes.Layers (Residue s.field) → History
  | .last _ => []
  | .step _ _ cells tail =>
    batch proper (NativeMerkle.scalar s.passed (tail.rounds+2)) (paired (tail.rounds+1) ids) cells ++
      layers proper s ids tail

def collect {A : Type} (proper : Proper hash) (packet : GoldLate.Packet) (r : GoldLate.Result)
    (proof : Bytes) (read : BatchBytes.Reader A) (fmt : Schema A) : History :=
  let t := r.transcript
  let p := r.sel.field
  match BatchBytes.proof p.q (encoding p).cast packet.initial t.betas t.ids proof with
  | none => []
  | some (opened,tail) =>
    let k := opened.layers.rounds
    let ids := paired k t.ids
    match BatchBytes.exactRead (BatchBytes.readBatch read (k+1) ids) tail with
    | none => []
    | some aux =>
      layers proper r.sel t.ids opened.layers ++
        (batch proper (NativeMerkle.trace r.sel.passed t.header.size.log2) ids opened.table ++
         batch proper fmt ids aux)
end GoldLateReplay

namespace GoldLate

def declarations (packet : Packet) (r : Result) : History :=
  (packet.trace :: packet.mask :: r.transcript.roots).map fun d => Event.declare (NativeMerkle.pin d)

def digests (proper : Proper hash) (packet : Packet) (r : Result) : History :=
  let p := r.sel.field
  GoldLateReplay.collect proper packet r packet.proof (BatchBytes.readCell p.q (encoding p).cast)
    (NativeMerkle.scalar r.sel.passed r.transcript.header.size.log2)

def events (proper : Proper hash) (packet : Packet) (r : Result) :=
  declarations packet r ++ digests proper packet r
end GoldLate

namespace GoldRotatedLate

def declarations (packet : GoldLate.Packet) (r : Result) : History :=
  GoldLate.declarations packet r.late

def transmitted (packet : GoldLate.Packet) (r : Result) : Option (Opened r.late.sel.field) := do
  let t := r.late.transcript
  let p := r.late.sel.field
  let (_,proof) ← readThree p packet.proof
  let (_,b) ← BatchBytes.readRow p.q (encoding p).cast proof
  let (_,d) ← BatchBytes.many BatchBytes.block (t.header.size.log2-1-1) b
  let (_,tail) ← BatchBytes.readCell p.q (encoding p).cast d
  openings t tail

def digests (proper : Proper hash) (nonce : Bytes) (packet : GoldLate.Packet) (r : Result) : History :=
  match transmitted packet r with
  | none => []
  | some opened =>
    let t := r.late.transcript
    let signs := paired opened.layers.rounds t.ids
    GoldLateReplay.layers proper r.late.sel t.ids opened.layers ++
      (GoldLateReplay.batch proper (traceSchema nonce r.late.sel t.header.size.log2) signs opened.table ++
       GoldLateReplay.batch proper (auxSchema nonce r.late.sel t.header.size.log2) signs opened.blind)

def events (proper : Proper hash) (nonce : Bytes) (packet : GoldLate.Packet) (r : Result) :=
  declarations packet r ++ digests proper nonce packet r
end GoldRotatedLate

namespace GoldLateReplay

theorem batch_calls {A : Type} {proper : Proper hash} {fmt : Schema A} {ids : List Nat}
    {opening : BatchBytes.Batch A} {d : Bytes}
    (decl : d.length = 32 ∧ Event.declare (NativeMerkle.pin d) ∈ hist)
    (seen : batch proper fmt ids opening ⊆ hist)
    (checked : opening.root (fmt.hashes (NativeMerkle.digest proper)) fmt.height ids = some d) :
    Calls proper hist fmt .raw d ids opening :=
  MerkleCalls.calls proper decl.1 decl.2 seen (by rw [checked]; rfl)

private theorem split {a b : History} (seen : a ++ b ⊆ hist) : a ⊆ hist ∧ b ⊆ hist :=
  ⟨fun _ hit => seen (List.mem_append_left _ hit),
   fun _ hit => seen (List.mem_append_right _ hit)⟩

private theorem layer_calls {proper : Proper hash} {s : NativeProjection.Selection}
    {ids : List Nat} {ls : BatchBytes.Layers (Residue s.field)}
    {head : NativeFri.Public}
    (small : ls.rounds+1 ≤ 17)
    (decl : ∀ p ∈ NativeMerkle.schedule ls,
      p.1.length = 32 ∧ Event.declare (NativeMerkle.pin p.1) ∈ hist)
    (seen : layers proper s ids ls ⊆ hist)
    (verified : ls.authenticate (NativeFri.commitments hash s.field pin head).scalar ids) :
    LogLayers s.passed proper hist ids ls := by
  induction ls with
  | last => trivial
  | step d beta cells tail ih =>
    change tail.rounds+2 ≤ 17 at small
    rw [layers] at seen
    have seen := split seen
    rw [NativeMerkle.schedule,List.forall_mem_cons] at decl
    rw [BatchBytes.Layers.authenticate,Bool.and_eq_true,decide_eq_true_eq,
      NativeMerkle.scalar_eq (passed:=s.passed) proper small] at verified
    refine ⟨batch_calls decl.1 seen.1 ?_,ih (by omega) decl.2 seen.2 verified.2⟩
    rw [Format.schema_height,show (NativeMerkle.scalar s.passed (tail.rounds+2)).height = tail.rounds+2 from
      Nat.min_eq_left small]
    exact verified.1

private theorem widths {n b ds tail}
    (hit : BatchBytes.many BatchBytes.block n b = some (ds,tail)) : ∀ d ∈ ds, d.length = 32 := by
  induction n generalizing b ds tail with
  | zero =>
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj hit)
    simp
  | succ n ih =>
    obtain ⟨⟨_,_⟩,block,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨_,_⟩,more,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj hit)
    exact List.forall_mem_cons.mpr ⟨(BatchBytes.block_iff.mp block).1,ih more⟩

private theorem replay {A : Type} {r : GoldLate.Result} {proper : Proper hash}
    {proof tail : Bytes} {opened : BatchBytes.Proof (Residue r.sel.field)}
    {read : BatchBytes.Reader A} {fmt : Schema A} {aux : BatchBytes.Batch A}
    (seen : GoldLate.declarations packet r ++ collect proper packet r proof read fmt ⊆ hist)
    (parsed : BatchBytes.proof r.sel.field.q (encoding r.sel.field).cast packet.initial
      r.transcript.betas r.transcript.ids proof = some (opened,tail))
    (parsedAux : BatchBytes.exactRead (BatchBytes.readBatch read (opened.layers.rounds+1)
      (paired opened.layers.rounds r.transcript.ids)) tail = some aux)
    (width : ∀ d ∈ packet.trace :: packet.mask :: r.transcript.roots, d.length = 32)
    (steps : NativeMerkle.schedule opened.layers = r.transcript.roots.zip r.transcript.betas)
    (small : r.transcript.header.size.log2 ≤ 17)
    (power : 2^r.transcript.header.size.log2 = r.transcript.header.size)
    (size : opened.layers.rounds+1 = r.transcript.header.size.log2)
    (verified : opened.layers.authenticate
      (NativeFri.commitments hash r.sel.field pin r.transcript.header).scalar r.transcript.ids)
    (table : opened.raw (NativeFri.commitments hash r.sel.field pin r.transcript.header)
      r.transcript.ids = some packet.trace)
    (last : aux.root (fmt.hashes (NativeMerkle.digest proper)) fmt.height
      (paired opened.layers.rounds r.transcript.ids) = some packet.mask) :
    let ids := paired opened.layers.rounds r.transcript.ids
    LogLayers r.sel.passed proper hist r.transcript.ids opened.layers ∧
    Calls proper hist (NativeMerkle.trace r.sel.passed r.transcript.header.size.log2)
      .raw packet.trace ids opened.table ∧
    Calls proper hist fmt .raw packet.mask ids aux := by
  obtain ⟨roots,events⟩ := split seen
  have decl : ∀ d ∈ packet.trace :: packet.mask :: r.transcript.roots,
      d.length = 32 ∧ Event.declare (NativeMerkle.pin d) ∈ hist :=
    fun d hit => ⟨width d hit,roots (List.mem_map.mpr ⟨d,hit,rfl⟩)⟩
  obtain ⟨traceDecl,maskDecl,foldDecl⟩ := (show _ ∧ _ ∧ _ by
    rw [List.forall_mem_cons,List.forall_mem_cons] at decl; exact decl)
  simp only [collect,parsed,parsedAux] at events
  obtain ⟨folds,rest⟩ := split events
  obtain ⟨trace,blind⟩ := split rest
  refine ⟨layer_calls (by omega) ?_ folds verified,
    batch_calls traceDecl trace ?_,batch_calls maskDecl blind last⟩
  · rw [steps]
    exact fun _ hit => foldDecl _ (List.of_mem_zip hit).1
  · unfold BatchBytes.Proof.raw at table
    rw [NativeMerkle.trace_eq (passed:=r.sel.passed) proper small power.symm] at table
    rw [Format.schema_height,show (NativeMerkle.trace r.sel.passed r.transcript.header.size.log2).height =
      opened.layers.rounds+1 from (Nat.min_eq_left small).trans size.symm]
    exact table

end GoldLateReplay

namespace GoldLate

variable {r : Result}

theorem logged_of_replay
    (ok : verify hash fuel sourceDigest compiledDigest pin active h bytes packet = some r)
    (proper : Proper hash) (seen : events proper packet r ⊆ hist) :
    Logged proper hist packet r := by
  obtain ⟨_,_,tested,_,_,derived⟩ := sources ok
  obtain ⟨_,head,_,_,_,_,_,_,_,_,_,_,_,_,blocks,roots,_⟩ := NativeFri.sources derived
  obtain ⟨lo,hi,power⟩ := NativeFri.parse_size head
  have low : 3 ≤ r.transcript.header.size.log2 := (Nat.le_log2 (by omega)).mpr lo
  have high : r.transcript.header.size.log2 ≤ 17 := by
    apply Nat.le_of_not_gt
    intro too
    have := (Nat.le_log2 (by omega : r.transcript.header.size ≠ 0)).mp
      (show 18 ≤ r.transcript.header.size.log2 by omega)
    omega
  have initial := (header ok).2.2
  have width : ∀ d ∈ packet.trace :: packet.mask :: r.transcript.roots, d.length = 32 := by
    unfold verify at ok
    obtain ⟨_,sizes,_⟩ := Option.bind_eq_some_iff.mp ok
    simp [guard] at sizes
    rw [roots,initial,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨by grind,by grind,by grind,GoldLateReplay.widths blocks⟩
  unfold valid at tested
  obtain ⟨_,_,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨⟨opened,tail⟩,parsed,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨batch,parsedMask,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨_,layers,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨_,table,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨_,blindRoot,_⟩ := Option.bind_eq_some_iff.mp tested
  simp [guard] at layers table blindRoot
  have prefixRead := parsed
  rw [← initial] at prefixRead
  obtain ⟨_,steps,_,len⟩ := NativeMerkle.agree_prefix derived prefixRead
  have size : opened.layers.rounds+1 = r.transcript.header.size.log2 := by omega
  intro decoded rest maskBatch read
  dsimp only
  intro tailRead
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans parsed))
  obtain rfl := Option.some.inj (tailRead.symm.trans parsedMask)
  apply GoldLateReplay.replay (r:=r) (fmt:=(NativeMerkle.scalar r.sel.passed
    r.transcript.header.size.log2).schema) seen parsed parsedMask width steps high power size layers table
  rw [size,NativeMerkle.scalar_eq (passed:=r.sel.passed) proper high] at blindRoot
  rw [Format.schema_height,show (NativeMerkle.scalar r.sel.passed r.transcript.header.size.log2).height =
      r.transcript.header.size.log2 from Nat.min_eq_left high]
  exact blindRoot

#print axioms logged_of_replay
end GoldLate

namespace GoldRotatedLate

variable {r : Result} {nonce : Bytes} {earlyRows : Nat} {plan : Record.Plan}

theorem logged_of_replay
    (ok : verify hash fuel sourceDigest compiledDigest pin nonce active h bytes earlyRows packet plan = some r)
    (proper : Proper hash) (seen : events proper nonce packet r ⊆ hist) :
    Logged proper hist nonce packet r := by
  obtain ⟨_,_,_,_,_,hit⟩ := sources ok
  obtain ⟨_,initial,_,_,_,_,_,_,_,proof,tail,_,read,_,_,pre,tested⟩ := derived hit
  obtain ⟨lo,hi,_,_⟩ := domain ok
  have low : 3 ≤ r.late.transcript.header.size.log2 := (Nat.le_log2 (by omega)).mpr lo
  have high : r.late.transcript.header.size.log2 ≤ 17 := by
    apply Nat.le_of_not_gt
    intro too
    have := (Nat.le_log2 (by omega : r.late.transcript.header.size ≠ 0)).mp
      (show 18 ≤ r.late.transcript.header.size.log2 by omega)
    omega
  unfold valid at tested
  obtain ⟨_,_,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨opened,parsed,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨_,layers,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨_,table,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨_,blindRoot,_⟩ := Option.bind_eq_some_iff.mp tested
  simp [guard] at layers table blindRoot
  obtain ⟨steps,_,size⟩ := schedule pre parsed low
  have transmitted_eq (b rest x) (rd : readThree r.late.sel.field packet.proof = some (r.values,b))
      (src : Prefix r.late.transcript b rest) (parse : openings r.late.transcript rest = some x) :
      transmitted packet r = some x := by
    obtain ⟨_,_,_,claim,blocks,_,term,_⟩ := src
    simp only [transmitted,rd,claim,blocks,term,Option.bind_eq_bind,Option.bind_some,parse]
  have body := transmitted_eq proof tail opened read pre parsed
  have width : ∀ d ∈ packet.trace :: packet.mask :: r.late.transcript.roots, d.length = 32 := by
    unfold verify at ok
    obtain ⟨_,sizes,_⟩ := Option.bind_eq_some_iff.mp ok
    simp [guard] at sizes
    obtain ⟨_,_,_,_,blocks,roots,_⟩ := pre
    rw [roots,initial,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨by grind,by grind,by grind,GoldLateReplay.widths blocks⟩
  intro b rest x rd src parse
  obtain rfl := Option.some.inj ((transmitted_eq b rest x rd src parse).symm.trans body)
  simp only [events,declarations,digests,body] at seen
  obtain ⟨roots,events⟩ := GoldLateReplay.split seen
  have decl : ∀ d ∈ packet.trace :: packet.mask :: r.late.transcript.roots,
      d.length = 32 ∧ Event.declare (NativeMerkle.pin d) ∈ hist :=
    fun d hit => ⟨width d hit,roots (List.mem_map.mpr ⟨d,hit,rfl⟩)⟩
  rw [List.forall_mem_cons,List.forall_mem_cons] at decl
  obtain ⟨traceDecl,maskDecl,foldDecl⟩ := decl
  obtain ⟨folds,extra⟩ := GoldLateReplay.split events
  obtain ⟨trace,blind⟩ := GoldLateReplay.split extra
  refine ⟨GoldLateReplay.layer_calls (by omega) ?_ folds layers,
    GoldLateReplay.batch_calls traceDecl trace ?_,GoldLateReplay.batch_calls maskDecl blind ?_⟩
  · rw [steps]
    exact fun _ mem => foldDecl _ (List.of_mem_zip mem).1
  · rw [size,trace_eq r.late.sel proper high] at table
    rw [show (traceSchema nonce r.late.sel r.late.transcript.header.size.log2).height =
      r.late.transcript.header.size.log2 from Nat.min_eq_left high]
    exact table
  · rw [size,auxiliary_eq r.late.sel proper high] at blindRoot
    rw [show (auxSchema nonce r.late.sel r.late.transcript.header.size.log2).height =
      r.late.transcript.header.size.log2 from Nat.min_eq_left high]
    exact blindRoot

#print axioms logged_of_replay
end GoldRotatedLate
end No

namespace No
open Encoding MerklePrefix
open NativeMerkle (Proper)
variable {hash : NativeFri.Suite}

namespace GoldLateReplay

def Raw (proper : Proper hash) (events : History) :=
  ∀ e ∈ events, ∃ msg, e = Event.digest msg (NativeMerkle.digest proper msg)

private theorem batch_raw {A : Type} (proper : Proper hash) (f : Schema A)
    (ids : List Nat) (b : BatchBytes.Batch A) : Raw proper (batch proper f ids b) :=
  (MerkleCalls.program f .raw ids b).emitted _

private theorem Raw.append {proper : Proper hash} {xs ys : History}
    (a : Raw proper xs) (b : Raw proper ys) : Raw proper (xs ++ ys) :=
  List.forall_mem_append.mpr ⟨a,b⟩

private theorem layers_raw (proper : Proper hash) (s : NativeProjection.Selection)
    (ids : List Nat) (ls : BatchBytes.Layers (PrimeField.Residue s.field)) :
    Raw proper (layers proper s ids ls) := by
  induction ls with
  | last => simp [Raw,layers]
  | step _ _ _ _ ih => exact (batch_raw _ _ _ _).append ih

theorem collect_raw {A : Type} (proper : Proper hash) (packet : GoldLate.Packet)
    (r : GoldLate.Result) (proof : Bytes) (read : BatchBytes.Reader A) (fmt : Schema A) :
    Raw proper (collect proper packet r proof read fmt) := by
  unfold collect
  dsimp only
  split
  · simp [Raw]
  · split
    · simp [Raw]
    · exact (layers_raw _ _ _ _).append ((batch_raw _ _ _ _).append (batch_raw _ _ _ _))

end GoldLateReplay

theorem GoldLate.digests_raw (proper : Proper hash) (packet : GoldLate.Packet)
    (r : GoldLate.Result) : GoldLateReplay.Raw proper (GoldLate.digests proper packet r) :=
  GoldLateReplay.collect_raw _ _ _ _ _ _

theorem GoldRotatedLate.digests_raw (proper : Proper hash) (nonce : Bytes) (packet : GoldLate.Packet)
    (r : GoldRotatedLate.Result) :
    GoldLateReplay.Raw proper (GoldRotatedLate.digests proper nonce packet r) := by
  unfold GoldRotatedLate.digests
  split
  · simp [GoldLateReplay.Raw]
  · exact (GoldLateReplay.layers_raw _ _ _ _).append
      ((GoldLateReplay.batch_raw _ _ _ _).append (GoldLateReplay.batch_raw _ _ _ _))

#print axioms GoldLate.digests_raw
#print axioms GoldRotatedLate.digests_raw
end No

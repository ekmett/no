import GoldMerkle
import GoldSampler

/- The early FRI prefix. The caller fixes n and the 32-byte context,
   checks the returned mixed rows against its own composition, then
   authenticates the remaining batches through the end of the proof. -/
namespace No.GoldFri
open Encoding MerklePrefix Merkle.Batch CheckedPaths
open GoldCubic (E)
open GoldMerkle (cubic)

abbrev Hash := Bytes → Nat → Bytes
abbrev Layer := Pin × E

def generator (d : Nat) := GoldCubic.embed (Goldilocks.radix d)
def shift := EarlyGeometry.shift GoldCubic.encoding

def start (context : Bytes) (n d : Nat) :=
  "No/gold/fri/radix2/half/v1".toUTF8.data.toList ++ context ++
    little 8 (4*n) ++ little 8 512 ++ little 8 (2^32-1) ++
    little 8 (GoldMerkle.value (Goldilocks.radix d))

-- One XOF per root. Absorb the canonical cubic response before
-- processing the next root. Exhausting the local rejection budget
-- rejects the prefix.
def rounds (hash : Hash) :
    Nat → Bytes → Bytes → Option (List Layer × Bytes × Bytes)
  | 0,state,b => some ([],state,b)
  | k+1,state,b => do
    let (root,tail) ← BatchBytes.block b
    let msg := state ++ root
    let stream := hash msg (8*256)
    guard (stream.length = 8*256)
    let beta ← GoldSampler.challenge stream
    let (rest,final,more) ← rounds hash k (msg ++ cubic.emit beta) tail
    return ((NativeMerkle.pin root,beta)::rest,final,more)

structure Header where
  commitments : List Layer
  terminal : E
  draws : List Nat

def prefixOf (hash : Hash) (n : Nat)
    (context proof : Bytes) : Option (Header × Bytes) := do
  let d := n.log2+1
  guard (context.length = 32 ∧ 256 ≤ n ∧ n ≤ 2^30 ∧ 2^n.log2 = n)
  let (roots,state,more) ← rounds hash d (start context n d) proof
  let (terminal,rest) ← cubic.read more
  let stream := hash (state ++ cubic.emit terminal) (512*4)
  let words ← BatchBytes.exactRead (BatchBytes.many NativeFri.words 512) stream
  return (⟨roots,terminal,picked d words⟩,rest)

structure Read where
  calls : History
  opened : Openings E
  rest : Bytes

-- The tail length counts remaining folds. Each layer has twice
-- as many cells as its half-domain, including the last four cells.
def batches (hash : Bytes → Pin) (ids : List Nat) (terminal : E) :
    List Layer → Bytes → Option Read
  | [],b => some ⟨[],.last terminal,b⟩
  | (root,beta)::tail,b => do
    if fit : tail.length+2 ≤ 32 then
      let (calls,result) := GoldMerkle.receive cubic (tail.length+2) fit hash root
        (paired (tail.length+1) ids) b
      let (rows,more) ← result
      let rest ← batches hash ids terminal tail more
      return ⟨rest.calls ++ calls,.step rows beta rest.opened,rest.rest⟩
    else failure

structure Packet extends Header where
  calls : History
  opened : Openings E

def Packet.mixed (p : Packet) : CheckedPaths.Rows E :=
  match p.opened with
  | .last _ => []
  | .step rows _ _ => rows

private def digest (hash : Hash) (b : Bytes) := NativeMerkle.pin (hash b 32)

def replay (hash : Hash) (d : Nat) (hdr : Header) (b : Bytes) :
    Option (Packet × Bytes) := do
  let r ← batches (digest hash) hdr.draws hdr.terminal hdr.commitments b
  guard (hdr.commitments.length = d ∧ hdr.draws.length = 512 ∧
    (∀ i ∈ hdr.draws, i < 2^d) ∧ depth r.opened = d)
  guard (layers hdr.draws (generator d) shift r.opened)
  return (⟨hdr,r.calls,r.opened⟩,r.rest)

def readChecked (hash : Hash) (n : Nat) (context proof : Bytes) :
    Option (Packet × Bytes) := do
  let (hdr,body) ← prefixOf hash n context proof
  replay hash (n.log2+1) hdr body

-- Each fold oracle is determined by its own prechallenge history.
-- Later calls can include openings from unrelated trials.
def Issued (pre : Nat → History) (log : History) : List Layer → Prop
  | [] => True
  | (root,_)::tail =>
    (∃ later, log = later ++ pre (tail.length+2)) ∧
    Event.declare root ∈ pre (tail.length+2) ∧ Issued pre log tail

noncomputable def transcript (pre : Nat → History) (terminal : E) :
    List Layer → E → E → Sampling.Transcript E
  | [],_,_ => .constant terminal
  | (root,beta)::tail,g,s =>
    if fit : tail.length+2 ≤ 32 then
      let v := GoldMerkle.oracle cubic (tail.length+2) fit (pre (tail.length+2)) root g s
      .step v beta (transcript pre terminal tail (g*g) (s*s))
    else .constant terminal

variable {suite : NativeFri.Suite} {pre : Nat → History} {log : History}
  {roots : List Layer} {ids : List Nat} {g s terminal : E} {input : Bytes} {r : Read}

private theorem digest_eq (valid : NativeMerkle.Proper suite) :
    digest suite.b3 = NativeMerkle.digest valid := by
  funext b
  exact Subtype.ext (by simp [digest,NativeMerkle.pin,valid,NativeMerkle.digest])

theorem authenticated (valid : NativeMerkle.Proper suite)
    (safe : Safe log) (issued : Issued pre log roots) (logged : r.calls ⊆ log)
    (cert : g^(2^roots.length : Nat) = -1) (nz : s ≠ 0)
    (hit : batches (digest suite.b3) ids terminal roots input = some r) :
    depth r.opened = roots.length ∧
      Auth ids g s (transcript pre terminal roots g s) r.opened := by
  rw [digest_eq valid] at hit
  induction roots generalizing g s input r with
  | nil =>
    simp only [batches,Option.some.injEq] at hit
    subst r
    exact ⟨rfl,.last⟩
  | cons layer tail ih =>
    obtain ⟨root,beta⟩ := layer
    rw [batches] at hit
    split at hit
    · rename_i fit
      let result := GoldMerkle.receive cubic (tail.length+2) fit
        (NativeMerkle.digest valid) root (paired (tail.length+1) ids) input
      obtain ⟨⟨rows,b⟩,read,next⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨rest,step,done⟩ := Option.bind_eq_some_iff.mp next
      cases done
      obtain ⟨⟨later,eq⟩,decl,prior⟩ := issued
      have calls : result.1 ⊆ log :=
        fun _ mem => logged (List.mem_append_right _ mem)
      have sub : rest.calls ⊆ log :=
        fun _ mem => logged (List.mem_append_left _ mem)
      rw [List.length_cons] at cert
      have sep : (Coset.points (2^(tail.length+2)) g s).Nodup := by
        rw [Nat.pow_succ']
        exact Coset.distinct cert GoldCubic.odd nz
      obtain ⟨len,auth⟩ := ih prior sub
        (Coset.squared_certificate (by rw [Nat.pow_succ'] at cert; exact cert))
        (show s*s ≠ 0 by grind) step
      rw [eq] at safe calls
      have here := GoldMerkle.authenticated valid safe decl sep (paired_range _ _) calls read
      rw [transcript,dif_pos fit]
      refine ⟨by simp [depth,len],.step ?_ auth⟩
      rw [len]
      exact here
    · contradiction

variable {hdr : Header} {d n : Nat} {context proof tail : Bytes} {p : Packet}

theorem replayed {hash : Hash} (hit : replay hash d hdr input = some (p,tail)) :
    p.toHeader = hdr ∧
    batches (digest hash) p.draws p.terminal p.commitments input =
      some ⟨p.calls,p.opened,tail⟩ ∧
    p.commitments.length = d ∧ p.draws.length = 512 ∧
    (∀ i ∈ p.draws, i < 2^d) ∧ depth p.opened = d ∧
    layers p.draws (generator d) shift p.opened = true := by
  obtain ⟨r,read,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,shape,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,ok,done⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
  have shape' : hdr.commitments.length = d ∧ hdr.draws.length = 512 ∧
      (∀ i ∈ hdr.draws, i < 2^d) ∧ depth r.opened = d := by simpa [guard] using shape
  exact ⟨rfl,read,shape'.1,shape'.2.1,shape'.2.2.1,shape'.2.2.2,by simpa [guard] using ok⟩

private theorem mixed {t : Sampling.Transcript E} {p : Packet}
    (auth : Auth p.draws g s t p.opened)
    (depthOK : depth p.opened = d) (pos : 0 < d) (i : Nat) (hit : i ∈ paired d p.draws) :
    p.mixed.lookup i = some (Sampling.values t (s*g^i)) := by
  have eq := auth.read (i:=i) (by rwa [depthOK])
  unfold Packet.mixed
  cases h : p.opened with
  | last => simp [h,depth] at depthOK; omega
  | step => rw [h] at eq; exact eq

-- All checked indices refer to the first half of the original
-- domain, in draw order and with multiplicities preserved.
def Observed (d : Nat) (pre : Nat → History) (p : Packet) :=
  let g := generator d
  let t := transcript pre p.terminal p.commitments g shift
  Sampling.bound t + 1 = 2^d ∧ p.draws.length = 512 ∧
    ∀ i ∈ p.draws,
      let x := shift*g^i
      i < 2^d ∧ Sampling.accepts t x ∧
        p.mixed.lookup i = some (Sampling.values t x) ∧
        p.mixed.lookup (i+2^d) = some (Sampling.values t (-x))

theorem observed (valid : NativeMerkle.Proper suite)
    (safe : Safe log) (issued : Issued pre log p.commitments) (logged : p.calls ⊆ log)
    (pos : 0 < d) (fit : d ≤ 31)
    (hit : replay suite.b3 d hdr input = some (p,tail)) : Observed d pre p := by
  obtain ⟨_,read,len,count,range,deep,ok⟩ := replayed hit
  let g := generator d
  let t := transcript pre p.terminal p.commitments g shift
  have cert : g^(2^d : Nat) = -1 := GoldCubic.radix_ok fit
  have auth : Auth p.draws g shift t p.opened :=
    (authenticated valid safe issued logged (by rw [len]; exact cert)
      (EarlyGeometry.shift_nonzero GoldCubic.encoding) read).2
  have rate : Sampling.bound t+1 = 2^d := by rw [auth.rate,deep]
  refine ⟨rate,count,?_⟩
  intro i mem
  have small := range i mem
  have onPath := (layers_iff auth).mp ok i mem
  have pass := (Coset.indexed_iff (t:=t) (by rw [rate]; exact cert) i).mp onPath
  rw [rate,Nat.mod_eq_of_lt small] at pass
  have base : i ∈ paired d p.draws := List.mem_flatMap.mpr ⟨i,mem,by simp [Nat.mod_eq_of_lt small]⟩
  have neg : i+2^d ∈ paired d p.draws := List.mem_flatMap.mpr ⟨i,mem,by simp [Nat.mod_eq_of_lt small]⟩
  refine ⟨small,pass,mixed auth deep pos i base,?_⟩
  have other := mixed auth deep pos _ neg
  rw [Nat.add_comm i (2^d),Coset.paired_index cert] at other
  rw [Nat.add_comm i (2^d)]
  exact other

theorem extracted {hash : Hash} (hit : readChecked hash n context proof = some (p,tail)) :
    context.length = 32 ∧ 256 ≤ n ∧ n ≤ 2^30 ∧ 2^n.log2 = n ∧
      ∃ b, prefixOf hash n context proof = some (p.toHeader,b) ∧
        replay hash (n.log2+1) p.toHeader b = some (p,tail) := by
  obtain ⟨⟨hdr,b⟩,parsed,checked⟩ := Option.bind_eq_some_iff.mp hit
  have eq := (replayed checked).1
  have ⟨_,shape,_⟩ := Option.bind_eq_some_iff.mp parsed
  have bounds : context.length = 32 ∧ 256 ≤ n ∧ n ≤ 2^30 ∧ 2^n.log2 = n := by
    simpa [guard] using shape
  rw [eq]
  exact ⟨bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2,b,parsed,checked⟩

-- The path block follows all ordered roots, challenges and the
-- terminal. No row or auxiliary Merkle digest enters its input.
theorem queries {hash : Hash} (hit : readChecked hash n context proof = some (p,tail)) :
    let d := n.log2+1
    ∃ state rest more words,
      rounds hash d (start context n d) proof = some (p.commitments,state,rest) ∧
      cubic.read rest = some (p.terminal,more) ∧
      BatchBytes.exactRead (BatchBytes.many NativeFri.words 512)
        (hash (state ++ cubic.emit p.terminal) (512*4)) = some words ∧
      p.draws = picked d words ∧ replay hash d p.toHeader more = some (p,tail) := by
  obtain ⟨_,_,_,_,_,parsed,checked⟩ := extracted hit
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨roots,state,rest⟩,got,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨term,more⟩,cell,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨words,read,done⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨eq,rfl⟩ := Prod.mk.inj (Option.some.inj done)
  intro d
  refine ⟨state,rest,more,words,?_,?_,?_,?_,checked⟩
  · rw [← eq]; exact got
  · rw [← eq]; exact cell
  · rw [← eq]; exact read
  · rw [← eq]

theorem accepted (valid : NativeMerkle.Proper suite)
    (safe : Safe log) (issued : Issued pre log p.commitments) (logged : p.calls ⊆ log)
    (hit : readChecked suite.b3 n context proof = some (p,tail)) :
    Observed (n.log2+1) pre p := by
  obtain ⟨_,_,le,_,_,_,checked⟩ := extracted hit
  have small : n.log2 < 31 := (Nat.log2_lt (by omega)).mpr (by omega)
  exact observed valid safe issued logged (Nat.succ_pos _) small checked

theorem generator_eq (P : Nat) :
    generator (EarlyGeometry.depth P + 1) = EarlyGeometry.outer GoldCubic.encoding P := by
  rw [generator,Goldilocks.radix,GoldCubic.embed_pow,EarlyGeometry.outer]
  rw [show 31-(EarlyGeometry.depth P + 1) = 30-EarlyGeometry.depth P by omega]
  rfl

-- The application supplies the equality of the two opened cells with
-- its computed composition, including any mask. This check cannot be
-- inferred from the scalar FRI proof alone.
def Composed (P : Nat) (p : Packet) (v : Batch.Col E) :=
  ∀ i ∈ p.draws, i < 2^(EarlyGeometry.depth P+1) →
    p.mixed.lookup i = some (v (GoldMerkle.point P i)) ∧
    p.mixed.lookup (i+2^(EarlyGeometry.depth P+1)) = some (v (-GoldMerkle.point P i))

theorem checked {P : Nat} {v : Batch.Col E}
    (valid : NativeMerkle.Proper suite)
    (safe : Safe log) (issued : Issued pre log p.commitments) (logged : p.calls ⊆ log)
    (hit : readChecked suite.b3 (2^EarlyGeometry.depth P) context proof = some (p,tail))
    (composed : Composed P p v) :
    let k := EarlyGeometry.depth P
    let t := transcript pre p.terminal p.commitments
      (EarlyGeometry.outer GoldCubic.encoding P) shift
    let points := p.draws.map (GoldMerkle.point P)
    Sampling.bound t = 2*2^k-1 ∧
      points ∈ Sampling.draws (EarlyGeometry.pairs GoldCubic.encoding P) 512 ∧
      ∀ x ∈ points, Combined.Checked t v x := by
  have ok := accepted valid safe issued logged hit
  rw [Nat.log2_two_pow] at ok
  unfold Observed at ok
  rw [generator_eq] at ok
  obtain ⟨rate,len,all⟩ := ok
  rw [Nat.pow_succ'] at rate
  refine ⟨by rw [← rate,Nat.add_sub_cancel],?_,?_⟩
  · refine sampled (by rw [List.length_map,len]) ?_
    intro x mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    have small := (all i hi).1
    rw [Nat.pow_succ'] at small
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr small,rfl⟩
  · intro x mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    obtain ⟨small,folds,left,right⟩ := all i hi
    obtain ⟨one,two⟩ := composed i hi small
    exact ⟨folds,Option.some.inj (left.symm.trans one),Option.some.inj (right.symm.trans two)⟩

#print axioms authenticated
#print axioms queries
#print axioms accepted
#print axioms checked
end No.GoldFri

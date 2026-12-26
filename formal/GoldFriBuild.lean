import GoldFri
import CausalFri

/- Deterministic early FRI from the mixed evaluation vector. The
   polynomial extension is used only to justify honest folds. Each
   root is fixed before the corresponding cubic challenge. -/
namespace No.GoldFriBuild
open Encoding HonestFri
open GoldCubic (E)
open GoldMerkle (cubic)
open Sampling (Transcript accepts values)
open GoldFri (generator shift Hash)
open CausalFri (Strategy)

def digest (hash : Hash) (m : Bytes) := NativeMerkle.pin (hash m 32)

-- Only the scalar projection of HonestFri.Hashes is used for FRI.
-- The two trace batches and optional mask are committed separately.
def hashes (hash : Hash) : Hashes E where
  scalar k := (cubic.format (min k 32) (Nat.min_le_right ..)).hashes (digest hash)
  trace := ⟨fun _ => [],fun _ _ => []⟩
  wrap := id

theorem sized (hash : Hash) (k : Nat) : Sized ((hashes hash).scalar k) := by
  constructor
  · intro i x
    exact (digest hash _).property
  · intro x y hx hy
    simp only [hashes, MerklePrefix.Format.hashes, MerklePrefix.Schema.hashes,
      hx,hy,and_self,if_true]
    exact (digest hash _).property

-- A proper 32-byte oracle needs no length correction by NativeMerkle.pin.
theorem leaf {hash : Hash} (proper : ∀ m, (hash m 32).length = 32)
    {k : Nat} (fit : k ≤ 32) (i : Nat) (x : E) :
    ((hashes hash).scalar k).leaf (i,x) =
      hash ("No/gold/merkle/row/v1".toUTF8.data.toList ++ little 8 3 ++ little 8 (2^k) ++
        little 8 1 ++ little 8 i ++ cubic.emit x) 32 := by
  simp only [hashes,Nat.min_eq_left fit,MerklePrefix.Format.hashes,
    MerklePrefix.Schema.hashes,MerklePrefix.Format.schema,digest,NativeMerkle.pin,
    dif_pos (proper _),GoldMerkle.Code.leaf]
  rfl

theorem node {hash : Hash} (proper : ∀ m, (hash m 32).length = 32)
    (k : Nat) {left right : Bytes} (hl : left.length = 32) (hr : right.length = 32) :
    ((hashes hash).scalar k).node left right =
      hash (MerklePrefix.parent left right) 32 := by
  simp only [hashes,MerklePrefix.Format.hashes,MerklePrefix.Schema.hashes,hl,hr,
    and_self,if_true,digest,NativeMerkle.pin,dif_pos (proper _)]
  rfl

def layers (hash : Hash) (g s : E) (t : Transcript E) : List GoldFri.Layer :=
  ((roots (hashes hash) g s t).map NativeMerkle.pin).zip (betas t)

structure Output where
  t : Transcript E
  ids : List Nat

def domain (n : Nat) := Coset.points (4*n) (generator (n.log2+1)) shift

def play (hash : Hash) (g s : E) (msg : Bytes) :
    {r : Nat} → {v : E → E} → Strategy E r v → Option (Transcript E × Bytes)
  | _, _, .last c => some (.constant c,msg)
  | r+1, _, .step v _ _ more => do
    let d := root ((hashes hash).scalar (r+2)) (atIndex g s v) (r+2)
    let input := msg ++ d
    let stream := hash input (8*256)
    guard (stream.length = 8*256)
    let beta ← GoldSampler.challenge stream
    let (t,last) ← play hash (g*g) (s*s) (input ++ cubic.emit beta) (more beta)
    return (.step v beta t,last)

-- Follow only the branch chosen by each successful bounded draw.
-- Include the failing input itself if the sampler runs out of words.
def requests (hash : Hash) (g s : E) (msg : Bytes) :
    {r : Nat} → {v : E → E} → Strategy E r v → List Bytes
  | _, _, .last _ => []
  | r+1, _, .step v _ _ more =>
    let d := root ((hashes hash).scalar (r+2)) (atIndex g s v) (r+2)
    let input := msg ++ d
    input :: match GoldSampler.challenge (hash input (8*256)) with
      | none => []
      | some beta => requests hash (g*g) (s*s) (input ++ cubic.emit beta) (more beta)

noncomputable section
open Classical

-- Normalize the vector before choosing its polynomial extension, so
-- even the off-domain branches depend only on the supplied cells.
def restrict (n : Nat) (v : E → E) : E → E :=
  fun x => if x ∈ domain n then v x else 0

private def run (hash : Hash) (n : Nat) (context : Bytes) (v : E → E) : Option Output := do
  let d := n.log2+1
  guard (context.length = 32 ∧ 256 ≤ n ∧ n ≤ 2^30 ∧ 2^n.log2 = n)
  if fit : Composition.Fits (domain n) (2^d-1) v then
    let strategy := Classical.choice (CausalFri.strategy GoldCubic.odd fit.choose_spec.1)
    let (t,last) ← play hash (generator d) shift (GoldFri.start context n d) strategy
    let bytes := hash (last ++ cubic.emit (terminal t)) (512*4)
    let words ← BatchBytes.exactRead (BatchBytes.many NativeFri.words 512) bytes
    return ⟨t,CheckedPaths.picked d words⟩
  else failure

def build (hash : Hash) (n : Nat) (context : Bytes) (v : E → E) :=
  run hash n context (restrict n v)

def inputs (hash : Hash) (n : Nat) (context : Bytes) (v : E → E) :=
  let d := n.log2+1
  if fit : Composition.Fits (domain n) (2^d-1) (restrict n v) then
    let a := Classical.choice (CausalFri.strategy GoldCubic.odd fit.choose_spec.1)
    requests hash (generator d) shift (GoldFri.start context n d) a
  else []

variable {hash : Hash} {d n : Nat} {context msg final : Bytes} {g s : E} {v : E → E}
  {t : Transcript E} {out : Output}

theorem replay {a : Strategy E d v} (ok : play hash g s msg a = some (t,final)) :
    (betas t).length = d ∧ values t = v ∧ (∀ x, x ≠ 0 → accepts t x) ∧
    ∀ tail, GoldFri.rounds hash d msg ((roots (hashes hash) g s t).flatten ++ tail) =
      some (layers hash g s t,final,tail) := by
  induction a generalizing t final g s msg with
  | last c =>
    rw [play] at ok
    cases ok
    exact ⟨rfl,rfl,fun _ _ => trivial,fun _ => rfl⟩
  | @step r f next fold more ih =>
    rw [play] at ok
    obtain ⟨_,width,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨beta,draw,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨rest,last⟩,ran,done⟩ := Option.bind_eq_some_iff.mp ok
    cases done
    obtain ⟨len,head,accept,replayed⟩ := ih beta ran
    refine ⟨by simp [betas,len],rfl,?_,?_⟩
    · intro x nz
      exact ⟨by rw [head]; exact fold beta x nz,accept (x*x) (by grind)⟩
    · intro tail
      let digest := root ((hashes hash).scalar (r+2)) (atIndex g s f) (r+2)
      let input := msg ++ digest
      have first : commitment (hashes hash) g s (.step f beta rest) = digest := by
        simp [digest,commitment,betas,len,values]
      have size : digest.length = 32 := by
        rw [← first]
        exact later_roots (sized hash) g s (.step f beta rest) _ List.mem_cons_self
      have block (b : Bytes) : BatchBytes.block (digest ++ b) = some (digest,b) :=
        BatchBytes.block_iff.mpr ⟨size,rfl⟩
      have count : (hash input (8*256)).length = 8*256 := by simpa [guard] using width
      change GoldSampler.challenge (hash input (8*256)) = some beta at draw
      simp only [layers,roots,betas,first,List.flatten_cons,List.append_assoc,GoldFri.rounds,
        block,Option.bind_eq_bind,Option.bind_some]
      simp only [input,count,draw,guard] at replayed ⊢
      have decoded := replayed tail
      simp only [layers,List.append_assoc] at decoded
      simp [digest,decoded]

theorem sources (ok : build hash n context v = some out) :
    let d := n.log2 + 1
    (context.length = 32 ∧ 256 ≤ n ∧ n ≤ 2^30 ∧ 2^n.log2 = n) ∧
    ∃ f, ∃ a : Strategy E d f, ∃ final words,
      Polynomial.Degree (2^d-1) f ∧ (∀ x ∈ domain n, f x = v x) ∧
      play hash (generator d) shift (GoldFri.start context n d) a = some (out.t,final) ∧
      BatchBytes.exactRead (BatchBytes.many NativeFri.words 512)
        (hash (final ++ cubic.emit (terminal out.t)) (512*4)) = some words ∧
      out.ids = CheckedPaths.picked d words := by
  unfold build run at ok
  obtain ⟨_,shape,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i fit
  obtain ⟨⟨t,last⟩,played,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨words,read,done⟩ := Option.bind_eq_some_iff.mp ok
  cases done
  refine ⟨by simpa [guard] using shape,fit.choose,_,last,words,fit.choose_spec.1,?_,played,read,rfl⟩
  intro x hx
  rw [fit.choose_spec.2 x hx,restrict,if_pos hx]

theorem dimensions (ok : build hash n context v = some out) :
    (betas out.t).length = n.log2+1 ∧ out.ids.length = 512 := by
  obtain ⟨_,_,_,_,_,_,_,played,read,ids⟩ := sources ok
  have size := NativeMerkle.many_length (BatchBytes.exact_iff.mp read)
  exact ⟨(replay played).1,by rw [ids,CheckedPaths.picked,List.length_map,size]⟩

theorem range (ok : build hash n context v = some out) :
    ∀ i ∈ out.ids, i < 2*n := by
  obtain ⟨bounds,_,_,_,words,_,_,_,_,ids⟩ := sources ok
  have rate : 2^(n.log2+1) = 2*n := by rw [Nat.pow_succ',bounds.2.2.2]
  rw [ids,← rate]
  exact CheckedPaths.picked_lt _ _

def prefixBytes (hash : Hash) (n : Nat) (out : Output) :=
  (roots (hashes hash) (generator (n.log2+1)) shift out.t).flatten ++
    cubic.emit (terminal out.t)

def header (hash : Hash) (n : Nat) (out : Output) : GoldFri.Header :=
  ⟨layers hash (generator (n.log2+1)) shift out.t,terminal out.t,out.ids⟩

theorem honest (ok : build hash n context v = some out) :
    (∀ x ∈ domain n, values out.t x = v x) ∧ (∀ x, x ≠ 0 → accepts out.t x) := by
  obtain ⟨_,_,_,_,_,_,same,played,_⟩ := sources ok
  obtain ⟨_,eq,accepted,_⟩ := replay played
  exact ⟨by rw [eq]; exact same,accepted⟩

-- Gamma is the complete folded transcript state, before appending the
-- 24-byte constant. No opening or Merkle sibling enters the path query.
theorem queries (ok : build hash n context v = some out) :
    let d := n.log2 + 1
    ∃ gamma words,
      (∀ tail, GoldFri.rounds hash d (GoldFri.start context n d)
        ((roots (hashes hash) (generator d) shift out.t).flatten ++ tail) =
          some ((header hash n out).commitments,gamma,tail)) ∧
      BatchBytes.exactRead (BatchBytes.many NativeFri.words 512)
        (hash (gamma ++ cubic.emit (terminal out.t)) (512*4)) = some words ∧
      out.ids = CheckedPaths.picked d words ∧ words.length = 512 := by
  obtain ⟨_,_,_,last,words,_,_,played,read,ids⟩ := sources ok
  exact ⟨last,words,(replay played).2.2.2,read,ids,
    NativeMerkle.many_length (BatchBytes.exact_iff.mp read)⟩

theorem decoded (ok : build hash n context v = some out) (tail : Bytes) :
    GoldFri.prefixOf hash n context (prefixBytes hash n out ++ tail) =
      some (header hash n out,tail) := by
  obtain ⟨state,words,rounds,read,ids,_⟩ := queries ok
  have bounds := (sources ok).1
  have cell := GoldMerkle.roundtrip cubic (terminal out.t) tail
  unfold GoldFri.prefixOf prefixBytes
  rw [List.append_assoc]
  simp only [guard,if_pos bounds,Option.bind_eq_bind,Option.bind_some,pure,rounds,cell,read]
  simp [header,ids]

-- Two oracles agreeing on this coset induce the same transcript and
-- the same decision to abort, even if unrelated elsewhere.
theorem determined {w : E → E} (agree : ∀ x ∈ domain n, v x = w x) :
    build hash n context v = build hash n context w := by
  have eq : restrict n v = restrict n w := by
    funext x
    by_cases hx : x ∈ domain n
    · simp [restrict,hx,agree x hx]
    · simp [restrict,hx]
  rw [build,build,eq]

private theorem count (a : Strategy E d v) : (requests hash g s msg a).length ≤ d := by
  induction a generalizing g s msg with
  | last => exact Nat.le_refl _
  | step _ _ _ _ ih =>
    rw [requests,List.length_cons]
    apply Nat.succ_le_succ
    split
    · exact Nat.zero_le _
    · exact ih _

theorem bounded (hash : Hash) (n : Nat) (context : Bytes) (v : E → E) :
    (inputs hash n context v).length ≤ n.log2+1 := by
  unfold inputs
  dsimp only
  split
  · exact count _
  · exact Nat.zero_le _

-- Both challenge and path sampling ask for 2048 bytes. An insufficient
-- number of canonical words is a refusal, never a replacement challenge.
private theorem played (a : Strategy E d v)
    (size : ∀ input, (hash input (8*256)).length = 8*256)
    (ready : ∀ input ∈ requests hash g s msg a,
      ∃ b, GoldSampler.challenge (hash input (8*256)) = some b) :
    ∃ t final, play hash g s msg a = some (t,final) := by
  induction a generalizing g s msg with
  | last c => exact ⟨_,_,rfl⟩
  | @step r f next fold more ih =>
    let input := msg ++ root ((hashes hash).scalar (r+2)) (atIndex g s f) (r+2)
    rw [requests,List.forall_mem_cons] at ready
    obtain ⟨beta,draw⟩ := ready.1
    have cont := ready.2
    rw [draw] at cont
    obtain ⟨tail,last,success⟩ :=
      ih beta (g:=g*g) (s:=s*s) (msg:=input ++ cubic.emit beta) cont
    exact ⟨.step f beta tail,last,by
      rw [play]
      simp only [input,guard,size,draw,if_true,success,Option.bind_eq_bind,
        Option.bind_some,pure] at success ⊢⟩

theorem available (bounds : context.length = 32 ∧ 256 ≤ n ∧ n ≤ 2^30 ∧ 2^n.log2 = n)
    (fit : Composition.Fits (domain n) (2*n-1) v)
    (size : ∀ input, (hash input (8*256)).length = 8*256)
    (ready : ∀ input ∈ inputs hash n context v,
      ∃ b, GoldSampler.challenge (hash input (8*256)) = some b) :
    ∃ out, build hash n context v = some out := by
  let d := n.log2+1
  have low : Composition.Fits (domain n) (2^d-1) (restrict n v) := by
    rw [show 2^d = 2*n by rw [show d = n.log2+1 from rfl,Nat.pow_succ',bounds.2.2.2]]
    obtain ⟨f,deg,eq⟩ := fit
    exact ⟨f,deg,fun x hx => by rw [restrict,if_pos hx,eq x hx]⟩
  let a := Classical.choice (CausalFri.strategy GoldCubic.odd low.choose_spec.1)
  unfold inputs at ready
  rw [dif_pos low] at ready
  obtain ⟨t,final,ok⟩ := played (g:=generator d) (s:=shift)
    (msg:=GoldFri.start context n d) a size ready
  obtain ⟨words,read,_⟩ := CausalFri.query_words (m:=512)
    (size (final ++ cubic.emit (terminal t)))
  have found := BatchBytes.exact_iff.mpr read
  unfold build run
  simp only [guard,if_pos bounds,Option.bind_eq_bind,Option.bind_some,pure]
  rw [dif_pos low]
  change ∃ out, (play hash (generator d) shift (GoldFri.start context n d) a >>= _) = some out
  rw [ok]
  exact ⟨⟨t,CheckedPaths.picked d words⟩,by
    simp only [Option.bind_eq_bind,Option.bind_some,found]
    rfl⟩

theorem refused (bounds : context.length = 32 ∧ 256 ≤ n ∧ n ≤ 2^30 ∧ 2^n.log2 = n)
    (fit : Composition.Fits (domain n) (2*n-1) v)
    (size : ∀ input, (hash input (8*256)).length = 8*256)
    (stop : build hash n context v = none) :
    ∃ input ∈ inputs hash n context v, GoldSampler.challenge (hash input (8*256)) = none := by
  apply Classical.byContradiction
  intro no
  have ready : ∀ input ∈ inputs hash n context v,
      ∃ b, GoldSampler.challenge (hash input (8*256)) = some b := by
    intro input hit
    cases eq : GoldSampler.challenge (hash input (8*256)) with
    | none => exact False.elim (no ⟨input,hit,eq⟩)
    | some b => exact ⟨b,rfl⟩
  obtain ⟨_,done⟩ := available bounds fit size ready
  rw [stop] at done
  contradiction

theorem complete (bounds : context.length = 32 ∧ 256 ≤ n ∧ n ≤ 2^30 ∧ 2^n.log2 = n)
    (fit : Composition.Fits (domain n) (2*n-1) v)
    (size : ∀ input, (hash input (8*256)).length = 8*256)
    (ready : ∀ input, ∃ b, GoldSampler.challenge (hash input (8*256)) = some b) :
    ∃ out, build hash n context v = some out :=
  available bounds fit size (fun i _ => ready i)

end

#print axioms leaf
#print axioms node
#print axioms replay
#print axioms sources
#print axioms dimensions
#print axioms range
#print axioms honest
#print axioms queries
#print axioms decoded
#print axioms determined
#print axioms bounded
#print axioms available
#print axioms refused
#print axioms complete
end No.GoldFriBuild

import GoldFriBuild

/- The canonical cubic scalar tree uses no salts. Its entire opening
   can be computed from the mixed vector and the public transcript.
   Preserve the unread suffix for the protected tables. -/
namespace No.GoldFriRead
open Encoding HonestFri
open GoldFriBuild (digest hashes layers sized)
open GoldCubic (E)
open GoldMerkle (cubic)
open Merkle.Batch (paired paired_range)
open Sampling (Transcript)
open MerklePrefix (History)

variable (hash : GoldFri.Hash) (ids : List Nat) (g s : E) (t : Transcript E)

def body := batches cubic.emit (scalar (hashes hash) ids g s t)

private theorem one (k : Nat) (fit : k+2 ≤ 32) (row : Nat → E) (tail : Bytes)
    (live : ∃ i, i ∈ ids) :
    let h := (hashes hash).scalar (k+2)
    let is := paired (k+1) ids
    let pkt := opened h row (k+2) is
    (GoldMerkle.receive cubic (k+2) fit (digest hash)
      (NativeMerkle.pin (root h row (k+2))) is (payload cubic.emit pkt ++ tail)).2 =
      some (pkt.index is,tail) := by
  intro h is pkt
  have signed : ∃ i, i ∈ is := by
    obtain ⟨i,hi⟩ := live
    exact ⟨i%2^(k+1),List.mem_flatMap.mpr ⟨i,hi,by simp⟩⟩
  have read := decode_batch (sized hash (k+2))
    (fun x b => (cubic.read_iff (x:=x) (tail:=b)).mpr rfl) row (k+2) is tail
  have valid := recovers (h:=h) row (paired_range (k+1) ids) signed
  have len : (root h row (k+2)).length = 32 := by
    show (Merkle.root h (Merkle.Batch.segment row 0 (k+2))).length = 32
    generalize 0 = start
    generalize k+2 = n
    have size : Sized h := sized hash _
    induction n generalizing start with
    | zero => exact size.leaf _ _
    | succ n ih => exact size.node _ _ (ih _) (ih _)
  let fmt := (cubic.format (k+2) fit).schema
  have same : fmt.hashes (digest hash) = h := by
    simp only [h,hashes,Nat.min_eq_left fit,fmt]
  have decoded : BatchBytes.readBatch cubic.read (k+2) is (payload cubic.emit pkt ++ tail) =
      some (pkt,tail) := read
  have height : fmt.height = k+2 := rfl
  have cert : pkt.root h (k+2) is = some (root h row (k+2)) := valid
  unfold fmt at height same
  simp only [GoldMerkle.receive,show cubic.width = 0 ↔ False by decide,if_false,
    MerkleCalls.receive,decoded,MerkleCalls.erase,height,same,cert,
    MerklePrefix.Kind.wrap,Option.map_some,NativeMerkle.pin,dif_pos len,if_true]

theorem dimensions :
    (layers hash g s t).length = (betas t).length := by
  simp [layers,(HonestFri.dimensions (hashes hash) [] g s t).2.2]

theorem read (fit : (betas t).length + 1 ≤ 32) (live : ∃ i, i ∈ ids) (tail : Bytes) :
    ∃ calls, GoldFri.batches (digest hash) ids (terminal t) (layers hash g s t)
      (body hash ids g s t ++ tail) =
      some ⟨calls,(scalar (hashes hash) ids g s t).openings ids,tail⟩ := by
  induction t generalizing g s with
  | constant => exact ⟨[],rfl⟩
  | step v b t ih =>
    have small : (betas t).length+2 ≤ 32 := fit
    let hs := hashes hash
    let id := paired ((betas t).length+1) ids
    let row := atIndex g s v
    let pkt := opened (hs.scalar ((betas t).length+2)) row ((betas t).length+2) id
    let rest := body hash ids (g*g) (s*s) t ++ tail
    let more := layers hash (g*g) (s*s) t
    have limit : more.length+2 ≤ 32 := by rw [show more.length = _ from dimensions ..]; exact small
    let commit := commitment hs g s (.step v b t)
    let output := GoldMerkle.receive cubic (more.length+2) limit (digest hash)
      (NativeMerkle.pin commit) (paired (more.length+1) ids) (payload cubic.emit pkt ++ rest)
    have head : output.2 = some (pkt.index id,rest) := by
      unfold output
      have eq : more.length = (betas t).length := dimensions ..
      simp only [eq]
      exact one hash ids _ small row rest live
    obtain ⟨calls,read⟩ := ih (g*g) (s*s) (by omega)
    refine ⟨calls ++ output.1,?_⟩
    have step : layers hash g s (.step v b t) =
        (NativeMerkle.pin commit,b)::more := rfl
    have bytes : body hash ids g s (.step v b t) ++ tail = payload cubic.emit pkt ++ rest := by
      exact List.append_assoc _ _ _
    rw [step,terminal,bytes,GoldFri.batches,dif_pos limit]
    have size := (HonestFri.dimensions hs ids (g*g) (s*s) t).1
    change (do
      let (rows,moreBytes) ← output.2
      let r ← GoldFri.batches (digest hash) ids (terminal t) more moreBytes
      pure (GoldFri.Read.mk (r.calls ++ output.1) (.step rows b r.opened) r.rest)) = _
    rw [head]
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [read,scalar,BatchBytes.Layers.openings]
    change (scalar (hashes hash) ids (g*g) (s*s) t).rounds = _ at size
    rw [size]
    rfl

open GoldFri (generator shift)
open GoldFriBuild (build Output prefixBytes header)
variable {hash} {n : Nat} {ctx : Bytes} {V : E → E} {out : Output}

def stream (hash : GoldFri.Hash) (n : Nat) (out : Output) :=
  prefixBytes hash n out ++ body hash out.ids (generator (n.log2+1)) shift out.t

theorem decode (limit : n.log2 ≤ 30) (ok : build hash n ctx V = some out) (tail : Bytes) :
    ∃ pkt, GoldFri.readChecked hash n ctx (stream hash n out ++ tail) = some (pkt,tail) ∧
      pkt.toHeader = header hash n out ∧
      CheckedPaths.Auth out.ids (generator (n.log2+1)) shift out.t pkt.opened := by
  let d := n.log2+1
  let g := generator d
  let o := (scalar (hashes hash) out.ids g shift out.t).openings out.ids
  have depth : (betas out.t).length = d := (GoldFriBuild.dimensions ok).1
  have count := (GoldFriBuild.dimensions ok).2
  have live : ∃ i, i ∈ out.ids := List.exists_mem_of_ne_nil _ (by
    intro empty
    rw [empty] at count
    contradiction)
  have inside : ∀ i ∈ out.ids, i < 2^d := by
    obtain ⟨_,words,_,_,ids,_⟩ := GoldFriBuild.queries ok
    rw [ids]
    exact CheckedPaths.picked_lt d words
  have auth : CheckedPaths.Auth out.ids g shift out.t o :=
    (HonestFri.authenticated _ _ _ _ live).2
  have len : CheckedPaths.depth o = d :=
    (HonestFri.dimensions (hashes hash) out.ids g shift out.t).2.1.trans depth
  have rate := auth.rate.trans (congrArg (2^·) len)
  have cert : g^(2^d) = -1 := GoldCubic.radix_ok (by unfold d; omega : d ≤ 31)
  have passes : CheckedPaths.layers out.ids g shift o = true := by
    apply (CheckedPaths.layers_iff auth).mpr
    intro i hi
    rw [Coset.indexed_iff (by rw [rate]; exact cert)]
    apply (GoldFriBuild.honest ok).2
    rw [rate,Nat.mod_eq_of_lt (inside _ hi)]
    apply Coset.nonzero cert GoldCubic.odd (EarlyGeometry.shift_nonzero _)
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr
      (Nat.lt_of_lt_of_le (inside _ hi) (by omega)),rfl⟩
  obtain ⟨calls,batches⟩ := read hash out.ids g shift out.t
    (by rw [depth]; unfold d; omega) live tail
  let hdr := header hash n out
  let packet : GoldFri.Packet := ⟨hdr,calls,o⟩
  refine ⟨packet,?_,rfl,auth⟩
  rw [GoldFri.readChecked,stream,List.append_assoc,GoldFriBuild.decoded ok]
  change GoldFri.replay hash d hdr (body hash out.ids g shift out.t ++ tail) = some (packet,tail)
  have shape : hdr.commitments.length = d := (dimensions hash g shift out.t).trans depth
  change GoldFri.batches _ hdr.draws hdr.terminal hdr.commitments _ = some ⟨calls,o,tail⟩ at batches
  unfold GoldFri.replay
  refine Option.bind_eq_some_iff.mpr ⟨_,batches,?_⟩
  change (do
    guard (hdr.commitments.length = d ∧ out.ids.length = 512 ∧
      (∀ i ∈ out.ids, i < 2^d) ∧ CheckedPaths.depth o = d)
    guard (CheckedPaths.layers out.ids g shift o)
    pure (packet,tail)) = _
  simp [guard,shape,count,len,passes,if_pos inside]

#print axioms read
#print axioms decode
end No.GoldFriRead

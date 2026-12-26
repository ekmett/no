import ProtectedWire
import GoldLateAccept

/- Recover the actual verifier batches from the five ordered trees.
   All parser statements retain the following proof bytes exactly. -/
namespace No.GoldHonestBatch
open Encoding Merkle.Batch SaltedMerkle ProtectedWire
open CheckedPaths (Matches)
open GoldCubic (E)

def Gold (hash : NativeFri.Suite) (roots : GoldTables.Roots)
    (g : Nat) (draws : List Nat) (body : Bytes)
    (bits : Nat → GoldTables.First) (helper : Nat → GoldTables.Last) (mask : Nat → E) :=
  let ids := GoldMerkle.indices g draws
  let signs := paired (g+1) draws
  ∃ first last blind s t,
    GoldTables.table hash.b3 roots.saltNonce .bits GoldMerkle.early g roots.first ids body =
      some (first,s) ∧
    GoldTables.table hash.b3 roots.saltNonce .helper GoldMerkle.late g roots.last ids s =
      some (last,t) ∧
    GoldTables.blind hash.b3 roots.saltNonce g roots.mask signs t = some (blind,[]) ∧
    Matches ids first.rows bits ∧ Matches ids last.rows helper ∧
    ∀ i ∈ signs, (if roots.mask.isSome then blind.rows.lookup i else some 0) = some (mask i)

open SaltedBatch (Coins)
variable {A : Type} {p : Shape} {hash : NativeFri.Suite} {c : Coins}
  {w : SaltedBatch.Rows} {tree : Tree} {ids : List Nat} {root bytes : Bytes}

private def salt (c : Coins) (t : Tree) (row : Nat → A) (i : Nat) : Row A :=
  (⟨Shape.word (c.opened (t.tag,i)),little_length ..⟩,row i)

private def hashes (p : Shape) (hash : NativeFri.Suite) (t : Tree) (write : A → Bytes) :=
  digests (fun m => hash.b3 m 32) p.nonce t (p.header t) write

private theorem subtree (hash : NativeFri.Suite) (c : Coins)
    {write : A → Bytes} {row : Nat → A} (encoded : ∀ i < 2^p.base.height tree.tag,
      w (tree.tag,i) = write (row i))
    {start h : Nat} (fit : start + 2^h ≤ 2^p.base.height tree.tag) :
    Merkle.root (hashes p hash tree (fun x => x)) (segment (salt c tree (fun i => w (tree.tag,i))) start h) =
      Merkle.root (hashes p hash tree write) (segment (salt c tree row) start h) := by
  induction h generalizing start with
  | zero =>
    simp only [segment,Merkle.root,hashes,digests,salt,encoded start fit]
  | succ n ih =>
    rw [Nat.pow_succ] at fit
    rw [segment,segment,Merkle.root,Merkle.root,ih (start:=start) (by omega),
      ih (start:=start+2^n) (by omega)]
    rfl

private theorem serialized {write : A → Bytes} {row : Nat → A}
    (encoded : ∀ i < 2^p.base.height tree.tag, w (tree.tag,i) = write (row i))
    (range : InRange (p.base.height tree.tag) ids)
    (sent : p.send (fun m => hash.b3 m 32) c w tree ids = some (root,bytes)) :
    ∃ packet, produce (hashes p hash tree write) (salt c tree row) (p.base.height tree.tag) 2 ids =
      some packet ∧ packet.commitment = root ∧ encode (emit write) (fun x => x) packet = bytes := by
  change (produce (hashes p hash tree (fun x => x)) (salt c tree (fun i => w (tree.tag,i)))
    (p.base.height tree.tag) 2 ids).map
    (fun pkt => (pkt.commitment, encode (fun x => x.1.val ++ x.2) (fun x => x) pkt)) =
    some (root,bytes) at sent
  rw [packet _ _ _ _ range] at sent
  cases sent
  refine ⟨_,packet _ _ _ _ range,?_,?_⟩
  · exact (subtree hash c encoded (by simp)).symm
  · simp only [encode,List.flatMap_map]
    congr 1
    · simp only [List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro i hi
      simp only [emit,salt,encoded i (range i (mem_ordered.mp hi))]
    · simp only [List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro a ha
      have bounded : InRange (p.base.height tree.tag) (ordered ids) :=
        fun i h => range i (mem_ordered.mp h)
      obtain ⟨lo,lt⟩ := route_range bounded 0 a ha
      rw [Nat.zero_add] at lo lt
      symm
      apply subtree hash c encoded
      rw [Nat.shiftLeft_eq,← Nat.succ_mul]
      have h := Nat.mul_le_mul_right (2^a.1) lt
      rwa [← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt lo)] at h

private theorem root_width (proper : NativeMerkle.Proper hash) (p : Shape) (t : Tree)
    (write : A → Bytes) (row : Nat → Row A) (start h : Nat) :
    (Merkle.root (hashes p hash t write) (segment row start h)).length = 32 := by
  induction h generalizing start with
  | zero => exact proper _
  | succ h ih =>
    rw [segment,Merkle.root]
    simp only [hashes,digests] at *
    rw [if_pos ⟨ih start,ih _⟩]
    exact proper _

private theorem atIndex (c : Coins) (t : Tree) (row : Nat → A) {i}
    (mem : i ∈ ids) :
    (ids.zip (ids.map (salt c t row))).lookup i = some (salt c t row i) := by
  induction ids with
  | nil => contradiction
  | cons j js ih =>
    by_cases eq : i = j
    · subst i; simp
    · have ne : (i == j) = false := by simp [eq]
      simp only [List.map_cons,List.zip_cons_cons,List.lookup,ne]
      exact ih (List.mem_cons.mp mem |>.resolve_left eq)

private theorem received {write : A → Bytes} {row : Nat → A} {readCell : BatchBytes.Reader A}
    (proper : NativeMerkle.Proper hash)
    (codec : ∀ x, BatchBytes.RoundTrip readCell write x)
    (encoded : ∀ i < 2^p.base.height tree.tag, w (tree.tag,i) = write (row i))
    (range : InRange (p.base.height tree.tag) ids) (hit : ∃ i, i ∈ ids)
    (sent : p.send (fun m => hash.b3 m 32) c w tree ids = some (root,bytes))
    (tail : Bytes) :
    ∃ batch : BatchBytes.Batch (Row A),
      BatchBytes.readBatch (read readCell) (p.base.height tree.tag) ids (bytes ++ tail) =
        some (batch,tail) ∧
      batch.root (hashes p hash tree write) (p.base.height tree.tag) ids = some root ∧
      Matches ids (SaltedMerkle.project (batch.index ids)) row := by
  obtain ⟨pkt,made,rfl,rfl⟩ := serialized encoded range sent
  have paths : ∀ x ∈ pkt.path, x.length = 32 := by
    obtain rfl := Option.some.inj ((packet _ _ _ _ range).symm.trans made)
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact root_width proper ..
  have checked := BatchBytes.honest range hit made
    (fun r _ => SaltedMerkle.roundtrip r (codec _)) paths tail
  obtain ⟨⟨batch,b⟩,parsed,more⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨d,digest,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  refine ⟨_,parsed,digest,?_⟩
  obtain rfl := Option.some.inj ((packet _ _ _ _ range).symm.trans made)
  intro i hi
  rw [SaltedMerkle.lookup,BatchBytes.Batch.index]
  dsimp only
  rw [atIndex c tree row (mem_ordered.mpr hi)]
  rfl

variable {late early : List Nat} {parts : Shape.Parts}

-- Commitment order differs from disclosure order. Keep the split
-- explicit so neither verifier can consume the other one's bytes.
private theorem partsOf {a b d e f : Bytes}
    (sent : p.sendAll (fun m => hash.b3 m 32) c w late early = some parts)
    (roots : parts.roots = [a,b,d,e,f]) :
    ∃ xs ys zs us vs,
      p.send (fun m => hash.b3 m 32) c w .bits (GoldMerkle.indices p.g early) = some (a,xs) ∧
      p.send (fun m => hash.b3 m 32) c w .trace (paired (p.l+1) late) = some (b,ys) ∧
      p.send (fun m => hash.b3 m 32) c w .aux (paired (p.l+1) late) = some (d,zs) ∧
      p.send (fun m => hash.b3 m 32) c w .helper (GoldMerkle.indices p.g early) = some (e,us) ∧
      p.send (fun m => hash.b3 m 32) c w .mask (paired (p.g+1) early) = some (f,vs) ∧
      parts.native = ys ++ zs ∧ parts.gold = xs ++ (us ++ vs) := by
  let send := p.send (fun m => hash.b3 m 32) c w
  change Shape.assemble [send .bits (GoldMerkle.indices p.g early),
    send .trace (paired (p.l+1) late), send .aux (paired (p.l+1) late),
    send .helper (GoldMerkle.indices p.g early), send .mask (paired (p.g+1) early)] =
    some parts at sent
  unfold Shape.assemble at sent
  split at sent <;> try contradiction
  rename_i hit
  cases sent
  simp only [List.cons.injEq] at roots hit
  obtain ⟨rfl,rfl,rfl,rfl,rfl,_⟩ := roots
  obtain ⟨x,y,z,u,v,_⟩ := hit
  exact ⟨_,_,_,_,_,x,y,z,u,v,rfl,List.append_assoc ..⟩

private theorem nonempty (k : Nat) (pos : ids ≠ []) : ∃ i, i ∈ paired k ids := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ pos
  exact ⟨i%2^k,List.mem_flatMap.mpr ⟨i,hi,List.mem_cons_self⟩⟩

open PrimeField GoldRotatedLate PaddingMask
variable {m : Modulus}

private theorem nativeCell (fit : m.q ≤ 256^32) (x : Residue m) :
    BatchBytes.RoundTrip (BatchBytes.readCell m.q (encoding m).cast)
      (fun a => little 32 (val m a)) x :=
  BatchBytes.cell_roundtrip fit (val_lt m x) (cast_val m x)

private theorem auxiliary (fit : m.q ≤ 256^32) (x : Aux m) :
    BatchBytes.RoundTrip (readAux m) auxBytes x := by
  intro tail
  have read (a : Residue m) (b : Bytes) :
      BatchBytes.readCell m.q (encoding m).cast (little 32 (val m a) ++ b) = some (a,b) :=
    nativeCell fit a b
  let cell := fun a => little 32 (val m a)
  change readAux m (cell x.1 ++ (cell (x.2 .x) ++ (cell (x.2 .y) ++ (cell (x.2 .z) ++ []))) ++ tail) = _
  simp only [readAux,readThree,cell,List.append_nil,List.append_assoc,read,
    Option.bind_eq_bind,Option.bind_some,pure,Option.some.injEq,Prod.mk.injEq,
    and_true]
  refine Prod.ext rfl ?_
  funext j
  cases j <;> rfl

theorem native {packet : GoldLate.Packet} {t : NativeFri.Transcript p.sel.field}
    {a : Residue p.sel.field → Air.Row (Residue p.sel.field)}
    {M : Batch.Col (Residue p.sel.field)} {U : Column → Batch.Col (Residue p.sel.field)}
    {x y z : Bytes} (proper : NativeMerkle.Proper hash)
    (sent : p.sendAll (fun m => hash.b3 m 32) c w t.ids early = some parts)
    (nonzero : t.ids ≠ [])
    (roots : parts.roots = [x,packet.trace,packet.mask,y,z])
    (trace : ∀ i < 2^(p.l+2),
      w (Tree.trace.tag,i) = rowBytes (a (t.shift*t.g^i)))
    (mask : ∀ i < 2^(p.l+2),
      w (Tree.aux.tag,i) = auxBytes (aux M U (t.shift*t.g^i))) :
    GoldLateAccept.Tables hash p.nonce packet t (p.l+1) parts.native a M U := by
  obtain ⟨_,ys,zs,_,_,_,left,right,_,_,wire,_⟩ := partsOf sent roots
  have fit : p.sel.field.q ≤ 256^32 := Nat.le_of_lt (NativeMerkle.codec p.sel.passed).fits
  have codec : ∀ x, BatchBytes.RoundTrip
      (BatchBytes.readRow p.sel.field.q (encoding p.sel.field).cast)
      (rowBytes (p:=p.sel.field)) x :=
    BatchBytes.row_roundtrip (nativeCell fit)
  have pos := nonempty (p.l+1) nonzero
  obtain ⟨r,readT,rootT,hT⟩ := received (p:=p) (tree:=.trace)
    (row:=fun i => a (t.shift*t.g^i)) proper codec trace
    (paired_range _ _) pos left zs
  obtain ⟨s,readA,rootA,hA⟩ := received (p:=p) (tree:=.aux)
    (row:=fun i => aux M U (t.shift*t.g^i)) proper (auxiliary fit) mask
    (paired_range _ _) pos right []
  rw [List.append_nil] at readA
  rw [wire]
  exact ⟨r,s,zs,readT,BatchBytes.exact_iff.mpr readA,rootT,rootA,hT,hA⟩

private theorem gold_table {k : GoldMerkle.Code A} {row : Nat → A} {r : MerklePrefix.Pin}
    (proper : NativeMerkle.Proper hash)
    (height : p.base.height tree.tag = p.g+2)
    (header : p.header tree = (k.format (p.g+2) (by have := p.gold; omega)).header)
    (encoded : ∀ i < 2^(p.g+2), w (tree.tag,i) = k.emit (row i))
    (range : InRange (p.g+2) ids) (hit : ∃ i, i ∈ ids)
    (sent : p.send (fun m => hash.b3 m 32) c w tree ids = some (r.val,bytes))
    (tail : Bytes) :
    ∃ opening, GoldTables.table hash.b3 (some p.nonce) tree k p.g r ids (bytes ++ tail) =
      some (opening,tail) ∧ Matches ids opening.rows row := by
  obtain ⟨batch,parsed,checked,rows⟩ := received (row:=row) proper
    (GoldMerkle.roundtrip k) (height.symm ▸ encoded) (height.symm ▸ range) hit sent tail
  rw [height] at parsed checked
  have fit : p.g+2 ≤ 32 := by have := p.gold; omega
  let fmt := k.format (p.g+2) fit
  let digest := fun m => NativeMerkle.pin (hash.b3 m 32)
  have frame := SaltedMerkle.framing digest p.nonce tree fmt k.emit (fun _ => rfl)
  have same : (fun m => (digest m).val) = (fun m => hash.b3 m 32) := by
    funext m
    simp [digest,NativeMerkle.pin,proper m]
  rw [same,← show p.header tree = fmt.header from header] at frame
  have rootEq : (MerkleCalls.collect (format p.nonce tree fmt) digest .raw ids batch).2 =
      some r.val := by
    rw [MerkleCalls.erase,← frame]
    change (batch.root (hashes p hash tree k.emit) (p.g+2) ids).map _ = some r.val
    rw [checked]
    rfl
  let log := (MerkleCalls.collect (format p.nonce tree fmt) digest .raw ids batch).1
  refine ⟨⟨log,_⟩,?_,rows⟩
  unfold GoldTables.table
  rw [dif_pos fit]
  unfold SaltedMerkle.receive MerkleCalls.receive
  simp only [p.freshSize,if_true]
  have ht : (format p.nonce tree (k.format (p.g+2) fit)).height = p.g+2 := rfl
  unfold fmt digest at rootEq
  simp only [ht,parsed,rootEq,if_true]
  rfl

theorem gold {keys : GoldTables.Roots} {root : MerklePrefix.Pin}
    {bits : Nat → GoldTables.First} {helper : Nat → GoldTables.Last} {mask : Nat → E}
    {x y : Bytes} (proper : NativeMerkle.Proper hash)
    (sent : p.sendAll (fun m => hash.b3 m 32) c w late early = some parts)
    (nonzero : early ≠ [])
    (nonce : keys.saltNonce = some p.nonce) (blind : keys.mask = some root)
    (roots : parts.roots = [keys.first.val,x,y,keys.last.val,root.val])
    (one : ∀ i < 2^(p.g+2), w (Tree.bits.tag,i) = GoldMerkle.early.emit (bits i))
    (two : ∀ i < 2^(p.g+2), w (Tree.helper.tag,i) = GoldMerkle.late.emit (helper i))
    (three : ∀ i < 2^(p.g+2), w (Tree.mask.tag,i) = GoldMerkle.cubic.emit (mask i)) :
    Gold hash keys p.g early parts.gold bits helper mask := by
  obtain ⟨xs,_,_,us,vs,left,_,_,middle,right,_,wire⟩ := partsOf sent roots
  have signed := nonempty (p.g+1) nonzero
  have both : ∃ i, i ∈ GoldMerkle.indices p.g early := by
    obtain ⟨i,h⟩ := signed
    exact ⟨i,List.mem_append_left _ h⟩
  obtain ⟨b,hb,mb⟩ := gold_table (p:=p) (tree:=.bits) (k:=GoldMerkle.early)
    (row:=bits) proper rfl rfl one (GoldMerkle.range _ _) both left (us ++ vs)
  obtain ⟨h,hh,mh⟩ := gold_table (p:=p) (tree:=.helper) (k:=GoldMerkle.late)
    (row:=helper) proper rfl rfl two (GoldMerkle.range _ _) both middle vs
  obtain ⟨m,hm,mm⟩ := gold_table (p:=p) (tree:=.mask) (k:=GoldMerkle.cubic)
    (row:=mask) proper rfl rfl three (paired_range _ _) signed right []
  rw [List.append_nil] at hm
  unfold Gold
  rw [nonce,blind,wire]
  exact ⟨b,h,m,us ++ vs,vs,hb,hh,hm,mb,mh,mm⟩

#print axioms native
#print axioms gold
end No.GoldHonestBatch

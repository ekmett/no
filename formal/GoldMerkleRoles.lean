import GoldRoleSeparation
import GoldLateReplay
import GoldMerkle

/- The sparse receivers issue only leaf and node digests. Opaque
   siblings are inputs to parent hashes, never extra leaf calls. -/
namespace No.GoldMerkleRoles
open GoldRoleSeparation Encoding MerklePrefix
open MerkleCalls (evaluate Program)
open GoldLateReplay (batch layers)

variable {A : Type}

def Tagged (es : History) := ∀ {m d}, Event.digest m d ∈ es → Issued .merkle m

theorem Tagged.append {xs ys : History} (l : Tagged xs) (r : Tagged ys) :
    Tagged (xs ++ ys) :=
  fun hit => (List.mem_append.mp hit).elim l r

structure Framed (f : Schema A) : Prop where
  leaf : ∀ i x, Issued .merkle (f.leaf i x)
  node : ∀ x y, Issued .merkle (node f.nodeTag x y)

private theorem single {m : Bytes} (d : Pin) (ok : Issued .merkle m) :
    Tagged [.digest m d] := by
  intro x y h
  cases List.mem_singleton.mp h
  exact ok

private theorem tagged_eval {f : Schema A} (framed : Framed f)
    (hash : Bytes → Pin) (shape : MerkleCalls.Shape A) :
    Tagged ((evaluate f shape).run hash).1 := by
  induction shape with
  | closed => simp [evaluate,Program.run,Tagged]
  | cell x => exact single _ (framed.leaf x.1 x.2)
  | branch left right l r =>
    simp only [evaluate,Program.sequence]
    apply l.append
    apply r.append
    split
    · exact single _ (framed.node _ _)
    · simp [Tagged,Program.run]

theorem tagged {f : Schema A} (framed : Framed f) (hash : Bytes → Pin)
    (ids : List Nat) (b : BatchBytes.Batch A) :
    Tagged (MerkleCalls.collect f hash .raw ids b).1 := by
  unfold MerkleCalls.collect MerkleCalls.program
  split
  · simp [Program.run,Tagged]
  · rw [Program.sequence]
    apply Tagged.append (tagged_eval framed hash _)
    split <;> simp [Tagged,MerkleCalls.wrap,Program.run,Program.bind]

private theorem tagged_format {f : Format A} (header : Starts .merkle f.header) :
    Framed f.schema := by
  constructor
  · intro i x
    obtain ⟨t,mem,pre⟩ := header
    exact Starts.merkle ⟨t,mem,pre.trans (List.prefix_append _ _)⟩
  · intro x y
    exact Starts.merkle ⟨tag "No/merkle/node/v1",by decide,List.prefix_append _ _⟩

theorem salted (nonce : Bytes) (tree : SaltedMerkle.Tree) (f : Format A) :
    Framed (SaltedMerkle.format nonce tree f) := by
  constructor
  · intro i x
    exact Starts.merkle ⟨tag "No/gold/salted-row/v3",by decide,List.prefix_append _ _⟩
  · intro x y
    exact Starts.merkle ⟨tag "No/gold/salted-node/v3",by decide,
      (List.prefix_append _ _).trans (List.prefix_append _ _)⟩

theorem gold (c : GoldMerkle.Code A) (k : Nat) (fit : k ≤ 32) :
    Framed (c.format k fit).schema :=
  tagged_format ⟨tag "No/gold/merkle/row/v1",by decide,List.prefix_append _ _⟩

private theorem native {f : Format A}
    (eq : f.header = nativeHeader f.q f.height f.width) : Framed f.schema := by
  apply tagged_format
  rw [eq]
  exact ⟨tag "No/merkle/row/v1",by decide,List.prefix_append _ _⟩

variable {hash : NativeFri.Suite} (proper : NativeMerkle.Proper hash)

private theorem chain (sel : NativeProjection.Selection) (ids : List Nat)
    (ls : BatchBytes.Layers (PrimeField.Residue sel.field)) :
    Tagged (layers proper sel ids ls) := by
  induction ls with
  | last => simp [layers,Tagged]
  | step _ _ _ _ ih =>
    rw [layers]
    exact Tagged.append (tagged (native rfl) _ _ _) ih

theorem plain (pkt : GoldLate.Packet) (r : GoldLate.Result) :
    Tagged (GoldLate.digests proper pkt r) := by
  unfold GoldLate.digests GoldLateReplay.collect
  dsimp only
  split
  · simp [Tagged]
  · split
    · simp [Tagged]
    · apply Tagged.append (chain proper _ _ _)
      exact Tagged.append (tagged (native rfl) _ _ _) (tagged (native rfl) _ _ _)

theorem padded (nonce : Bytes) (pkt : GoldLate.Packet) (r : GoldRotatedLate.Result) :
    Tagged (GoldRotatedLate.digests proper nonce pkt r) := by
  unfold GoldRotatedLate.digests
  split
  · simp [Tagged]
  · apply Tagged.append (chain proper _ _ _)
    exact Tagged.append (tagged (salted nonce .trace _) _ _ _) (tagged (salted nonce .aux _) _ _ _)

#print axioms tagged
#print axioms plain
#print axioms padded
end No.GoldMerkleRoles

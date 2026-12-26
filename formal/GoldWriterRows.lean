import GoldWriterSpace
import GoldPaddedTrace
import GoldPaddedTrees
import ReleaseSupport

/- Native commitments are made before drawing an outside point.
   The executable tables must therefore agree with the causal rows
   even if all 128 point attempts are later rejected. -/
namespace No.GoldWriterRows
open Encoding
open ProtectedPrefix (Prefix height)
open ProtectedOracle (Instance parents)
open ProtectedCausal (base rank)
open ProtectedSelection (labelRoot)
open NativeProjection (Selection)
open SaltedMerkle (Tree)
open SaltedBatch (Salts Word)
open GoldEnvelope (geometry)
open OrdinaryPrivacy (Setup RecordInput prior)
open GoldWriterSpace (Keys Table)

variable {P : Record.Plan} {p : Prefix}

private theorem word_eq {x y : Word}
    (eq : ProtectedWire.Shape.word x = ProtectedWire.Shape.word y) : x = y := by
  have h := congrArg decode eq
  rw [ProtectedWire.Shape.word,ProtectedWire.Shape.word,roundtrip (show x.val < 256^32 from x.isLt),
    roundtrip (show y.val < 256^32 from y.isLt)] at h
  exact Fin.ext h

-- The other trees need not yet be available. Only the live rows of
-- this tree must reproduce the typed inputs used for its labels.
theorem root (a : Instance p P) (o : SaltedOracle.Oracle) (sel : Selection) (t : Tree)
    (payload : Nat → Bytes)
    (hit : ∀ i, i < 2^(base P).height t.tag →
      a.rows (a.labels o) (t.tag,i) =
        (geometry p sel a.nonce a.plan.limits).header t ++ payload i) :
    GoldPaddedTrees.root (Instance.install p P o) P sel a.salts t payload =
      labelRoot (base P) (a.labels o) (parents p) t.tag := by
  let q := Instance.install p P o
  let rows : SaltedBatch.Rows := fun x => payload x.2
  have parent : parents q = parents p :=
    SingleRelease.protected_parents (Instance.unchanged o p P)
  refine (GoldPaddedTrees.root_eq q P sel a.salts t rows).trans ?_
  rw [parent]
  apply ProtectedSelection.root_eq
  intro i hi
  have live : (base P).live (t.tag,i) := by
    refine ⟨?_,hi⟩
    change t.tag ∈ ProtectedBatch.tags
    cases t <;> decide
  have used := SaltedOracle.answer (base P) rank a.salts a.rows a.causal o _ live
  change a.labels o _ = o ⟨_,_,a.rows (a.labels o) (t.tag,i)⟩ at used
  rw [used,hit i hi]
  apply word_eq
  have read := GoldPaddedTrees.consistent q P sel a.salts rows a.nonce a.plan.limits
    (fun m => (a.xof_installed o).size .blake m 32)
  exact (read.leaves t i hi).symm.trans
    (ProtectedOverlay.fires p.hash (geometry p sel a.nonce a.plan.limits) o t
      (a.salts (t.tag,i)) (payload i) hi)

#print axioms root

open GoldWriterSpace (build)
open Goldilocks (F)
open GoldRotatedLate (rowBytes auxBytes)

variable {sel : Selection} (d : Setup p P) (w : RecordInput P) (keys : Keys)
  (bits tail : List F) (f : Table) (salts labels : Salts)
  (selected : OrdinaryPrivacy.select p P labels = some sel)
  (hn : (f sel).length = 2*ProtectedPrefix.rows P + 3*GoldRequest.spares P)

include selected hn

theorem trace (i : Nat) (hi : i < 2^(height P+2)) :
    (prior d w (build d.plan.limits keys bits tail f) salts).rows labels (Tree.trace.tag,i) =
      (geometry p sel d.nonce d.plan.limits).header .trace ++
        rowBytes ((GoldPaddedTrace.build P w.r.words sel keys.val (f sel)).trace i) := by
  obtain ⟨u,ok⟩ := GoldWriterSpace.chosen d.plan.limits sel
  let a := prior d w (build d.plan.limits keys bits tail f) salts
  refine (ProtectedCausal.selectedNative p d.plan.limits d.nonce w.r a.valid a.tape
    (parents p) labels ok selected .trace rfl i).trans ?_
  unfold a
  simp only [prior,GoldWriterSpace.input d.plan.limits keys bits tail f ok]
  exact congrArg (_ ++ ·) (congrArg rowBytes
    (GoldPaddedTrace.lookup p d.plan.limits ok w keys.val (f sel) (bits ++ tail) hn i hi).1.symm)

theorem aux (i : Nat) (hi : i < 2^(height P+2)) :
    (prior d w (build d.plan.limits keys bits tail f) salts).rows labels (Tree.aux.tag,i) =
      (geometry p sel d.nonce d.plan.limits).header .aux ++
        auxBytes ((GoldPaddedTrace.build P w.r.words sel keys.val (f sel)).aux i) := by
  obtain ⟨u,ok⟩ := GoldWriterSpace.chosen d.plan.limits sel
  let a := prior d w (build d.plan.limits keys bits tail f) salts
  refine (ProtectedCausal.selectedNative p d.plan.limits d.nonce w.r a.valid a.tape
    (parents p) labels ok selected .aux rfl i).trans ?_
  unfold a
  simp only [prior,GoldWriterSpace.input d.plan.limits keys bits tail f ok]
  exact congrArg (_ ++ ·) (congrArg auxBytes
    (GoldPaddedTrace.lookup p d.plan.limits ok w keys.val (f sel) (bits ++ tail) hn i hi).2.symm)

#print axioms trace
#print axioms aux
end No.GoldWriterRows

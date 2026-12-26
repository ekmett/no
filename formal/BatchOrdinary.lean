import ReleaseSupport
import BatchSuite

/- A proof issued at a fresh nonce verifies on the shared suite.
   Other releases can change protected leaves, but the producer reads
   those for its own nonce from its fixed local table. -/
namespace No.BatchSuite
open Encoding (Bytes)
open NativeFri (Suite)
open NativeCalls (Program Entry)
open ProtectedPrefix (Prefix)
open OrdinaryPrivacy (Setup RecordInput prior)

theorem agrees (P : Record.Plan) (base : Suite) (xs : List Overlay) :
    ProtectedSuite.Agrees base (install P base xs) := by
  induction xs with
  | nil => exact ⟨rfl,fun _ _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨b,o⟩ := x
    rw [install]
    refine ⟨ih.shake,fun m n safe => ?_⟩
    exact ((ProtectedOverlay.agrees ..).other m n safe).trans (ih.other m n safe)

variable {P : Record.Plan} {p : Prefix}

def setup (d : Setup p P) (xs : List Overlay) : Setup {p with hash := install P p.hash xs} P :=
  ⟨⟨d.plan.parsed,d.plan.supported,d.plan.zero,d.plan.limits⟩,d.nonce,xof _ _ _ d.xof⟩

theorem verified (d : Setup p P) (w : RecordInput P) (t : ProtectedCausal.Tape P)
    (salt : SaltedBatch.Salts) (o : SaltedOracle.Oracle) (l r : List Overlay)
    (fresh : ∀ x ∈ l ++ r, x.1 ≠ p.nonce) {b : Bytes}
    (emitted : (prior d w t salt).ordinary o = some b) :
    GoldCRTReader.verify (install P p.hash (l ++ (p.nonce,o)::r)) p.fuel .padded p.source b = true := by
  rw [focus P p.hash l r _ _ fresh,GoldCRTReader.raw .padded (.inl rfl)]
  have issued := (SingleRelease.protected_eq d (setup d (l ++ r)) (agrees ..)
    w t salt o).trans emitted
  exact (prior (setup d (l ++ r)) w t salt).verifies o issued

-- Preserve the entire stream at every earlier address, including any
-- suffix that an observer may request after seeing the released files.
theorem preserve (P : Record.Plan) (base : Suite) (xs : List Overlay)
    {es : List Entry} {old : List Bytes} {e : Entry}
    (safe : ∀ x ∈ xs, ProtectedNonce.Safe x.1 es old) (seen : e ∈ es) (n : Nat) :
    NativeJoint.stream (install P base xs) e.query.engine e.query.input n =
      NativeJoint.stream base e.query.engine e.query.input n := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,o⟩ := x
    rw [install]
    exact ((safe _ List.mem_cons_self).preserve seen _ _ _ _ n).trans
      (ih (fun y h => safe y (List.mem_cons_of_mem _ h)))

theorem replay {A : Type} (P : Record.Plan) (base : Suite) (xs : List Overlay)
    (prog : Program A) {old : List Bytes}
    (safe : ∀ x ∈ xs, ProtectedNonce.Safe x.1 (prog.run base).1 old) :
    prog.run (install P base xs) = prog.run base := by
  apply prog.replay
  intro e seen
  exact (preserve P base xs safe seen e.query.width).trans (prog.agrees e seen)

#print axioms agrees
#print axioms verified
#print axioms preserve
#print axioms replay
end No.BatchSuite

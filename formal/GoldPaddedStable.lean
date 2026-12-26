import GoldPaddedScope
import GoldPlainStable

/- Hold the private draws fixed before sampling the public suite. The
   padded bits tree fixes the selector pin. At a given selection the
   trace and auxiliary trees precede every native or cubic draw. -/
namespace No.GoldPaddedStable
open Encoding (Bytes little)
open SingleRelease (Source)
open NativeWorld (Tape hashes pool)
open NativeRaw (Agree Support part)
open GoldPaddedTape (Prior)
open GoldPaddedScope (ctx first key late table)
open NativeProjection (Selection select limit)
open LinkedComplete (Field)
open GoldPlainStable (Sampler public_digest checked32 wrapper)
open GoldRoleSeparation (Issued tag)
open ProtectedPrefix (raw compiled)
open SaltedMerkle (Tree)

variable {P : Record.Plan} (src : Source P) (words : List Nat) (prior : Prior)
  (f : (s : Selection) → List (Field s)) (sel : Selection)
  {x y : Tape} {m : Bytes}

private theorem trees
    (stable : ∀ msg, Issued .merkle msg → (hashes x).b3 msg 32 = (hashes y).b3 msg 32) :
    GoldPaddedTrees.bits (ctx src prior x) = GoldPaddedTrees.bits (ctx src prior y) ∧
    GoldPaddedTrees.root (ctx src prior x) = GoldPaddedTrees.root (ctx src prior y) := by
  apply GoldPaddedTrees.hashes_eq
  · funext t a b
    apply Fin.ext
    let msg := tag "No/gold/salted-node/v3" ++
      (prior.nonce.val ++ [t.stage.toUInt8,t.purpose.toUInt8]) ++
      (ProtectedPrefix.word a ++ ProtectedPrefix.word b)
    have role : Issued .merkle msg := by
      apply GoldRoleSeparation.Starts.merkle
      refine ⟨tag "No/gold/salted-node/v3",by decide,?_⟩
      simp only [msg,List.append_assoc]
      exact List.prefix_append ..
    change Encoding.decode ((hashes x).b3 msg 32) % _ = Encoding.decode ((hashes y).b3 msg 32) % _
    rw [stable msg role]
  · intro t hdr i salt data
    apply stable
    exact GoldRoleSeparation.Starts.merkle
      ⟨tag "No/gold/salted-row/v3",by decide,List.prefix_append ..⟩

theorem key_length (x : Tape) : (key src words prior x).length = 32 :=
  (NativeWorld.xof x).size .blake _ _

theorem root (tree : Tree) (row : Nat → Bytes)
    (role : Sampler m) (same : Agree (hashes x) (hashes y) .blake m 0) :
    GoldPaddedTrees.root (ctx src prior x) P sel prior.salts tree row =
      GoldPaddedTrees.root (ctx src prior y) P sel prior.salts tree row := by
  rw [(trees src prior fun _ h => GoldPlainStable.merkle role same h 32).2]

section Variation
variable (role : Sampler m) (same : Agree (hashes x) (hashes y) .blake m 0)
include role same

theorem first_eq : first src words prior x = first src words prior y := by
  simp only [first,GoldPaddedWriter.start,
    (trees src prior fun _ h => GoldPlainStable.merkle role same h 32).1]

theorem late_eq : late src words prior f sel x = late src words prior f sel y := by
  simp only [late,GoldPaddedWriter.native,
    (trees src prior fun _ h => GoldPlainStable.merkle role same h 32).2]

theorem raw_eq : raw (ctx src prior x) = raw (ctx src prior y) :=
  public_digest src.parsed role same

theorem compiled_eq : compiled (ctx src prior x) P = compiled (ctx src prior y) P := by
  have h := src.supported
  simp [Compare.supported] at h
  exact public_digest h.2 role same

theorem key_eq : key src words prior x = key src words prior y := by
  unfold key ProtectedPrefix.pin
  rw [raw_eq src prior role same,compiled_eq src prior role same,first_eq src words prior role same]
  apply GoldPlainStable.outer role same
  refine ⟨tag "No/gold/early-masked/v3",by decide,?_,trivial⟩
  unfold GoldProtocol.preimage
  simp only [List.append_assoc]
  exact List.prefix_append ..

theorem selection :
    select (hashes x) (key src words prior x) = select (hashes y) (key src words prior y) := by
  rw [key_eq src words prior role same,GoldPlainStable.selected _ same]

theorem selected :
    GoldPaddedScope.selected src words prior sel x ↔ GoldPaddedScope.selected src words prior sel y := by
  rw [GoldPaddedScope.selected,GoldPaddedScope.selected,selection src words prior role same]

private theorem pair (source plan pin : Bytes) (n h bytes : Nat) (packet : GoldLate.Packet) :
    GoldRotatedLate.binding (hashes x) source plan pin n h bytes packet =
      GoldRotatedLate.binding (hashes y) source plan pin n h bytes packet := by
  let run (hash : NativeFri.Suite) := do
    let profile ← checked32 hash (tag "No/gold/late-profile/v3" ++ source ++ plan ++ little 8 bytes)
    let trace ← checked32 hash (tag "No/trace/residual/v1" ++ pin ++ little 8 n ++ packet.trace)
    checked32 hash (tag "No/gold/masked-pair/v3" ++ profile ++ trace ++ little 8 h ++ packet.mask)
  change run (hashes x) = run (hashes y)
  simp only [run,List.append_assoc,
    wrapper "No/gold/late-profile/v3" (by decide) (fun _ => trivial) _ role same,
    wrapper "No/trace/residual/v1" (by decide) (fun _ => trivial) _ role same,
    wrapper "No/gold/masked-pair/v3" (by decide) (fun _ => trivial) _ role same]

theorem table_eq : table src words prior f sel x = table src words prior f sel y := by
  simp only [table,ProtectedPrefix.binding,late_eq src words prior f sel role same,
    raw_eq src prior role same,compiled_eq src prior role same,key_eq src words prior role same]
  apply pair role same

end Variation

theorem table_length (x : Tape) {b : Bytes}
    (hit : table src words prior f sel x = some b) : b.length = 32 := by
  unfold table ProtectedPrefix.binding GoldRotatedLate.binding at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  change checked32 (hashes x) _ = some b at hit
  unfold checked32 at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  exact (NativeWorld.xof x).size .blake _ _

private theorem shake_only (agree : (hashes x).b3 = (hashes y).b3) :
    key src words prior x = key src words prior y := by
  have firstSame : first src words prior x = first src words prior y := by
    simp only [first,GoldPaddedWriter.start,
      (trees (x:=x) (y:=y) src prior fun _ _ => by rw [agree]).1]
  rw [key,key,firstSame]
  simp only [ProtectedPrefix.pin,raw,compiled,NativeProjection.digest,ctx,
    GoldPaddedWriter.context,agree]

variable {support : Support} (horizon : Nat)
  (shake : ∀ msg : Bytes, msg.length ≤ 8192 → (.shake,msg) ∈ support)

-- Reveal just the BLAKE3 pin. Every SHAKE candidate is still fresh
-- within that part of the population, including the first candidate.
include shake in
theorem scan (x : Tape) :
    GoldSelection.Scan support horizon (key src words prior x)
      (part (pool support horizon) (key src words prior) (key src words prior x)) := by
  have len := key_length src words prior x
  refine ⟨len,?_,?_⟩
  · intro i _
    apply shake
    rw [GoldSelection.message,List.length_append,List.length_append,len,Encoding.little_length]
    decide
  · intro i _
    apply (NativeRaw.start ..).part_eq
    intro a b fixed
    apply shake_only
    funext msg n
    exact fixed .blake msg n (.inl (by simp))

include shake in
theorem exhaustion :
    (2^256)^limit * Distance.count (pool support horizon)
        (fun x => select (hashes x) (key src words prior x) = none) ≤
      GoldSelection.misses^limit * (pool support horizon).length := by
  apply GoldCell.aggregate (key src words prior) []
  intro x _ _
  rw [Nat.mul_comm (GoldSelection.misses^limit),← (scan src words prior horizon shake x).exhaustion]
  apply Nat.mul_le_mul_left
  exact Distance.mono fun w hw hit => (NativeRaw.member.mp hw).2 ▸ hit

#print axioms root
#print axioms selection
#print axioms table_eq
#print axioms table_length
#print axioms scan
#print axioms exhaustion
end No.GoldPaddedStable

import Encoding

/- Separate serialized requests before applying either hash function.
   A prefix identifies a family except at the two shared frames below.
   No uniqueness of hash responses is assumed. -/
namespace No.GoldRoleSeparation
open Encoding

inductive Group where
  | candidate
  | early
  | late
  | outer
  | merkle
  deriving DecidableEq

def tag (s : String) : Bytes := s.toUTF8.data.toList

def tags : Group → List Bytes
  | .candidate => [tag "No/projection/254/v1"]
  | .early => [tag "No/gold/agreement/v1",tag "No/gold/agreement/v3",tag "No/gold/fri/radix2/half/v1"]
  | .late => [tag "No/trace/open/v1",tag "No/audit/masked-quotient/v1",tag "No/quotient/mix/v2",
      tag "No/gold/rotated-columns/v3",tag "No/fri/radix2/half/v4"]
  | .outer => [tag "NO-NAT-1 ",tag "No/gold/early-masked/v1",tag "No/gold/early-masked/v3",
      tag "No/gold/late-profile/v1",tag "No/gold/late-profile/v3",tag "No/trace/residual/v1",
      tag "No/gold/masked-pair/v1",tag "No/gold/masked-pair/v3",tag "No/gold/late-packet/v1",
      tag "No/gold/late-commitment/v3",tag "No/gold/rotated-columns/v3",tag "No/fri/radix2/half/v4"]
  | .merkle => [tag "No/merkle/row/v1",tag "No/merkle/node/v1",tag "No/gold/merkle/row/v1",
      tag "No/gold/salted-row/v3",tag "No/gold/salted-node/v3"]

def Starts (g : Group) (m : Bytes) := ∃ t ∈ tags g, t <+: m

-- A native fold input consumes a fixed frame and zero or more pairs
-- of 32-byte blocks. The derived late digest appends 20 bytes. The
-- rotated-column digest precedes its two one-byte weight indices.
def Framing (g : Group) (t : Bytes) (n : Nat) : Prop :=
  match g with
  | .late =>
    if t = tag "No/fri/radix2/half/v4" then n % 64 = 37
    else if t = tag "No/gold/rotated-columns/v3" then n = 380 else True
  | .outer =>
    if t = tag "No/fri/radix2/half/v4" then n % 64 = 57
    else if t = tag "No/gold/rotated-columns/v3" then n = 378 else True
  | _ => True

def Issued (g : Group) (m : Bytes) := ∃ t ∈ tags g, t <+: m ∧ Framing g t m.length

variable {g h : Group} {m n : Bytes}

theorem Issued.starts (x : Issued g m) : Starts g m := by
  obtain ⟨t,tagged,pre,_⟩ := x
  exact ⟨t,tagged,pre⟩

theorem Starts.early (x : Starts .early m) : Issued .early m := by
  obtain ⟨t,tagged,pre⟩ := x
  exact ⟨t,tagged,pre,trivial⟩

theorem Starts.candidate (x : Starts .candidate m) : Issued .candidate m := by
  obtain ⟨t,tagged,pre⟩ := x
  exact ⟨t,tagged,pre,trivial⟩

theorem Starts.merkle (x : Starts .merkle m) : Issued .merkle m := by
  obtain ⟨t,tagged,pre⟩ := x
  exact ⟨t,tagged,pre,trivial⟩

private def Pair (g h : Group) := (g = .late ∧ h = .outer) ∨ (h = .late ∧ g = .outer)
private def Shared (t : Bytes) :=
  t = tag "No/fri/radix2/half/v4" ∨ t = tag "No/gold/rotated-columns/v3"

private instance (g h : Group) : Decidable (Pair g h) := by unfold Pair; infer_instance
private instance (t : Bytes) : Decidable (Shared t) := by unfold Shared; infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem overlap (g h : Group) :
    ∀ t ∈ tags g, ∀ u ∈ tags h,
      (t <+: u ∨ u <+: t) → t = u ∧ (g = h ∨ Pair g h ∧ Shared t) := by
  cases g <;> cases h <;> decide

theorem unique (a : Issued g m) (b : Issued h m) : g = h := by
  obtain ⟨t,gt,start,valid⟩ := a
  obtain ⟨u,hu,other,valid'⟩ := b
  obtain ⟨rfl,same | ⟨pair,shared⟩⟩ :=
    overlap g h _ gt _ hu (List.prefix_or_prefix_of_prefix start other)
  · exact same
  · rcases pair with (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rcases shared with rfl|rfl <;>
      simp [Framing,show tag "No/gold/rotated-columns/v3" ≠ tag "No/fri/radix2/half/v4" by decide] at valid valid' <;> omega

theorem distinct (a : Issued g m) (b : Issued h n) (ne : g ≠ h) : m ≠ n := by
  rintro rfl
  exact ne (unique a b)

#print axioms unique
#print axioms distinct
end No.GoldRoleSeparation

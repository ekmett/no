import NativeFri

/- Only the protected salted leaf domain changes. Node requests and
   every other stream keep their original replies, at every length. -/
namespace No.ProtectedSuite
open Encoding

def tag (s : String) : Bytes := s.toUTF8.data.toList

def Reserved (m : Bytes) := tag "No/gold/salted-row/v3" <+: m

structure Agrees (base full : NativeFri.Suite) : Prop where
  shake : full.shake = base.shake
  other : ∀ m n, ¬ Reserved m → full.b3 m n = base.b3 m n

variable {base full : NativeFri.Suite} (eq : Agrees base full)
include eq

theorem Agrees.tagged (t : String)
    (safe : ¬ Reserved (tag t) ∧ ¬ tag t <+: tag "No/gold/salted-row/v3")
    (b : Bytes) (n : Nat) : full.b3 (tag t ++ b) n = base.b3 (tag t ++ b) n := by
  apply eq.other
  intro bad
  exact (List.prefix_or_prefix_of_prefix bad (List.prefix_append (tag t) b)).elim safe.1 safe.2

theorem Agrees.preserve {m : Bytes} (t : String)
    (safe : ¬ Reserved (tag t) ∧ ¬ tag t <+: tag "No/gold/salted-row/v3")
    (starts : tag t <+: m) (n : Nat) : full.b3 m n = base.b3 m n := by
  obtain ⟨b,rfl⟩ := starts
  exact eq.tagged t safe b n

#print axioms Agrees.tagged
#print axioms Agrees.preserve
end No.ProtectedSuite

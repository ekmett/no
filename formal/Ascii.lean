import Utf8

namespace No.Ascii

-- Preserve the existing specialization for decimal record writers.
theorem roundtrip {s : String} (_ok : ∀ c ∈ s.data, c.toNat < 128) :
    String.fromUTF8? s.toUTF8 = some s :=
  Utf8.roundtrip s

#print axioms roundtrip
end No.Ascii

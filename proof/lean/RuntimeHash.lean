/- Native implementations for the optional driver alone. The formal
   verifier takes the two functions as parameters. -/
namespace No.RuntimeHash

@[extern "no_lean_blake3"]
private opaque b3 (input : @& ByteArray) (count : @& Nat) : ByteArray

@[extern "no_lean_shake256"]
private opaque shake (input : @& ByteArray) (count : @& Nat) : ByteArray

def blake3 (input : List UInt8) (n : Nat) : List UInt8 :=
  (b3 ⟨input.toArray⟩ n).data.toList

def shake256 (input : List UInt8) (n : Nat) : List UInt8 :=
  (shake ⟨input.toArray⟩ n).data.toList

end No.RuntimeHash

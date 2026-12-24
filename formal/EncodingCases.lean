import Encoding

/- Emit canonical decimal inputs and the exact little-endian payload
   under the plan v, k 1, v, v. All values are public test vectors. -/
open No.Encoding

def main : IO Unit := do
  for n in [1:33] do
    let top := 2^(16*n)-1
    for val in [0,1,255,256,65535,top/2,top-1,top] do
      let payload := cells n [val,1,top-val,val]
      let encoded := String.intercalate " " (payload.map fun b => toString b.toNat)
      IO.println s!"{16*n} 00{val} {top-val} {val} {encoded}"

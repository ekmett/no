import Interleaved

open No.Montgomery No.Limbs

-- Explicit boundary vectors. REDC only needs q mod 2^64 = 1, not primality.
private def words (x : Nat) : List Nat :=
  (List.range 4).map fun i => x / limb^i % limb

def main : IO Unit := do
  for k in [2^125+1, 2^125+2^64-1, 2^126-1, 2^126-2^63+1] do
    let q := k*2^128 + 1
    let qs := words q
    let edges := [0,1,2,limb-1,limb,limb+1,limb^2-1,limb^2,limb^3-1,
      limb^3,q/2,q-2,q-1]
    for x in edges ++ [q,q+1,2*q-1,radix/2,radix-2,radix-1] do
      for y in edges ++ [radix%q, radix*radix%q] do
        let xs := words x
        let ys := words y
        let some old := No.Borrow.multiply limb xs ys qs
          | throw (IO.userError "scratch overflow or uncancelled word")
        let w (v : List Nat) : No.Interleaved.Words := ⟨v[0]!,v[1]!,v[2]!,v[3]!⟩
        let out := No.Interleaved.multiply (w xs) (w ys) qs[2]! qs[3]!
        unless old = out do throw (IO.userError "routines differ")
        let result := value limb out
        unless result = mont limb q 4 x y && result < q && result*radix%q = x*y%q do
          throw (IO.userError "invalid reduction")
        IO.println (String.intercalate " " ((xs ++ ys ++ qs ++ out).map toString))

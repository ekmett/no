import RootResidues

open No.AffineView No.RootResidues

-- X=1 and Y=2*X+1 give 3. Moving the shift before the scale
-- instead gives an even product, as does dropping it.
#guard Id.run do
  let hasThree := fun f g => (image f g 2).getLsbD 3
  let one : View := ⟨false,1⟩
  return hasThree View.identity one && !hasThree one View.identity &&
    !hasThree View.identity View.identity

-- Reversing the final link in Y = 3*(X+1)+1 changes the odd
-- products from 3 to 1 modulo 4. In particular it loses 1*7.
#guard Id.run do
  let one : View := ⟨false,1⟩
  return (image one one 3).getLsbD 7 && !(image one one.inverse 3).getLsbD 7

def main : IO Unit := do
  let views : List View := [View.identity,⟨false,1⟩,⟨true,2^255+5⟩,
    ⟨false,2^256-1⟩,⟨false,2^256+3⟩,⟨true,-(2^320+7)⟩]
  for k in ([2,3,-(2^300+5)] : List Int) do
    for f in views do
      for g in views do
        let m := image f g (residue k)
        IO.println s!"{k} {f.reflected} {f.offset} {g.reflected} {g.offset} {m.toNat}"

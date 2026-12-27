import ChoiceResolvedPairSound

namespace No.ChoiceRelation.Resolved.Local
set_option autoImplicit false

-- An unrelated opaque proof must keep its ordinal without acquiring
-- a resolved column. The comparison may use any compatible alias.
#guard Id.run do
  let base := 2^256+8
  let ys : List Data := [⟨[1,2],[[],[]]⟩,⟨[base],[[]]⟩,⟨[base+1,1,2],[[],[],[]]⟩,
    ⟨[0,0],[[],[]]⟩,⟨[0,0],[[],[]]⟩]
  let ps : List PairCheck := [⟨4,0,⟨0,2,.lt⟩⟩]
  let some v := build base ys (roots base ys [] ps) | return false
  unless v.views[3]?.join.isNone do return false
  let some q := lower base ys [] ps | return false
  let some tape := ChoiceRelation.build q.sizes q.tests | return false
  let good := fun js =>
    let full := q.lift js
    (tape.encode full).any fun ws =>
      Record.check tape.plan ws && (Record.prepare tape.plan ws).any fun cells =>
        tape.decode (Record.values cells) == full && full.take ys.length == js
  return good [0,0,2,0,0] && !good [0,0,0,0,0] &&
    good [0,0,0,1,1] && good [0,0,1,1,1] && good [0,0,1,0,1]

-- The selected proof can constrain one earlier binding to another,
-- or choose a different proof leaving them independent. Selecting an
-- alias and selecting the same literal must remain distinct.
#guard Id.run do
  let base := 2^256+8
  let rs : List Data := [⟨[1,2],[[],[]]⟩,⟨[base,1,2],[[],[],[]]⟩,
    ⟨[0,0,0],[[(0,base+1)],[],[]]⟩]
  let checks : List PairCheck := [⟨2,1,⟨0,1,.lt⟩⟩]
  let some q := lower base rs [] checks | return false
  let some tape := ChoiceRelation.build q.sizes q.tests | return false
  for i in [0,1] do
    for j in [0,1,2] do
      for k in [0,1,2] do
        let x := i+1
        let y := if j == 0 then x else j
        let full := q.lift [i,j,k]
        let accepted := (tape.encode full).any fun ws =>
          Record.check tape.plan ws && (Record.prepare tape.plan ws).any fun cells =>
            tape.decode (Record.values cells) == full && full.take rs.length == [i,j,k]
        let expected := if k == 0 then x == y else if k == 1 then x < y else true
        unless accepted == expected do return false
  return true

#print axioms pairLower_exact
end No.ChoiceRelation.Resolved.Local

import TextLines

/- Framing shared by LF evidence, signed answer graphs and event
   traces. Declaration syntax and typed row checks belong to the
   individual consumers. -/
namespace No.EventText

-- Graphs and event traces use first-visit postorder. A second visit can only reuse
-- a completed shareable row. Every other row has one owner. The bound
-- counts one descent, at most five edges and one finish per node.
structure Visit where
  children : List Nat
  shared : Bool

def postorder (table : Array Visit) (roots : List Nat) : Bool := Id.run do
  let mut done := 0
  let mut work := roots.map fun i => (i,false)
  for _ in [:7 * table.size + roots.length + 1] do
    let (i,finish) :: todo := work | return done == table.size
    let some row := table[i-1]? | return false
    if i == 0 then return false
    if finish then
      if i != done+1 then return false
      done := i
      work := todo
    else if i ≤ done then
      if !row.shared then return false
      work := todo
    else
      work := row.children.foldr (fun j xs => (j,false) :: xs) ((i,true) :: todo)
  return false

def number (s : String) : Option Nat := do
  guard (s.length ≤ 8)
  let i ← s.toNat?
  guard (s == toString i)
  return i

abbrev tableBody := TextRecord.framed

-- Keep each object in its original slot when resolving a signature.
theorem mapped_slot {os : List α} {ts : List β} {f : α → Option β} {i : Nat} {o}
    (done : os.mapM f = some ts) (a : os[i]? = some o) :
    ∃ t, f o = some t ∧ ts[i]? = some t := by
  induction os generalizing ts i with
  | nil => simp at a
  | cons x os ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at done
    obtain ⟨_,read,rest,more,rfl⟩ := done
    cases i with
    | zero => cases a; exact ⟨_,read,rfl⟩
    | succ j => exact ih (i:=j) (ts:=rest) more a

#print axioms mapped_slot
end No.EventText

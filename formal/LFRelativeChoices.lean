import LFRelativePlan
import Marginal

/- One active branch. Each port on that branch selects one alternative,
   and every port on an inactive branch is zero. Only alternatives,
   never their combinations, occupy selector wires. -/
namespace No.LFRelative.Select
set_option autoImplicit false

abbrev Ports := List (List (List Nat))

def wireCount (l : Layout) := l.length + l.flatten.flatten.length
def first (l : Layout) := 1 + l.length
def events (l : Layout) := l.flatten.flatten.zipIdx (first l)
def footprint (l : Layout) (v : Values) :=
  (events l).flatMap fun e => if v e.2 = 1 then e.1 else []

def slots (l : Layout) : Record.Slots := some 1 :: List.replicate (wireCount l) none

def portBanks (b : Nat) : Ports → Nat → Marginal.Banks
  | [],_ => []
  | p::ps,i => [[b],List.range' i p.length] :: portBanks b ps (i+p.length)

def banks : Layout → Nat → Nat → Marginal.Banks
  | [],_,_ => []
  | r::rs,b,i => portBanks b r i ++ banks rs (b+1) (i+r.flatten.length)

def choices (l : Layout) : Marginal.Banks :=
  [[0],List.range' 1 l.length] :: banks l 1 (first l)

def hot (n j : Nat) := List.replicate j 0 ++ 1 :: List.replicate (n-(j+1)) 0

def bits : Ports → List Nat → Option (List Nat)
  | [],[] => some []
  | p::ps,j::js => do
    guard (j < p.length)
    return hot p.length j ++ (← bits ps js)
  | _,_ => none

def rowBits : Layout → Nat → List Nat → Option (List Nat)
  | [],_,_ => none
  | r::rs,0,js => return (← bits r js) ++ List.replicate rs.flatten.flatten.length 0
  | r::rs,k+1,js => return List.replicate r.flatten.length 0 ++ (← rowBits rs k js)

def encode (l : Layout) (p : Pick) : Option (List Nat) := do
  let body ← rowBits l p.branch p.choices
  return hot l.length p.branch ++ body

def wireValues (v : Values) (i n : Nat) := (List.range' i n).map v

def readPorts (v : Values) : Ports → Nat → List Nat
  | [],_ => []
  | p::ps,i => (wireValues v i p.length).idxOf 1 :: readPorts v ps (i+p.length)

def readRows (v : Values) : Layout → Nat → Nat → List Nat
  | [],_,_ => []
  | r::_,0,i => readPorts v r i
  | r::rs,k+1,i => readRows v rs k (i+r.flatten.length)

def decode (l : Layout) (v : Values) : Pick :=
  let k := (wireValues v 1 l.length).idxOf 1
  ⟨k,readRows v l k (first l)⟩

-- Encoding checks selector shape. Duplicate reads stay visible to
-- the separate linear resource columns.
#guard Id.run do
  let l : Layout := [[],[[[0],[1,1]],[[2]]],[[[3,4]]]]
  let p : Pick := ⟨1,[1,0]⟩
  let some ws := encode l p | return false
  let v := Record.values (1::ws)
  return ws == [0,1,0,0,1,1,0] && decode l v == p && footprint l v == [1,1,2] &&
    (encode l ⟨1,[1]⟩).isNone && (encode l ⟨1,[2,0]⟩).isNone &&
    (encode l ⟨0,[]⟩ == some [1,0,0,0,0,0,0]) && (encode l ⟨3,[]⟩).isNone

#print axioms encode
#print axioms decode
end No.LFRelative.Select

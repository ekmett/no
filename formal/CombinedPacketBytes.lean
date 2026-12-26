import CombinedPacket
import NativeFri

/- The audit sends D field elements per round, followed by one terminal
   element. The verifier supplies the degree and depth. Evidence travels
   separately, and the scalar parser makes no authentication claim. -/
namespace No.CombinedPacketBytes
open PrimeField Encoding BatchBytes
open PublicCheck (Packet)
variable {p : Modulus} {A : Type} {D d : Nat} {b : Bytes}

def cell (p : Modulus) (x : Residue p) := little 32 (val p x)

def emit (p : Modulus) (pkt : Packet (Residue p) A) :=
  pkt.coefficients.flatMap (cell p) ++ cell p pkt.terminal

def parse (p : Modulus) (D d : Nat) (token : Option A) (bs : Bytes) :
    Option (Packet (Residue p) A) := do
  let read := readCell p.q (encoding p).cast
  let (cs,rest) ← many read (D*d) bs
  let y ← exactRead read rest
  return ⟨cs,y,token⟩

private theorem canonical (fit : p.q ≤ 256^32) {x : Residue p} {tail} :
    readCell p.q (encoding p).cast b = some (x,tail) ↔ b = cell p x ++ tail := by
  rw [cell_iff fit]
  constructor
  · rintro ⟨v,lt,rfl,h⟩
    rwa [cell,val_cast,Nat.mod_eq_of_lt lt]
  · intro h
    exact ⟨_,val_lt _ _,(cast_val ..).symm,h⟩

private theorem cells (fit : p.q ≤ 256^32) {n xs rest} :
    many (readCell p.q (encoding p).cast) n b = some (xs,rest) ↔
      xs.length = n ∧ b = xs.flatMap (cell p) ++ rest := by
  induction n generalizing b xs with
  | zero => cases xs <;> simp [many]
  | succ n ih =>
    constructor
    · intro ok
      obtain ⟨⟨x,tail⟩,head,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨ys,final⟩,read,eq⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      obtain ⟨size,rfl⟩ := ih.mp read
      simp [(canonical fit).mp head,size]
    · rintro ⟨len,rfl⟩
      cases xs with
      | nil => contradiction
      | cons x ys =>
        have first := (canonical fit (x:=x) (tail:=ys.flatMap (cell p) ++ rest)).mpr rfl
        simp [many,first,ih.mpr ⟨Nat.succ.inj len,rfl⟩]

theorem parse_iff (fit : p.q ≤ 256^32) {token : Option A} {pkt : Packet (Residue p) A} :
    parse p D d token b = some pkt ↔
      pkt.coefficients.length = D*d ∧ b = emit p pkt ∧ pkt.opening = token := by
  constructor
  · intro ok
    obtain ⟨⟨cs,rest⟩,read,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y,final,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨len,rfl⟩ := (cells fit).mp read
    rw [(canonical fit).mp (exact_iff.mp final),List.append_nil]
    exact ⟨len,rfl,rfl⟩
  · cases pkt with
    | mk cs y tag =>
      rintro ⟨len,rfl,rfl⟩
      have last := exact_iff.mpr ((canonical fit (x:=y) (tail:=[])).mpr (by simp : cell p y = _))
      simp [parse,emit,(cells fit (xs:=cs) (rest:=cell p y) (n:=D*d)).mpr ⟨len,rfl⟩,last]

-- The verifier's length check supplies the parser's coefficient count.
-- Parsing never chooses the token, the degree or the terminal key.
theorem verify_iff (fit : p.q ≤ 256^32) {K : Type}
    (L : ByteRound.Rule (Residue p) D) (d : Nat)
    (auth : PublicCheck.Authenticator (Residue p) K A) (key : K)
    (s : WireSumcheck.Vector (Residue p)) (request : WireSumcheck.Requests (Residue p))
    (reply : WireOpening.Reply (Residue p)) (path : List (Residue p)) (token : Option A) :
    (parse p D d token b).any (fun pkt =>
      CombinedPacket.verify L d auth key s request reply pkt path) = true ↔
    ∃ pkt, b = emit p pkt ∧ pkt.opening = token ∧
      CombinedPacket.verify L d auth key s request reply pkt path = true := by
  constructor
  · intro ok
    cases read : parse p D d token b with
    | none => simp [read] at ok
    | some pkt =>
      obtain ⟨_,same,attached⟩ := (parse_iff fit).mp read
      exact ⟨pkt,same,attached,by simpa [read] using ok⟩
  · rintro ⟨pkt,same,attached,ok⟩
    rw [(parse_iff fit).mpr ⟨(CombinedPacket.required ok).2.1,same,attached⟩]
    exact ok

#print axioms parse_iff
#print axioms verify_iff
end No.CombinedPacketBytes

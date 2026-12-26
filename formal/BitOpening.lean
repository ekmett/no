import RationalDigits
import CombinedPacket
import PayloadBits
import MaskedCheck

/- The arithmetic prefix expands into bits. Reserve and odd-lane
   coordinates stay in their original order. The verifier uses one
   selected field and one authenticated evaluation of the bit vector. -/
namespace No.BitOpening
open RetainedRecord PaddingMask PrimeField
open WireSumcheck (Vector Requests combine)
open WireOpening (Reply)

variable {P : Record.Plan} {c : Profile P} {h : Nat}
  {F : Type} [Lean.Grind.Field F] {s : Schedule F} {u : F}

def suffix (P : Record.Plan) (c : Profile P) (h : Nat) :=
  SupportOpening.draws (.retained P c) h * 64

def depth (P : Record.Plan) (c : Profile P) (h : Nat) :=
  PayloadBits.depth (widths P c).sum (suffix P c h)

def requests (P : Record.Plan) (c : Profile P) (h : Nat)
    (s : Schedule F) (cast : Nat → F) (u : F) : Requests F := fun a b =>
  PayloadBits.lift (widths P c).sum (suffix P c h) (MaskedAD.requests P c h s cast u a b)

def response (P : Record.Plan) (c : Profile P) (h : Nat)
    (s : Schedule F) (cast : Nat → F) (u : F) (v : Vector F) :=
  MaskedAD.response P c h s cast u (PayloadBits.collapse (widths P c).sum (suffix P c h) v)

theorem dots (P : Record.Plan) (c : Profile P) (h : Nat)
    (s : Schedule F) (cast : Nat → F) (u : F) (v : Vector F) (a b : F) :
    Wiring.dot v (requests P c h s cast u a b) (2^depth P c h) =
      combine a b (response P c h s cast u v) := by
  exact (PayloadBits.transpose (widths P c).sum (suffix P c h) v
    (MaskedAD.requests P c h s cast u a b) (PayloadBits.fits _ _) (SupportDot.fits P c h)).trans
    (MaskedAD.combined P c h s cast u _ a b)

open PublicMatrix (Witness coins)
variable [DecidableEq F]

-- A representative fixes a single set of reserve values throughout
-- the field. Only its arithmetic prefix is linked to prior digits.
def Represents (x : Witness (.retained P c) h) (header bs : Encoding.Bytes)
    (cast : Nat → F) (v : Vector F) :=
  reconstructWith P c bs = some (x.record.inputs,x.record.words) ∧
  SupportBody.read P c h header (SupportBody.body x) = some x ∧
  ∀ r : Schedule F, r.Valid → ∀ (count : r.reserve.length = h) (z), z^r.n ≠ 1 →
    response P c h r cast z v = MaskedWire.respond r x.record cast (coins x r cast count) z

variable (sel : NativeProjection.Selection)
  {v : Vector (Residue sel.field)} {s : Schedule (Residue sel.field)}
  {u : Residue sel.field} {reply : Reply (Residue sel.field)}

theorem realize (ok : Valid P) (h : Nat) (header : Encoding.Bytes)
    (rs : Nat → RationalDigits.Slot)
    (small : ∀ i < 8*(widths P c).sum, RationalDigits.Bounded 2 (rs i))
    (link : ∀ i < 8*(widths P c).sum, v i = RationalDigits.value (encoding sel.field).cast (rs i))
    (clean : ∀ i < 8*(widths P c).sum, v i = 0 ∨ v i = 1) :
    ∃ x : Witness (.retained P c) h, Represents x header
      (RationalDigits.packBits (widths P c).sum rs) (encoding sel.field).cast v := by
  let bs := RationalDigits.packBits (widths P c).sum rs
  obtain ⟨len,bits⟩ := RationalDigits.bits (widths P c).sum rs small sel v link clean
  obtain ⟨⟨ins,xs⟩,read⟩ := Option.isSome_iff_exists.mp
    ((exact_sizeWith (p:=P) (c:=c) (b:=bs)).mpr ⟨ok,len⟩)
  have same (i : Nat) (lt : i < bs.length) :
      PayloadBits.collapse (widths P c).sum (suffix P c h) v i =
        SupportDot.bytes (encoding sel.field).cast bs i := by
    rw [← len,SupportDot.bytes,List.getElem?_eq_getElem lt]
    exact PayloadBits.collapse_prefix _ _ bits lt
  obtain ⟨x,record,body,all⟩ := MaskedSuffix.realize sel h header read _ same
  exact ⟨x,by rw [record]; exact read,body,all⟩

variable {K A : Type} {key : K} {auth : PublicCheck.Authenticator (Residue sel.field) K A}

-- Four transmitted coefficients per round. The issue function sees
-- both batching draws, the equality coordinates, the mixing scalar
-- and the earlier round coordinates. It does not see the next draw.
def Packets (d m : Nat) (req : Requests (Residue sel.field))
    (auth : PublicCheck.Authenticator (Residue sel.field) K A) (key : K)
    (reply : Reply (Residue sel.field)) :=
  let cast := (encoding sel.field).cast
  ∃ (Ω : Type) (tapes : List Ω) (path : Ω → List (Residue sel.field))
      (pkt : Ω → PublicCheck.Packet (Residue sel.field) A)
      (issue : CombinedPacket.Issuer (Residue sel.field)),
    WireSumcheck.Draws sel.field.q (d+(d+1)+2) tapes path ∧
    (∀ ω ∈ tapes, CombinedPacket.issued 4 d issue (pkt ω) (path ω)) ∧
    (5*d+1) * tapes.length < sel.field.q * Distance.count tapes (fun ω =>
      CombinedPacket.verify (ByteRound.prefixFor 2 cast) d auth key
        (PayloadBits.support _ m) req
        reply (pkt ω) (path ω) = true)

theorem packets {d m} {req : Requests (Residue sel.field)}
    (hit : Packets sel d m req auth key reply) :
    MaskedCheck.Often sel.field.q d (ByteRound.prefixFor 2 (encoding sel.field).cast)
      (PublicCheck.authenticated auth key) (PayloadBits.support _ m) req reply := by
  obtain ⟨Ω,tapes,path,pkt,issue,draws,issued,many⟩ := hit
  exact ⟨Ω,tapes,path,CombinedPacket.strategy issue reply,_,draws,
    fun ω mem ok => CombinedPacket.ordered (issued ω mem) ok,many⟩

theorem checked {d m} {req : Requests (Residue sel.field)} {correct : Reply (Residue sel.field)}
    (room : 8*m ≤ 2^d)
    (dots : ∀ a b, Wiring.dot v (req a b) (2^d) = combine a b correct)
    (bound : MaskedCheck.Binding d (PublicCheck.authenticated auth key) v)
    (game : MaskedCheck.Often sel.field.q d (ByteRound.prefixFor 2 (encoding sel.field).cast)
      (PublicCheck.authenticated auth key) (PayloadBits.support _ m) req reply) :
    (∀ i < 8*m, v i = 0 ∨ v i = 1) ∧ reply = correct := by
  obtain ⟨clean,eq⟩ := game.forced bound dots
  refine ⟨?_,eq⟩
  intro i hi
  have bit := clean i (Nat.lt_of_lt_of_le hi room)
  rw [PayloadBits.support,if_pos hi] at bit
  exact (RationalDigits.boolean sel _).mp bit

def Often (P : Record.Plan) (c : Profile P) (h : Nat)
    (s : Schedule (Residue sel.field)) (u : Residue sel.field)
    (auth : PublicCheck.Authenticator (Residue sel.field) K A) (key : K)
    (reply : Reply (Residue sel.field)) :=
  Packets sel (depth P c h) (widths P c).sum
    (requests P c h s (encoding sel.field).cast u) auth key reply

theorem forced (bound : MaskedCheck.Binding (depth P c h) (PublicCheck.authenticated auth key) v)
    (hit : Often sel P c h s u auth key reply) :
    (∀ i < 8*(widths P c).sum, v i = 0 ∨ v i = 1) ∧
      reply = response P c h s (encoding sel.field).cast u v :=
  checked sel (Nat.le_trans (Nat.le_add_right ..) (PayloadBits.fits _ (suffix P c h)))
    (dots P c h s (encoding sel.field).cast u v) bound (packets sel hit)

theorem prior (ok : Valid P) (header : Encoding.Bytes) (rs : Nat → RationalDigits.Slot)
    (small : ∀ i < 8*(widths P c).sum, RationalDigits.Bounded 2 (rs i))
    (link : ∀ i < 8*(widths P c).sum, v i = RationalDigits.value (encoding sel.field).cast (rs i))
    (bound : MaskedCheck.Binding (depth P c h) (PublicCheck.authenticated auth key) v)
    (hit : Often sel P c h s u auth key reply)
    (valid : s.Valid) (count : s.reserve.length = h) (away : u^s.n ≠ 1) :
    let cast := (encoding sel.field).cast
    ∃ x : Witness (.retained P c) h,
      Represents x header (RationalDigits.packBits (widths P c).sum rs) cast v ∧
      reply = MaskedWire.respond s x.record cast (coins x s cast count) u := by
  obtain ⟨bits,eq⟩ := forced sel bound hit
  obtain ⟨x,rep⟩ := realize sel ok h header rs small link bits
  exact ⟨x,rep,eq.trans (rep.2.2 s valid count u away)⟩

-- Keep the representative and the binding vector fixed throughout.
-- The public query adds the known biases and supplies both selectors.
theorem five_of {x : Witness (.retained P c) h} {header bs}
    (rep : Represents x header bs (encoding sel.field).cast v)
    (seen : Residue sel.field → Reply (Residue sel.field) → Prop)
    (correct : ∀ u reply, seen u reply →
      reply = response P c h s (encoding sel.field).cast u v)
    (valid : s.Valid) (count : s.reserve.length = h)
    (order : s.active.map s.selectors = MaskedWire.selectors (.retained P c)) :
    let cast := (encoding sel.field).cast
    let masks := coins x s cast count
    ∃ data : Schedule.Data (Residue sel.field),
      s.active.map (s.table data masks) =
        (Residual.active (Rows.retained P c).residuals).map
          (Wiring.gather (cast ∘ Record.values x.record.words)) ∧
      ∀ u reply, u^s.n ≠ 1 → seen u reply →
        ∀ j, Rows.claims cast (.retained P c) s.n s.active u reply j =
          Extraction.column (s.extend data masks) j u := by
  intro cast masks
  obtain ⟨data,hyp⟩ := MaskedWire.bridge s valid order x.record (encoding sel.field)
  obtain ⟨rows,_,_,answer⟩ := hyp masks
  refine ⟨data,rows,?_⟩
  intro u reply away hit
  rw [correct u reply hit,rep.2.2 s valid count u away]
  exact answer u away

theorem five {x : Witness (.retained P c) h} {header bs}
    (rep : Represents x header bs (encoding sel.field).cast v)
    (bound : MaskedCheck.Binding (depth P c h) (PublicCheck.authenticated auth key) v)
    (valid : s.Valid) (count : s.reserve.length = h)
    (order : s.active.map s.selectors = MaskedWire.selectors (.retained P c)) :
    let cast := (encoding sel.field).cast
    let masks := coins x s cast count
    ∃ data : Schedule.Data (Residue sel.field),
      s.active.map (s.table data masks) =
        (Residual.active (Rows.retained P c).residuals).map
          (Wiring.gather (cast ∘ Record.values x.record.words)) ∧
      ∀ u reply, u^s.n ≠ 1 → Often sel P c h s u auth key reply →
        ∀ j, Rows.claims cast (.retained P c) s.n s.active u reply j =
          Extraction.column (s.extend data masks) j u :=
  five_of sel rep (fun z a => Often sel P c h s z auth key a)
    (fun _ _ hit => (forced sel bound hit).2) valid count order

section Honest
variable {q : Nat} {bs header : Encoding.Bytes} {s : Schedule F} {u : F}
  {x : Witness (.retained P c) h}

-- Exactly the physical body with the first m bytes expanded low bit
-- first. The header has no positions in the authenticated vector.
def cells (P : Record.Plan) (c : Profile P) (h : Nat) (cast : Nat → F) (bs : Encoding.Bytes) :=
  let m := (widths P c).sum
  PayloadBits.encode cast (bs.take m) (suffix P c h) (SupportDot.bytes cast (bs.drop m))

omit [DecidableEq F] in
theorem collapse (e : Air.Encoding F q) (hit : SupportBody.read P c h header bs = some x) :
    PayloadBits.collapse (widths P c).sum (suffix P c h) (cells P c h e.cast bs) =
      SupportDot.bytes e.cast bs := by
  let m := (widths P c).sum
  have size : bs.length = m + suffix P c h :=
    (SupportBody.exact_length.mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)).2
  have len : (bs.take m).length = m := by rw [List.length_take]; omega
  have eq := PayloadBits.collapse_encode e (bs.take m) (suffix P c h)
    (SupportDot.bytes e.cast (bs.drop m))
  rw [len] at eq
  apply eq.trans
  funext i
  rw [PayloadBits.withSuffix]
  by_cases live : i < m
  · have lt : i < bs.length := by omega
    rw [if_pos live,List.getElem?_take,if_pos live,SupportDot.bytes,List.getElem?_eq_getElem lt]
    rfl
  rw [if_neg live]
  split
  · simp only [SupportDot.bytes,List.getElem?_drop,Nat.add_sub_of_le (Nat.le_of_not_gt live)]
  · rw [SupportDot.bytes,List.getElem?_eq_none (by omega)]
    rfl

theorem complete {auth : PublicCheck.Authenticator F K A} (e : Air.Encoding F q)
    (hit : SupportBody.read P c h header bs = some x) (valid : s.Valid)
    (count : s.reserve.length = h) (away : u^s.n ≠ 1)
    (opens : ∀ zs, zs.length = depth P c h → PublicCheck.authenticated auth key zs
      (WireSumcheck.evaluate (cells P c h e.cast bs) zs)) :
    let d := depth P c h
    let answer := MaskedWire.respond s x.record e.cast (coins x s e.cast count) u
    ∃ issue, ∀ path : List F, path.length = d+(d+1)+2 →
      ∃ pkt, CombinedPacket.issued 4 d issue pkt path ∧
        CombinedPacket.verify (ByteRound.prefixFor 2 e.cast) d auth key
          (PayloadBits.support _ (widths P c).sum) (requests P c h s e.cast u)
          answer pkt path = true := by
  intro d answer
  apply CombinedPacket.complete _ _ opens
  · intro a b
    rw [dots,response,collapse e hit,MaskedAD.response_eq hit e valid count away]
  · let m := (widths P c).sum
    have size : bs.length = m + suffix P c h :=
      (SupportBody.exact_length.mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)).2
    have len : (bs.take m).length = m := by rw [List.length_take]; omega
    have room : 8*(bs.take m).length ≤ 2^d := by
      rw [len]
      exact Nat.le_trans (Nat.le_add_right ..) (PayloadBits.fits m (suffix P c h))
    have enc := PayloadBits.encoded e (bs.take m) (suffix P c h)
      (SupportDot.bytes e.cast (bs.drop m)) room
    rw [len] at enc
    exact enc

end Honest

#print axioms dots
#print axioms realize
#print axioms forced
#print axioms prior
#print axioms five
#print axioms collapse
#print axioms complete
end No.BitOpening

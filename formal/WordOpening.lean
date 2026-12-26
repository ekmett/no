import WordWeights
import RoundTransfer

/- Project each physical suffix word to one field coordinate before
   running the same degree-four prefix check. The weighted terminal
   query still refers to the original bit and suffix-byte vector. -/
namespace No.WordOpening
open RetainedRecord PaddingMask PrimeField
open WireSumcheck (Vector Requests vector combine)
open WireOpening (Reply block)
open WordWeights (depth)
variable {P : Record.Plan} {c : Profile P} {h : Nat}
  {F : Type} [Lean.Grind.Field F] {s : Schedule F} {u : F}

private def column (h : Nat) (s : Schedule F) (u : F) (j : Column) :=
  MaskedAD.columns (s.reserve.map (Wiring.weight s.n u)) (List.replicate h 0) j

private def extend (xs : List F) : Vector F :=
  let a := xs.toArray
  fun i => a[i]?.getD 0

-- The public coefficient arrays stop after Z. In particular the
-- verifier never allocates the 64-byte suffix weights for the dot.
@[macro_inline] def requests (P : Record.Plan) (c : Profile P) (h : Nat)
    (s : Schedule F) (cast : Nat → F) (u : F) : Requests F :=
  let m := (widths P c).sum
  let tape := fun j => extend (RetainedOpening.request P c.allow c.bytes cast
    s.n s.active u (MaskedAD.slot j))
  let w := fun j => extend (column h s u j)
  let tx := tape .x
  let ty := tape .y
  let tz := tape .z
  let wx := w .x
  let wy := w .y
  let wz := w .z
  fun a b i =>
    if i < 8*m then
      let k := i/8
      (2:F)^(i%8) * (tx k + a*ty k + b*tz k)
    else
      let k := i-8*m
      wx k + a*wy k + b*wz k

private theorem extend_eq (xs : List F) : extend xs = vector xs := by
  funext i
  simp [extend,vector]

private theorem column_length (count : s.reserve.length = h) (u : F) (j : Column) :
    (column h s u j).length = 3*h := by
  cases j <;> simp only [column,MaskedAD.columns,List.length_append,
    List.length_map,List.length_replicate,count] <;> omega

private theorem at_byte (cast : Nat → F) (w : F) {i n : Nat} (lt : i < n) :
    vector (block cast n w) i = w * cast 256 ^ i := by
  induction n generalizing i w with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [vector,block]; grind
    | succ i =>
      change vector (block cast n (w * cast 256)) i = _
      rw [ih _ (by omega),Lean.Grind.Semiring.pow_succ]
      grind

private theorem at_coin (cast : Nat → F) (ws : List F) (i j : Nat) (lt : j < 64) :
    vector (ws.flatMap (block cast 64)) (i*64+j) =
      vector ws i * cast 256 ^ j := by
  induction ws generalizing i with
  | nil => simp [vector]; grind
  | cons w ws ih =>
    cases i with
    | zero =>
      rw [Nat.zero_mul,Nat.zero_add,List.flatMap_cons,vector,
        List.getElem?_append_left (by rw [WireOpening.block_length]; exact lt)]
      exact at_byte cast w lt
    | succ i =>
      rw [List.flatMap_cons,vector,List.getElem?_append_right
        (by rw [WireOpening.block_length]; omega),WireOpening.block_length,
        show (i+1)*64+j-64 = i*64+j by omega]
      exact ih i

private theorem zeros (cast : Nat → F) (n : Nat) :
    (List.replicate n 0).flatMap (block cast 64) = List.replicate (n*64) 0 := by
  have zero (k : Nat) : block cast k 0 = List.replicate k 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [block,show (0:F)*cast 256 = 0 by grind,ih,List.replicate_succ]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatMap_cons,zero,ih,Nat.succ_mul,
      Nat.add_comm,List.replicate_append_replicate]

private theorem split (P : Record.Plan) (c : Profile P) (h : Nat)
    (s : Schedule F) (cast : Nat → F) (u : F) (j : Column) :
    MaskedAD.request P c h s cast u j =
      RetainedOpening.request P c.allow c.bytes cast s.n s.active u (MaskedAD.slot j) ++
      ((column h s u j).flatMap (block cast 64) ++
        List.replicate (((SupportOpening.live (.retained P c)).length + 3*h)*64) 0) := by
  cases j <;> simp only [MaskedAD.request,column,MaskedAD.columns,
    List.flatMap_append,zeros,List.flatMap_map,MaskedAD.reserve]

private theorem pad_zero (xs : List F) (n i : Nat) :
    vector (xs ++ List.replicate n 0) i = vector xs i := by
  unfold vector
  by_cases lt : i < xs.length
  · rw [List.getElem?_append_left lt]
  rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (Nat.le_of_not_gt lt),
    List.getElem?_replicate]
  split <;> rfl

private theorem after (P : Record.Plan) (c : Profile P) (h : Nat)
    (s : Schedule F) (cast : Nat → F) (u : F) (j : Column) (i : Nat) :
    vector (MaskedAD.request P c h s cast u j) ((widths P c).sum+i) =
      vector (column h s u j) (i/64) * cast 256 ^ (i%64) := by
  rw [split,vector,List.getElem?_append_right (by rw [MaskedAD.head_length]; omega),
    MaskedAD.head_length,Nat.add_sub_cancel_left]
  have eq := at_coin cast (column h s u j) (i/64) (i%64) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod' i 64] at eq
  exact (pad_zero _ _ _).trans eq

theorem lift (P : Record.Plan) (c : Profile P) (h : Nat)
    (s : Schedule F) (cast : Nat → F) (u a b : F) :
    WordWeights.lift (widths P c).sum (SupportOpening.draws (.retained P c) h) (cast 256)
      (requests P c h s cast u a b) = BitOpening.requests P c h s cast u a b := by
  funext i
  rw [WordWeights.lift,BitOpening.requests,PayloadBits.lift,BitOpening.suffix]
  by_cases lt : i < 8*(widths P c).sum
  · have before (j) : vector (MaskedAD.request P c h s cast u j) (i/8) =
        vector (RetainedOpening.request P c.allow c.bytes cast s.n s.active u (MaskedAD.slot j))
          (i/8) := by
      rw [split,vector,List.getElem?_append_left (by rw [MaskedAD.head_length]; omega)]
      rfl
    simp only [if_pos lt,requests,MaskedAD.requests,before,extend_eq]
  rw [if_neg lt,if_neg lt]
  split
  · simp only [requests,
      Nat.add_sub_cancel_left,extend_eq,MaskedAD.requests,after]
    grind
  · rfl

theorem padding (P : Record.Plan) (c : Profile P) (count : s.reserve.length = h)
    (cast : Nat → F) (u a b : F) {i : Nat} (off : 8*(widths P c).sum+3*h ≤ i) :
    requests P c h s cast u a b i = 0 := by
  have zero (j) : vector (column h s u j) (i-8*(widths P c).sum) = 0 := by
    rw [vector,List.getElem?_eq_none (by rw [column_length count]; omega)]
    rfl
  simp only [requests,extend_eq,if_neg (show ¬i < 8*(widths P c).sum by omega),zero]
  grind

theorem dots (P : Record.Plan) (c : Profile P) (h : Nat) (s : Schedule F)
    (cast : Nat → F) (u : F) (v : Vector F) (a b : F) :
    Wiring.dot (WordWeights.collapse (widths P c).sum (SupportOpening.draws (.retained P c) h)
      (cast 256) v) (requests P c h s cast u a b) (2^depth P c h) =
      combine a b (BitOpening.response P c h s cast u v) := by
  rw [WordWeights.depth,← WordWeights.transpose _ _ _ _ _ (PayloadBits.fits ..) (PayloadBits.fits ..),lift]
  exact BitOpening.dots ..

open PublicMatrix (Witness coins)
open RetainedRecord
variable [DecidableEq F] {K A : Type} {key : K}

section Honest
variable {q : Nat} {bs header : Encoding.Bytes} {x : Witness (.retained P c) h}

theorem packed_dots (e : Air.Encoding F q) (hit : SupportBody.read P c h header bs = some x)
    (valid : s.Valid) (count : s.reserve.length = h) (away : u^s.n ≠ 1) (a b : F) :
    Wiring.dot (WordWeights.cells P c h e.cast bs) (requests P c h s e.cast u a b) (2^depth P c h) =
      combine a b (MaskedWire.respond s x.record e.cast (coins x s e.cast count) u) := by
  rw [WordWeights.cells,dots,BitOpening.response,BitOpening.collapse e hit,
    MaskedAD.response_eq hit e valid count away]

theorem complete {auth : PublicCheck.Authenticator F K A} (e : Air.Encoding F q)
    (hit : SupportBody.read P c h header bs = some x) (valid : s.Valid)
    (count : s.reserve.length = h) (away : u^s.n ≠ 1)
    (opens : ∀ zs, zs.length = depth P c h → PublicCheck.authenticated auth key zs
      (WireSumcheck.evaluate (WordWeights.cells P c h e.cast bs) zs)) :
    let d := depth P c h
    let answer := MaskedWire.respond s x.record e.cast (coins x s e.cast count) u
    ∃ issue, ∀ path : List F, path.length = d+(d+1)+2 →
      ∃ pkt, CombinedPacket.issued 4 d issue pkt path ∧
        CombinedPacket.verify (ByteRound.prefixFor 2 e.cast) d auth key
          (PayloadBits.support _ (widths P c).sum) (requests P c h s e.cast u)
          answer pkt path = true := by
  intro d answer
  apply CombinedPacket.complete (packed_dots e hit valid count away) _ opens
  rw [WordWeights.packed e hit]
  let m := (widths P c).sum
  let k := SupportOpening.draws (.retained P c) h
  have size : bs.length = m + k*64 :=
    (SupportBody.exact_length.mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)).2
  have len : (bs.take m).length = m := by rw [List.length_take]; omega
  have room : 8*(bs.take m).length ≤ 2^d := by
    rw [len]
    exact Nat.le_trans (Nat.le_add_right ..) (PayloadBits.fits m k)
  have enc := PayloadBits.encoded e (bs.take m) k
    (vector ((SupportFrame.packed x).map fun t => e.cast t.val)) room
  rw [len] at enc
  exact enc

end Honest

-- The path length is logical. Each token must bind the physical
-- vector with all 64 radix weights per suffix coordinate.
def Binding (P : Record.Plan) (c : Profile P) (h : Nat) (cast : Nat → F)
    (v : Vector F) (auth : PublicCheck.Authenticator F K A) (key : K) :=
  let m := (widths P c).sum
  let k := SupportOpening.draws (.retained P c) h
  ∀ (z : List F) y, z.length = depth P c h → ∀ token, auth key z y token = true →
    y = Wiring.dot v (WordWeights.request m k cast z) (2^BitOpening.depth P c h)

variable (sel : NativeProjection.Selection)
  {v : Vector (Residue sel.field)} {s : Schedule (Residue sel.field)}
  {u : Residue sel.field} {reply : Reply (Residue sel.field)}
  {auth : PublicCheck.Authenticator (Residue sel.field) K A}

-- A common postcondition of both packet checks. The draws are the two
-- batching coordinates, d equality coordinates, one mixing scalar and
-- the d sumcheck coordinates. Both checks use the same public request.
def Often (P : Record.Plan) (c : Profile P) (h : Nat)
    (s : Schedule (Residue sel.field)) (u : Residue sel.field)
    (auth : PublicCheck.Authenticator (Residue sel.field) K A) (key : K)
    (reply : Reply (Residue sel.field)) :=
  let cast := (encoding sel.field).cast
  MaskedCheck.Often sel.field.q (depth P c h) (ByteRound.prefixFor 2 cast)
    (PublicCheck.authenticated auth key) (PayloadBits.support _ (widths P c).sum)
    (requests P c h s cast u) reply

theorem packets (hit : BitOpening.Packets sel (depth P c h) (widths P c).sum
    (requests P c h s (encoding sel.field).cast u) auth key reply) :
    Often sel P c h s u auth key reply :=
  BitOpening.packets sel hit

-- Masked packets also require a separate token for the same fixed
-- correction tape across all paths. Only the packets and tokens may
-- depend on completed paths, subject to the common causal issuer.
theorem masked {H B Ω : Type} {prior : H}
    {check : PublicCheck.Authenticator (Residue sel.field) H B}
    {m : RoundMask.Tape (Residue sel.field) 4 (depth P c h)}
    (fixed : RoundTransfer.Fixed (PublicCheck.authenticated check prior) m)
    (issue : CombinedPacket.Issuer (Residue sel.field))
    {tapes : List Ω} {path : Ω → List (Residue sel.field)} {out : Ω → Bool}
    (draws : let d := depth P c h
      WireSumcheck.Draws sel.field.q (d+(d+1)+2) tapes path)
    (accept : ∀ ω ∈ tapes, out ω = true → ∃ pkt g b,
      CombinedPacket.issued 4 (depth P c h) issue pkt (path ω) ∧
      RoundTransfer.verify (ByteRound.prefixFor 2 (encoding sel.field).cast)
        (depth P c h) auth key check prior (PayloadBits.support _ (widths P c).sum)
        (requests P c h s (encoding sel.field).cast u) reply pkt g b (path ω) = true)
    (many : (5*depth P c h+1) * tapes.length <
        sel.field.q * Distance.count tapes (fun ω => out ω = true)) :
    Often sel P c h s u auth key reply := by
  refine ⟨Ω,tapes,path,RoundTransfer.unmask m issue reply,out,draws,?_,many⟩
  intro ω mem yes
  obtain ⟨pkt,g,b,sent,hit⟩ := accept ω mem yes
  exact RoundTransfer.ordered fixed sent hit

theorem forced (bound : Binding P c h (encoding sel.field).cast v auth key)
    (hit : Often sel P c h s u auth key reply) :
    (∀ i < 8*(widths P c).sum, v i = 0 ∨ v i = 1) ∧
      reply = BitOpening.response P c h s (encoding sel.field).cast u v := by
  let cast := (encoding sel.field).cast
  let n := (widths P c).sum
  let k := SupportOpening.draws (.retained P c) h
  have bind := (WordWeights.binding_iff n k cast v (PublicCheck.authenticated auth key)).mpr
    (fun z y len ⟨token,ok⟩ => bound z y len token ok)
  have fits := Nat.le_trans (Nat.le_add_right ..) (PayloadBits.fits n k)
  obtain ⟨bits,eq⟩ := BitOpening.checked sel fits (dots P c h s cast u v) bind hit
  refine ⟨?_,eq⟩
  intro i hi
  simpa only [WordWeights.collapse,if_pos hi] using bits i hi

-- The original prefix is determined by the bounded prior slots.
-- Only a representative for this field is needed for the suffix.
theorem prior (ok : Valid P) (header : Encoding.Bytes) (rs : Nat → RationalDigits.Slot)
    (small : ∀ i < 8*(widths P c).sum, RationalDigits.Bounded 2 (rs i))
    (link : ∀ i < 8*(widths P c).sum, v i = RationalDigits.value (encoding sel.field).cast (rs i))
    (bound : Binding P c h (encoding sel.field).cast v auth key)
    (hit : Often sel P c h s u auth key reply)
    (valid : s.Valid) (count : s.reserve.length = h) (away : u^s.n ≠ 1) :
    let cast := (encoding sel.field).cast
    ∃ x : Witness (.retained P c) h,
      BitOpening.Represents x header (RationalDigits.packBits (widths P c).sum rs) cast v ∧
      reply = MaskedWire.respond s x.record cast (coins x s cast count) u := by
  obtain ⟨bits,eq⟩ := forced sel bound hit
  obtain ⟨x,rep⟩ := BitOpening.realize sel ok h header rs small link bits
  exact ⟨x,rep,eq.trans (rep.2.2 s valid count u away)⟩

theorem five {x : Witness (.retained P c) h} {header bs}
    (rep : BitOpening.Represents x header bs (encoding sel.field).cast v)
    (bound : Binding P c h (encoding sel.field).cast v auth key)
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
  BitOpening.five_of sel rep (fun z a => Often sel P c h s z auth key a)
    (fun _ _ hit => (forced sel bound hit).2) valid count order

#print axioms lift
#print axioms padding
#print axioms dots
#print axioms packed_dots
#print axioms complete
#print axioms packets
#print axioms masked
#print axioms forced
#print axioms prior
#print axioms five
end No.WordOpening

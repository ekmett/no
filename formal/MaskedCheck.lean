import MaskedSuffix
import CombinedCheck
import CompactBytes

/- One joint sumcheck on the physical field vector. Its authenticated
   terminal is the evaluation of that vector at the sumcheck path.
   The commitment and privacy of the nonlinear rounds remain external. -/
namespace No.MaskedCheck
open RetainedRecord PaddingMask PrimeField
open WireSumcheck (Opening Vector evaluate Draws Requests combine)
open WireOpening (Reply)
open PublicMatrix (Witness coins)
open SupportDot (bytes depth)

variable {P : Record.Plan} {c : Profile P} {h d D q : Nat}
  {F : Type} [Lean.Grind.Field F] {s : Schedule F} {u : F}
  {auth : Opening F} {v a : Vector F} {L : ByteRound.Rule F D} {reply : Reply F}

-- Fix the binding vector, path authenticator, outside point and reply
-- before drawing a,b, the d equality coordinates, the batch scalar and
-- the d sumcheck coordinates. Only the final d coordinates are opened.
def Binding (d : Nat) (auth : Opening F) (v : Vector F) :=
  ∀ (z : List F) y, z.length = d → auth z y → y = evaluate v z

def Often (q d : Nat) (L : ByteRound.Rule F D) (auth : Opening F) (a : Vector F)
    (request : Requests F) (reply : Reply F) :=
  ∃ (Ω : Type) (tapes : List Ω) (path : Ω → List F) (issue : CombinedCheck.Strategy F)
      (out : Ω → Bool),
    Draws q (d+(d+1)+2) tapes path ∧
    (∀ ω ∈ tapes, out ω = true → CombinedCheck.Verify L d auth a request reply issue (path ω)) ∧
    ((D+1)*d+1) * tapes.length < q * Distance.count tapes (fun ω => out ω = true)

theorem Often.forced {req : Requests F} {correct : Reply F}
    (hit : Often q d L auth a req reply) (bound : Binding d auth v)
    (dots : ∀ x y, Wiring.dot v (req x y) (2^d) = combine x y correct) :
    (∀ i < 2^d, L.gate (v i) (a i) = 0) ∧ reply = correct := by
  obtain ⟨Ω,tapes,path,issue,out,draws,accept,many⟩ := hit
  have pos : 0 < q := Nat.pos_of_ne_zero (by intro eq; rw [eq,Nat.zero_mul] at many; omega)
  have good := fun bad => Nat.not_le.mpr many
    (CombinedCheck.sound dots (L:=L) (a:=a) (reply:=reply) bad bound pos draws accept)
  exact ⟨fun i hi => Classical.byContradiction fun ne => good (.inl ⟨i,hi,ne⟩),
    Classical.byContradiction fun ne => good (.inr ne)⟩

theorem forced (e : Air.Encoding F q) (bound : Binding (depth P c h) auth v)
    (hit : Often q (depth P c h) L auth a (MaskedAD.requests P c h s e.cast u) reply) :
    (∀ i < 2^depth P c h, L.gate (v i) (a i) = 0) ∧
      reply = MaskedAD.response P c h s e.cast u v :=
  hit.forced bound (MaskedAD.combined P c h s e.cast u v)

variable [DecidableEq F]

-- The same decoded witness works at every legal point and schedule.
-- Only the first k positions are asserted to be the original field
-- coordinates. A representative need not predate field selection.
def Realized (P : Record.Plan) (c : Profile P) (h : Nat) (header : Encoding.Bytes)
    (cast : Nat → F) (v : Vector F) (k : Nat) :=
  ∃ bs x, SupportBody.read P c h header bs = some x ∧
    (∀ i < k, v i = bytes cast bs i) ∧
    ∀ (s : Schedule F), s.Valid → ∀ (count : s.reserve.length = h) (u), u^s.n ≠ 1 →
      MaskedAD.response P c h s cast u v =
        MaskedWire.respond s x.record cast (coins x s cast count) u

theorem full (e : Air.Encoding F q) (ok : Valid P) (header : Encoding.Bytes)
    (bound : Binding (depth P c h) auth v)
    (hit : Often q (depth P c h) (ByteRound.fullRule e.cast) auth (SupportDot.support F P c h)
      (MaskedAD.requests P c h s e.cast u) reply) :
    Realized P c h header e.cast v (2^depth P c h) ∧
      reply = MaskedAD.response P c h s e.cast u v := by
  obtain ⟨clean,eq⟩ := forced e bound hit
  obtain ⟨bs,x,read,same⟩ := CompactBytes.decode (c:=c) (h:=h) e ok header clean
  refine ⟨⟨bs,x,read,same,?_⟩,eq⟩
  intro schedule valid count u away
  rw [MaskedAD.response_congr P c h schedule e.cast u same,
    MaskedAD.response_eq read e valid count away]

section Native
variable (sel : NativeProjection.Selection)
  {v : Vector (Residue sel.field)} {s : Schedule (Residue sel.field)} {u : Residue sel.field}
  {auth : Opening (Residue sel.field)} {reply : Reply (Residue sel.field)}

def PrefixOften (P : Record.Plan) (c : Profile P) (h : Nat)
    (s : Schedule (Residue sel.field)) (u : Residue sel.field)
    (auth : Opening (Residue sel.field)) (reply : Reply (Residue sel.field)) :=
  let e := encoding sel.field
  Often sel.field.q (depth P c h) (ByteRound.prefixRule e.cast) auth (CompactBytes.support _ P c)
      (MaskedAD.requests P c h s e.cast u) reply

-- Arbitrary suffix entries are interpreted by their radix-256 sums.
-- The odd lane has zero AD weight. No byte claim is made off the prefix.
theorem retained (ok : Valid P) (header : Encoding.Bytes)
    (bound : Binding (depth P c h) auth v) (hit : PrefixOften sel P c h s u auth reply) :
    Realized P c h header (encoding sel.field).cast v (widths P c).sum ∧
      reply = MaskedAD.response P c h s (encoding sel.field).cast u v := by
  obtain ⟨clean,eq⟩ := forced (encoding sel.field) bound hit
  obtain ⟨bs,ins,xs,read,same⟩ := CompactBytes.payload (c:=c) (h:=h) (encoding sel.field) ok clean
  obtain ⟨x,record,body,all⟩ := MaskedSuffix.realize sel h header read v same
  refine ⟨⟨_,x,body,?_,all⟩,eq⟩
  have len := (exact_sizeWith.mp (Option.isSome_iff_exists.mpr ⟨_,read⟩)).2
  intro i hi
  have lt := Nat.lt_of_lt_of_eq hi len.symm
  rw [same i lt,SupportBody.body,record]
  change _ = bytes _ (encodeFor P c.allow c.bytes (Record.values xs) ++ _) _
  rw [(priorWith read).2.2.1,bytes,bytes,List.getElem?_append_left lt]

-- Only the bounded arithmetic coordinates are linked to a prior
-- integer vector. Their recovered bytes are independent of the field.
theorem prior (ok : Valid P) (header : Encoding.Bytes) (w : Nat → Nat)
    (small : ∀ i < (widths P c).sum, w i ≤ 2^253)
    (link : ∀ i < (widths P c).sum, v i = (encoding sel.field).cast (w i))
    (bound : Binding (depth P c h) auth v) (hit : PrefixOften sel P c h s u auth reply) :
    let bs := CompactBytes.pack (widths P c).sum w
    let cast := (encoding sel.field).cast
    CompactBytes.Exact w bs ∧ reply = MaskedAD.response P c h s cast u v ∧
    ∃ x : Witness (.retained P c) h,
      reconstructWith P c bs = some (x.record.inputs,x.record.words) ∧
      SupportBody.read P c h header (SupportBody.body x) = some x ∧
      ∀ (r : Schedule (Residue sel.field)), r.Valid → ∀ (count : r.reserve.length = h) (z),
        z^r.n ≠ 1 → MaskedAD.response P c h r cast z v =
          MaskedWire.respond r x.record cast (coins x r cast count) z := by
  obtain ⟨clean,eq⟩ := forced (encoding sel.field) bound hit
  obtain ⟨ins,xs,read,exactBytes,same⟩ :=
    CompactBytes.prior_payload (c:=c) (h:=h) ok w small sel v link clean
  obtain ⟨x,record,body,all⟩ := MaskedSuffix.realize sel h header read v same
  exact ⟨exactBytes,eq,x,by rw [record]; exact read,body,all⟩

end Native

#print axioms forced
#print axioms full
#print axioms retained
#print axioms prior
end No.MaskedCheck

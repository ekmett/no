import EarlyTrace
import Goldilocks
import GoldOpening

/- One fixed Goldilocks bit table serves all three masked replies
   and all later arithmetic fields. Terminal authentication, privacy
   and the probabilities of the frequency hypotheses are separate. -/
namespace No.GoldSound
open PrimeField Record RetainedRecord PaddingMask
open WireOpening (Reply)
open PublicMatrix (Witness coins)
open GoldOpening (size request read)
open MaskedSound (layout Correct)

abbrev encode := Goldilocks.encoding

variable {F : Type} [Lean.Grind.Field F] {base : Air.Encoding F Goldilocks.p}

variable {v : Nat → F} {P : Plan} {c : Profile P} {h : Nat} {header b : Encoding.Bytes}
  {x : Witness (.retained P c) h}
  {sel : NativeProjection.Selection} {s : Schedule (Residue sel.field)}
  {u : Residue sel.field} {a : Reply (Residue sel.field)}

def weights (P : Plan) (c : Profile P) (h : Nat) (sel : NativeProjection.Selection)
    (s : Schedule (Residue sel.field)) (u : Residue sel.field) :=
  request P c h s (encoding sel.field).cast u

-- Private witnesses include the eight accumulators per column and
-- the bit-decomposed quotient and biased carries. The three public
-- responses already include the matching reserve contributions.
def Answers (base : Air.Encoding F Goldilocks.p) (P : Plan) (c : Profile P) (h : Nat) (v : Nat → F)
    (sel : NativeProjection.Selection) (s : Schedule (Residue sel.field))
    (u : Residue sel.field) (a : Reply (Residue sel.field)) :=
  ∃ w, EarlyTrace.Valid base (size P c h) v sel.field (weights P c h sel s u)
    (fun j => a.get (MaskedAD.slot j)) w

def Evidence (base : Air.Encoding F Goldilocks.p) (P : Plan) (c : Profile P) (h : Nat) (v : Nat → F)
    (sel : NativeProjection.Selection) (s : Schedule (Residue sel.field))
    (u : Residue sel.field) (claim : Extraction.Slot → Residue sel.field) :=
  ∃ a, Answers base P c h v sel s u a ∧
    claim = Rows.claims (encoding sel.field).cast (.retained P c) s.n s.active u a

def Runs (base : Air.Encoding F Goldilocks.p) (P : Plan) (h : Nat) (v : Nat → F)
    (sel : NativeProjection.Selection) :=
  MaskedSound.Trials (layout P) h sel
    (Evidence base (Compare.compile P) (CompareWidths.profile P) h v sel)

theorem answers_iff (hit : read P c h header b = some x) (bits : GoldTrace.Reads base b v)
    (small : 255*size P c h < 2^28) (valid : s.Valid) (count : s.reserve.length = h)
    (away : u^s.n ≠ 1) :
    Answers base P c h v sel s u a ↔
      a = MaskedWire.respond s x.record (encoding sel.field).cast
        (coins x s (encoding sel.field).cast count) u := by
  let e := encoding sel.field
  let y := MaskedWire.respond s x.record e.cast (coins x s e.cast count) u
  have len := GoldOpening.length hit
  have limit : sel.field.q < 2^254 :=
    (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1
  have eq (j : Column) :
      WireOpening.linear e.cast (weights P c h sel s u j) b = y.get (MaskedAD.slot j) :=
    GoldOpening.reply hit e valid count away j
  rw [Answers,EarlyTrace.batch_iff base _ v (weights P c h sel s u) _ limit small
    (fun j => (GoldOpening.shape P c count e.cast u j).1)]
  constructor
  · rintro ⟨other,size',reads,same⟩
    obtain rfl := reads.unique bits (size'.trans len.symm)
    have col (j) : a.get (MaskedAD.slot j) = y.get (MaskedAD.slot j) := (same j).symm.trans (eq j)
    change a = y
    exact congr (congr (congrArg Reply.mk (col .x)) (col .y)) (col .z)
  · rintro rfl
    exact ⟨b,len,bits,eq⟩

-- Build the early record before seeing any late field. For every
-- compatible layout the actual five masked columns have witnesses
-- for all three range-enforced agreement checks.
theorem honest (base : Air.Encoding F Goldilocks.p) {inputs : List Nat} {reserve : Encoding.Bytes}
    (ok : Valid P) (yes : check P inputs = true) (header : Encoding.Bytes)
    (len : reserve.length = 3*h*64)
    (small : 255*size (Compare.compile P) (CompareWidths.profile P) h < 2^28) :
    let ring := Compare.compile P
    let c := CompareWidths.profile P
    ∃ full xs x v, Compare.expand P inputs = some full ∧ prepare ring full = some xs ∧
      read ring c h header (GoldOpening.pack P xs reserve) = some x ∧
      x.record.inputs = full ∧ x.record.words = xs ∧
      GoldTrace.Reads base (GoldOpening.pack P xs reserve) v ∧
      GoldTrace.Early base (size ring c h) v ∧
      ∀ (sel : NativeProjection.Selection) (s : Schedule (Residue sel.field)), s.Valid →
        s.active.map s.selectors = MaskedWire.selectors (layout P) →
        ∀ count : s.reserve.length = h,
          let masks := coins x s (encoding sel.field).cast count
          ∃ data : Schedule.Data (Residue sel.field),
            s.active.map (s.table data masks) =
              (Residual.active (layout P).residuals).map
                (Wiring.gather ((encoding sel.field).cast ∘ values x.record.words)) ∧
            Air.Valid (s.roots.map (s.extend data masks)) ∧
            ∀ u, u^s.n ≠ 1 →
              Evidence base ring c h v sel s u (HonestFri.claims (s.extend data masks) u) := by
  intro ring c
  obtain ⟨full,xs,x,expanded,ready,hit,ins,words⟩ := GoldOpening.honest ok yes header len
  let b := GoldOpening.pack P xs reserve
  let v := base.cast ∘ PayloadBits.bits b
  have bits : GoldTrace.Reads base b v := fun _ _ => rfl
  refine ⟨full,xs,x,v,expanded,ready,hit,ins,words,bits,?_,?_⟩
  · rw [← GoldOpening.length hit]
    exact bits.early
  intro sel s valid order count masks
  let e := encoding sel.field
  obtain ⟨data,bridge⟩ := MaskedWire.bridge s valid order x.record e
  obtain ⟨rows,_,_,columns⟩ := bridge masks
  refine ⟨data,rows,?_,?_⟩
  · apply (s.constraints valid data masks).mpr
    have passed : check ring x.record.inputs = true := by
      obtain ⟨ys,source,pos,_,eq⟩ := Compare.expand_iff.mp expanded
      rw [ins,eq]
      exact (Compare.compile_iff source pos _).mpr ⟨yes,rfl⟩
    have active := x.record.active e passed
    rw [← rows] at active
    intro z live
    rw [← s.real_row valid data masks live]
    exact active _ (List.mem_map_of_mem live)
  · intro u away
    exact ⟨_,(answers_iff (sel:=sel) hit bits small valid count away).mpr rfl,
      (funext (columns u away)).symm⟩

variable {w : Witness (layout P) h}

theorem pass (ok : Valid P)
    (hit : read (Compare.compile P) (CompareWidths.profile P) h header b = some w)
    (bits : GoldTrace.Reads base b v)
    (small : 255*size (Compare.compile P) (CompareWidths.profile P) h < 2^28)
    (runs : Runs base P h v sel) :
    Bridge.Pass (Compare.compile P).gates (values w.record.words)
      (fun i => values w.record.words i % sel.field.q) sel.field.q := by
  apply MaskedSound.pass_of_active (w:=w) (sel:=sel) ok (GoldOpening.retained hit)
  apply MaskedSound.active_of_trials runs
  rintro schedule valid count z away _ ⟨reply,accepted,rfl⟩
  rw [(answers_iff (sel:=sel) hit bits small valid count away).mp accepted]

-- Each qualifying characteristic has at least one successful early
-- proof. It therefore supplies the Boolean constraints on the shared
-- table without a separate assumption of byte membership.
theorem early (runs : Runs base P h v sel) :
    GoldTrace.Early base (size (Compare.compile P) (CompareWidths.profile P) h) v := by
  obtain ⟨s,_,us,_,_,_,_,_,_,_,_,many,_,all⟩ := runs
  cases us with
  | nil =>
    have pos : 2 ≤ s.n := Nat.le_max_left ..
    simp only [List.length_nil] at many
    omega
  | cons u tail =>
    obtain ⟨_,⟨_,⟨_,trace⟩,_⟩,_⟩ := all u List.mem_cons_self
    exact trace.1

def FrequentAt (base : Air.Encoding F Goldilocks.p) (P : Plan) (h : Nat) (v : Nat → F) (q : Nat) :=
  ∃ sel : NativeProjection.Selection, sel.field.q = q ∧ Runs base P h v sel

variable {qs : List Nat}

theorem count (ok : Valid P)
    (hit : read (Compare.compile P) (CompareWidths.profile P) h header b = some w)
    (bits : GoldTrace.Reads base b v)
    (small : 255*size (Compare.compile P) (CompareWidths.profile P) h < 2^28)
    (bad : ¬Correct w) (distinct : qs.Nodup)
    (runs : ∀ q ∈ qs, FrequentAt base P h v q) :
    qs.length ≤ RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) := by
  apply RetainedSound.count_of_pass ok (GoldOpening.retained hit) bad distinct
  · intro q hq
    obtain ⟨sel,rfl,_⟩ := runs q hq
    exact MaskedSound.selection sel
  · intro q hq
    obtain ⟨sel,rfl,yes⟩ := runs q hq
    exact ⟨_,pass ok hit bits small yes⟩

-- The decoded bytes are unique by GoldTrace.Reads.unique. No
-- assignment, comparison scratch or masked reply is supplied here.
def Source (base : Air.Encoding F Goldilocks.p) (P : Plan) (h : Nat)
    (header : Encoding.Bytes) (v : Nat → F) :=
  ∃ b w, GoldTrace.Reads base b v ∧
    read (Compare.compile P) (CompareWidths.profile P) h header b = some w ∧
    check P (w.record.inputs.take (P.slots.count none)) = true ∧
    w.record.inputs.drop (P.slots.count none) =
      Compare.witness (values (w.record.words.take P.slots.length)) P.gates

theorem accepted (ok : Valid P) (header : Encoding.Bytes)
    (small : 255*size (Compare.compile P) (CompareWidths.profile P) h < 2^28)
    (distinct : qs.Nodup) (runs : ∀ q ∈ qs, FrequentAt base P h v q)
    (many : RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) < qs.length) :
    Source base P h header v := by
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil qs
    (show qs ≠ [] from fun eq => Nat.not_lt_zero _ (eq ▸ many))
  obtain ⟨sel,_,first⟩ := runs q hq
  obtain ⟨b,len,bits⟩ := (GoldTrace.early_iff ..).mp (early first)
  obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp
    ((GoldOpening.exact_length (header:=header)).mpr ⟨ok.compile,len⟩)
  exact ⟨b,x,bits,hit,Classical.byContradiction
    fun bad => Nat.not_le.mpr many (count ok hit bits small bad distinct runs)⟩

theorem accepted_one (ok : Valid P) (header : Encoding.Bytes)
    (small : 255*size (Compare.compile P) (CompareWidths.profile P) h < 2^28)
    (zero : RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) = 0)
    (runs : Runs base P h v sel) : Source base P h header v :=
  accepted (qs:=[sel.field.q]) ok header small (by simp)
    (by simpa using (show FrequentAt base P h v sel.field.q from ⟨sel,rfl,runs⟩)) (by simp [zero])

section Authentication
variable {K : Type} {key : K} {nonce : Encoding.Bytes}

-- An external early proof verifier is indexed by the public plan,
-- reserve count, header, nonce, late selection, schedule and point.
-- The one prior table must explain its accepted replies in all fields.
abbrev Verifier (K : Type) :=
  K → Plan → Nat → Encoding.Bytes → Encoding.Bytes →
    ∀ sel : NativeProjection.Selection,
      Schedule (Residue sel.field) → Residue sel.field → Reply (Residue sel.field) → Prop

def Binding (base : Air.Encoding F Goldilocks.p) (verify : Verifier K) (key : K) (P : Plan) (h : Nat)
    (header nonce : Encoding.Bytes) (v : Nat → F) :=
  ∀ sel s u a, verify key P h header nonce sel s u a →
    Answers base (Compare.compile P) (CompareWidths.profile P) h v sel s u a

def Trials (verify : Verifier K) (key : K) (P : Plan) (h : Nat)
    (header nonce : Encoding.Bytes) (sel : NativeProjection.Selection) :=
  MaskedSound.Trials (layout P) h sel (fun s u claim =>
    ∃ a, verify key P h header nonce sel s u a ∧
      claim = Rows.claims (encoding sel.field).cast (layout P) s.n s.active u a)

variable {verify : Verifier K}

theorem transfer (bound : Binding base verify key P h header nonce v)
    (runs : Trials verify key P h header nonce sel) : Runs base P h v sel := by
  obtain ⟨s,pairs,us,M,t,valid,n,order,arity,dom,sep,many,away,all⟩ := runs
  refine ⟨s,pairs,us,M,t,valid,n,order,arity,dom,sep,many,away,?_⟩
  intro u hu
  obtain ⟨claim,⟨a,checked,eq⟩,heavy⟩ := all u hu
  exact ⟨claim,⟨a,bound sel s u a checked,eq⟩,heavy⟩

theorem authenticated (ok : Valid P)
    (small : 255*size (Compare.compile P) (CompareWidths.profile P) h < 2^28)
    (bound : Binding base verify key P h header nonce v)
    (distinct : qs.Nodup)
    (runs : ∀ q ∈ qs, ∃ sel : NativeProjection.Selection,
      sel.field.q = q ∧ Trials verify key P h header nonce sel)
    (many : RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) < qs.length) :
    Source base P h header v := by
  apply accepted ok header small distinct _ many
  intro q hq
  obtain ⟨sel,rfl,trial⟩ := runs q hq
  exact ⟨sel,rfl,transfer bound trial⟩

end Authentication

-- Zero projection cap still requires frequency in the selected field.
private def demo := Lowering.compile (Triangle.program 256)

#guard
  let ring := Compare.compile demo
  let c := CompareWidths.profile demo
  let bs : Encoding.Bytes := [49,0,64,2,6,17,23,0,17,16]
  let d := fun nums => read ring c 1 [] (nums ++ List.replicate 192 0)
  let good := fun nums => (d nums).any fun x => check demo (x.record.inputs.take (demo.slots.count none))
  let wrong := bs.set 5 18
  size ring c 1025 == 196810 && RetainedBound.cap ring c == 0 &&
    good bs && (d bs.tail).isNone && (d (0::bs)).isNone &&
    good wrong && (d wrong).any (fun x => !check ring x.record.inputs) &&
    !good (List.replicate 10 255) && (d (List.replicate 10 255)).isSome

#print axioms answers_iff
#print axioms honest
#print axioms pass
#print axioms early
#print axioms count
#print axioms accepted
#print axioms accepted_one
#print axioms transfer
#print axioms authenticated
end No.GoldSound

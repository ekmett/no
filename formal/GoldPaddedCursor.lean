import GoldPaddedWriter

/- Characterize exactly which prefixes a successful writer consumes.
   The cut points include rejected words. The returned bytes do not
   depend on any suffix beyond the last accepted cubic coefficient. -/
namespace No.GoldPaddedWriter
open Encoding
open NativeProjection (Selection)
open NativeFri (Suite)
open SingleRelease (Source)
open LinkedComplete (Field)
open GoldPaddedTape (Prior)
open ProtectedPrefix (field outside)
open OrdinaryPrivacy (RecordInput)

structure Draws (sel : Selection) where
  prior : Prior
  native : List (Field sel)
  u : Field sel
  tail : List Goldilocks.F

variable {P : Record.Plan} {sel : Selection} (hash : Suite) (src : Source P)
    (words : List Nat) (d : Draws sel) (tape rest : Bytes)

def Reads (P : Record.Plan) : Prop :=
  ∃ a b, GoldPaddedTape.prior P tape = some (d.prior,a) ∧
    GoldPaddedTape.native P sel a = some (d.native,b) ∧
    GoldPaddedTape.early P b = some (d.tail,rest)

def Selected : Prop :=
  let p := context hash src d.prior
  let z := start p P words d.prior
  let n := native p P d.prior words sel d.native
  field p P z.root = some sel ∧ outside p P sel z.root n.trace n.aux = some d.u

-- A mathematical reordering for completed tapes. Refusing a native
-- sampler still prevents a result before any further random read.
noncomputable def render : Option Bytes := do
  let t := d.prior
  let p := context hash src t
  let z := start p P words t
  let n := native p P t words sel d.native
  let claim := n.table.claim d.u
  let st := fold p P z n d.u claim
  guard st.ok
  let spec ← GoldPaddedMix.spec P sel d.u claim
  send p P t z n (early p P sel t z spec d.tail) spec st

variable {hash src words tape rest} {xs : List Nat} {proof : Bytes}

theorem file_iff :
    file hash src xs tape = some (proof,rest) ↔
    ∃ words sel, ∃ d : Draws sel, GoldPaddedPrior.prepare P xs = some words ∧ Reads d tape rest P ∧
      Selected hash src words d ∧ render hash src words d = some proof := by
  constructor
  · intro done
    obtain ⟨⟨ws,t,z,sel,a⟩,before,after⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨_,read,before⟩ := Option.bind_eq_some_iff.mp before
    obtain ⟨⟨_,_⟩,left,before⟩ := Option.bind_eq_some_iff.mp before
    obtain ⟨_,selected,before⟩ := Option.bind_eq_some_iff.mp before
    cases before
    obtain ⟨⟨cs,b⟩,mid,after⟩ := Option.bind_eq_some_iff.mp after
    obtain ⟨u,point,after⟩ := Option.bind_eq_some_iff.mp after
    obtain ⟨_,guarded,after⟩ := Option.bind_eq_some_iff.mp after
    obtain ⟨s,spec,after⟩ := Option.bind_eq_some_iff.mp after
    obtain ⟨⟨pads,_⟩,right,after⟩ := Option.bind_eq_some_iff.mp after
    obtain ⟨_,emitted,after⟩ := Option.bind_eq_some_iff.mp after
    cases after
    refine ⟨ws,sel,⟨t,cs,u,pads⟩,read,⟨a,b,left,mid,right⟩,⟨selected,point⟩,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,guarded,Option.bind_eq_some_iff.mpr ⟨s,spec,emitted⟩⟩
  · rintro ⟨ws,s,x,read,⟨a,b,left,mid,right⟩,⟨selected,point⟩,output⟩
    obtain ⟨_,guarded,output⟩ := Option.bind_eq_some_iff.mp output
    obtain ⟨_,spec,emitted⟩ := Option.bind_eq_some_iff.mp output
    let p := context hash src x.prior
    let z := start p P ws x.prior
    have init : beginProof hash src xs tape = some (ws,x.prior,z,s,a) :=
      Option.bind_eq_some_iff.mpr ⟨_,read,Option.bind_eq_some_iff.mpr
        ⟨_,left,Option.bind_eq_some_iff.mpr ⟨_,selected,rfl⟩⟩⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,init,Option.bind_eq_some_iff.mpr
      ⟨_,mid,Option.bind_eq_some_iff.mpr ⟨_,point,Option.bind_eq_some_iff.mpr
        ⟨_,guarded,Option.bind_eq_some_iff.mpr ⟨_,spec,Option.bind_eq_some_iff.mpr
          ⟨_,right,Option.bind_eq_some_iff.mpr ⟨_,emitted,rfl⟩⟩⟩⟩⟩⟩⟩

variable {d}

theorem Reads.lengths (h : Reads d tape rest P) :
    d.prior.keys.length = 3 ∧ d.prior.bits.length = ProtectedBytes.firstCount P ∧
    d.native.length = 2 * ProtectedPrefix.rows P + 3 * GoldRequest.spares P ∧
    d.tail.length = ProtectedBytes.remaining P := by
  obtain ⟨a,b,left,mid,right⟩ := h
  obtain ⟨keys,bits⟩ := GoldPaddedTape.prior_ok left
  exact ⟨keys,bits,GoldPaddedTape.native_ok mid,GoldPaddedTape.early_ok right⟩

theorem Reads.append (h : Reads d tape rest P) (extra : Bytes) :
    Reads d (tape ++ extra) (rest ++ extra) P := by
  obtain ⟨a,b,left,mid,right⟩ := h
  exact ⟨a++extra,b++extra,GoldPaddedTape.prior_append left extra,
    GoldPaddedTape.native_append mid extra,GoldPaddedTape.early_append right extra⟩

theorem append (hit : file hash src xs tape = some (proof,rest)) (extra : Bytes) :
    file hash src xs (tape ++ extra) = some (proof,rest ++ extra) := by
  obtain ⟨a,s,x,read,parts,found,sent⟩ := file_iff.mp hit
  exact file_iff.mpr ⟨a,s,x,read,parts.append extra,found,sent⟩

-- Independent ideal word tapes may be allocated before the public
-- selectors. Only the chosen field's coefficient list is inspected.
noncomputable def ideal (hash : Suite) (src : Source P) (words : List Nat) (t : Prior)
    (f : (s : Selection) → List (Field s)) (tail : List Goldilocks.F) : Option Bytes := do
  let p := context hash src t
  let z := start p P words t
  let s ← field p P z.root
  let n := native p P t words s (f s)
  let u ← outside p P s z.root n.trace n.aux
  render hash src words (sel:=s) ⟨t,f s,u,tail⟩

theorem prepare {w : RecordInput P} (_valid : Record.check P xs = true)
    (orig : SingleRelease.Original w xs) :
    GoldPaddedPrior.prepare P xs = some w.r.words := by
  rw [GoldPaddedPrior.prepare,orig.1,Option.bind_some]
  exact w.r.ready


theorem Reads.strip (h : Reads d tape rest P) :
    ∃ used, tape = used ++ rest ∧ Reads d used [] P := by
  obtain ⟨a,b,left,mid,right⟩ := h
  obtain ⟨x,rfl,px⟩ := GoldPaddedTape.prior_strip left
  obtain ⟨y,rfl,py⟩ := GoldPaddedTape.native_strip mid
  obtain ⟨z,rfl,pz⟩ := GoldPaddedTape.early_strip right
  have first := GoldPaddedTape.prior_append px (y ++ z)
  have second := GoldPaddedTape.native_append py z
  simp only [List.nil_append] at first second
  exact ⟨x ++ (y ++ z),by simp only [List.append_assoc],y ++ z,z,first,second,pz⟩

theorem consumed (hit : file hash src xs tape = some (proof,rest)) :
    ∃ used, tape = used ++ rest ∧
      ∀ tail, file hash src xs (used ++ tail) = some (proof,tail) := by
  obtain ⟨a,s,x,read,parts,found,sent⟩ := file_iff.mp hit
  obtain ⟨used,split,prefixRead⟩ := parts.strip
  refine ⟨used,split,?_⟩
  intro tail
  exact append (rest:=[]) (file_iff.mpr ⟨a,s,x,read,prefixRead,found,sent⟩) tail

#print axioms file_iff
#print axioms consumed
#print axioms append
#print axioms prepare
end No.GoldPaddedWriter

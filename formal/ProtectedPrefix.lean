import ProtectedLabels
import GoldProtocol
import GoldRotatedPaths

/- The executable prefix of a padded v3 opening. Use the actual
   preimage, pair binding, field selector and outside-point sampler.
   A fixed public suite supplies their replies. The ideal occupied
   labels and salt tapes are separate from those public lookups. -/
namespace No.ProtectedPrefix
open GoldRequest Encoding
open NativeProjection (Selection)
open LinkedComplete (Field)
open SaltedBatch (Word)
open ProtectedSelection (Protocol Layout Run)
set_option exponentiation.threshold 520

structure Prefix where
  hash : NativeFri.Suite
  fuel : Nat
  source : String
  nonce : Bytes

variable (p : Prefix) (P : Record.Plan)

def raw := NativeProjection.digest p.hash p.source
def compiled := NativeProjection.digest p.hash (Compare.render (ring P))
def rows := NativeProjection.size (active P + 2049)
def word (w : Word) := little 32 w.val

def pin (bits : Bytes) :=
  p.hash.b3 (GoldProtocol.preimage .padded P (raw p) (compiled p P) p.nonce bits) 32

def field (bits : Word) := NativeProjection.select p.hash (pin p P (word bits))

-- Neither the first FRI root nor a proof byte is an input here.
def binding (pin trace aux : Bytes) :=
  GoldRotatedLate.binding p.hash (raw p) (compiled p P) pin (active P) (spares P)
    (scalarBytes P) ⟨trace,aux,[],[]⟩

theorem binding_eq (pin : Bytes) (packet : GoldLate.Packet) :
    binding p P pin packet.trace packet.mask =
      GoldRotatedLate.binding p.hash (raw p) (compiled p P) pin (active P)
        (spares P) (scalarBytes P) packet := rfl

def draw (sel : Selection) (pin table : Bytes) : Option (Field sel) := do
  let size := 4*rows P
  let shift ← NativeFri.cosetShift sel.field size
  guard (shift ≠ 0)
  let u ← (NativeFri.outsidePoint p.hash p.fuel sel.field pin ⟨none,size,table,[]⟩ shift).toOption
  let rot := GoldRotatedLate.rotation sel size shift
  let rotated := (rot*shift)^size
  guard (rot ≠ 0 ∧ rotated ≠ 1 ∧ rotated ≠ shift^size ∧ (u/rot)^size ≠ shift^size)
  return u

def outside (sel : Selection) (bits trace aux : Word) : Option (Field sel) := do
  let root := pin p P (word bits)
  let table ← binding p P root (word trace) (word aux)
  draw p P sel root table

-- The checked packet's initial root is ignored by outsidePoint.
-- Derive the same answer including all four rotation guards.
theorem draw_eq {sel : Selection} {pin table : Bytes} {packet : GoldLate.Packet}
    {t : NativeFri.Transcript sel.field} {values : PaddingMask.Column → Field sel}
    (ok : GoldRotatedLate.derive p.hash p.fuel sel pin p.nonce table
      (4*rows P) (spares P) packet = some (t,values)) :
    draw p P sel pin table = some t.outside := by
  obtain ⟨_,_,_,shift,point,nz,_,_,_,_⟩ := GoldRotatedLate.derived ok
  have same : (NativeFri.outsidePoint p.hash p.fuel sel.field pin
      ⟨none,4*rows P,table,[]⟩ t.shift).toOption = some t.outside :=
    congrArg Except.toOption point
  unfold GoldRotatedLate.derive at ok
  obtain ⟨a,ha,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b,hb,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,test,_⟩ := Option.bind_eq_some_iff.mp ok
  have ea := Option.some.inj (ha.symm.trans shift)
  subst a
  have eb := Option.some.inj (hb.symm.trans same)
  subst b
  simp only [guard] at test
  split at test
  · rename_i good
    simp [draw,shift,guard,nz,same,good]
  · contradiction

private theorem as_word {xs : Bytes} (len : xs.length = 32) : ∃ w, word w = xs := by
  have lt := decode_lt xs
  rw [len] at lt
  refine ⟨⟨decode xs,lt⟩,?_⟩
  simpa only [len] using little_decode xs

-- On every successful read, all three root words come from that same
-- frame. Replay selection and the point before reading any claims.
theorem checked {hash : NativeFri.Suite} {fuel : Nat} {source : String} {proof : Bytes}
    {result : GoldProtocol.Result}
    (ok : GoldProtocol.readChecked hash fuel .padded source proof = some result) :
    let q : Prefix := ⟨hash,fuel,source,result.nonce⟩
    ∃ frame bits trace aux,
      GoldProtocol.parse .padded (raw q) proof = some frame ∧
      word bits = frame.early ∧ word trace = frame.late.trace ∧ word aux = frame.late.mask ∧
      pin q result.plan (word bits) = result.pin ∧
      field q result.plan bits = some result.late.sel ∧
      outside q result.plan result.late.sel bits trace aux =
        some result.late.transcript.outside := by
  intro q
  obtain ⟨_,_,_,_,_,_,f,parsed,_,pinned,route,_,_,_,_,_,nonce,_⟩ := GoldProtocol.linked ok
  obtain ⟨_,_,_,_,lb,lt,la,_⟩ := GoldProtocol.canonical parsed
  obtain ⟨bits,hb⟩ := as_word lb
  obtain ⟨trace,ht⟩ := as_word lt
  obtain ⟨aux,ha⟩ := as_word la
  have hp : pin q result.plan (word bits) = result.pin := by
    rw [hb]
    unfold pin q
    dsimp only [raw,compiled]
    rw [nonce]
    exact pinned.symm
  refine ⟨f,bits,trace,aux,parsed,hb,ht,ha,hp,?_,?_⟩
  · rw [field,hp]
    exact (GoldProtocol.pinned route).1
  obtain ⟨v,verified,_⟩ := GoldProtocol.padded route
  obtain ⟨_,_,_,table,bind,derived⟩ := GoldRotatedLate.sources verified
  have matchTable : binding q result.plan result.pin (word trace) (word aux) = some table := by
    rw [ht,ha,binding_eq q result.plan result.pin f.late]
    exact bind
  rw [outside,hp,matchTable]
  apply draw_eq (packet:=f.late) (values:=v)
  change GoldRotatedLate.derive hash fuel result.late.sel result.pin result.nonce table
    (4*rows result.plan) (spares result.plan) f.late = _
  rw [nonce]
  exact derived

-- The public profile fixes both address maps and the reserve size.
-- A failed coset search cannot produce a point in draw.
def layout : Layout where
  base := Goldilocks.encoding
  reserve := 2048
  earlyPoint := ProtectedBatch.goldPoint (EarlyMasked.width (scalarBytes P) 2048)
  late := GoldRequest.schedule P (spares P)
  b := firstRoot P (spares P)
  shift sel := (NativeFri.cosetShift sel.field (4*rows P)).getD 0
  latePoint sel i := (NativeFri.cosetShift sel.field (4*rows P)).getD 0 *
    LinkedComplete.generator sel (active P+2049)^i

def height := (rows P).log2
def gold := GoldProtocol.depth P .padded

abbrev Script (A : Type) (n : Nat) (sel : Selection) (u : Field sel) :=
  Run (layout P) P A (height P) (gold P) n sel u

variable {A : Type} {n : Nat}

-- Supply scripts on every successful field/point branch. Unsupported
-- configurations are not silently removed from the population.
structure Scripts (p : Prefix) (P : Record.Plan) (A : Type) (n : Nat) where
  build : (sel : Selection) → (u : Field sel) → Option (Script P A n sel u)
  ready : ∀ bits trace aux sel u,
    field p P bits = some sel → outside p P sel bits trace aux = some u →
    (build sel u).isSome

variable (scripts : Scripts p P A n)

def protocol : Protocol P A (height P) (gold P) n :=
  ⟨layout P,field p P,outside p P,scripts.build⟩

theorem success (bits trace aux helper mask : Word) {sel : Selection} {u : Field sel}
    (chose : field p P bits = some sel) (drew : outside p P sel bits trace aux = some u) :
    ∃ a, scripts.build sel u = some a ∧
      ∀ finish, (protocol p P scripts).path [bits,trace,aux,helper,mask] finish =
        (finish sel u a).map (ProtectedSelection.Report.done [bits,trace,aux,helper,mask]
          sel (PrimeField.val sel.field u)) := by
  obtain ⟨a,hit⟩ := Option.isSome_iff_exists.mp (scripts.ready bits trace aux sel u chose drew)
  refine ⟨a,hit,?_⟩
  intro finish
  simp [Protocol.path,protocol,chose,drew,hit]

-- Field and point failures remain visible, including exhaustion of
-- the executable samplers. The bound is for the unconditioned run.
theorem privacy (r : Rows.Witness (MaskedSound.layout P)) (valid : RetainedRecord.Valid P)
    (pass : Record.check (Compare.compile P) r.inputs = true)
    (background : SaltedBatch.Key → Word) (node : SaltedBatch.Parents) :
    let net := protocol p P scripts
    0 < (net.real r valid background node).length ∧ 0 < (net.model background node).length ∧
    LateMask.Close 1 (Protocol.cost n) (net.real r valid background node)
      (net.model background node) :=
  (protocol p P scripts).joint r valid background node pass

#print axioms binding_eq
#print axioms draw_eq
#print axioms checked
#print axioms success
#print axioms privacy
end No.ProtectedPrefix

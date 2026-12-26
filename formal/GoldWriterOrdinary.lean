import GoldPaddedReceipt
import GoldWriterRows

/- Compare the deterministic writer on the installed suite with issuance
   by ordinary typed queries. Both results retain all refusals. -/
namespace No.GoldWriterOrdinary
open Encoding ProtectedPrefix
open SingleRelease (Source Index)
open GoldPaddedWriter (context start native ideal Draws render)
open GoldWriterSpace (Keys Table Supply build)
open GoldEnvelope (geometry)
open SaltedMerkle (Tree)
open SaltedBatch (Coins Salts Word)
open SaltedOracle (Oracle)
open ProtectedOracle (Instance parents)
open ProtectedCausal (base)
open ProtectedSetup (Chosen Limits script)
open OrdinaryPrivacy (Setup RecordInput prior)
open NativeProjection (Selection)
open LinkedComplete (Field)
open Goldilocks (F)
noncomputable section

variable {P : Record.Plan} {sel : Selection} {u : Field sel}

private theorem roots_eq (p : Prefix) (lim : Limits P) (sel : Selection)
    (n : p.nonce.length = 32) (v : SaltedBatch.Rows) (a b : Coins)
    (opened : a.opened = b.opened) (parent : a.node = b.node)
    (ca : (geometry p sel n lim).Consistent (fun m => p.hash.b3 m 32) a v)
    (cb : (geometry p sel n lim).Consistent (fun m => p.hash.b3 m 32) b v) :
    (base P).roots a.labels a.node = (base P).roots b.labels b.node := by
  rw [parent]
  change (base P).trees.map (ProtectedSelection.labelRoot (base P) a.labels b.node) =
    (base P).trees.map (ProtectedSelection.labelRoot (base P) b.labels b.node)
  apply List.map_congr_left
  intro tag on
  apply ProtectedSelection.root_eq
  have order : tag ∈ ProtectedWire.order.map Tree.tag := on
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp order
  intro i live
  have cod := ca.leaves t i live
  rw [opened] at cod
  have eq := congrArg decode (cod.symm.trans (cb.leaves t i live))
  rw [ProtectedWire.Shape.word,ProtectedWire.Shape.word,
    roundtrip (show (a.labels (t.tag,i)).val < 256^32 from (a.labels _).isLt),
    roundtrip (show (b.labels (t.tag,i)).val < 256^32 from (b.labels _).isLt)] at eq
  exact Fin.ext eq

private theorem same_bytes (p : Prefix) (lim : Limits P) (ok : Chosen P sel u)
    (n : p.nonce.length = 32) (z : List LateMask.Coin → ScalarView.Script.Data F)
    (data : PaddingMask.Schedule.Data (Field sel)) (x : (script lim ok).Input)
    (rs : SaltedBatch.Schedule.Roots) (a b : Coins) (opened : a.opened = b.opened)
    (ca : (geometry p sel n lim).Consistent (fun m => p.hash.b3 m 32) a (GoldHonest.rows p lim ok z data x))
    (cb : (geometry p sel n lim).Consistent (fun m => p.hash.b3 m 32) b (GoldHonest.rows p lim ok z data x)) :
    GoldHonest.output p lim ok z data rs x a = GoldHonest.output p lim ok z data rs x b := by
  let msgs := fun c => GoldHonest.packets p lim ok z data rs x c
  have serial : ProtectedWire.Shape.serialize (msgs a) = ProtectedWire.Shape.serialize (msgs b) := by
    let pair := GoldHonest.ids p lim ok z data rs x
    let q := geometry p sel n lim
    let digest := fun m => p.hash.b3 m 32
    let rows := GoldHonest.rows p lim ok z data x
    have packet (c : Coins) : msgs c = (q.batch pair.1 pair.2).packets c rows c.opened := by
      unfold msgs GoldHonest.packets GoldLateActual.observation
      dsimp only
      rw [ProtectedPrivacy.actual p lim ok rs]
      rfl
    rw [packet,packet,← q.wire digest _ _ _ _ ca,← q.wire digest _ _ _ _ cb]
    cases a; cases b
    dsimp only at opened
    cases opened
    rfl
  unfold GoldHonest.output ProtectedWeights.bytes
  unfold msgs at serial
  rw [serial]

structure Input (p : Prefix) (P : Record.Plan) where
  d : Setup p P
  w : RecordInput P
  o : Oracle
  salt : Salts
  keys : Keys
  bits : List F
  tail : List F
  f : Table

namespace Input
variable {p : Prefix} (i : Input p P)

def source : Source P := ⟨p.source,p.fuel,i.d.plan.parsed,i.d.plan.supported,i.d.plan.zero,i.d.plan.limits⟩
def a := prior i.d i.w (build i.d.plan.limits i.keys i.bits i.tail i.f) i.salt
def q := Instance.install p P i.o
def t : GoldPaddedTape.Prior := ⟨i.keys.val,⟨p.nonce,i.d.nonce⟩,i.salt,i.bits⟩
def z := start i.q P i.w.r.words i.t
def n (sel : Selection) := native i.q P i.t i.w.r.words sel (i.f sel)

def Good : Prop :=
  i.bits.length = ProtectedBytes.firstCount P ∧
  ∀ sel, GoldWriterSpace.Relevant sel →
    (i.f sel).length = 2*rows P + 3*GoldRequest.spares P

variable (good : i.Good)
include good

private theorem bit (s : Selection) : i.z.root = (i.a.roots i.o)[0]?.getD 0 := by
    let bits := GoldPaddedPrior.bits P
      (GoldPaddedPrior.payload P i.w.r.words i.keys.val) i.bits
    have h := GoldWriterRows.root i.a i.o s .bits (GoldMerkle.early.emit ∘ bits)
      (GoldWriterSpace.bits_row i.d i.w i.keys i.bits i.tail i.f i.salt (i.a.labels i.o)
        s good.1)
    rw [← GoldPaddedTrees.bits_eq] at h
    exact h

theorem first : ProtectedPrefix.field i.q P i.z.root =
    OrdinaryPrivacy.select p P (i.a.labels i.o) := by
  apply Option.ext
  intro s
  rw [i.bit good s]
  exact iff_of_eq (congrArg (· = some s)
    ((Instance.unchanged i.o p P).field i.d.plan.parsed _))

variable (found : i.a.FieldAt i.o sel)

include found in
theorem enough : (i.f sel).length = 2*rows P + 3*GoldRequest.spares P :=
  good.2 sel ⟨p.hash,_,NativeProjection.first found⟩

include found in
theorem point :
    outside i.q P sel i.z.root (i.n sel).trace (i.n sel).aux =
      OrdinaryPrivacy.point p P (i.a.labels i.o) sel := by
  let rs := i.a.roots i.o
  have bit := i.bit good sel
  let a := GoldPaddedTrace.build P i.w.r.words sel i.keys.val (i.f sel)
  have tr : (i.n sel).trace = rs[1]?.getD 0 := by
    have h := GoldWriterRows.root i.a i.o sel .trace (GoldRotatedLate.rowBytes ∘ a.trace)
      (GoldWriterRows.trace i.d i.w i.keys i.bits i.tail i.f i.salt (i.a.labels i.o) found
        (i.enough good found))
    exact h
  have m : (i.n sel).aux = rs[2]?.getD 0 := by
    have h := GoldWriterRows.root i.a i.o sel .aux (GoldRotatedLate.auxBytes ∘ a.aux)
      (GoldWriterRows.aux i.d i.w i.keys i.bits i.tail i.f i.salt (i.a.labels i.o) found
        (i.enough good found))
    exact h
  rw [bit,tr,m]
  exact (Instance.unchanged i.o p P).outside i.d.plan.parsed _ _ _ _

variable (sample : i.a.OutsideAt i.o u)
open GoldPaddedWriter (pins values coins)
open GoldPadded (witness data input)

include found sample in
theorem rendered :
    render i.q.hash i.source i.w.r.words (sel:=sel) ⟨i.t,i.f sel,u,i.tail⟩ =
      i.a.ordinary i.o := by
  let x : Draws sel := ⟨i.t,i.f sel,u,i.tail⟩
  let l := i.d.plan.limits
  let ok : Chosen P sel u := ProtectedSetup.accepted p sample
  let v := i.a.valid
  let send := input l ok x.prior.keys x.native x.pads
  let z := witness i.q l ok i.w v
  let data := data i.q l ok i.w
  let rows := values i.q l i.w x ok v
  let left := coins i.q l i.w x ok v
  let right := i.a.coins i.o
  let shape := geometry i.q sel i.d.nonce l
  let digest := fun m => i.q.hash.b3 m 32
  have read : x.Fits P := ⟨LateMask.draw_length i.keys.property,good.1,i.enough good found⟩
  have ht := GoldWriterSpace.input l i.keys i.bits i.tail i.f ok
  have tape : i.a.tape.input l ok = send := ht
  have ready : shape.Consistent digest left rows :=
    GoldPaddedTrees.consistent i.q P sel i.salt rows i.d.nonce l
      (fun m => (i.a.xof_installed i.o).size .blake m 32)
  have correct : shape.Consistent digest right rows := by
    have law := i.a.consistent i.o ok found sample
    dsimp only at law
    rw [tape] at law
    exact law
  have same : pins i.q l i.w x ok v = i.a.roots i.o := by
    refine (GoldPaddedTrees.roots_eq i.q P sel i.salt rows).trans ?_
    exact roots_eq i.q l sel i.d.nonce rows left right rfl
      (SingleRelease.protected_parents (Instance.unchanged i.o p P)) ready correct
  have direct : i.a.ordinary i.o =
      GoldHonest.output i.q l ok z data (i.a.roots i.o) send right := by
    have link := i.a.agree i.o ok found sample
    dsimp only at link
    rw [tape] at link
    exact link
  refine (GoldPaddedWriter.render_eq i.w x ok v read i.q.hash i.source).trans ?_
  change GoldHonest.output i.q l ok z data (pins i.q l i.w x ok v) send left = _
  rw [same,direct]
  exact same_bytes i.q l ok i.d.nonce z data send _ left right rfl ready correct

-- Do not condition on choosing a field, reaching an outside point or
-- completing either folding protocol. Each refusal is an actual none.
theorem equality :
    ideal i.q.hash i.source i.w.r.words i.t i.f i.tail = i.a.ordinary i.o := by
  change (do
    let s ← field i.q P i.z.root
    let v ← outside i.q P s i.z.root (i.n s).trace (i.n s).aux
    render i.q.hash i.source i.w.r.words (sel:=s) ⟨i.t,i.f s,v,i.tail⟩) = _
  rw [i.first good]
  cases chosen : OrdinaryPrivacy.select p P (i.a.labels i.o) with
  | none =>
    simp only [OrdinaryPrivacy.select,OrdinaryPrivacy.atRoots] at chosen
    simp only [Instance.ordinary,Instance.issue,chosen,Option.bind_eq_bind,Option.bind_none]
  | some s =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [i.point good (sel:=s) chosen]
    cases get : OrdinaryPrivacy.point p P (i.a.labels i.o) s with
    | none =>
      simp only [OrdinaryPrivacy.select,OrdinaryPrivacy.point,OrdinaryPrivacy.atRoots] at chosen get
      simp only [Instance.ordinary,Instance.issue,chosen,get,Option.bind_eq_bind,
        Option.bind_some,Option.bind_none]
    | some v => exact i.rendered good (sel:=s) (u:=v) chosen get

end Input

theorem align (c : Source P) (supply : Supply P) (i : Index)
    (w : RecordInput P) (o : Oracle) (salt : Salts) (keys : Keys)
    (bits : List F) (hb : bits ∈ GoldWriterSpace.bits P)
    (tail : List F) (_ht : tail ∈ GoldWriterSpace.tail P)
    (f : Table) (hf : f ∈ supply.tables) :
    let t : GoldPaddedTape.Prior := ⟨keys.val,NativeMerkle.pin i.2,salt,bits⟩
    ideal (Instance.install (c.start i) P o).hash c w.r.words t f tail =
      (prior (c.setup i) w (build c.limits keys bits tail f) salt).ordinary o := by
  let env : Input (c.start i) P := ⟨c.setup i,w,o,salt,keys,bits,tail,f⟩
  unfold GoldWriterSpace.bits LateMask.ideal at hb
  have legal : env.Good := by
    refine ⟨LateMask.draw_length hb,?_⟩
    intro s relevant
    have h := supply.present s relevant f hf
    unfold GoldWriterSpace.native LateMask.ideal at h
    exact LateMask.draw_length h
  exact env.equality legal

#print axioms Input.first
#print axioms Input.point
#print axioms Input.rendered
#print axioms Input.equality
#print axioms align
end
end No.GoldWriterOrdinary

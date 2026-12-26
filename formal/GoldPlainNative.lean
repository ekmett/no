import FriVector
import GoldPlainLate
import GoldPlainTrace
import GoldWindows

/- Executable native writer for one plain member. The roots bind both
   tables before the outside point. All folds and all five-column
   openings use the same finite extension table. -/
namespace No.GoldPlainNative
open Encoding PrimeField
open NativeProjection (Selection)
open LinkedComplete (Field)
open GoldPlain (height gen shift Data)
open GoldLateHonest (header scheme folded transcript draw Tape)
open GoldPlainLate (before mixed)
open HonestFri (betas atIndex opened payload)

abbrev Table (sel : Selection) := Array (Air.Row (Field sel))

private def read {sel : Selection} (a : Table sel) (i : Nat) :=
  a[i]?.getD (Air.idle 0 0 0)

-- Include the quotient with its sampled coefficient, correcting for the
-- copy that the ordinary composition already contains.
def vector (P : Record.Plan) (sel : Selection) (a : Table sel)
    (t : NativeFri.Transcript sel.field) (c : Field sel) : Array (Field sel) :=
  let n := t.header.size / 4
  Array.ofFn fun i : Fin (2^(height P+2)) =>
    let row := read a i.val
    let x := t.shift * t.g^i.val
    let q := Air.constraint row / (x^n - 1)
    CheckedPaths.compose n t.outside t.claimAt t.weights x row + (c - 1)*q

-- Share the two geometric progressions and inverse tables across
-- the whole coset. Both arrays are materialized before visiting rows.
def vectorFast (P : Record.Plan) (sel : Selection) (a : Table sel)
    (t : NativeFri.Transcript sel.field) (c : Field sel) : Array (Field sel) :=
  let n := t.header.size / 4
  let size := 2^(height P+2)
  let points := GoldWindows.geometric size t.g t.shift
  let powers := GoldWindows.geometric size (t.g^n) (t.shift^n)
  let ex := GoldWindows.batch size fun i => points[i]?.getD 0 - t.outside
  let van := GoldWindows.batch size fun i => powers[i]?.getD 0 - 1
  Array.ofFn fun i : Fin size =>
    let row := read a i.val
    let x := points[i.val]?.getD 0
    let xn := powers[i.val]?.getD 0
    let inv := ex[i.val]?.getD 0
    let q := Air.constraint row * van[i.val]?.getD 0
    let terms := Extraction.slots.flatMap fun j =>
      let v := Extraction.column (fun _ => row) j x
      [v, xn*v, (v-t.claimAt j)*inv]
    (terms.zip t.weights).foldl (fun acc pair => acc + pair.2*pair.1) q + (c-1)*q

@[csimp] theorem vectorFast_eq : @vector = @vectorFast := by
  funext P sel a t c
  unfold vector vectorFast
  dsimp only
  apply congrArg Array.ofFn
  funext i
  have powers : (t.shift*t.g^i.val)^(t.header.size / 4) =
      t.shift^(t.header.size / 4) * (t.g^(t.header.size / 4))^i.val := by
    rw [Coset.product_power,Coset.power_power,Coset.power_power,Nat.mul_comm i.val]
  simp only [CheckedPaths.compose,GoldWindows.batch_eq _ _ i.isLt,
    GoldWindows.geometric_eq _ _ _ i.isLt,powers,Lean.Grind.Field.div_eq_mul_inv]

def packet (hash : NativeFri.Suite) (pin : Bytes) (P : Record.Plan) (sel : Selection)
    (a : Table sel) (prior : GoldLate.Packet) (t : NativeFri.Transcript sel.field)
    (layers : Bytes) : GoldLate.Packet :=
  let h := CausalFri.hashes hash sel.field pin t.header
  let k := height P + 1
  let signs := Merkle.Batch.paired k t.ids
  let trace := opened h.trace (read a) (k+1) signs
  let mask := opened (h.scalar (k+1)) (fun _ => 0) (k+1) signs
  let emit := CausalFri.emit sel.field
  let row := BatchBytes.rowBytes emit
  let body := row t.claim ++ t.roots.tail.flatten ++ emit t.terminal ++ layers ++
    payload row trace ++ payload emit mask
  {prior with initial := t.header.initial, proof := body}

variable {P : Record.Plan} (d : Data P) (sel : Selection) (a : Table sel)
  (agrees : ∀ i < 2^(height P+2), read a i = atIndex (gen sel P) (shift P sel) (d.trace sel) i)
  (table : Bytes) (u c : Field sel) (ws : List (Field sel))
  {hash : NativeFri.Suite} {fuel : Nat} {pin : Bytes}

include agrees in
private theorem vector_eq (len : ws.length = 15) :
    vector P sel a (before P sel table (d.trace sel u) u ws) c =
      FriVector.tabulate (height P+1) (gen sel P) (shift P sel) (mixed d sel table u ws c) := by
  let t := before P sel table (d.trace sel u) u ws
  unfold vector FriVector.tabulate
  dsimp only
  congr 1
  funext i
  rw [agrees i.val i.isLt]
  have eq := GoldLate.equation (t:=t) (a:=d.trace sel) (c:=c) (M:=fun _ => 0)
    len (shift P sel * gen sel P^i.val)
  rw [Lean.Grind.AddCommMonoid.zero_add] at eq
  exact eq

include agrees in
private theorem packet_eq (V : Field sel → Field sel) (tape : Tape sel.field (height P+1))
    (hit : draw hash fuel sel pin table (height P) (gen sel P) (shift P sel)
      (d.trace sel u) V = some tape) :
    let g := gen sel P
    let z := shift P sel
    let l := height P
    let f := folded sel l g z V tape
    let t := transcript hash sel pin table l g z (d.trace sel u) V tape u ws
    let layers := HonestFri.scalar (scheme hash sel.field pin table l) tape.ids g z f
    packet hash pin P sel a (GoldPlainLate.initial hash pin d sel) t
      (HonestFri.batches (CausalFri.emit sel.field) layers) =
      GoldPlainTables.make hash pin t (d.trace sel) f := by
  intro g z l f t layers
  obtain ⟨_,_,_,_,cert,_,nz⟩ := GoldPlainLate.shape d sel
  have ids : t.ids = tape.ids :=
    (GoldLateHonest.generated (u:=u) (weights:=ws) cert nz hit).1
  have depth : (betas f).length = height P+1 :=
    (congrArg List.length (GoldLateHonest.replay cert nz hit).1).trans tape.depth
  simp only [packet,GoldPlainTables.make,HonestFri.write,HonestFri.make,depth,ids]
  rw [FriVector.opened_eq _ _ _ agrees]
  rfl

def finish (hash : NativeFri.Suite) (fuel : Nat) (pin : Bytes) (P : Record.Plan)
    (sel : Selection) (a : Table sel) (prior : GoldLate.Packet) (table : Bytes)
    (claim : Air.Row (Field sel)) (u : Field sel) (ws : List (Field sel)) (c : Field sel) :
    Option GoldLate.Packet := do
  let g := gen sel P
  let s := shift P sel
  let v := vector P sel a (before P sel table claim u ws) c
  let tape ← FriVector.late hash fuel sel pin table (height P) g s claim v
  let result := FriVector.native (sel:=sel) hash pin table claim tape u ws g s v
  return packet hash pin P sel a prior result.1 result.2

include agrees in
private theorem finish_iff (pkt : GoldLate.Packet)
    (out : NativeFri.outsidePoint hash fuel sel.field pin (header table (height P))
      (shift P sel) = .ok u)
    (mix : NativeFri.mix hash fuel sel.field pin (header table (height P)) (shift P sel)
      (d.trace sel u) = .ok ws) :
    finish hash fuel pin P sel a (GoldPlainLate.initial hash pin d sel) table
        (d.trace sel u) u ws c = some pkt ↔
      ∃ tape,
        let V := mixed d sel table u ws c
        draw hash fuel sel pin table (height P) (gen sel P) (shift P sel)
          (d.trace sel u) V = some tape ∧
        let f := folded sel (height P) (gen sel P) (shift P sel) V tape
        let t := transcript hash sel pin table (height P) (gen sel P) (shift P sel)
          (d.trace sel u) V tape u ws
        GoldPlainTables.make hash pin t (d.trace sel) f = pkt := by
  obtain ⟨_,_,_,_,cert,_,nz⟩ := GoldPlainLate.shape d sel
  have len := (NativeAddress.weights mix).1
  have fit := GoldPlainLate.mixed_fits d sel c u ws out len
  simp only [finish,vector_eq d sel a agrees table u c ws len,
    FriVector.late_eq _ _ _ _ _ cert nz fit,
    FriVector.native_eq _ _ _ _ _ _ _ cert nz fit,Option.bind_eq_bind,Option.bind_eq_some_iff]
  apply exists_congr
  intro tape
  apply and_congr_right
  intro hit
  change some _ = some pkt ↔ _
  rw [Option.some.injEq,packet_eq d sel a agrees table u ws _ tape hit]

def native (hash : NativeFri.Suite) (fuel : Nat) (pin raw compiled : Bytes)
    (P : Record.Plan) (words : List Nat) (sel : Selection) :
    Option (Field sel × GoldLate.Packet) := do
  let a := GoldPlainTrace.table P words sel
  let prior := GoldPlainTrace.initial hash pin P sel a
  let table ← GoldLate.binding hash raw compiled pin
    (GoldRequest.active P) 0 (GoldRequest.payload P) prior
  let head := header table (height P)
  let z := shift P sel
  let u ← (NativeFri.outsidePoint hash fuel sel.field pin head z).toOption
  let claim := GoldPlainTrace.claim P words sel u
  let ws ← (NativeFri.mix hash fuel sel.field pin head z claim).toOption
  let c ← GoldLate.quotientWeight hash fuel (before P sel table claim u ws)
  let pkt ← finish hash fuel pin P sel a prior table claim u ws c
  return (u,pkt)

-- The request only reads the outside point and the five claimed fields.
def spec (P : Record.Plan) (words : List Nat) (sel : Selection) (u : Field sel) :
    Option (EarlyRows.Statement PaddingMask.Column) :=
  GoldRequest.derive P 0 sel (before P sel [] (GoldPlainTrace.claim P words sel u) u [])

private theorem except_iff {A B : Type} {x : Except A B} {y : B} :
    x.toOption = some y ↔ x = .ok y := by cases x <;> simp [Except.toOption]

theorem spec_eq (d : Data P) (sel : Selection) (u : Field sel)
    (away : u^(GoldRequest.schedule P 0 sel).n ≠ 1) :
    spec P d.x.record.words sel u = some (d.spec sel u) := by
  rw [spec,GoldPlainTrace.claim_eq]
  rw [d.sized sel] at away
  exact d.derive sel _ away rfl

theorem native_iff (hash : NativeFri.Suite) (fuel : Nat) (pin raw compiled : Bytes)
    (d : Data P) (sel : Selection) (u : Field sel) (pkt : GoldLate.Packet) :
    native hash fuel pin raw compiled P d.x.record.words sel = some (u,pkt) ↔
      GoldPlainLate.Rendered hash fuel pin raw compiled d sel u (· = pkt) := by
  let rows := GoldPlainTrace.table P d.x.record.words sel
  have agree (i) (hi : i < 2^(height P+2)) :
      read rows i = atIndex (gen sel P) (shift P sel) (d.trace sel) i := by
    rw [Nat.pow_succ',Nat.pow_succ',(GoldPlainLate.shape d sel).2.2.1] at hi
    exact GoldPlainTrace.lookup d sel (i:=i) (by omega)
  simp only [native,GoldPlainTrace.initial_eq,GoldPlainTrace.claim_eq,
    Option.bind_eq_bind,Option.bind_eq_some_iff,
    except_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨table,bind,x,out,ws,mix,c,wt,p,done,hx,hp⟩
    subst x p
    obtain ⟨tape,hit,eq⟩ := (finish_iff d sel rows agree table u c ws pkt out mix).mp done
    exact ⟨table,ws,c,tape,bind,out,mix,wt,hit,eq⟩
  · rintro ⟨table,ws,c,tape,bind,out,mix,wt,hit,eq⟩
    exact ⟨table,bind,u,out,ws,mix,c,wt,pkt,
      (finish_iff d sel rows agree table u c ws pkt out mix).mpr ⟨tape,hit,eq⟩,rfl,rfl⟩

#print axioms spec_eq
#print axioms native_iff
#print axioms vectorFast_eq
end No.GoldPlainNative

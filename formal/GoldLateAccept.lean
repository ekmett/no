import GoldEnvelope

/- Read the causal native FRI tape embedded in an extended envelope.
   Only the final joint table check is left to the salted openings
   and the arithmetic identities for the observed mixed vector. -/
namespace No.GoldLateAccept
open Encoding PrimeField GoldEnvelope ProtectedPrefix
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open SaltedBatch.Schedule (Roots)
open ProtectedDraws (start table nativeDraw)
open ScalarView.Script (Late)
open GoldRotatedLate (message rotation extraWeights valid nativePrefix)
noncomputable section

def body {sel : Selection} (v : Late sel) (n : Native sel) :=
  n.packet.proof.drop (nativePrefix n.transcript v.1.atOutside).length

variable {p : Prefix} {P : Record.Plan} {sel : Selection} {u : Field sel}
    {roots : Roots} {v : Late sel} {n : Native sel} {base : Bytes}
    {w : GoldRotatedLate.Weights sel.field} {tail : Bytes}

def seed (p : Prefix) (P : Record.Plan) (roots : Roots) :=
  binding p P (start p P roots) (word (roots[1]?.getD 0)) (word (roots[2]?.getD 0))

def scale (P : Record.Plan) (sel : Selection) :=
  rotation sel (4*rows P) ((layout P).shift sel)

private theorem shift_ok
    (point : draw p P sel (start p P roots) base = some u) :
    let size := 4*rows P
    let s := (layout P).shift sel
    let c := scale P sel
    NativeFri.cosetShift sel.field size = some s ∧ s ≠ 0 ∧
    (NativeFri.outsidePoint p.hash p.fuel sel.field (start p P roots)
      ⟨none,size,base,[]⟩ s).toOption = some u ∧
      (c ≠ 0 ∧ (c*s)^size ≠ 1 ∧ (c*s)^size ≠ s^size ∧ (u/c)^size ≠ s^size) := by
  unfold draw at point
  obtain ⟨a,shift,point⟩ := Option.bind_eq_some_iff.mp point
  obtain ⟨_,nz,point⟩ := Option.bind_eq_some_iff.mp point
  obtain ⟨_,outside,point⟩ := Option.bind_eq_some_iff.mp point
  obtain ⟨_,rotation,point⟩ := Option.bind_eq_some_iff.mp point
  cases point
  have eq : (layout P).shift sel = a := by simp [layout,shift]
  simp [guard] at nz rotation
  dsimp only [scale]
  rw [eq]
  exact ⟨shift,nz,outside,rotation⟩

theorem rows_eq (cap : rows P ≤ 2^15) : 2^height P = rows P := by
  obtain ⟨_,_,len,_⟩ := LinkedComplete.dimensions _ cap
  rw [ProtectedDraws.Profile.rounds_eq,Nat.pow_succ'] at len
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) len

private theorem consume {size h : Nat} {pin : Bytes} {packet : GoldLate.Packet}
    {t : NativeFri.Transcript sel.field} {r : PaddingMask.Column → Field sel}
    {rest : Bytes}
    (width : NativeMerkle.Proper p.hash)
    (shift : NativeFri.cosetShift sel.field size = some t.shift)
    (nz : t.shift ≠ 0)
    (outside : (NativeFri.outsidePoint p.hash p.fuel sel.field pin
      ⟨none,size,base,packet.initial⟩ t.shift).toOption = some t.outside)
    (rot : let c := rotation sel size t.shift
      c ≠ 0 ∧ (c*t.shift)^size ≠ 1 ∧ (c*t.shift)^size ≠ t.shift^size ∧
        (t.outside/c)^size ≠ t.shift^size)
    (head : let msg := message base t.outside (rotation sel size t.shift) t.claim r
      t.header = ⟨none,size,p.hash.b3 msg 32,packet.initial⟩)
    (gen : t.g = radix sel.passed (size.log2-1))
    (mix : (NativeFri.mix p.hash p.fuel sel.field pin t.header t.shift t.claim).toOption =
      some t.weights)
    (more : extraWeights p.hash p.fuel sel.field
      (message base t.outside (rotation sel size t.shift) t.claim r) = some w)
    (pre : let last := CausalFri.emit sel.field t.terminal ++ rest
      let ds := t.roots.tail.flatten ++ last
      packet.initial :: t.roots.tail = t.roots ∧
      GoldRotatedLate.readThree sel.field packet.proof =
        some (r,GoldRotatedLate.rowBytes t.claim ++ ds) ∧
      BatchBytes.readRow sel.field.q (encoding sel.field).cast (GoldRotatedLate.rowBytes t.claim ++ ds)
        = some (t.claim, ds) ∧
      BatchBytes.many BatchBytes.block (size.log2-1-1) ds = some (t.roots.tail,last) ∧
      BatchBytes.readCell sel.field.q (encoding sel.field).cast last = some (t.terminal,rest))
    (fri : ∃ seed,
      NativeFri.folds p.hash p.fuel sel.field (NativeFri.start sel.field pin t.header t.shift t.claim)
        t.roots = .ok (t.betas,seed) ∧
      BatchBytes.exactRead (BatchBytes.many NativeFri.words 512)
        (p.hash.b3 (seed ++ CausalFri.emit sel.field t.terminal) (512*4)) = some t.draws)
    (checked : valid p.hash p.fuel pin p.nonce h packet t r w
      (t.outside / rotation sel size t.shift) rest = some ()) :
    GoldRotatedLate.derive p.hash p.fuel sel pin p.nonce base size h packet = some (t,r) := by
  obtain ⟨rootsEq,three,row,blocks,cell⟩ := pre
  obtain ⟨seed,folds,draws⟩ := fri
  unfold GoldRotatedLate.derive
  refine Option.bind_eq_some_iff.mpr ⟨_,shift,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨(),by simp [guard,nz],?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,outside,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨(),by simp only [guard,if_pos rot];rfl,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,three,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,row,?_⟩
  let msg := message base t.outside (rotation sel size t.shift) t.claim r
  refine Option.bind_eq_some_iff.mpr ⟨p.hash.b3 msg 32,?_,?_⟩
  · refine Option.bind_eq_some_iff.mpr ⟨(),?_,rfl⟩
    exact show (guard ((p.hash.b3 msg 32).length = 32) : Option Unit) = some () by
      simp [guard,width msg]
  dsimp only
  dsimp only at head
  rw [← head]
  refine Option.bind_eq_some_iff.mpr ⟨_,mix,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,more,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,blocks,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,cell,?_⟩
  dsimp only
  rw [rootsEq]
  refine Option.bind_eq_some_iff.mpr ⟨_,congrArg Except.toOption folds,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,draws,?_⟩
  dsimp only
  rw [← gen]
  exact Option.bind_eq_some_iff.mpr ⟨(),checked,rfl⟩

-- The suffix begins at the unsalted scalar layers and ends with both
-- salted tables. The packet's own prefix is never taken as an input.
theorem derive
    (width : NativeMerkle.Proper p.hash) (cap : rows P ≤ 2^15)
    (bind : seed p P roots = some base)
    (point : draw p P sel (start p P roots) base = some u)
    (hit : native p P sel u roots v = some n)
    (extra : extraWeights p.hash p.fuel sel.field
      (message base u (scale P sel) v.1.outside v.1.atOutside) = some w)
    (checked : valid p.hash p.fuel (start p P roots) p.nonce (GoldRequest.spares P)
      (extend sel n tail) n.transcript v.1.atOutside w (u/scale P sel)
      (body v n ++ tail) = some ()) :
    GoldRotatedLate.derive p.hash p.fuel sel (start p P roots) p.nonce base
      (4*rows P) (GoldRequest.spares P) (extend sel n tail) = some (n.transcript,v.1.atOutside) := by
  obtain ⟨shift,nz,outside,rot⟩ := shift_ok point
  obtain ⟨digest,digestEq,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨tape,tapeEq,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨weights,mix,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  obtain ⟨d,tableEq,tapeHit⟩ := Option.bind_eq_some_iff.mp tapeEq
  have : d = digest := Option.some.inj (tableEq.symm.trans digestEq)
  subst d
  obtain ⟨b,pair,digestEq⟩ := Option.bind_eq_some_iff.mp digestEq
  have : b = base := Option.some.inj (pair.symm.trans bind)
  subst b
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp digestEq
  cases eq
  let g := generator sel (GoldRequest.active P+2049)
  let s := (layout P).shift sel
  let tag := p.hash.b3 (message base u (scale P sel) v.1.outside v.1.atOutside) 32
  let root := start p P roots
  let t := GoldLateHonest.transcript p.hash sel root tag (height P) g s v.1.outside v.2.1 tape u weights
  let h := GoldLateHonest.scheme p.hash sel.field root tag (height P)
  let fold := GoldLateHonest.folded sel (height P) g s v.2.1 tape
  let stream := HonestFri.batches (CausalFri.emit sel.field) (HonestFri.scalar h tape.ids g s fold)
  let file : Native sel := ⟨⟨word (roots[1]?.getD 0),word (roots[2]?.getD 0),
    t.header.initial,nativePrefix t v.1.atOutside ++ stream⟩,t⟩
  have cert : g^(2*2^height P) = -1 := by
    rw [← Nat.pow_succ']; exact ProtectedDraws.Profile.cert P sel cap
  have drawn : GoldLateHonest.draw p.hash p.fuel sel root tag (height P)
      g s v.1.outside v.2.1 = some tape := tapeHit
  obtain ⟨_,_,q,seed,folds,input⟩ := GoldLateHonest.generated (u:=u) (weights:=weights) cert nz drawn
  obtain ⟨init,_,three,row,blocks,term⟩ :=
    GoldLateHonest.prefix_read (u:=u) (weights:=weights) width cert nz drawn v.1.atOutside
      (stream ++ tail)
  have size : t.header.size = 4 * rows P := congrArg (4*·) (rows_eq cap)
  have gen : t.g = radix sel.passed ((4*rows P).log2-1) := by
    unfold rows; rw [(LinkedComplete.dimensions _ cap).2.2.2]; rfl
  change valid p.hash p.fuel root p.nonce (GoldRequest.spares P) (extend sel file tail)
    t v.1.atOutside w (u/scale P sel) (body v file ++ tail) = some () at checked
  have bodyEq : body v file = stream := List.drop_left
  rw [bodyEq] at checked
  refine consume (t:=t) (rest:=stream ++ tail) width shift nz outside rot ?_ gen mix extra ?_ ?_ checked
  · exact congrArg (fun z => (⟨none,z,tag,t.header.initial⟩ : NativeFri.Public)) size
  · change BatchBytes.many BatchBytes.block (t.header.size.log2-1-1) _ = _ at blocks
    rw [size] at blocks
    exact ⟨init,by change GoldRotatedLate.readThree _ ((_ ++ stream) ++ tail) = _;rw [List.append_assoc];exact three,
      row,blocks,term⟩
  · unfold GoldLateHonest.query at q
    rw [input] at q
    exact ⟨seed,folds,q⟩

#print axioms rows_eq
#print axioms derive
end
end No.GoldLateAccept

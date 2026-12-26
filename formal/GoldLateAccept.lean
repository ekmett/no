import GoldEnvelope
import NativeAddress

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

open GoldRotatedLate (Aux openedRows traceDigests auxDigests readAux aux)
open PaddingMask (Column)
open Merkle.Batch (paired)
open CheckedPaths (Matches)

-- The two opened batches need only agree at the signed indices. This
-- premise concerns the selected trace and auxiliary tables, independently
-- of the folded column and its arithmetic interpretation.
def Tables {m : Modulus} (hash : NativeFri.Suite) (nonce : Bytes)
    (packet : GoldLate.Packet) (t : NativeFri.Transcript m) (k : Nat) (tail : Bytes)
    (a : Residue m → Air.Row (Residue m)) (M : Batch.Col (Residue m))
    (U : Column → Batch.Col (Residue m)) : Prop :=
  let signs := paired k t.ids
  ∃ rows blind rest,
    BatchBytes.readBatch (SaltedMerkle.read (BatchBytes.readRow m.q (encoding m).cast))
      (k+1) signs tail = some (rows,rest) ∧
    BatchBytes.exactRead (BatchBytes.readBatch (SaltedMerkle.read (readAux m))
      (k+1) signs) rest = some blind ∧
    rows.root (traceDigests hash nonce m (k+1)) (k+1) signs = some packet.trace ∧
    blind.root (auxDigests hash nonce m (k+1)) (k+1) signs = some packet.mask ∧
    Matches signs (openedRows rows signs) (fun i => a (t.shift*t.g^i)) ∧
    Matches signs (openedRows blind signs) (fun i => aux M U (t.shift*t.g^i))

def Mixed {m : Modulus} (t : NativeFri.Transcript m) (k h : Nat)
    (rot c : Residue m) (r : Column → Residue m) (w : GoldRotatedLate.Weights m)
    (V : Residue m → Residue m) (a : Residue m → Air.Row (Residue m))
    (M : Batch.Col (Residue m)) (U : Column → Batch.Col (Residue m)) :=
  let cols := ScaledMix.columns (t.header.size/4) h t.outside rot a U t.claimAt r
  let weights := c :: (t.weights ++ GoldRotatedLate.coefficients w)
  ∀ i ∈ paired k t.ids, V (t.shift*t.g^i) = Batch.sum M (cols.zip weights) (t.shift*t.g^i)

private theorem checked {m : Modulus} {t : NativeFri.Transcript m}
    {k h : Nat} {rot c : Residue m} {r : Column → Residue m}
    {ws : GoldRotatedLate.Weights m} {V : Residue m → Residue m}
    {a : Residue m → Air.Row (Residue m)} {M : Batch.Col (Residue m)}
    {U : Column → Batch.Col (Residue m)}
    {rows : CheckedPaths.Rows (Air.Row (Residue m))} {blind : CheckedPaths.Rows (Aux m)}
    {cells : CheckedPaths.Openings (Residue m)}
    (positive : 0 < h) (rate : 2^k = 2*(t.header.size/4)) (len : t.weights.length = 15)
    (dep : CheckedPaths.depth cells = k) (folds : CheckedPaths.layers t.ids t.g t.shift cells)
    (atRows : Matches (paired k t.ids) rows (fun i => a (t.shift*t.g^i)))
    (atBlind : Matches (paired k t.ids) blind (fun i => aux M U (t.shift*t.g^i)))
    (atCells : ∀ i ∈ paired k t.ids, CheckedPaths.cell i cells = some (V (t.shift*t.g^i)))
    (mixed : Mixed t k h rot c r ws V a M U) :
    GoldLate.check t h c cells rows (GoldRotatedLate.adjust t h (t.outside/rot) r ws blind) := by
  simp only [GoldLate.check,dep,rate,len,and_self,decide_true,folds,Bool.true_and,
    List.all_eq_true,Merkle.Batch.mem_ordered]
  intro i hi
  have adjusted := GoldRotatedLate.adjusted (h:=h) (r:=r) (w:=ws) (z:=t.outside/rot) atBlind
  rw [atCells _ hi,atRows _ hi,adjusted _ hi,mixed _ hi]
  refine decide_eq_true ⟨by omega,?_⟩
  have eq : (ScaledMix.columns (t.header.size/4) h t.outside rot a U t.claimAt r).zip
      (c :: (t.weights ++ GoldRotatedLate.coefficients ws)) =
      GoldLate.terms t a c ++ GoldRotatedLate.extra (t.header.size/4) h (t.outside/rot) U r ws := by
    unfold ScaledMix.columns MaskedMix.columns GoldLate.terms GoldRotatedLate.extra
    rw [List.cons_append,List.zip_cons_cons,List.zip_append (by rw [len];rfl),List.cons_append]
  rw [eq,GoldRotatedLate.sum]
  exact (GoldLate.equation (M:=fun x => GoldRotatedLate.added (t.header.size/4) h
    (t.outside/rot) r ws x (aux M U x)) (a:=a) (c:=c) len _).symm

private theorem scalar
    (width : NativeMerkle.Proper p.hash) (cap : rows P ≤ 2^15)
    (nz : (layout P).shift sel ≠ 0) (hit : native p P sel u roots v = some n) (tail : Bytes) :
    let t := n.transcript
    let k := height P + 1
    let hs := NativeFri.commitments p.hash sel.field (start p P roots) t.header
    t.outside = u ∧ 2^k = 2*(t.header.size/4) ∧ t.weights.length = 15 ∧
    ∃ cells, BatchBytes.readLayers (BatchBytes.readCell sel.field.q (encoding sel.field).cast)
      t.ids t.terminal (t.roots.zip t.betas) (body v n ++ tail) = some (cells,tail) ∧
    cells.rounds = k ∧ cells.authenticate hs.scalar t.ids = true ∧
    CheckedPaths.layers t.ids t.g t.shift (cells.openings t.ids) = true ∧
    ∀ i ∈ paired k t.ids,
      CheckedPaths.cell i (cells.openings t.ids) = some (v.2.1 (t.shift*t.g^i)) := by
  obtain ⟨digest,tableEq,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨tape,tapeEq,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨weights,mix,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  unfold nativeDraw at tapeEq
  rw [tableEq] at tapeEq
  let g := generator sel (GoldRequest.active P+2049)
  let s := (layout P).shift sel
  let root := start p P roots
  let l := height P
  let V := v.2.1
  let fold := GoldLateHonest.folded sel l g s V tape
  let h := GoldLateHonest.scheme p.hash sel.field root digest l
  let cells := HonestFri.scalar h tape.ids g s fold
  let t := GoldLateHonest.transcript p.hash sel root digest l g s v.1.outside V tape u weights
  have drawn : GoldLateHonest.draw p.hash p.fuel sel root digest l g s v.1.outside V =
      some tape := tapeEq
  have cert : g^(2*2^l) = -1 := by
    rw [← Nat.pow_succ']; exact ProtectedDraws.Profile.cert P sel cap
  have ids : t.ids = tape.ids := (GoldLateHonest.generated cert nz drawn
    (u:=u) (weights:=weights)).1
  obtain ⟨bs,agree,_⟩ := GoldLateHonest.replay cert nz drawn
  obtain ⟨read,auth,tests⟩ := GoldLateHonest.decode width cert nz drawn tail
  have len : cells.rounds = l+1 :=
    (HonestFri.dimensions h tape.ids g s fold).1.trans ((congrArg List.length bs).trans tape.depth)
  have count : weights.length = 15 := by
    apply (NativeAddress.weights (p:=sel.field) (hash:=p.hash) (fuel:=p.fuel) (pin:=root)
      (head:=GoldLateHonest.header digest l) (shift:=s) (claim:=v.1.outside) (ws:=weights) ?_).1
    change (NativeFri.mix p.hash p.fuel sel.field root (GoldLateHonest.header digest l)
      s v.1.outside).toOption = some weights at mix
    cases e : NativeFri.mix p.hash p.fuel sel.field root (GoldLateHonest.header digest l)
        s v.1.outside with
    | error => rw [e] at mix; contradiction
    | ok ws => rw [e] at mix; exact congrArg Except.ok (Option.some.inj mix)
  have atCells (i) (hi : i ∈ paired (l+1) tape.ids) :
      CheckedPaths.cell i (cells.openings tape.ids) = some (V (s*g^i)) := by
    have live : ∃ j, j ∈ tape.ids := List.exists_mem_of_ne_nil _ (by
      intro eq
      have bad := tape.count
      rw [eq] at bad
      contradiction)
    have ok := (HonestFri.authenticated h g s fold live).2
    rw [ok.read (by rw [BatchBytes.depth_eq,len];exact hi)]
    apply congrArg some
    apply agree
    rw [CausalFri.extension,← Coset.opposite _ cert]
    apply List.mem_map.mpr
    refine ⟨i,List.mem_range.mpr ?_,rfl⟩
    rw [← Nat.pow_succ',← Nat.pow_succ']
    exact Merkle.Batch.paired_range _ _ i hi
  dsimp only [t,root,l,g,s,V] at ids
  dsimp only [AdaptiveScaled.head]
  refine ⟨rfl,?_,count,cells,?_,len,?_,?_,?_⟩
  · change 2^(l+1) = 2*(4*2^l/4)
    rw [Nat.pow_succ',Nat.mul_div_cancel_left _ (by decide)]
  · unfold body
    dsimp only
    rw [List.drop_left,ids]
    exact read
  · rw [ids];exact auth
  · rw [ids];exact tests
  · rw [ids];exact atCells

variable {a : Field sel → Air.Row (Field sel)} {M : Batch.Col (Field sel)}
    {U : Column → Batch.Col (Field sel)} {c : Field sel}

/-- Close the arithmetic and fold checks on the same sampled indices
    as the two salted reads. Values outside this set remain unrestricted. -/
theorem validate (width : NativeMerkle.Proper p.hash) (cap : rows P ≤ 2^15)
    (nz : (layout P).shift sel ≠ 0) (hit : native p P sel u roots v = some n)
    (weight : GoldLate.quotientWeight p.hash p.fuel n.transcript = some c)
    (tables : Tables p.hash p.nonce n.packet n.transcript (height P+1) tail a M U)
    (mix : Mixed n.transcript (height P+1) (GoldRequest.spares P) (scale P sel) c
      v.1.atOutside w v.2.1 a M U) :
    valid p.hash p.fuel (start p P roots) p.nonce (GoldRequest.spares P)
      (extend sel n tail) n.transcript v.1.atOutside w (u/scale P sel)
      (body v n ++ tail) = some () := by
  obtain ⟨point,rate,len,cells,read,depth,auth,folds,atCells⟩ := scalar width cap nz hit tail
  obtain ⟨rows,blind,rest,one,two,root,mask,trace,aux⟩ := tables
  let opened : GoldRotatedLate.Opened sel.field := ⟨cells,rows,blind⟩
  have got : GoldRotatedLate.openings n.transcript (body v n ++ tail) = some opened := by
    simp only [GoldRotatedLate.openings,read,Option.bind_eq_bind,Option.bind_some,depth,one,two]
    rfl
  have arithmetic := checked (Nat.lt_of_lt_of_le (by decide) (GoldRequest.spares_spec P).1)
    rate len ((BatchBytes.depth_eq _ _).trans depth) folds trace aux atCells mix
  unfold valid
  refine Option.bind_eq_some_iff.mpr ⟨_,weight,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,got,?_⟩
  rw [point] at arithmetic
  simp only [opened,depth,auth,root,mask,arithmetic,extend,guard,if_true,
    Option.bind_eq_bind]
  rfl

private theorem roots_match (hit : native p P sel u roots v = some n) :
    n.packet.trace = word (roots[1]?.getD 0) ∧
    n.packet.mask = word (roots[2]?.getD 0) := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  exact ⟨rfl,rfl⟩

open GoldRequest (active spares scalarBytes)

theorem verify {ctx : Bytes}
    (width : NativeMerkle.Proper p.hash) (nonce : p.nonce.length = 32)
    (count : active P ≤ 16384) (cap : rows P ≤ 2^15)
    (room : scalarBytes P + 2048 < 2^18)
    (initial : n.packet.initial.length = 32)
    (length : (extend sel n tail).proof.length ≤ 3*2^20)
    (select : NativeProjection.select p.hash (start p P roots) = some sel)
    (bind : seed p P roots = some base)
    (point : draw p P sel (start p P roots) base = some u)
    (hit : native p P sel u roots v = some n)
    (context : commitment p P sel u roots v = some ctx)
    (extra : extraWeights p.hash p.fuel sel.field
      (message base u (scale P sel) v.1.outside v.1.atOutside) = some w)
    (weight : GoldLate.quotientWeight p.hash p.fuel n.transcript = some c)
    (tables : Tables p.hash p.nonce n.packet n.transcript (height P+1) tail a M U)
    (mix : Mixed n.transcript (height P+1) (spares P) (scale P sel) c
      v.1.atOutside w v.2.1 a M U) :
    GoldRotatedLate.verify p.hash p.fuel (raw p) (compiled p P) (start p P roots)
      p.nonce (active P) (spares P) (scalarBytes P) (2^gold P) (extend sel n tail) P =
      some ⟨⟨sel,n.transcript,ctx⟩,v.1.atOutside⟩ := by
  obtain ⟨trace,mask⟩ := roots_match hit
  have ready := validate width cap (shift_ok point).2.1 hit weight tables mix
  have accepted := derive width cap bind point hit extra ready
  have high := (GoldRequest.spares_spec P).1
  have eq : active P + spares P = rows P := by unfold spares rows at *; omega
  have dim : rows P = (active P+2049).nextPowerOfTwo := by
    unfold rows NativeProjection.size at *
    omega
  have bound : GoldRotatedLate.binding p.hash (raw p) (compiled p P) (start p P roots)
      (active P) (spares P) (scalarBytes P) (extend sel n tail) = some base := by
    rw [← binding_eq]
    exact show binding p P (start p P roots) n.packet.trace n.packet.mask = some base by
      rw [trace,mask];exact bind
  unfold GoldRotatedLate.verify
  refine Option.bind_eq_some_iff.mpr ⟨(),?_,?_⟩
  · have a : (raw p).length = 32 := width _
    have b : (compiled p P).length = 32 := width _
    have d : (start p P roots).length = 32 := width _
    simp [guard,extend,a,b,d,trace,mask,initial,nonce,word,Encoding.little_length]
  refine Option.bind_eq_some_iff.mpr ⟨(),?_,?_⟩
  · have min : 192 ≤ scalarBytes P := Nat.le_add_left _ _
    simp [guard,count,room,length,min]
  refine Option.bind_eq_some_iff.mpr ⟨(),?_,?_⟩
  · simp [guard,← dim,eq,high,cap]
  refine Option.bind_eq_some_iff.mpr ⟨_,select,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,bound,?_⟩
  rw [dim] at accepted
  refine Option.bind_eq_some_iff.mpr ⟨_,accepted,?_⟩
  rw [commitment,hit] at context
  exact Option.bind_eq_some_iff.mpr ⟨ctx,context,rfl⟩

#print axioms rows_eq
#print axioms derive
#print axioms validate
#print axioms verify
end
end No.GoldLateAccept

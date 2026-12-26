import GoldLateHonest
import GoldPlainLateSize
import GoldPlain
import NativeAddress
import NativeJoint

/- The plain native header commits to the trace and to the zero scalar
   table before drawing the outside point. The packet contains the
   authenticated opening of this zero table after the ordinary FRI proof. -/
namespace No.GoldPlainLate
open Encoding PrimeField HonestFri
open NativeProjection (Selection)
open LinkedComplete (Field)
open GoldLateHonest (header scheme draw folded transcript Tape)
noncomputable section

variable {hash : NativeFri.Suite} {fuel l : Nat} {sel : Selection}
  {pin table : Bytes} {g z u c : Field sel} {a : Field sel → Air.Row (Field sel)}
  {V : Field sel → Field sel} {ws : List (Field sel)} {tape : Tape sel.field (l+1)}

private theorem log_eq (l : Nat) : (4*2^l).log2-1 = l+1 := by
  rw [show 4*2^l = 2^(l+2) by rw [Nat.pow_succ,Nat.pow_succ]; omega,Nat.log2_two_pow]
  omega

private theorem derive (width : NativeJoint.Xof hash) (hp : pin.length = 32)
    (ht : table.length = 32) (low : 1 ≤ l) (high : l ≤ 15)
    (gen : g = radix sel.passed (l+1)) (cert : g^(2*2^l) = -1)
    (shift : NativeFri.cosetShift sel.field (4*2^l) = some z) (nz : z ≠ 0)
    (out : NativeFri.outsidePoint hash fuel sel.field pin (header table l) z = .ok u)
    (mix : NativeFri.mix hash fuel sel.field pin (header table l) z (a u) = .ok ws)
    (hit : draw hash fuel sel pin table l g z (a u) V = some tape) :
    let f := folded sel l g z V tape
    let t := transcript hash sel pin table l g z (a u) V tape u ws
    let packet := GoldPlainTables.make hash pin t a f
    packet.initial.length = 32 ∧
      NativeFri.derive hash fuel sel.passed pin
        (String.intercalate ":" (NativeFri.tokens t.header)) packet.proof = .ok t := by
  intro f t packet
  let h := scheme hash sel.field pin table l
  have proper : NativeMerkle.Proper hash := fun m => width.size .blake m 32
  have sized (k) : Sized (h.scalar k) := NativeHeader.sized proper sel.field _ _ _
  have initial : t.header.initial.length = 32 := FriSize.node_width (sized _) _ _ _
  have bound : 8 ≤ 4*2^l ∧ 4*2^l ≤ 2^17 ∧ 2^(4*2^l).log2 = 4*2^l := by
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) low
    have lt := Nat.pow_le_pow_right (by decide : 0 < 2) high
    rw [show 4*2^l = 2^(l+2) by rw [Nat.pow_succ,Nat.pow_succ]; omega,Nat.log2_two_pow]
    rw [Nat.pow_succ,Nat.pow_succ]
    omega
  have parsed : NativeFri.parse (String.intercalate ":" (NativeFri.tokens t.header)) =
      some t.header := by
    rw [show String.intercalate ":" (NativeFri.tokens t.header) = NativeHeader.render t.header from
      NativeHeader.intercalate _ _ _]
    exact NativeHeader.parse_render bound (fun _ h => nomatch h) ht initial
  obtain ⟨bs,_,_,_⟩ := GoldLateHonest.replay cert nz hit
  have depth : (betas f).length = l+1 := by rw [bs,tape.depth]
  have rounds : t.header.size.log2-1 = l+1 := log_eq _
  have nonempty : betas f ≠ [] := by intro bad; simp [bad] at depth
  obtain ⟨_,_,query,seed,folds,addr⟩ :=
    GoldLateHonest.generated (u:=u) (weights:=ws) cert nz hit
  rw [← bs] at folds
  obtain ⟨draws,_,read,derived⟩ := CausalFri.derived (tested:=sel.passed) (t:=f)
    (s:=z) (u:=u) (weights:=ws) (claim:=a u) (h:=h) (hash:=hash) (fuel:=fuel)
    hp parsed (gen.trans (by rw [rounds])) shift nz out mix rfl
    (depth.trans rounds.symm) nonempty sized folds (width.size .blake _ _)
  unfold GoldLateHonest.query at query
  rw [addr] at query
  have same : draws = t.draws := Option.some.inj (read.symm.trans query)
  let ids := t.ids
  let frame := make h ids g z u a f
  let suffix := payload (CausalFri.emit sel.field)
    (opened (h.scalar ((betas f).length+1)) (fun _ => 0) ((betas f).length+1)
      (Merkle.Batch.paired (betas f).length ids))
  have actual := derived (batches (CausalFri.emit sel.field) frame.layers ++
    payload (BatchBytes.rowBytes (CausalFri.emit sel.field)) frame.table ++ suffix)
  dsimp only at actual
  rw [same,bs] at actual
  refine ⟨initial,?_⟩
  change NativeFri.derive hash fuel sel.passed pin _
    (write (CausalFri.emit sel.field) h ids g z u a f ++ suffix) = _
  simp only [write,List.append_assoc] at actual ⊢
  exact actual

open GoldPlain (Data rows height gen shift)
open GoldRequest (active payload)

-- Only these first two commitments enter the outside and mix challenges.
def initial (hash : NativeFri.Suite) (pin : Bytes) {P : Record.Plan}
    (d : Data P) (sel : Selection) : GoldLate.Packet :=
  let h := scheme hash sel.field pin [] (height P)
  let k := height P + 2
  ⟨root h.trace (atIndex (gen sel P) (shift P sel) (d.trace sel)) k,
    root (h.scalar k) (fun _ => 0) k,[],[]⟩

def before (P : Record.Plan) (sel : Selection) (table : Bytes)
    (claim : Air.Row (Field sel)) (u : Field sel) (ws : List (Field sel)) :
    NativeFri.Transcript sel.field :=
  ⟨header table (height P),claim,gen sel P,shift P sel,u,ws,[],[],0,[]⟩

def mixed {P : Record.Plan} (d : Data P) (sel : Selection) (table : Bytes)
    (u : Field sel) (ws : List (Field sel)) (c : Field sel) :=
  let t := before P sel table (d.trace sel u) u ws
  Batch.sum (fun _ => 0) (GoldLate.terms t (d.trace sel) c)

-- Retain the exact native packet when certifying the file. Sampler
-- success needs only the context of that same serialization.
def Rendered (hash : NativeFri.Suite) (fuel : Nat) (pin raw compiled : Bytes)
    {P : Record.Plan} (d : Data P) (sel : Selection) (u : Field sel) (observe : GoldLate.Packet → Prop) : Prop :=
  let l := height P
  let g := gen sel P
  let z := shift P sel
  let a := d.trace sel
  ∃ table ws c tape,
    GoldLate.binding hash raw compiled pin (active P) 0 (payload P) (initial hash pin d sel) =
      some table ∧
    NativeFri.outsidePoint hash fuel sel.field pin (header table l) z = .ok u ∧
    NativeFri.mix hash fuel sel.field pin (header table l) z (a u) = .ok ws ∧
    GoldLate.quotientWeight hash fuel (before P sel table (a u) u ws) = some c ∧
    let V := mixed d sel table u ws c
    draw hash fuel sel pin table l g z (a u) V = some tape ∧
    let f := folded sel l g z V tape
    let t := transcript hash sel pin table l g z (a u) V tape u ws
    observe (GoldPlainTables.make hash pin t a f)

def Reached (hash : NativeFri.Suite) (fuel : Nat) (pin raw compiled : Bytes)
    {P : Record.Plan} (d : Data P) (sel : Selection) (u : Field sel) (ctx : Bytes) : Prop :=
  Rendered hash fuel pin raw compiled d sel u fun packet => packet.context hash pin = some ctx

def Success (hash : NativeFri.Suite) (fuel : Nat) (pin raw compiled : Bytes)
    {P : Record.Plan} (d : Data P) (sel : Selection) :=
  ∃ u ctx, Reached hash fuel pin raw compiled d sel u ctx

variable {P : Record.Plan}

private theorem shape (d : Data P) (s : Selection) :
    1 ≤ height P ∧ height P ≤ 15 ∧ 2^height P = rows P ∧
    gen s P = radix s.passed (height P + 1) ∧ gen s P ^ (2*2^height P) = -1 ∧
    NativeFri.cosetShift s.field (4*2^height P) = some (shift P s) ∧ shift P s ≠ 0 := by
  have min : 2 ≤ rows P := Nat.le_max_left _ _
  have lo := (Nat.le_log2 (by omega : rows P ≠ 0)).mpr (show 2^1 ≤ rows P from min)
  have hi : (rows P).log2 ≤ 15 := by
    apply Nat.le_of_not_gt
    intro bad
    have := (Nat.le_log2 (by omega : rows P ≠ 0)).mp (show 16 ≤ (rows P).log2 by omega)
    have := d.cap
    omega
  obtain ⟨rowsEq,_,_,_⟩ := LinkedComplete.dimensions _ d.cap
  have size : 2^height P = rows P := by
    change rows P = 2*2^((rows P).log2-1) at rowsEq
    rw [← Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel lo] at rowsEq
    exact rowsEq.symm
  have g : gen s P = radix s.passed (height P + 1) := by
    change radix s.passed ((rows P).log2-1+2) = _
    unfold height
    rw [show (rows P).log2-1+2 = (rows P).log2+1 by omega]
  refine ⟨lo,hi,size,g,?_,by rw [size]; exact d.shift_eq s,
    (LinkedComplete.shifted d.cap (d.shift_eq s)).1⟩
  rw [g,← Nat.pow_succ']
  exact checked_radix s.passed (by unfold height; omega)

theorem complete (hash : NativeFri.Suite) (fuel : Nat) (raw compiled pin : Bytes)
    {P : Record.Plan} (d : Data P) (sel : Selection)
    (width : NativeJoint.Xof hash) (hr : raw.length = 32) (hc : compiled.length = 32)
    (hp : pin.length = 32) (chosen : NativeProjection.select hash pin = some sel)
    (ok : Success hash fuel pin raw compiled d sel) :
    ∃ packet result,
      GoldLate.verify hash fuel raw compiled pin (active P) 0 (payload P) packet = some result ∧
      result.sel = sel ∧
      (∃ spec, GoldRequest.derive P 0 result.sel result.transcript = some spec ∧
        spec = d.spec result.sel result.transcript.outside ∧
        result.transcript.outside ^ (GoldRequest.schedule P 0 result.sel).n ≠ 1) ∧
      6*32 ≤ packet.proof.length ∧ packet.proof.length % 32 = 0 ∧
      packet.trace.length = 32 ∧ packet.mask.length = 32 ∧ packet.initial.length = 32 ∧
      packet.proof.length ≤ 3*2^20 ∧ result.context.length = 32 ∧
      Reached hash fuel pin raw compiled d result.sel result.transcript.outside result.context ∧
      result.transcript.claim = d.trace result.sel result.transcript.outside ∧
      packet.trace = (initial hash pin d result.sel).trace ∧
      packet.mask = (initial hash pin d result.sel).mask ∧
      Rendered hash fuel pin raw compiled d result.sel result.transcript.outside (· = packet) := by
  obtain ⟨u,ctx,reached⟩ := ok
  have saved := reached
  obtain ⟨table,ws,c,tape,bind,out,mix,weight,hit,context⟩ := reached
  have proper : NativeMerkle.Proper hash := fun m => width.size .blake m 32
  let l := height P
  let g := gen sel P
  let z := shift P sel
  let a := d.trace sel
  let V := mixed d sel table u ws c
  let f := folded sel l g z V tape
  let t := transcript hash sel pin table l g z (a u) V tape u ws
  let h := scheme hash sel.field pin table l
  let packet := GoldPlainTables.make hash pin t a f
  obtain ⟨low,high,size,gEq,cert,shiftEq,nz⟩ := shape d sel
  obtain ⟨table',bind',ht⟩ := GoldLate.binding_total hash proper raw compiled pin
    (active P) 0 (payload P) (initial hash pin d sel)
  have tableEq := Option.some.inj (bind'.symm.trans bind)
  subst table'
  obtain ⟨ct,ctEq,hlen⟩ := packet.context_total hash proper pin
  have ctxEq : ct = ctx := Option.some.inj (ctEq.symm.trans context)
  subst ct
  obtain ⟨init,derived⟩ := derive (a:=a) width hp ht low high gEq cert shiftEq nz out mix hit
  obtain ⟨bs,_,_,_⟩ := GoldLateHonest.replay cert nz hit
  have depth : (betas f).length = height P + 1 := by rw [bs,tape.depth]
  have count : t.ids.length = 512 := by
    have ids : t.ids = tape.ids :=
      (GoldLateHonest.generated (u:=u) (weights:=ws) cert nz hit).1
    rw [ids,tape.count]
  have live : ∃ i, i ∈ t.ids := List.exists_mem_of_ne_nil _ (by intro nil; simp [nil] at count)
  obtain ⟨paths,values⟩ := GoldPlainTables.paths (ws:=ws) (c:=c) (a:=a)
    (u:=u) proper cert nz hit rfl
  have quarter : t.header.size / 4 = 2^height P := by
    change 4*2^height P / 4 = _
    omega
  have valid : GoldLate.valid hash fuel pin 0 packet t = some () :=
    GoldPlainTables.valid proper (checked_fits sel.passed).width bs.symm
      (by rw [quarter,depth,Nat.pow_succ']) (NativeAddress.weights mix).1 live weight paths values
  obtain ⟨lb,ub,align⟩ := GoldPlainLateSize.bound proper pin t a f count (by omega) (by omega)
  have htTrace : packet.trace.length = 32 := FriSize.node_width
    (NativeHeader.sized proper sel.field _ _ _) _ _ _
  have htMask : packet.mask.length = 32 := FriSize.node_width
    (NativeHeader.sized proper sel.field _ _ _) _ _ _
  obtain ⟨_,_,_,eligible,_⟩ := NativeAddress.outside out
  have away : t.outside ^ rows P ≠ 1 := by rw [← size,← quarter]; exact eligible.2.1
  have trace : packet.trace = (initial hash pin d sel).trace := by
    change root h.trace (atIndex g z a) ((betas f).length+1) = _
    rw [depth]
    rfl
  have mask : packet.mask = (initial hash pin d sel).mask := by
    change root (h.scalar ((betas f).length+1)) (fun _ => 0) ((betas f).length+1) = _
    rw [depth]
    rfl
  refine ⟨packet,⟨sel,t,ctx⟩,?_,rfl,⟨_,d.derive sel t away rfl,rfl,?_⟩,lb,align,
    htTrace,htMask,init,ub,hlen,saved,rfl,trace,mask,
    ⟨table,ws,c,tape,bind,out,mix,weight,hit,rfl⟩⟩
  · have bound : GoldLate.binding hash raw compiled pin (active P) 0 (payload P) packet =
        some table := by
      unfold GoldLate.binding
      rw [trace,mask]
      exact bind
    have headerEq : (⟨none,4*NativeProjection.size (active P),table,packet.initial⟩ :
        NativeFri.Public) = t.header := by
      change (⟨none,4*rows P,table,packet.initial⟩ : NativeFri.Public) = _
      rw [← size]
      rfl
    have small : payload P ≤ 2^20 := by have := d.small; omega
    change packet.initial.length = 32 at init
    change NativeFri.derive hash fuel sel.passed pin
      (String.intercalate ":" (NativeFri.tokens t.header)) packet.proof = .ok t at derived
    change packet.context hash pin = some ctx at context
    change packet.proof.length ≤ 3*2^20 at ub
    simp [GoldLate.verify,hr,hc,hp,htTrace,htMask,init,d.lim,small,ub,guard,
      chosen,bound,headerEq,derived,Except.toOption,valid,context]
    rw [← headerEq]
    simp
  · change t.outside ^ (GoldRequest.schedule P 0 sel).n ≠ 1
    rwa [d.sized]

-- The noncomputable writer chooses an interpolant. Its degree guard
-- follows from the checked trace, including the padded idle rows.
theorem mixed_fits (d : Data P) (sel : Selection) (c u : Field sel)
    (ws : List (Field sel))
    (out : NativeFri.outsidePoint hash fuel sel.field pin (header table (height P))
      (shift P sel) = .ok u)
    (len : ws.length = 15) :
    Composition.Fits (CausalFri.extension (2^height P) (gen sel P) (shift P sel))
      (2^(height P+1)-1) (mixed d sel table u ws c) := by
  let t := before P sel table (d.trace sel u) u ws
  obtain ⟨_,_,size,_⟩ := shape d sel
  obtain ⟨_,_,_,eligible,_⟩ := NativeAddress.outside out
  have off : u^(4*rows P) ≠ (shift P sel)^(4*rows P) := by
    rw [← size]
    exact eligible.2.2
  have roots := (d.layout sel).1.domain
  rw [d.sized sel,(d.layout sel).2.2.2] at roots
  rw [Nat.pow_succ',size]
  refine MaskedMix.payload (d.trace_degree sel) roots (d.trace_valid sel) (d.domain sel)
    ((d.geometry sel).2.2 u off) ?_
  have cols := (GoldLate.columns (a:=d.trace sel) (t:=t) (c:=c) len).1
  have n : t.header.size / 4 = rows P := by
    change 4 * 2^height P / 4 = _
    omega
  have point : t.claimAt = claims (d.trace sel) u := by funext j; cases j <;> rfl
  rw [n,point] at cols
  exact cols

theorem available (d : Data P) (sel : Selection) (width : NativeJoint.Xof hash)
    {raw compiled : Bytes} {u c : Field sel} {ws : List (Field sel)}
    (binding : GoldLate.binding hash raw compiled pin (active P) 0 (payload P)
      (initial hash pin d sel) = some table)
    (out : NativeFri.outsidePoint hash fuel sel.field pin (header table (height P))
      (shift P sel) = .ok u)
    (mix : NativeFri.mix hash fuel sel.field pin (header table (height P))
      (shift P sel) (d.trace sel u) = .ok ws)
    (weight : GoldLate.quotientWeight hash fuel
      (before P sel table (d.trace sel u) u ws) = some c) :
    (∃ ctx, Reached hash fuel pin raw compiled d sel u ctx) ∨
      ∃ msg e, NativeFri.challenge hash fuel sel.field msg = .error e := by
  have fits := mixed_fits d sel c u ws out (NativeAddress.weights mix).1
  rcases GoldLateHonest.complete (sel:=sel) (hash:=hash) (fuel:=fuel)
      (pin:=pin) (table:=table) (claim:=d.trace sel u) fits (fun m => width.size .blake m _)
      with ⟨tape,hit⟩ | failed
  · let V := mixed d sel table u ws c
    let t := transcript hash sel pin table (height P) (gen sel P) (shift P sel)
      (d.trace sel u) V tape u ws
    let f := folded sel (height P) (gen sel P) (shift P sel) V tape
    let packet := GoldPlainTables.make hash pin t (d.trace sel) f
    obtain ⟨ctx,context,_⟩ := packet.context_total hash (fun m => width.size .blake m 32) pin
    exact .inl ⟨ctx,table,ws,c,tape,binding,out,mix,weight,hit,context⟩
  · exact .inr failed

end
#print axioms complete
#print axioms mixed_fits
#print axioms available
end No.GoldPlainLate

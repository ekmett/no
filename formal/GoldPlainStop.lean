import GoldPlainWriter
import GoldRefusals
import NativeCalls

/- After field selection a plain member stops only at a sampler it
   actually reached. Later stages are indexed by the replies of all
   earlier stages, including the whole late packet for the early FRI. -/
namespace No.GoldPlain
open Encoding (Bytes)
open NativeFri (Suite)
open NativeProjection (Selection)
open PrimeField (Modulus Residue)
open GoldLateHonest (header scheme)
open GoldPlainLate (initial before mixed Reached)
open LinkedComplete (Field)

variable {P : Record.Plan} {hash : Suite} {fuel : Nat}

private theorem point_error (law : NativeJoint.Xof hash) (p : Modulus) (key : Bytes)
    (head : NativeFri.Public) (shift : Residue p) {e}
    (hit : NativeFri.outsidePoint hash fuel p key head shift = .error e) :
    e = .exhausted ∨ e = .outsideExhausted := by
  rw [← NativeCalls.point_eq] at hit
  generalize List.range' 0 128 = js at hit
  induction js with
  | nil => exact .inr (Except.error.inj hit).symm
  | cons i rest ih =>
    rw [NativeCalls.point] at hit
    simp at hit
    cases draw : NativeFri.draw hash p
        (NativeAddress.Address.outside (NativeAddress.scope key head shift) i).bytes 0 fuel with
    | error err =>
      rw [draw] at hit
      cases hit
      exact .inl (GoldEnvelope.exhausted (law.size .blake) _ _ draw)
    | ok x =>
      rw [draw] at hit
      simp only [bind,Except.bind] at hit
      split at hit
      · contradiction
      · exact ih hit

-- Construct the actual input at each reached native fold, stopping
-- before computing the next root if rejection sampling runs out.
def foldInputs (hash : Suite) (fuel : Nat) {p : Modulus}
    (h : HonestFri.Hashes (Residue p)) :
    Nat → Residue p → Residue p → Bytes → Array (Residue p) → List Bytes
  | 0,_,_,_,_ => []
  | j+1,g,z,msg,a =>
    let m := msg ++ HonestFri.root (h.scalar (j+2)) (FriVector.lookup a) (j+2)
    m :: match NativeFri.challenge hash fuel p m with
      | .error _ => []
      | .ok b => foldInputs hash fuel h j (g*g) (z*z) (m ++ CausalFri.emit p b)
          (FriVector.next (j+1) g z b a)

theorem foldInputs_length (hash : Suite) (fuel : Nat) {p : Modulus}
    (h : HonestFri.Hashes (Residue p)) (j : Nat) (g z : Residue p) (m : Bytes)
    (a : Array (Residue p)) : (foldInputs hash fuel h j g z m a).length ≤ j := by
  induction j generalizing g z m a with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [foldInputs,List.length_cons]
    apply Nat.succ_le_succ
    split
    · exact Nat.zero_le _
    · exact ih _ _ _ _

theorem fold_inputs_or_exhausted (law : NativeJoint.Xof hash) (fuel : Nat) {p : Modulus}
    (h : HonestFri.Hashes (Residue p)) (j : Nat) (g z : Residue p) (m : Bytes)
    (a : Array (Residue p)) :
    (∃ t last, FriVector.play h (fun x => (NativeFri.challenge hash fuel p x).toOption)
        (CausalFri.emit p) j g z m a = some (t,last) ∧ t.challenges.length = j) ∨
      ∃ msg ∈ foldInputs hash fuel h j g z m a,
        NativeFri.challenge hash fuel p msg = .error .exhausted := by
  induction j generalizing g z m a with
  | zero => exact .inl ⟨_,_,rfl,rfl⟩
  | succ j ih =>
    let input := m ++ HonestFri.root (h.scalar (j+2)) (FriVector.lookup a) (j+2)
    cases hit : NativeFri.challenge hash fuel p input with
    | error e =>
      have eq := GoldEnvelope.exhausted (law.size .blake) p input (n:=fuel) (j:=0) hit
      exact .inr ⟨input,by rw [foldInputs]; exact List.mem_cons_self,eq ▸ hit⟩
    | ok b =>
      rcases ih (g*g) (z*z) (input ++ CausalFri.emit p b) (FriVector.next (j+1) g z b a) with
        ⟨t,last,step,len⟩ | ⟨msg,mem,err⟩
      · left
        rw [FriVector.play]
        unfold input at hit step
        simp only [hit,show (Except.ok (ε:=NativeFri.Error) b).toOption = some b from rfl,
          Option.bind_eq_bind,Option.bind_some,step]
        exact ⟨.step a b t,last,rfl,by rw [FriVector.Layers.challenges,List.length_cons,len]⟩
      · right
        refine ⟨msg,?_,err⟩
        rw [foldInputs,hit]
        exact List.mem_cons_of_mem _ mem

variable {sel : Selection} {key table : Bytes} {d : Data P}
  {u c : Field sel} {ws : List (Field sel)}

def LateFolds (hash : Suite) (fuel : Nat) (key table : Bytes) (d : Data P)
    (sel : Selection) (u : Field sel) (ws : List (Field sel)) (c : Field sel) :=
  let l := height P
  let g := gen sel P
  let z := shift P sel
  let claim := d.trace sel u
  let V := mixed d sel table u ws c
  GoldLateHonest.draw hash fuel sel key table l g z claim V = none ∧
    ∃ msg ∈ foldInputs hash fuel (scheme hash sel.field key table l) (l+1) g z
      (NativeFri.start sel.field key (header table l) z claim) (FriVector.tabulate (l+1) g z V),
      NativeFri.challenge hash fuel sel.field msg = .error .exhausted

private theorem fold_stop (law : NativeJoint.Xof hash)
    (outside : NativeFri.outsidePoint hash fuel sel.field key (header table (height P))
      (shift P sel) = .ok u)
    (len : ws.length = 15)
    (stop : GoldLateHonest.draw hash fuel sel key table (height P) (gen sel P) (shift P sel)
      (d.trace sel u) (mixed d sel table u ws c) = none) :
    LateFolds hash fuel key table d sel u ws c := by
  refine ⟨stop,?_⟩
  obtain ⟨_,_,_,_,cert,_,nz⟩ := GoldPlainLate.shape d sel
  rw [← FriVector.late_eq _ _ _ _ _ cert nz
    (GoldPlainLate.mixed_fits d sel c u ws outside len)] at stop
  let l := height P
  let z := shift P sel
  let claim := d.trace sel u
  let V := mixed d sel table u ws c
  rcases fold_inputs_or_exhausted law fuel (scheme hash sel.field key table l) (l+1) (gen sel P) z
      (NativeFri.start sel.field key (header table l) z claim)
      (FriVector.tabulate (l+1) (gen sel P) z V) with ⟨t,last,played,depth⟩ | hit
  · obtain ⟨words,read,count⟩ := CausalFri.query_words (m:=512)
      (b:=hash.b3 (last ++ CausalFri.emit sel.field t.final) (512*4))
      (law.size .blake _ _)
    have size : (CheckedPaths.picked (l+1) words).length = 512 := by
      rw [CheckedPaths.picked,List.length_map,count]
    unfold l z claim V at played
    unfold l at size depth
    simp only [FriVector.late,played,Option.bind_eq_bind,Option.bind_some,
      BatchBytes.exact_iff.mpr read,dif_pos depth,dif_pos size] at stop
    contradiction
  · exact hit

-- A native point can fail either within one draw or after all 128
-- sampled points were excluded. Mixing precedes the quotient scalar.
def NativeStop (hash : Suite) (fuel : Nat) (key raw compiled : Bytes) (d : Data P)
    (sel : Selection) : Prop :=
  ∃ table,
    GoldLate.binding hash raw compiled key (GoldRequest.active P) 0 (GoldRequest.payload P)
      (initial hash key d sel) = some table ∧
    let head := header table (height P)
    let z := shift P sel
    let draw := NativeFri.outsidePoint hash fuel sel.field key head z
    draw = .error .exhausted ∨ draw = .error .outsideExhausted ∨
    ∃ u, draw = .ok u ∧
      let mix := NativeFri.mix hash fuel sel.field key head z (d.trace sel u)
      mix = .error .exhausted ∨
      ∃ ws, mix = .ok ws ∧
        let q := GoldLate.quotientWeight hash fuel (before P sel table (d.trace sel u) u ws)
        q = none ∨ ∃ c, q = some c ∧ LateFolds hash fuel key table d sel u ws c

def CubicStop (hash : Suite) (d : Data P) (sel : Selection) (u : Field sel)
    (ctx : Bytes) : Prop :=
  ∃ away : u^(GoldRequest.schedule P 0 sel).n ≠ 1,
    let t := GoldPlainEarly.trace d sel u away
    let k := GoldPlainMix.keys hash (GoldPlainEarly.width P) t
    let msg := GoldMix.seed ctx k ++ "weights".toUTF8.data.toList
    let draw := GoldSampler.challenges 177 (hash.b3 msg (8*1024))
    let state := GoldMix.context hash.b3 ctx k
    draw = none ∨ ∃ ws, draw = some ws ∧
      ∃ input ∈ GoldFriBuild.inputs hash.b3 (2^EarlyGeometry.depth (GoldPlainEarly.width P)) state
        (GoldMixHonest.vectorAt 0 (d.spec sel u) ws t (fun _ => 0)),
        GoldSampler.challenge (hash.b3 input (8*256)) = none

def Stopped (hash : Suite) (fuel : Nat) (src : Source P) (d : Data P) (a : Draw) : Prop :=
  let key := pin hash src d a
  NativeStop hash fuel key (raw hash src) (compiled hash P) d a.sel ∨
  ∃ u ctx, Reached hash fuel key (raw hash src) (compiled hash P) d a.sel u ctx ∧
    CubicStop hash d a.sel u ctx

private theorem native (law : NativeJoint.Xof hash) (key a b : Bytes) (d : Data P)
    (sel : Selection) :
    (∃ u ctx, Reached hash fuel key a b d sel u ctx) ∨ NativeStop hash fuel key a b d sel := by
  have size : ∀ m n, (hash.b3 m n).length = n := law.size .blake
  obtain ⟨table,binding,_⟩ := GoldLate.binding_total hash (fun m => size m _) a b key
    (GoldRequest.active P) 0 (GoldRequest.payload P) (initial hash key d sel)
  let head := header table (height P)
  let z := shift P sel
  cases point : NativeFri.outsidePoint hash fuel sel.field key head z with
  | error e =>
    rcases point_error law _ _ _ _ point with rfl | rfl
    · exact .inr ⟨table,binding,.inl point⟩
    · exact .inr ⟨table,binding,.inr (.inl point)⟩
  | ok u =>
    let claim := d.trace sel u
    cases weight : NativeFri.mix hash fuel sel.field key head z claim with
    | error e =>
      have fail := weight
      unfold NativeFri.mix at fail
      obtain ⟨i,_,hit⟩ := GoldEnvelope.map_error fail
      have eq := GoldEnvelope.exhausted size sel.field _ (j:=0) (n:=fuel) hit
      exact .inr ⟨table,binding,.inr (.inr ⟨u,point,.inl (eq ▸ weight)⟩)⟩
    | ok ws =>
      cases q : GoldLate.quotientWeight hash fuel (before P sel table claim u ws) with
      | none => exact .inr ⟨table,binding,.inr (.inr ⟨u,point,.inr ⟨ws,weight,.inl q⟩⟩)⟩
      | some c =>
        let V := mixed d sel table u ws c
        let g := gen sel P
        cases pass : GoldLateHonest.draw hash fuel sel key table (height P) g z claim V with
        | none =>
          have fail := fold_stop law point (NativeAddress.weights weight).1 pass
          exact .inr ⟨table,binding,.inr (.inr ⟨u,point,.inr ⟨ws,weight,.inr ⟨c,q,fail⟩⟩⟩)⟩
        | some tape =>
          let t := GoldLateHonest.transcript hash sel key table (height P) g z claim V tape u ws
          let f := GoldLateHonest.folded sel (height P) g z V tape
          let pkt := GoldPlainTables.make hash key t (d.trace sel) f
          obtain ⟨ctx,hit,_⟩ := pkt.context_total hash (fun m => size m _) key
          exact .inl ⟨u,ctx,table,ws,c,tape,binding,point,weight,q,pass,hit⟩

private theorem early {ctx : Bytes} (fail : ¬ GoldPlainEarly.Success hash d sel u ctx) :
    CubicStop hash d sel u ctx := by
  obtain ⟨away,no⟩ := Classical.not_forall.mp fail
  refine ⟨away,?_⟩
  let t := GoldPlainEarly.trace d sel u away
  let k := GoldPlainMix.keys hash (GoldPlainEarly.width P) t
  let msg := GoldMix.seed ctx k ++ "weights".toUTF8.data.toList
  cases hit : GoldSampler.challenges 177 (hash.b3 msg (8*1024)) with
  | none => exact .inl hit
  | some ws =>
    refine .inr ⟨ws,hit,?_⟩
    apply Classical.byContradiction
    intro noFail
    apply no
    refine ⟨ws,hit,fun x mem => ?_⟩
    cases draw : GoldSampler.challenge (hash.b3 x (8*256)) with
    | none => exact False.elim (noFail ⟨x,mem,draw⟩)
    | some c => exact ⟨c,rfl⟩

theorem success_or_stop (hash : Suite) (fuel : Nat) {P : Record.Plan} (src : Source P)
    (d : Data P) (a : Draw) (law : NativeJoint.Xof hash)
    (chosen : NativeProjection.select hash (pin hash src d a) = some a.sel) :
    Success hash fuel src d a ∨ Stopped hash fuel src d a := by
  rcases native (fuel:=fuel) law (pin hash src d a) (raw hash src) (compiled hash P) d a.sel
    with ⟨u,ctx,reached⟩ | failed
  · by_cases done : GoldPlainEarly.Success hash d a.sel u ctx
    · exact .inl ⟨chosen,u,ctx,reached,done⟩
    · exact .inr (.inr ⟨u,ctx,reached,early done⟩)
  · exact .inr (.inl failed)

theorem stopped_not_success {src : Source P} {a : Draw}
    (stopped : Stopped hash fuel src d a) : ¬ Success hash fuel src d a := by
  rintro ⟨_,v,y,ran,good⟩
  rcases stopped with ⟨table,bind,bad⟩ | ⟨u,ctx,reached,away,fail⟩
  · obtain ⟨_,ws,c,tape,bind',out,mix,q,pass,_⟩ := ran
    cases Option.some.inj (bind'.symm.trans bind)
    rcases bad with stop | stop | ⟨_,other,later⟩
    · cases stop.symm.trans out
    · cases stop.symm.trans out
    cases Except.ok.inj (other.symm.trans out)
    rcases later with stop | ⟨_,yes,next⟩
    · cases stop.symm.trans mix
    cases Except.ok.inj (yes.symm.trans mix)
    rcases next with stop | ⟨_,yes,no,_⟩
    · cases stop.symm.trans q
    cases Option.some.inj (yes.symm.trans q)
    cases no.symm.trans pass
  · obtain ⟨rfl,rfl⟩ := reached_unique hash fuel d reached ran
    obtain ⟨ws,weights,drawn⟩ := good away
    rcases fail with no | ⟨_,hit,msg,mem,no⟩
    · cases no.symm.trans weights
    cases Option.some.inj (hit.symm.trans weights)
    obtain ⟨_,draw⟩ := drawn msg mem
    cases no.symm.trans draw

theorem stopped_iff {src : Source P} {a : Draw} (law : NativeJoint.Xof hash)
    (chosen : NativeProjection.select hash (pin hash src d a) = some a.sel) :
    Stopped hash fuel src d a ↔ ¬Success hash fuel src d a :=
  ⟨stopped_not_success,fun no => (success_or_stop hash fuel src d a law chosen).resolve_left no⟩

-- Equality with the executable member, including its refusal branch.
theorem member_none_iff {src : Source P} {a : Draw} {z : GoldPlainPrior.Prior}
    (valid : GoldPlainPrior.Valid hash d z) (law : NativeJoint.Xof hash)
    (chosen : NativeProjection.select hash (pin hash src d a) = some a.sel) :
    GoldPlainWriter.member hash fuel src z a.nonce = none ↔ Stopped hash fuel src d a := by
  rw [stopped_iff law chosen]
  constructor
  · intro miss yes
    obtain ⟨e,rfl,ok⟩ := one hash fuel src d law a yes
    cases miss.symm.trans (GoldPlainWriter.member_ok hash fuel src valid ok)
  · intro failed
    cases hit : GoldPlainWriter.member hash fuel src z a.nonce with
    | none => rfl
    | some bs =>
      obtain ⟨nonce,ok⟩ := GoldPlainWriter.member_success hash fuel src valid hit
      have same : bs.1 = a := by
        have eq := ok.1
        unfold pin at eq
        rw [nonce] at eq
        have sel := Option.some.inj (eq.symm.trans chosen)
        exact congr (congrArg Draw.mk nonce) sel
      exact False.elim (failed (same ▸ ok))

#print axioms member_none_iff
#print axioms foldInputs_length
#print axioms success_or_stop
#print axioms stopped_not_success
#print axioms stopped_iff
end No.GoldPlain

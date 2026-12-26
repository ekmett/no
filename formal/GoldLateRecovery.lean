import GoldOutsideRecovery
import GoldLatePrefix

/- Reconstruct each first-issue request from its serialized address,
   earlier public digests and answers at other addresses only. -/
namespace No.GoldLateRecovery
open Encoding NativeAddress GoldOutsideRecovery
open GoldLateRegistry (Frame F Extra Descriptor)
open GoldLateRoles (Role Canonical parse)
open GoldProtocol (Mode)
open GoldLink (View params)
open NativeProjection (Selection)
open GoldOuterReplay (base)
open GoldReplay (rotated)
open NativeFri (Suite Transcript)
open PrimeField
open GoldWatch (Depends)
open GoldReferences (watch)
open NativeMerkle (pin Proper)
open MerklePrefix (History Pin)

private def rowBytes : Role → Bytes
  | .outside .. => []
  | .quotient _ _ c | .weight _ c _ | .extra _ _ _ c .. | .fri _ c .. => c

private def triple (s : Selection) (vs : Bytes) :=
  let (x,t) := vs.splitAt 32
  let (y,z) := t.splitAt 32
  let v : PaddingMask.Column → F s := fun j => NativeExposure.uncell s.field
    (match j with | .x => x | .y => y | .z => z)
  if GoldRotatedLate.threeBytes v = vs then some v else none

private noncomputable def values (pre : History) : Role → Option Bytes
  | .extra _ _ _ _ vs .. => some vs
  | a => GoldOutsideRecovery.extra pre a.table

private def table (hash : Suite) (a : Role) (preimage : Bytes) :=
  match a with
  | .extra .. => hash.b3 preimage 32
  | _ => a.table

private def common (o : GoldOrigin.Frame) (s : Selection) (n : Nat)
    (header : Bytes) (z x : F s) (c : Air.Row (F s)) :=
  GoldLateAgenda.common (M:=s.field) o.integer.val
    ⟨⟨none,n,header,[]⟩,c,0,z,x,[],[],[],0,[]⟩

private noncomputable def prepare (m : Mode) (P : Record.Plan) (fuel : Nat)
    (o : GoldOrigin.Frame) (s : Selection) (pre : History) (a : Role) (hash : Suite) :
    Option (Frame s × List Bytes) := do
  let n := size m P
  let z := shift m P s
  let B := GoldOutsideRecovery.base pre a.table
  let inputs := GoldOutsideRecovery.inputs m P o s B
  let x ← value fuel m P o s B (GoldJournal.observe (fun _ : Unit => hash) inputs ())
  let c ← NativeExposure.unrow s.field (rowBytes a)
  let f : Frame s := ⟨o.trace.val,o.mask.val,n.log2,g m P s,z,x,c,none⟩
  match m with
  | .plain => return (f,common o s n a.table z x c)
  | .padded =>
    let r ← triple s (← values pre a)
    let l := GoldRotatedLate.rotation s n z
    let bs := GoldRotatedLate.message B x l c r
    let more : Extra s := ⟨o.nonce.val,GoldRequest.spares P,l,r .x,r .y,r .z⟩
    return ({f with extra:=some more},common o s n (table hash a bs) z x c ++ GoldLateAgenda.extra bs)

noncomputable def recover (m : Mode) (P : Record.Plan) (fuel : Nat)
    (o : GoldOrigin.Frame) (s : Selection) (pre : History) (msg : Bytes) (hash : Suite) :
    Option (Descriptor (params m P)) := do
  let a ← parse msg
  match a with
  | .outside .. => failure
  | .fri sc _ prior (.root d) =>
    let k := prior.length
    return ⟨s,msg,.fold (NativeExposure.squared (g m P s) k)
      (NativeExposure.squared (shift m P s) k) d (sc.depth-k-1) fuel⟩
  | _ =>
    let (f,msgs) ← prepare m P fuel o s pre a hash
    let ws ← earlier hash fuel s msg msgs
    match a with
    | .fri _ _ prior (.terminal b) =>
      return ⟨s,msg,.paths f ws (NativeExposure.priorValues s.field prior)
        (NativeExposure.uncell s.field b)⟩
    | _ => return ⟨s,msg,.weight f ws fuel⟩

variable {s : Selection}

private theorem qfit : s.field.q ≤ 256^32 := by
  exact Nat.le_of_lt (Nat.lt_trans (PrimeCheck.range (PrimeCheck.test_iff.mp s.passed).1).2.1 (by decide))

private theorem row_ok (c : Air.Row (F s)) :
    NativeExposure.unrow s.field (row c) = some c := by
  apply BatchBytes.exact_iff.mpr
  simpa using BatchBytes.row_roundtrip (emit:=cell)
    (fun x => BatchBytes.cell_roundtrip (qfit (s:=s)) (val_lt _ x) (cast_val _ x)) c []

private theorem split_cell (x : F s) (t : Bytes) : (cell x ++ t).splitAt 32 = (cell x,t) := by
  have len : (cell x).length = 32 := little_length ..
  rw [← len,List.splitAt_eq,List.take_left,List.drop_left]

private theorem three_ok (r : PaddingMask.Column → F s) :
    triple s (GoldRotatedLate.threeBytes r) = some r := by
  have eq : GoldRotatedLate.threeBytes r = cell (r .x) ++ (cell (r .y) ++ cell (r .z)) := by
    rw [GoldRotatedLate.threeBytes]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  have val : (fun j : PaddingMask.Column => NativeExposure.uncell s.field
      (match j with | .x => cell (r .x) | .y => cell (r .y) | .z => cell (r .z))) = r := by
    funext j; cases j <;> exact uncell_ok _
  simp only [triple,eq,split_cell,val,if_true]

variable {hash alt : Suite} {proper : Proper hash} {m : Mode} {P : Record.Plan}
  {fuel : Nat} {source : String} {proof : Bytes} {v : View}
  {hist pre : History} {origin : Pin} {msg : Bytes} {a : Role}

private theorem outside_eq (same : Agree alt hash msg)
    (parsed : parse msg = some a) (used : ∀ sc i, a ≠ .outside sc i)
    (o : GoldOrigin.Frame) (s : Selection) (B : Bytes) :
    let inputs := GoldOutsideRecovery.inputs m P o s B
    GoldJournal.observe (fun _ : Unit => alt) inputs () =
      GoldJournal.observe (fun _ : Unit => hash) inputs () := by
  intro inputs
  funext alg bs n
  unfold GoldJournal.observe
  split
  · rename_i h
    obtain ⟨_,hit,eq⟩ := List.mem_map.mp h
    cases eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    apply same
    intro eq
    have serial := (GoldLateRoles.parse_iff.mp parsed).2.trans eq.symm
    have marker := congrArg (fun b : Bytes => b[3]?) serial
    have notEqual {x : UInt8} (y : UInt8) (ne : y ≠ x) : some y ≠ some x := by simp [ne]
    cases a with
    | outside sc i => exact used sc i rfl
    | quotient => exact notEqual (x:=116) 97 (by decide) marker
    | weight => exact notEqual (x:=116) 113 (by decide) marker
    | extra => exact notEqual (x:=116) 103 (by decide) marker
    | fri => exact notEqual (x:=116) 102 (by decide) marker
  · rfl

private theorem names
    (read : GoldLink.General hash fuel m source proof v) :
    (GoldOrigin.frame m v).trace.val = v.frame.late.trace ∧
    (GoldOrigin.frame m v).mask.val = v.frame.late.mask ∧
    (GoldOrigin.frame m v).nonce.val = v.frame.nonce := by
  obtain ⟨_,_,_,nonce,_,trace,mask,_⟩ := GoldProtocol.canonical read.1
  simp only [GoldOrigin.frame,NativeMerkle.pin,dif_pos nonce,dif_pos trace,dif_pos mask,and_self]

private def preimage (B : Bytes) (v : View) :=
  let r := rotated v
  let t := v.run.late.transcript
  GoldRotatedLate.message B t.outside r.scale t.claim r.values

private def rotationData (B : Bytes) (v : View) : Mode → Option GoldLateRoles.Rotation
  | .plain => none
  | .padded => some (GoldLateRoles.rotated B (rotated v))

private def expected (P : Record.Plan) (v : View) : Mode → Frame v.run.late.sel
  | .plain => GoldLateRegistry.frame v.frame.late v.run.late none
  | .padded => GoldLateRegistry.frame v.frame.late v.run.late
      (some (GoldLateRegistry.rotated v.frame.nonce P (rotated v)))

private def messages (B : Bytes) (v : View) (m : Mode) :=
  let native := GoldLateAgenda.common v.run.pin v.run.late.transcript
  match m with
  | .plain => native
  | .padded => native ++ GoldLateAgenda.extra (preimage B v)

private theorem fields {B : Bytes}
    (can : Canonical v.run.pin v.run.late.transcript (rotationData B v m) a) :
    rowBytes a = row v.run.late.transcript.claim ∧
    (a.table = v.run.late.transcript.header.table ∨ a.table = B) ∧
    (∀ sc i, a ≠ .outside sc i) := by
  cases a with
  | outside => contradiction
  | weight | fri => exact ⟨can.2,.inl (by rw [can.1]; rfl),by intro _ _ h; cases h⟩
  | quotient => exact ⟨can.2.2,.inl can.1,by intro _ _ h; cases h⟩
  | extra =>
    cases m with
    | plain => cases can.1
    | padded =>
      have eq := can.1
      simp only [rotationData,GoldLateRoles.rotated,Option.some.injEq,Prod.mk.injEq] at eq
      exact ⟨can.2.2,.inr eq.1.symm,by intro _ _ h; cases h⟩

private theorem extra_fields
    (linked : GoldOuterLinks.Linked proper .padded P source fuel proof v watch hist)
    (access : GoldOrigin.Access hist pre origin)
    (parsed : parse msg = some a)
    (dep : Depends watch hist origin (pin a.table))
    (same : Agree alt hash msg)
    (can : Canonical v.run.pin v.run.late.transcript
      (rotationData (GoldOuterReplay.base hash .padded P source v) v .padded) a) :
    let bs := preimage (GoldOuterReplay.base hash .padded P source v) v
    values pre a = some (GoldRotatedLate.threeBytes (rotated v).values) ∧
      table alt a bs = v.run.late.transcript.header.table := by
  intro bs
  have ordinary (eq : a.table = v.run.late.transcript.header.table) :
      GoldOutsideRecovery.extra pre a.table = some (GoldRotatedLate.threeBytes (rotated v).values) := by
    rw [eq] at dep ⊢
    exact extra_ok linked access dep
  cases a with
  | outside => contradiction
  | quotient => exact ⟨ordinary can.1,can.1⟩
  | weight | fri =>
    have eq := can.1
    subst_vars
    exact ⟨ordinary rfl,rfl⟩
  | extra t u sc c vs i j =>
    obtain ⟨he,hu,hc⟩ := can
    simp only [rotationData,GoldLateRoles.rotated,Option.some.injEq,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    subst u c
    have full : bs ++ [i,j] = msg := (GoldLateRoles.parse_iff.mp parsed).2
    have ne : bs ≠ msg := by
      rw [← full]
      intro h
      have := congrArg List.length h
      simp at this
    refine ⟨rfl,?_⟩
    change alt.b3 bs 32 = _
    rw [same bs ne]
    obtain ⟨digest,_,_,bind,H,_⟩ := GoldLateAgenda.padded_sources (p:=params .padded P)
      (hist:=[]) (GoldReplay.padded (GoldReplay.routedGeneral linked.parsed linked.decoded))
    unfold bs preimage GoldOuterReplay.base GoldReplay.rotatedHead
    simp only [bind,Option.getD_some]
    exact H

private theorem prepare_ok
    (linked : GoldOuterLinks.Linked proper m P source fuel proof v watch hist)
    (access : GoldOrigin.Access hist pre origin)
    (parsed : parse msg = some a)
    (dep : Depends watch hist origin (pin a.table))
    (same : Agree alt hash msg)
    (can : Canonical v.run.pin v.run.late.transcript
      (rotationData (GoldOuterReplay.base hash m P source v) v m) a) :
    prepare m P fuel (GoldOrigin.frame m v) v.run.late.sel pre a alt =
      some (expected P v m,messages (GoldOuterReplay.base hash m P source v) v m) := by
  have src := linked.parsed
  have ok := linked.decoded
  obtain ⟨claim,ref,used⟩ := fields can
  have basis := base_ok linked access _ ref dep
  have obs := outside_eq (m:=m) (P:=P) same parsed used (GoldOrigin.frame m v)
    v.run.late.sel (GoldOuterReplay.base hash m P source v)
  obtain ⟨trace,mask,nonce⟩ := names ok
  have first := observed proper src ok
  have origin_ok := integer_ok proper src ok
  unfold prepare
  simp only [basis,obs,first,Option.bind_eq_bind,Option.bind_some,claim,row_ok,g_ok src ok,
    size_ok src ok,shift_ok src ok,trace,mask]
  cases m with
  | plain =>
    have eq : a.table = v.run.late.transcript.header.table := ref.elim id id
    simp only [eq,common,origin_ok]
    rfl
  | padded =>
    obtain ⟨values_ok,header⟩ := extra_fields linked access parsed dep same can
    simp only [values_ok,Option.bind_some,three_ok,nonce,common,origin_ok]
    change some (_,GoldLateAgenda.common _ (NativeFri.Transcript.mk
      ⟨none,_,table alt a (preimage (GoldOuterReplay.base hash .padded P source v) v),[]⟩
      _ _ _ _ _ _ _ _ _) ++ _) = _
    rw [header]
    rfl

private theorem schedule (linked : GoldOuterLinks.Linked proper m P source fuel proof v watch hist) :
    let t := v.run.late.transcript
    let B := GoldOuterReplay.base hash m P source v
    let msgs := messages B v m
    ∃ ws, GoldLateRoles.Framing v.run.pin t ∧
      GoldLateAgenda.Reads hash fuel v.run.pin t msgs ws ∧ msgs.Nodup ∧
      (∀ bs ∈ msgs, GoldLateRoles.Parsed v.run.pin t (rotationData B v m) (.weight .late) bs) ∧
      GoldTyped.late hash fuel P source v m =
        GoldLateRegistry.requests (params m P) fuel v.run.pin v.run.late (expected P v m) msgs ws := by
  have call := GoldReplay.routedGeneral linked.parsed linked.decoded
  cases m with
  | plain =>
    have ok := (GoldProtocol.plain call).1
    obtain ⟨c,first,read,_⟩ := GoldLateAgenda.plain_sources (p:=params .plain P) (hist:=[]) ok
    have good := GoldLateRoles.plain_frame ok
    refine ⟨_,good,read,common_distinct good,GoldLateRoles.common good,?_⟩
    change GoldLate.quotientWeight hash fuel v.run.late.transcript = some c at first
    simp only [GoldTyped.late,GoldLateRegistry.plain,first]; rfl
  | padded =>
    have ok := GoldReplay.padded call
    obtain ⟨digest,c,w,bind,_,draw,first,read,_⟩ :=
      GoldLateAgenda.padded_sources (p:=params .padded P) (hist:=[]) ok
    have good := GoldLateRoles.padded_frame ok
    have db : GoldOuterReplay.base hash .padded P source v = digest := by
      simp only [GoldOuterReplay.base,GoldReplay.rotatedHead,bind,Option.getD_some]
    have len : digest.length = 32 := by
      rw [← db,← GoldOuterReplay.paired proper linked.parsed linked.decoded]
      exact (NativeMerkle.digest proper _).property
    simp only [db]
    refine ⟨_,good,read,joined_distinct good (by rfl),?_,?_⟩
    · exact List.forall_mem_append.mpr
        ⟨GoldLateRoles.common good,GoldLateRoles.extra _ (rotated v) len⟩
    · simp only [GoldTyped.late,GoldLateRegistry.padded,bind,draw,first]
      rfl

-- Even the current stream may be replaced arbitrarily. The descriptor
-- does not consult its answer, the candidate file or a later opening.
theorem recovered {d : Descriptor (params m P)}
    (linked : GoldOuterLinks.Linked proper m P source fuel proof v watch hist)
    (access : GoldOrigin.Access hist pre origin)
    (mem : d ∈ GoldTyped.late hash fuel P source v m)
    (depends : ∀ role, parse d.msg = some role →
      Depends watch hist origin (pin role.table))
    (same : Agree alt hash d.msg) :
    recover m P fuel (GoldOrigin.frame m v) v.run.late.sel pre d.msg alt = some d := by
  let t := v.run.late.transcript
  let B := GoldOuterReplay.base hash m P source v
  let msgs := messages B v m
  obtain ⟨ws,good,reads,distinct,typed,descs⟩ := schedule linked
  obtain ⟨folds,path⟩ := fold_shape (params m P) fuel (s:=v.run.late.sel) good
  rw [descs,GoldLateRegistry.requests] at mem
  rcases List.mem_append.mp mem with left|last
  · rcases List.mem_append.mp left with weight|fold
    · obtain ⟨role,parsed,st,can⟩ := typed _ (weight_msg weight)
      have prep := prepare_ok linked access parsed (depends _ parsed) same can
      obtain ⟨prior,earlier,eq⟩ := earlier_weight reads.weights distinct weight same
      simp only [List.nil_append] at eq
      cases role with
      | outside => contradiction
      | fri sc row prior last => cases last <;> contradiction
      | _ =>
        simp only [recover,parsed,Option.bind_eq_bind,Option.bind_some,prep,earlier]
        exact congrArg some eq.symm
    · obtain ⟨prior,root,parsed,eq⟩ := folds _ fold
      simp only [recover,parsed,Option.bind_eq_bind,Option.bind_some,scope,Scope.depth,
        g_ok linked.parsed linked.decoded,shift_ok linked.parsed linked.decoded]
      exact congrArg some eq.symm
  · obtain rfl := List.mem_singleton.mp last
    obtain ⟨prior,parsed,values⟩ := path
    have can : Canonical v.run.pin t (rotationData B v m)
        (.fri (scope v.run.pin t.header t.shift) (row t.claim) prior (.terminal (cell t.terminal))) :=
      ⟨rfl,rfl⟩
    have prep := prepare_ok linked access parsed (depends _ parsed) same can
    have absent : GoldLateAgenda.last v.run.pin t ∉ msgs := by
      intro used
      obtain ⟨role,hit,st,_⟩ := typed _ used
      cases Option.some.inj (hit.symm.trans parsed)
      contradiction
    have got := earlier_all reads.weights absent same
    change earlier alt fuel v.run.late.sel (GoldLateAgenda.last v.run.pin v.run.late.transcript)
      (messages (GoldOuterReplay.base hash m P source v) v m) = some ws at got
    simp only [recover,parsed,Option.bind_eq_bind,Option.bind_some,prep,got,uncell_ok,values]
    rfl

#print axioms recovered
end No.GoldLateRecovery

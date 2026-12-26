import GoldOuterRole
import GoldReplay

/- Recover the public digest chain from a successful verifier replay.
   The selectors identify the same public plan, nonce and early root
   on the path from a paired commitment or a late context. -/
namespace No.GoldOuterReplay
open GoldLink GoldReplay GoldOuterRole GoldProtocol Encoding MerklePrefix
open NativeMerkle (pin Proper digest)
open GoldRequest (active spares)
open GoldRoleSeparation (tag)
open NativeAddress (cell row)
open PaddingMask (Column)

abbrev word (n : Nat) : Block 8 := ⟨little 8 n,little_length ..⟩

-- Keep the whole coordinate list including zero-width entries.
def metadata (m : Mode) (P : Record.Plan) : Bytes :=
  let d := depth P m
  let n := 2^d
  let coords := GoldRequest.coordinates P
  let fields := [m.h P,m.r,total P m,n,4*n,231,8,27,177,512,active P,coords.length]
  let g := PrimeField.val Goldilocks.modulus (Goldilocks.radix (d+1))
  fields.flatMap (little 8) ++ coords.flatMap (fun (i,w) => little 8 i ++ little 8 w) ++
    little 8 g ++ little 8 (2^32-1)

variable {hash : NativeFri.Suite} {fuel : Nat} {source : String} {m : Mode}
    {proof : Bytes} {v : View} {P : Record.Plan}

def publicSource (proper : Proper hash) (src : String) := digest proper src.toUTF8.data.toList
def publicPlan (proper : Proper hash) (P : Record.Plan) :=
  publicSource proper (Compare.render (GoldRequest.ring P))

def selector (proper : Proper hash) (m : Mode) (P : Record.Plan) (src : String)
    (f : Frame) : Role :=
  .selector m (publicSource proper src) (publicPlan proper P) (pin f.nonce)
    (metadata m P) (pin f.early)

def profile (proper : Proper hash) (m : Mode) (P : Record.Plan) (src : String) : Role :=
  .profile m (publicSource proper src) (publicPlan proper P) (word (total P m))

def trace (P : Record.Plan) (v : View) : Role :=
  .trace (pin v.run.pin) (word (active P)) (pin v.frame.late.trace)

def pair (proper : Proper hash) (m : Mode) (P : Record.Plan) (src : String)
    (v : View) : Role :=
  .pair m (digest proper (profile proper m P src).bytes) (digest proper (trace P v).bytes)
    (word (m.h P)) (pin v.frame.late.mask)

private theorem bytes {x : Bytes} (ok : x.length = 32) : (pin x).val = x := by
  simp [pin,ok]

theorem selected (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    (selector proper m P source v.frame).bytes = preimageFor hash m P source v.frame ∧
    digest proper (selector proper m P source v.frame).bytes = pin v.run.pin := by
  obtain ⟨_,_,_,nonce,early,_⟩ := canonical read.1
  have same : (selector proper m P source v.frame).bytes = preimageFor hash m P source v.frame := by
    cases m <;>
      simp only [selector,Role.bytes,Role.kind,Kind.prefix,Role.body,cat,endWith,bytes nonce,
        bytes early,metadata,preimageFor,preimage,List.append_assoc] <;> rfl
  have h := (facts parsed read).1
  refine ⟨same,?_⟩
  rw [same,h]
  exact Subtype.ext (bytes (proper _)).symm

-- All checked wrappers enforce 32-byte BLAKE3 digests.
private def checked (hash : NativeFri.Suite) (x : Bytes) : Option Bytes := do
  let y := hash.b3 x 32
  guard (y.length = 32)
  return y

private theorem got (proper : Proper hash) (x : Bytes) :
    checked hash x = some (digest proper x).val := by
  simp [checked,proper,guard,digest]

def base (hash : NativeFri.Suite) (m : Mode) (P : Record.Plan) (src : String) (v : View) :=
  match m with
  | .plain => v.run.late.transcript.header.table
  | .padded => (rotatedHead hash P src v).table

private def binding (hash : NativeFri.Suite) (m : Mode) (P : Record.Plan) (src : String)
    (v : View) :=
  let f := match m with | .plain => GoldLate.binding | .padded => GoldRotatedLate.binding
  f hash (raw hash src) (compiled hash P) v.run.pin (active P) (m.h P)
    (total P m) v.frame.late

private theorem bound (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    binding hash m P source v = some (base hash m P source v) := by
  have call := routedGeneral parsed read
  cases m with
  | plain => exact (GoldLate.header (plain call).1).2.1
  | padded =>
    obtain ⟨_,_,_,_,ok,_⟩ := GoldRotatedLate.sources (GoldReplay.padded call)
    rw [base,rotatedHead,ok]
    exact ok

private theorem sizes (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    v.run.pin.length = 32 ∧ v.frame.late.trace.length = 32 ∧
    v.frame.late.mask.length = 32 ∧ v.frame.late.initial.length = 32 := by
  obtain ⟨_,_,_,_,_,ht,hm,hi,_⟩ := canonical read.1
  exact ⟨by rw [(facts parsed read).1]; exact proper _,ht,hm,hi⟩

theorem paired (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    (digest proper (pair proper m P source v).bytes).val = base hash m P source v := by
  obtain ⟨ni,nt,nm,_⟩ := sizes proper parsed read
  have h := bound parsed read
  let start := (Kind.profile m).prefix ++ raw hash source ++ compiled hash P ++ little 8 (total P m)
  let second := Kind.trace.prefix ++ v.run.pin ++ little 8 (active P) ++ v.frame.late.trace
  let last := fun a b => (Kind.pair m).prefix ++ a ++ b ++ little 8 (m.h P) ++ v.frame.late.mask
  have call : (do
      let a ← checked hash start
      let b ← checked hash second
      checked hash (last a b)) = some (base hash m P source v) := by
    cases m <;> exact h
  simp only [got proper,Option.bind_eq_bind,Option.bind_some,Option.some.injEq] at call
  rw [← call]
  simp only [pair,profile,trace,Role.bytes,Role.kind,Role.body,cat,word,bytes ni,bytes nt,
    bytes nm,start,second,last,List.append_assoc]
  rfl

def packet (v : View) : Role :=
  .packet (pin v.run.pin) (pin v.frame.late.trace) (pin v.frame.late.mask)
    (pin v.frame.late.initial) v.frame.late.proof

theorem plain_context (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel .plain source proof v) :
    (digest proper (packet v).bytes).val = v.run.late.context := by
  obtain ⟨ni,nt,nm,na⟩ := sizes proper parsed read
  let p := v.frame.late
  let msg := Kind.packet.prefix ++ v.run.pin ++ p.trace ++ p.mask ++ p.initial ++
    little 8 p.proof.length ++ p.proof
  have call : checked hash msg = some v.run.late.context :=
    (GoldLate.sources (GoldProtocol.plain (routedGeneral parsed read)).1).2.1
  rw [got proper,Option.some.injEq] at call
  rw [← call]
  simp only [packet,Role.bytes,Role.kind,Role.body,cat,bytes ni,bytes nt,bytes nm,
    bytes na,msg,p,List.append_assoc]

private theorem three {p : PrimeField.Modulus} (r : Column → PrimeField.Residue p) :
    (GoldRotatedLate.threeBytes r).length = 96 := by
  change ([r .x,r .y,r .z].flatMap cell).length = 96
  simp [cell,little_length]

def columns (hash : NativeFri.Suite) (P : Record.Plan) (src : String) (v : View) : Role :=
  let t := v.run.late.transcript
  .columns (pin (base hash .padded P src v)) ⟨cell t.outside ++ cell (rotated v).scale ++
    row t.claim ++ GoldRotatedLate.threeBytes (rotated v).values,
    by simp [cell,little_length,NativeAddress.row_length,three]⟩

def layers {p : PrimeField.Modulus} (t : NativeFri.Transcript p) :=
  (t.roots.zip t.betas).flatMap fun z => z.1 ++ cell z.2

def draw (v : View) : Role :=
  let t := v.run.late.transcript
  .draw (pin v.run.pin) ⟨little 32 v.run.late.sel.field.q ++ cell t.shift ++
    little 8 t.header.size ++ little 8 512,by simp [cell,little_length]⟩
    (pin t.header.table) ⟨row t.claim,NativeAddress.row_length _⟩ (layers t)
    ⟨cell t.terminal,little_length ..⟩

def context (P : Record.Plan) (v : View) (d : Pin) : Role :=
  let t := v.run.late.transcript
  let a := active P
  let h := spares P
  let fields := [a,h,GoldRequest.scalarBytes P,a+h,2^depth P .padded].flatMap (little 8)
  let replies := [Column.x,.y,.z].flatMap fun j => little 32 (v.spec.reply j)
  .context (pin v.run.pin) ⟨fields ++ little 32 v.run.late.sel.field.q ++ cell t.outside ++
      cell (rotated v).scale,by simp [fields,cell,little_length]⟩
    (pin v.frame.late.trace) (pin v.frame.late.mask) (pin v.frame.late.initial)
    (GoldRotatedLate.nativePrefix t (rotated v).values)
    ⟨replies,by simp [replies,little_length]⟩ d

private theorem widths {n : Nat} {b tail : Bytes} {roots : List Bytes}
    (ok : BatchBytes.many BatchBytes.block n b = some (roots,tail)) :
    ∀ r ∈ roots, r.length = 32 := by
  induction n generalizing b tail roots with
  | zero => cases ok; simp
  | succ n ih =>
    obtain ⟨⟨_,_⟩,one,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,rest,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    exact List.forall_mem_cons.mpr ⟨(BatchBytes.block_iff.mp one).1,ih rest⟩

private theorem layer_count {p : PrimeField.Modulus} (t : NativeFri.Transcript p)
    (ok : ∀ r ∈ t.roots, r.length = 32) : (layers t).length % 64 = 0 := by
  have count (xs : List (Bytes × PrimeField.Residue p)) (all : ∀ z ∈ xs, z.1.length = 32) :
      (xs.flatMap fun z => z.1 ++ cell z.2).length = xs.length * 64 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨a,b⟩ := List.forall_mem_cons.mp all
      rw [List.flatMap_cons,List.length_append,List.length_append,a,ih b]
      simp only [cell,little_length,List.length_cons]; omega
  rw [layers,count _ (fun _ h => ok _ (List.of_mem_zip h).1)]
  simp

theorem rotated_columns (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel .padded source proof v) :
    (digest proper (columns hash P source v).bytes).val = v.run.late.transcript.header.table ∧
    (draw v).Valid := by
  obtain ⟨_,_,_,table,bind,ok⟩ := GoldRotatedLate.sources (GoldReplay.padded (routedGeneral parsed read))
  have same := Option.some.inj (bind.symm.trans (bound parsed read))
  subst table
  obtain ⟨head,_⟩ := GoldRotatedLate.derived ok
  obtain ⟨_,selected,_,_,_,_,_,_,_,_,_,_,many,roots,_⟩ := GoldRotatedLate.native_transcript ok
  constructor
  · have len : (base hash .padded P source v).length = 32 := by
      rw [← paired proper parsed read]
      exact proper _
    simp only [columns,Role.bytes,Role.body,Role.kind,cat,bytes len]
    unfold GoldRotatedLate.Result.scale
    change v.run.late.transcript.header.size = _ at head
    simp only [rotated,GoldRotatedLate.Result.late,head,List.append_assoc]
    simpa only [GoldRotatedLate.message,List.append_assoc] using selected
  · apply layer_count
    change v.run.late.transcript.roots = _ at roots
    rw [roots]
    exact List.forall_mem_cons.mpr ⟨(sizes proper parsed read).2.2.2,widths many⟩

private theorem fold {p : PrimeField.Modulus} (xs : List (Bytes × PrimeField.Residue p))
    (seed : Bytes) :
    xs.foldl (fun acc z => acc ++ z.1 ++ cell z.2) seed =
      seed ++ xs.flatMap (fun z => z.1 ++ cell z.2) := by
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,List.flatMap_cons]; simp only [List.append_assoc]

theorem draw_bytes (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel .padded source proof v) :
    (draw v).bytes =
      GoldRotatedLate.drawMessage v.run.pin v.run.late.transcript ++ tag "No/gold/late-draw/v3" := by
  have len : v.run.late.transcript.header.table.length = 32 := by
    rw [← (rotated_columns proper parsed read).1]
    exact proper _
  let t := v.run.late.transcript
  have eq : GoldRotatedLate.drawMessage v.run.pin t =
      NativeFri.start _ v.run.pin t.header t.shift t.claim ++ layers t ++ cell t.terminal :=
    congrArg (· ++ cell t.terminal) (fold (t.roots.zip t.betas) _)
  rw [eq]
  simp only [draw,Role.bytes,Role.kind,Role.body,cat,endWith,bytes len,
    bytes (sizes proper parsed read).1,NativeFri.start,List.append_assoc,t]
  rfl

theorem padded_context (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel .padded source proof v) :
    (digest proper (context P v (digest proper (draw v).bytes)).bytes).val =
      v.run.late.context := by
  obtain ⟨ni,nt,nm,na⟩ := sizes proper parsed read
  have call := routedGeneral parsed read
  have checkedLate := GoldReplay.padded call
  obtain ⟨values,_,has⟩ := GoldProtocol.padded call
  have request := read.2.2.2.1
  have plan := Option.some.inj ((GoldProtocol.linkedMember read.2.1).1.symm.trans parsed)
  unfold GoldVerifier.request at request
  rw [show v.run.values = _ from has,plan] at request
  have ctx := (GoldRotatedLate.pinned checkedLate).2
  obtain ⟨spec,exactSpec,ctx⟩ := Option.bind_eq_some_iff.mp ctx
  rw [rotated,show v.run.values = _ from has] at exactSpec
  obtain rfl : spec = v.spec := Option.some.inj (exactSpec.symm.trans request)
  obtain ⟨d,hd,ctx⟩ := Option.bind_eq_some_iff.mp ctx
  have ok : checked hash (GoldRotatedLate.drawMessage v.run.pin v.run.late.transcript ++
      tag "No/gold/late-draw/v3") = some d := hd
  rw [← draw_bytes proper parsed read,got proper,Option.some.injEq] at ok
  subst d
  obtain ⟨_,_,ctx⟩ := Option.bind_eq_some_iff.mp ctx
  have same := Option.some.inj ctx
  change _ = v.run.late.context at same
  rw [← same]
  simp only [context,Role.bytes,Role.kind,Role.body,cat,endWith,bytes ni,bytes nt,bytes nm,
    bytes na,List.append_assoc]
  rfl

def last (proper : Proper hash) (m : Mode) (P : Record.Plan) (v : View) : Role :=
  match m with
  | .plain => packet v
  | .padded => context P v (digest proper (draw v).bytes)

theorem late_context (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    (digest proper (last proper m P v).bytes).val = v.run.late.context := by
  cases m
  · exact plain_context proper parsed read
  · exact padded_context proper parsed read

-- These are the wrappers required for the public commitments. The
-- source and compiled plan digests are public inputs to this list.
def calls (proper : Proper hash) (m : Mode) (P : Record.Plan) (src : String) (v : View) :=
  [selector proper m P src v.frame,profile proper m P src,trace P v,pair proper m P src v,
    last proper m P v] ++ match m with
    | .plain => []
    | .padded => [columns hash P src v,draw v]

def events (proper : Proper hash) (m : Mode) (P : Record.Plan) (src : String) (v : View) :=
  (calls proper m P src v).map fun r => Event.digest r.bytes (digest proper r.bytes)

theorem count (proper : Proper hash) (m : Mode) (P : Record.Plan) (src : String) (v : View) :
    (events proper m P src v).length = (match m with | .plain => 5 | .padded => 7) := by
  cases m <;> rfl

theorem valid (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    ∀ r ∈ calls proper m P source v, r.Valid := by
  cases m with
  | plain =>
    simp [calls,selector,profile,trace,pair,last,packet,Role.Valid]
  | padded =>
    have h := (rotated_columns proper parsed read).2
    simp [calls,selector,profile,trace,pair,last,context,columns,Role.Valid]
    exact h

theorem issued (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v)
    {msg : Bytes} {key : Pin} (hit : Event.digest msg key ∈ events proper m P source v) :
    GoldRoleSeparation.Issued .outer msg ∧ digest proper msg = key ∧
    ∃ r ∈ calls proper m P source v, GoldOuterRole.read msg = some r := by
  obtain ⟨r,member,eq⟩ := List.mem_map.mp hit
  cases eq
  have ok := valid proper parsed read r member
  exact ⟨GoldOuterRole.issued ok,rfl,r,member,read_iff.mpr ⟨ok,rfl⟩⟩

#print axioms selected
#print axioms paired
#print axioms plain_context
#print axioms rotated_columns
#print axioms draw_bytes
#print axioms padded_context
#print axioms late_context
#print axioms issued
end No.GoldOuterReplay

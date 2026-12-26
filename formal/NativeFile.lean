import NativeBatchCalls
import NativeOwnership

/- A single dependency-carrying file program. All hash operations,
   including rejected sampler prefixes, use NativeCalls.Program.
   The byte readers, integer checks and arithmetic verdict are shared. -/
namespace No.NativeFile
open Encoding NativeFri NativeBatchCalls NativeCalls
open NativeProjection (Selection link parseInput)
open NativeRetry (Attempt)
open ResidualSweep (Mode)

def blake (msg : Bytes) : Program Bytes := .ask ⟨.blake,msg,32⟩ .done

def finish (file : Attempt) (m : Mode) (p : Record.Plan) (bytes : Bytes)
    (s : Selection) : Program Bool :=
  (transcript file.fuel s.passed file.pin file.statement file.proof).run >>= fun response =>
    match response with
    | .error _ => .done false
    | .ok t => chain (authenticate s.passed file.pin t file.proof) fun _ =>
        .done (link s m p bytes t)

def pinned (file : Attempt) (m : Mode) (p : Record.Plan) (bytes : Bytes) : Program Bool :=
  blake bytes >>= fun root =>
    if root = file.pin then
      selector file.pin >>= fun response =>
        match response with
        | none => .done false
        | some s => finish file m p bytes s
    else .done false

def prepare (file : Attempt) (m : Mode) (p : Record.Plan) (input : PreparedProjection.Input)
    (digest : Bytes) : Program Bool :=
  if digest.length = 32 ∧ file.nonce.length = 32 ∧ file.pin.length = 32 then
    match PreparedProjection.preimage m p digest file.nonce (fun _ => true) input with
    | none => .done false
    | some bytes => pinned file m p bytes
  else .done false

def program (source : String) (m : Mode) (file : Attempt) : Program Bool :=
  match TextRecord.decodePlan source, parseInput file.opening with
  | some p, some input =>
    blake source.toUTF8.data.toList >>= prepare file m p input
  | _,_ => .done false

def collect (hash : Suite) (source : String) (m : Mode) (file : Attempt) :=
  (program source m file).run hash

variable {hash : Suite} {source : String} {m : Mode} {p : Record.Plan} {file : Attempt}

private theorem preimage (p : Record.Plan) (input : PreparedProjection.Input)
    (d nonce : Bytes) (test : Bytes → Bool) :
    PreparedProjection.preimage m p d nonce test input =
      (PreparedProjection.preimage m p d nonce (fun _ => true) input).filter test := by
  have step (xs : Option (List Nat)) :
      (do
        let ys ← xs
        let bs := message (p.width/16) d nonce ys
        guard (test bs)
        return bs) =
      (do
        let ys ← xs
        let bs := message (p.width/16) d nonce ys
        guard (true : Bool)
        return bs : Option Bytes).filter test := by
    cases xs with
    | none => rfl
    | some ys =>
      cases eq : test (message (p.width/16) d nonce ys) <;> simp [guard,eq,Option.filter] <;> rfl
  unfold PreparedProjection.preimage
  split
  · rfl
  · exact step _

private theorem end_eq (valid : NativeMerkle.Proper hash) (s : Selection)
    (bytes : Bytes) : (finish file m p bytes s).value hash =
      (readChecked hash file.fuel s.passed file.pin file.statement file.proof).any
        (link s m p bytes) := by
  rw [finish,Program.value_bind]
  have same := derive_eq hash file.fuel s.passed file.pin file.statement file.proof
  change (transcript ..).run.value hash = _ at same
  rw [same,readChecked,status]
  cases d : NativeFri.derive hash file.fuel s.passed file.pin file.statement file.proof with
  | error => rfl
  | ok t =>
    dsimp only
    rw [chain,Program.value_bind,(authenticate_spec (hist:=[]) valid d).value]
    split <;> rfl

private theorem pinned_eq (valid : NativeMerkle.Proper hash) (bytes : Bytes) :
    (pinned file m p bytes).value hash =
      (NativeProjection.pinned hash file.pin bytes &&
        (NativeProjection.select hash file.pin).any (fun s =>
          (readChecked hash file.fuel s.passed file.pin file.statement file.proof).any
            (link s m p bytes))) := by
  rw [pinned,Program.value_bind,NativeProjection.pinned]
  change Program.value hash (if hash.b3 bytes 32 = file.pin then _ else _) = _
  split
  · rename_i eq
    rw [Program.value_bind,decide_eq_true eq,Bool.true_and]
    have same := select_eq hash file.pin
    change (selector _).value hash = _ at same
    rw [same]
    cases NativeProjection.select hash file.pin with
    | none => rfl
    | some => exact end_eq valid _ _
  · rename_i ne
    rw [decide_eq_false ne]
    rfl

/-- Erasure requires the Merkle digest interface's output width only.
    No parse, success or verifier verdict is a premise. -/
theorem erase (valid : NativeMerkle.Proper hash) (source : String) (m : Mode) (file : Attempt) :
    (collect hash source m file).2 =
      NativeProjection.verify hash file.fuel source file.opening file.nonce file.pin m
        file.statement file.proof := by
  change (program ..).value hash = _
  rw [program,NativeProjection.verify,NativeProjection.run]
  cases TextRecord.decodePlan source with
  | none => rfl
  | some p =>
    cases parseInput file.opening with
    | none => rfl
    | some input =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [Program.value_bind,prepare]
      let d := NativeProjection.digest hash source
      have plan : (blake source.toUTF8.data.toList).value hash = d := rfl
      rw [plan]
      split
      · rename_i good
        unfold d at good ⊢
        rw [guard,if_pos good,preimage _ _ _ _ (NativeProjection.pinned hash file.pin)]
        cases PreparedProjection.preimage m p (NativeProjection.digest hash source)
            file.nonce (fun _ => true) input with
        | none => rfl
        | some bytes =>
          simp only [pinned_eq valid,Option.filter]
          cases NativeProjection.pinned hash file.pin bytes
          · rfl
          cases NativeProjection.select hash file.pin with
          | none => rfl
          | some s =>
            simp only [Option.any,Bool.true_and,pure,Option.bind_some,if_true]
            cases readChecked hash file.fuel s.passed file.pin file.statement file.proof with
            | none => rfl
            | some t =>
              cases eq : link s m p bytes t <;>
                simp [guard,eq] <;> rfl
      · rename_i bad
        unfold d at bad
        simp [guard,bad] <;> rfl

variable {input : PreparedProjection.Input} {r : WireOpening.Bounded p}
  {s : Selection} {t : Transcript s.field}

private theorem trace
    (parsed : TextRecord.decodePlan source = some p) (opened : parseInput file.opening = some input)
    (d : r.planHash = NativeProjection.digest hash source) (nonce : r.nonce = file.nonce)
    (width : file.pin.length = 32) (valid : input.Valid m r)
    (active : (ForwardSweep.active .expanded p).isEmpty = false)
    (sealEq : hash.b3 r.bytes 32 = file.pin) (selected : NativeProjection.select hash file.pin = some s)
    (read : readChecked hash file.fuel s.passed file.pin file.statement file.proof = some t) :
    (collect hash source m file).1 =
      ⟨⟨.blake,source.toUTF8.data.toList,32⟩,r.planHash⟩::
      ⟨⟨.blake,r.bytes,32⟩,file.pin⟩::
      ((NativeCalls.select hash file.pin).1 ++
        ((NativeCalls.derive hash file.fuel s.passed file.pin file.statement file.proof).1 ++
          ((authenticate s.passed file.pin t file.proof).run hash).1)) := by
  have prepared := (PreparedProjection.preimage_iff (m:=m) (pin:=fun _ => true)
    (input:=input) (bytes:=r.bytes) parsed r.hashSize r.nonceSize).mpr
      ⟨active,r,rfl,rfl,valid,rfl,rfl⟩
  have firstRead : ((blake source.toUTF8.data.toList).run hash).2 = r.planHash := d.symm
  have root : ((blake r.bytes).run hash).2 = file.pin := sealEq
  have field : ((selector file.pin).run hash).2 = some s :=
    (select_eq ..).trans selected
  have sourceRead : ((transcript file.fuel s.passed file.pin file.statement file.proof).run.run hash).2 =
      .ok t := (derive_eq ..).trans (checked_iff.mp read).1
  rw [collect,program,parsed,opened,Program.run_bind,firstRead,prepare]
  rw [← nonce,if_pos ⟨r.hashSize,r.nonceSize,width⟩,prepared]
  dsimp only
  rw [pinned,Program.run_bind,root,if_pos rfl,Program.run_bind,field]
  dsimp only
  rw [finish,Program.run_bind,sourceRead]
  dsimp only
  rw [chain,Program.run_bind]
  have no : ∀ v : Bool,
      (Program.run hash (if v then .done (link s m p r.bytes t) else .done false)).1 = [] :=
    fun v => by cases v <;> rfl
  rw [no,List.append_nil]
  rw [d,← sealEq]
  rfl

open NativeJoint (Journal Answer Readable Consistent raw tree)
variable {j : Journal} {es : List Entry}

def Served (j : Journal) (es : List Entry) :=
  ∀ e ∈ es, Answer j e.query.engine e.query.input e.query.width e.reply ∧
    Readable j e.query.engine e.query.input

theorem Served.read {alg msg n} (present : Served j es) (hit : Asked es alg msg n) :
    Readable j alg msg := by
  obtain ⟨e,mem,eq⟩ := hit
  have ready := (present e mem).2
  rw [eq] at ready
  exact ready

theorem Served.includes (served : Served j es) (sync : Consistent hash j) :
    Includes (tree j) es := by
  intro msg d mem
  obtain ⟨ans,lookup⟩ := served _ mem
  obtain ⟨out,hit⟩ := lookup
  change (PriorFixation.Query.digest msg,out) ∈ raw j at hit
  have rawCall : NativeJoint.Action.digest msg out ∈ j := by
    clear ans sync mem served
    induction j with
    | nil => contradiction
    | cons e j ih =>
      cases e <;> simp [raw] at hit ⊢ <;> grind
  have actual : hash.b3 msg 32 = out.val := sync.replies _ rawCall
  have same : hash.b3 msg 32 = d.val := sync.answer ans
  rw [show d = out from Subtype.ext (same.symm.trans actual)]
  exact (NativeJoint.shared j msg out).mp hit

theorem Served.grouped (served : Served j es) (sync : Consistent hash j)
    (complete : NativeOwnership.Complete j) {n : Nat} (size : NativeOwnership.Size n) :
    GroupedAt (NativeJoint.groups j) es n := by
  intro sc c prior z len width valid asked
  let addr := NativeAddress.Address.fri sc c prior z
  have admitted : NativeOwnership.Admitted addr := ⟨valid,by change NativeOwnership.Size sc.size; rw [width]; exact size⟩
  obtain ⟨e,mem,eq⟩ := (complete addr admitted).mp (served.read asked)
  have same := (NativeAddress.key_eq admitted.1 (sync.order.valid _ mem)).mp eq
  refine ⟨e,mem,?_⟩
  have ident : e.addr = addr := by
    change addr = e.addr.group at same
    generalize e.addr = other at *
    cases other <;> simp [addr,NativeAddress.Address.group] at same ⊢
    grind
  exact congrArg NativeAddress.Address.bytes ident

def Authorized (j : Journal) (es : List Entry) :=
  ∀ n, NativeOwnership.Size n → GroupedAt (NativeJoint.groups j) es n

theorem Authorized.sub {small : List Entry} (guarded : Authorized j es) (sub : small ⊆ es) :
    Authorized j small := by
  rintro n size sc c ps z len width valid ⟨e,mem,eq⟩
  exact guarded n size sc c ps z len width valid ⟨e,sub mem,eq⟩

theorem Served.logs {j : Journal} (sync : Consistent hash j)
    (valid : NativeMerkle.Proper hash)
    (read : readChecked hash file.fuel s.passed file.pin file.statement file.proof = some t)
    (guarded : Authorized j (NativeCalls.derive hash file.fuel s.passed file.pin file.statement file.proof).1)
    (rest : Served j ((NativeCalls.derive hash file.fuel s.passed file.pin file.statement file.proof).1 ++
      ((authenticate s.passed file.pin t file.proof).run hash).1)) :
    NativeMerkle.Logged (passed:=s.passed) valid (tree j) t file.pin file.proof ∧
    NativeExposure.FoldReads (NativeJoint.groups j)
      (NativeAddress.scope file.pin t.header t.shift) (NativeAddress.row t.claim) [] t.roots t.betas ∧
    NativeExposure.Issued (NativeJoint.groups j) (NativeAddress.paths file.pin t).bytes := by
  obtain ⟨derived,verified⟩ := checked_iff.mp read
  obtain ⟨_,header,_⟩ := sources derived
  have issued := guarded _ (NativeOwnership.parsed_size header)
  obtain ⟨e,mem,_,decl,roots⟩ := NativeCalls.declarations_at read sync.order issued
  obtain ⟨_,later,eq⟩ := sync.order.roots e mem
  have earlier : Roots (tree j) t := by
    rw [eq]
    exact ⟨List.mem_append_right _ decl,fun _ h => List.mem_append_right _ (roots _ h)⟩
  have seen := Served.includes (fun _ h => rest _ (List.mem_append_right _ h)) sync
  exact ⟨(authenticate_spec valid derived).reads verified seen earlier,
    NativeCalls.groups_at read issued⟩

private theorem bytes_eq {u : WireOpening.Bounded p}
    (plan : r.planHash = u.planHash) (nonce : r.nonce = u.nonce)
    (same : r.inputs = u.inputs) : r.bytes = u.bytes := by
  have cells := Option.some.inj (r.ready.symm.trans (same.symm ▸ u.ready))
  have limbs : r.limbs = u.limbs := by have := r.width; have := u.width; omega
  rw [WireOpening.Bounded.bytes,WireOpening.Bounded.bytes,plan,nonce,limbs,cells]

-- Accepted files supply both projections. In particular no Merkle
-- logging condition or semantic cache hit is an input to the proof.
theorem coverageAt (parsed : TextRecord.decodePlan source = some p)
    (valid : NativeMerkle.Proper hash)
    (sync : Consistent hash j)
    (guarded : Authorized j (collect hash source m file).1)
    (served : Served j (collect hash source m file).1)
    (accepted : (collect hash source m file).2 = true) :
    NativePrior.Reads source p file hash (raw j) ∧
    NativeExposure.Reads valid file.fuel (tree j) (NativeJoint.groups j) file := by
  rw [erase valid] at accepted
  obtain ⟨p',input,r,s,t,declared,opened,d,nonce,widths,width,pin,selected,_,read,ready,_⟩ :=
    NativeProjection.accepted accepted
  obtain rfl := Option.some.inj (declared.symm.trans parsed)
  have nonempty := ((PreparedProjection.prepare_iff declared r.hashSize
    (by rw [← nonce]; exact r.nonceSize)).mp ready).1
  rw [trace declared opened d nonce width widths nonempty pin selected read] at served guarded
  unfold Served at served
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_append] at served
  obtain ⟨_,sealRead,selCalls,rest⟩ := served
  constructor
  · intro u choice len op hashEq salt _ chosen
    obtain rfl := Option.some.inj (selected.symm.trans chosen)
    obtain rfl := Option.some.inj (opened.symm.trans op)
    have eq := bytes_eq (r:=r) (u:=u) (d.trans hashEq.symm) (nonce.trans salt.symm) widths.1.symm
    refine ⟨by rw [← eq]; exact sealRead.2,?_⟩
    intro i le
    exact Served.read selCalls (counters (root:=⟨file.pin,len⟩) selected i le) _ _ rfl
  · refine ⟨rfl,?_⟩
    intro other transcript' same hit
    obtain rfl := Option.some.inj (selected.symm.trans same)
    obtain rfl := Option.some.inj (read.symm.trans hit)
    apply Served.logs sync valid read _ rest
    exact guarded.sub (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_append_left _ h))))

theorem coverage (parsed : TextRecord.decodePlan source = some p)
    (valid : NativeMerkle.Proper hash)
    (sync : Consistent hash j) (complete : NativeOwnership.Complete j)
    (served : Served j (collect hash source m file).1)
    (accepted : (collect hash source m file).2 = true) :
    NativePrior.Reads source p file hash (raw j) ∧
    NativeExposure.Reads valid file.fuel (tree j) (NativeJoint.groups j) file :=
  coverageAt parsed valid sync (fun _ => served.grouped sync complete) served accepted

#print axioms erase
#print axioms Served.logs
#print axioms coverage
end No.NativeFile

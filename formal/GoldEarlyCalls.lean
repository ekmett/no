import GoldMix
import NativeCalls

/- Chronological byte requests of the early verifier. Run the ordinary
   parsers, column evaluator and Merkle program, including rejected
   prefixes. The returned packet retains its existing digest histories. -/
namespace No.GoldEarlyCalls
open Encoding NativeCalls MerklePrefix Merkle.Batch
open GoldCubic (E)
open GoldMerkle (cubic)

variable {A B : Type} {hash : NativeFri.Suite}

private abbrev Job := OptionT Program

private def eval (hash : NativeFri.Suite) (p : Job A) := p.run.value hash

private def take (r : Option A) : Job A := OptionT.mk (.done r)

private def ask (msg : Bytes) (n : Nat) : Job Bytes :=
  OptionT.mk (.ask ⟨.blake,msg,n⟩ fun b => .done (some b))

@[simp] private theorem eval_bind (p : Job A) (k : A → Job B) :
    eval hash (p >>= k) = (eval hash p >>= fun a => eval hash (k a)) := by
  change (p.run >>= _).value hash = _
  rw [Program.value_bind]
  unfold eval
  cases p.run.value hash <;> rfl

@[simp] private theorem eval_pure (a : A) : eval hash (pure a) = some a := rfl
@[simp] private theorem eval_ask (b : Bytes) (n : Nat) : eval hash (ask b n) = some (hash.b3 b n) := rfl
@[simp] private theorem eval_take (o : Option A) : eval hash (take o) = o := rfl

-- This lift also returns the original Merkle events. Only the outer
-- journal stores the unmodified replies at their exact requested widths.
private def journal : MerkleCalls.Program A → Program (History × A)
  | .done x => .done ([],x)
  | .ask msg next => .ask ⟨.blake,msg,32⟩ fun bytes => do
    let d := NativeMerkle.pin bytes
    let (calls,x) ← journal (next d)
    return (.digest msg d :: calls,x)

private def digest (hash : NativeFri.Suite) (b : Bytes) :=
  NativeMerkle.pin (hash.b3 b 32)

private theorem journal_ok (p : MerkleCalls.Program A) :
    (journal p).value hash = p.run (digest hash) ∧
    ((journal p).run hash).1.length = (p.run (digest hash)).1.length := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | ask msg next ih =>
    let d := digest hash msg
    let k := fun r : History × A => (pure (.digest msg d :: r.1,r.2) : Program _)
    constructor
    · change (journal (next d) >>= k).value hash = _
      rw [Program.value_bind,(ih d).1]
      rfl
    · change (List.length ((journal (next d) >>= k).run hash).1) + 1 = _
      rw [Program.run_bind,List.length_append,(ih d).2]
      rfl

private def batch (reader : BatchBytes.Reader A) (schema : Schema A)
    (root : Pin) (ids : List Nat) (input : Bytes) (forget : CheckedPaths.Rows A → CheckedPaths.Rows B) :
    Job (GoldTables.Opening B × Bytes) :=
  match BatchBytes.readBatch reader schema.height ids input with
  | none => take none
  | some (p,rest) => OptionT.mk do
    let (calls,result) ← journal (MerkleCalls.program schema .raw ids p)
    if result = some root.val then
      return some (⟨calls,forget (p.index ids)⟩,rest)
    else return none

private theorem batch_eq (reader : BatchBytes.Reader A) (schema : Schema A)
    (root : Pin) (ids : List Nat) (input : Bytes) (forget : CheckedPaths.Rows A → CheckedPaths.Rows B) :
    eval hash (batch reader schema root ids input forget) =
      let (calls,result) := MerkleCalls.receive reader schema (digest hash) root ids input
      result.map fun (rows,rest) => (GoldTables.Opening.mk calls (forget rows),rest) := by
  rw [batch,MerkleCalls.receive]
  cases h : BatchBytes.readBatch reader schema.height ids input with
  | none => rfl
  | some b =>
    obtain ⟨p,tail⟩ := b
    simp only [eval,OptionT.run,OptionT.mk,Program.value_bind,(journal_ok _).1,MerkleCalls.collect]
    split <;> rfl

private def table (nonce : Option Bytes) (tree : SaltedMerkle.Tree) (c : GoldMerkle.Code A)
    (k : Nat) (root : Pin) (ids : List Nat) (input : Bytes) :
    Job (GoldTables.Opening A × Bytes) :=
  if fit : k+2 ≤ 32 then
    let f := c.format (k+2) fit
    match nonce with
    | none => batch c.read f.schema root ids input id
    | some n =>
      if n.length = 32 then
        batch (SaltedMerkle.read c.read) (SaltedMerkle.format n tree f) root ids input
          SaltedMerkle.project
      else take none
  else take none

private theorem table_eq (nonce : Option Bytes) (tree : SaltedMerkle.Tree)
    (c : GoldMerkle.Code A) (k : Nat) (root : Pin) (ids : List Nat) (input : Bytes) :
    eval hash (table nonce tree c k root ids input) =
      GoldTables.table hash.b3 nonce tree c k root ids input := by
  unfold table GoldTables.table
  split
  · rename_i fit
    cases nonce with
      | none =>
        simp only [batch_eq,SaltedMerkle.receive]
        unfold digest
        cases (MerkleCalls.receive c.read (c.format (k+2) fit).schema
          (fun m => NativeMerkle.pin (hash.b3 m 32)) root ids input).2 <;> rfl
      | some n =>
        simp only [SaltedMerkle.receive]
        split
        · simp only [batch_eq]
          unfold digest
          cases (MerkleCalls.receive (SaltedMerkle.read c.read)
            (SaltedMerkle.format n tree (c.format (k+2) fit))
            (fun m => NativeMerkle.pin (hash.b3 m 32)) root ids input).2 <;> rfl
        · rfl
  · rfl

private def blind (nonce : Option Bytes) (k : Nat) (mask : Option Pin)
    (ids : List Nat) (input : Bytes) : Job (GoldTables.Opening E × Bytes) :=
  match mask with
  | none => pure (⟨[],[]⟩,input)
  | some root => table nonce .mask cubic k root ids input

private theorem blind_eq (nonce : Option Bytes) (k : Nat) (mask : Option Pin)
    (ids : List Nat) (input : Bytes) :
    eval hash (blind nonce k mask ids input) =
      GoldTables.blind hash.b3 nonce k mask ids input := by
  cases mask
  · rfl
  · exact table_eq ..

private def rounds : Nat → Bytes → Bytes → Job (List GoldFri.Layer × Bytes × Bytes)
  | 0,state,b => pure ([],state,b)
  | k+1,state,b => do
    let (root,tail) ← take (BatchBytes.block b)
    let msg := state ++ root
    let stream ← ask msg (8*256)
    take (guard (stream.length = 8*256))
    let beta ← take (GoldSampler.challenge stream)
    let (rest,final,more) ← rounds k (msg ++ cubic.emit beta) tail
    return ((NativeMerkle.pin root,beta)::rest,final,more)

private theorem rounds_eq (k : Nat) (state b : Bytes) :
    eval hash (rounds k state b) = GoldFri.rounds hash.b3 k state b := by
  induction k generalizing state b with
  | zero => rfl
  | succ k ih =>
    rw [rounds,GoldFri.rounds]
    simp only [eval_bind,eval_take,eval_ask,eval_pure,Option.bind_eq_bind,Option.bind_some,ih]
    rfl

private def header (n : Nat) (context proof : Bytes) : Job (GoldFri.Header × Bytes) := do
  let d := n.log2+1
  take (guard (context.length = 32 ∧ 256 ≤ n ∧ n ≤ 2^30 ∧ 2^n.log2 = n))
  let (roots,state,more) ← rounds d (GoldFri.start context n d) proof
  let (terminal,rest) ← take (cubic.read more)
  let raw ← ask (state ++ cubic.emit terminal) (512*4)
  let words ← take (BatchBytes.exactRead (BatchBytes.many NativeFri.words 512) raw)
  return (⟨roots,terminal,CheckedPaths.picked d words⟩,rest)

private theorem header_eq (n : Nat) (context proof : Bytes) :
    eval hash (header n context proof) = GoldFri.prefixOf hash.b3 n context proof := by
  simp only [header,GoldFri.prefixOf,eval_bind,eval_take,eval_ask,eval_pure,
    Option.bind_eq_bind,Option.bind_some,rounds_eq]
  rfl

-- FRI trees are always unsalted. A missing nonce selects the ordinary
-- row codec regardless of the purpose used for protected tables.
private def batches (ids : List Nat) (terminal : E) :
    List GoldFri.Layer → Bytes → Job GoldFri.Read
  | [],b => pure ⟨[],.last terminal,b⟩
  | (root,beta)::tail,b => do
    let (cell,more) ← table none .mask cubic tail.length root (paired (tail.length+1) ids) b
    let rest ← batches ids terminal tail more
    return ⟨rest.calls ++ cell.calls,.step cell.rows beta rest.opened,rest.rest⟩

private theorem batches_eq (ids : List Nat) (terminal : E) (ls : List GoldFri.Layer)
    (b : Bytes) : eval hash (batches ids terminal ls b) =
      GoldFri.batches (digest hash) ids terminal ls b := by
  induction ls generalizing b with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨root,beta⟩ := pair
    rw [batches,GoldFri.batches]
    simp only [eval_bind,table_eq,GoldTables.table,SaltedMerkle.receive,eval_pure,ih,
      GoldMerkle.receive,show cubic.width ≠ 0 by decide,if_false]
    split
    · rename_i fit
      unfold digest
      cases (MerkleCalls.receive cubic.read (cubic.format (tail.length+2) fit).schema
        (fun m => NativeMerkle.pin (hash.b3 m 32)) root (paired (tail.length+1) ids) b).2 <;> rfl
    · rfl

private def fri (n : Nat) (context proof : Bytes) : Job (GoldFri.Packet × Bytes) := do
  let (hdr,body) ← header n context proof
  let d := n.log2+1
  let r ← batches hdr.draws hdr.terminal hdr.commitments body
  take (guard (hdr.commitments.length = d ∧ hdr.draws.length = 512 ∧
    (∀ i ∈ hdr.draws, i < 2^d) ∧ CheckedPaths.depth r.opened = d))
  take (guard (CheckedPaths.layers hdr.draws (GoldFri.generator d) GoldFri.shift r.opened))
  return (⟨hdr,r.calls,r.opened⟩,r.rest)

private theorem fri_eq (n : Nat) (context proof : Bytes) :
    eval hash (fri n context proof) = GoldFri.readChecked hash.b3 n context proof := by
  simp only [fri,eval_bind,eval_take,eval_pure,header_eq,batches_eq,GoldFri.readChecked,GoldFri.replay]
  rfl

private def tables (n : Nat) (context : Bytes) (r : GoldTables.Roots)
    (proof : Bytes) : Job GoldTables.Packet := do
  let (packet,rest) ← fri n context proof
  let k := n.log2
  let ids := GoldMerkle.indices k packet.draws
  let (first,rest) ← table r.saltNonce .bits GoldMerkle.early k r.first ids rest
  let (last,rest) ← table r.saltNonce .helper GoldMerkle.late k r.last ids rest
  let (mask,rest) ← blind r.saltNonce k r.mask (paired (k+1) packet.draws) rest
  take (guard (rest.isEmpty && r.mask.isSome == r.saltNonce.isSome))
  return ⟨packet,first,last,mask⟩

private theorem tables_eq (n : Nat) (context : Bytes) (r : GoldTables.Roots) (proof : Bytes) :
    eval hash (tables n context r proof) =
      GoldTables.readChecked hash.b3 n context r proof := by
  simp only [tables,eval_bind,eval_take,eval_pure,fri_eq,table_eq,blind_eq,GoldTables.readChecked]
  rfl

private def prepare (reserve : Nat) (s : GoldMix.Spec) (late : Bytes) (r : GoldTables.Roots) :
    Job (Bytes × GoldTables.Mix) := do
  take (guard (late.length = 32 ∧ GoldMix.width reserve s < 2^18 ∧ r.mask.isSome = decide (0 < reserve)))
  let ctx ← ask (GoldMix.seed late r ++ "fri".toUTF8.data.toList) 32
  take (guard (ctx.length = 32))
  let raw ← ask (GoldMix.seed late r ++ "weights".toUTF8.data.toList) (8*1024)
  let ws ← take (do
    guard (raw.length = 8*1024)
    let ws ← GoldSampler.challenges 177 raw
    guard (ws.length = 177)
    return ws)
  let P := GoldMix.width reserve s
  let c := GoldSelectors.cache P s
  let ab := GoldCompress.build P s ws
  return (ctx,GoldMix.cachedMix P s ws c ab)

private theorem prepare_eq (reserve : Nat) (s : GoldMix.Spec) (late : Bytes) (r : GoldTables.Roots) :
    eval hash (prepare reserve s late r) = GoldMix.prepare hash.b3 reserve s late r := by
  simp only [prepare,eval_bind,eval_take,eval_ask,eval_pure,Option.bind_eq_bind,
    Option.bind_some,GoldMix.prepare,GoldMix.context,GoldMix.weights]
  rfl

private def read (reserve : Nat) (s : GoldMix.Spec) (late : Bytes) (r : GoldTables.Roots)
    (proof : Bytes) : Job GoldTables.Packet := do
  let P := GoldMix.width reserve s
  let (ctx,mix) ← prepare reserve s late r
  let pkt ← tables (2^EarlyGeometry.depth P) ctx r proof
  take (guard (pkt.check P r mix))
  return pkt

def program (reserve : Nat) (st : GoldMix.Spec) (ctx : Bytes) (keys : GoldTables.Roots)
    (opening : Bytes) : Program (Option GoldTables.Packet) :=
  (read reserve st ctx keys opening).run

theorem erase (reserve : Nat) (st : GoldMix.Spec) (ctx : Bytes)
    (keys : GoldTables.Roots) (opening : Bytes) :
    (program reserve st ctx keys opening).value hash =
      GoldMix.readChecked hash.b3 reserve st ctx keys opening := by
  change eval hash (read ..) = _
  simp only [read,eval_bind,eval_take,eval_pure,prepare_eq,tables_eq,GoldMix.readChecked]
  rfl

theorem value (_law : NativeJoint.Xof hash) (reserve : Nat) (st : GoldMix.Spec) (ctx : Bytes)
    (keys : GoldTables.Roots) (opening : Bytes) :
    (program reserve st ctx keys opening).value hash =
      GoldMix.readChecked hash.b3 reserve st ctx keys opening :=
  erase ..

-- Equality on just the observed replies suffices, even for a failed read.
theorem replay {alt : NativeFri.Suite} {reserve : Nat} {st : GoldMix.Spec} {ctx : Bytes}
    {keys : GoldTables.Roots} {opening : Bytes}
    (same : Agrees alt ((program reserve st ctx keys opening).run hash).1) :
    GoldMix.readChecked alt.b3 reserve st ctx keys opening =
      GoldMix.readChecked hash.b3 reserve st ctx keys opening := by
  rw [← erase,← erase,Program.value,Program.value,Program.replay _ same]

-- Count every callback, even if a parser, an XOF width check, a
-- challenge sampler or the arithmetic check later rejects the proof.
private def cost (hash : NativeFri.Suite) (p : Job A) :=
  (p.run.run hash).1.length

private theorem bind_cost {p : Job A} {k : A → Job B} {n m b : Nat}
    (bound : cost hash p ≤ n) (sum : n+m ≤ b)
    (next : ∀ a, eval hash p = some a → cost hash (k a) ≤ m) :
    cost hash (p >>= k) ≤ b := by
  change ((p.run >>= _).run hash).1.length ≤ b
  rw [Program.run_bind,List.length_append]
  refine Nat.le_trans (Nat.add_le_add bound ?_) sum
  cases h : (p.run.run hash).2 with
  | none => exact Nat.zero_le _
  | some a => exact next a h

private theorem skip {o : Option A} {k : A → Job B} {m : Nat}
    (next : ∀ a, o = some a → cost hash (k a) ≤ m) :
    cost hash (take o >>= k) ≤ m :=
  bind_cost (n:=0) (m:=m) (Nat.le_refl _) (by omega) next

private theorem draw {msg : Bytes} {width n m : Nat} {k : Bytes → Job A}
    (sum : 1+n ≤ m) (next : ∀ b, cost hash (k b) ≤ n) :
    cost hash (ask msg width >>= k) ≤ m :=
  bind_cost (n:=1) (m:=n) (Nat.le_refl _) sum fun b _ => next b

private theorem batch_bound (reader : BatchBytes.Reader A) (schema : Schema A)
    (root : Pin) (ids : List Nat) (input : Bytes) (forget : CheckedPaths.Rows A → CheckedPaths.Rows B) :
    cost hash (batch reader schema root ids input forget) ≤ 2^(schema.height+1) := by
  rw [batch]
  split
  · exact Nat.zero_le _
  next p rest _ =>
    unfold cost
    simp only [OptionT.mk,OptionT.run,Program.run_bind,List.length_append,(journal_ok _).2]
    split <;> exact MerkleCalls.count schema (digest hash) .raw ids p

private theorem table_bound (nonce : Option Bytes) (tree : SaltedMerkle.Tree)
    (c : GoldMerkle.Code A) (k : Nat) (root : Pin) (ids : List Nat) (input : Bytes) :
    cost hash (table nonce tree c k root ids input) ≤ 2^(k+3) := by
  rw [table]
  split
  · cases nonce with
    | none => exact batch_bound ..
    | some n =>
      dsimp only
      split
      · exact batch_bound ..
      · exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem blind_bound (nonce : Option Bytes) (k : Nat) (mask : Option Pin)
    (ids : List Nat) (input : Bytes) :
    cost hash (blind nonce k mask ids input) ≤ 2^(k+3) := by
  cases mask
  · exact Nat.zero_le _
  · exact table_bound ..

private theorem rounds_bound (d : Nat) (state b : Bytes) :
    cost hash (rounds d state b) ≤ d := by
  induction d generalizing state b with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [rounds]
    apply skip
    rintro ⟨x,y⟩ _
    refine draw (n:=d) (by omega) fun _ => ?_
    apply skip
    intro _ _
    apply skip
    intro _ _
    refine bind_cost (ih _ _) (m:=0) (by omega) ?_
    rintro ⟨_,_,_⟩ _
    exact Nat.le_refl _

private theorem header_bound (n : Nat) (context proof : Bytes) :
    cost hash (header n context proof) ≤ n.log2+2 := by
  unfold header
  apply skip
  intro _ _
  refine bind_cost (rounds_bound ..) (m:=1) (by omega) ?_
  rintro ⟨_,_,_⟩ _
  apply skip
  rintro ⟨_,_⟩ _
  refine draw (n:=0) (by omega) fun _ => ?_
  apply skip
  exact fun _ _ => Nat.le_refl _

private theorem depth {d state b ls last rest} (ok :
    GoldFri.rounds hash.b3 d state b = some (ls,last,rest)) : ls.length = d := by
  induction d generalizing state b ls with
  | zero => cases ok; rfl
  | succ d ih =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_,_⟩,step,done⟩ := Option.bind_eq_some_iff.mp ok
    cases done
    exact congrArg Nat.succ (ih step)

private theorem batches_bound (ids : List Nat) (terminal : E) (ls : List GoldFri.Layer)
    (b : Bytes) : cost hash (batches ids terminal ls b) ≤ 2^(ls.length+3) := by
  induction ls generalizing b with
  | nil => exact Nat.zero_le _
  | cons pair ls ih =>
    obtain ⟨root,beta⟩ := pair
    rw [batches,List.length_cons,show ls.length+1+3 = ls.length+3+1 by omega,
      Nat.pow_succ,Nat.mul_two]
    refine bind_cost (table_bound ..) (m:=2^(ls.length+3)) (Nat.le_refl _) ?_
    rintro ⟨_,tail⟩ _
    exact bind_cost (ih tail) (m:=0) (by omega) (fun _ _ => Nat.le_refl _)

private theorem fri_bound (n : Nat) (ctx proof : Bytes) :
    cost hash (fri n ctx proof) ≤ n.log2 + 2 + 2^(n.log2+4) := by
  unfold fri
  refine bind_cost (header_bound ..) (m:=2^(n.log2+4)) (Nat.le_refl _) ?_
  rintro ⟨hdr,b⟩ read
  rw [header_eq] at read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨_,_,_⟩,hs,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp read
  cases done
  have len := depth hs
  refine bind_cost (batches_bound ..) (m:=0) (by dsimp; rw [len]; exact Nat.le_refl _) ?_
  intro _ _
  apply skip
  intro _ _
  apply skip
  exact fun _ _ => Nat.le_refl _

private theorem tables_bound (n : Nat) (ctx : Bytes) (r : GoldTables.Roots) (proof : Bytes) :
    cost hash (tables n ctx r proof) ≤ n.log2 + 2 + 5*2^(n.log2+3) := by
  unfold tables
  refine bind_cost (fri_bound ..) (m:=3*2^(n.log2+3))
    (by rw [show n.log2+4 = n.log2+3+1 by omega,Nat.pow_succ]; omega) ?_
  rintro ⟨_,_⟩ _
  refine bind_cost (table_bound ..) (m:=2*2^(n.log2+3)) (by omega) ?_
  rintro ⟨_,_⟩ _
  refine bind_cost (table_bound ..) (m:=2^(n.log2+3)) (by omega) ?_
  rintro ⟨_,_⟩ _
  refine bind_cost (blind_bound ..) (m:=0) (by omega) ?_
  rintro ⟨_,_⟩ _
  apply skip
  exact fun _ _ => Nat.le_refl _

private theorem setup_bound (reserve : Nat) (s : GoldMix.Spec) (late : Bytes)
    (r : GoldTables.Roots) : cost hash (prepare reserve s late r) ≤ 2 := by
  unfold prepare
  apply skip
  intro _ _
  refine draw (n:=1) (by decide) fun _ => ?_
  apply skip
  intro _ _
  refine draw (n:=0) (by decide) fun _ => ?_
  apply skip
  exact fun _ _ => Nat.le_refl _

-- At most 2^20 rows in the large domain. Three table batches, a
-- geometric series of FRI layers, and at most 22 other hash calls.
def limit : Nat := 5*2^21+22

theorem count (_law : NativeJoint.Xof hash) (reserve : Nat) (st : GoldMix.Spec)
    (ctx : Bytes) (keys : GoldTables.Roots) (opening : Bytes) :
    ((program reserve st ctx keys opening).run hash).1.length ≤ limit := by
  change cost hash (read ..) ≤ _
  unfold read
  refine bind_cost (setup_bound ..) (m:=5*2^21+20) (by decide) ?_
  rintro ⟨context,mix⟩ hit
  rw [prepare_eq] at hit
  have small := (GoldMix.prepared hit).1
  have cap : EarlyGeometry.depth (GoldMix.width reserve st) ≤ 18 := by
    rw [EarlyGeometry.depth,Nat.succ_le_iff,Nat.log2_lt (by omega)]
    omega
  refine bind_cost (tables_bound ..) (m:=0) ?_ ?_
  · rw [Nat.log2_two_pow]
    have bound : 2^(EarlyGeometry.depth (GoldMix.width reserve st) + 3) ≤ 2^21 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  intro _ _
  apply skip
  exact fun _ _ => Nat.le_refl _

#print axioms erase
#print axioms replay
#print axioms count
end No.GoldEarlyCalls

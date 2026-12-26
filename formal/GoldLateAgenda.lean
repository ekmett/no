import GoldBatchAgenda
import GoldRotation

/- Late requests in semantic order. Each field draw uses its own input
   stream, including all rejection blocks for that input. The terminal
   512 ordered words form one jointly charged draw. -/
namespace No.GoldLateAgenda
open Encoding PrimeField LinkedRetry GoldAgenda
open GoldRequest (active spares scalarBytes)
open NativeFri (Suite Transcript)
variable {M : Modulus}

private def tag (s : String) := s.toUTF8.data.toList
private def cell (x : Residue M) := little 32 (val M x)
def key (msg : Bytes) : Key := ⟨.blake,msg,0⟩

def quotient (t : Transcript M) :=
  tag "No/audit/masked-quotient/v1" ++ t.header.table ++ cell t.outside ++
    BatchBytes.rowBytes cell t.claim

def common (pin : Bytes) (t : Transcript M) :=
  let pre := tag "No/quotient/mix/v2" ++ pin ++ little 32 M.q ++ t.header.table ++
    little 8 t.header.size ++ cell t.shift ++ BatchBytes.rowBytes cell t.claim
  quotient t :: (List.range 15).map (fun i => pre ++ [i.toUInt8])

def extra (msg : Bytes) :=
  ([0,1,2] : Bytes).flatMap fun i => ([0,1,2] : Bytes).map fun j => msg ++ [i,j]

-- Fold inputs use the newly declared root before drawing beta. Absorb
-- the answer before the next root, or before the terminal constant.
def chain (M : Modulus) : Bytes → List (Bytes × Residue M) → List Bytes × Bytes
  | seed, [] => ([],seed)
  | seed, (root,beta)::xs =>
    let next := seed ++ root
    let tail := chain M (next ++ cell beta) xs
    (next :: tail.1,tail.2)

def seeds (pin : Bytes) (t : Transcript M) :=
  chain M (NativeFri.start M pin t.header t.shift t.claim) (t.roots.zip t.betas)

def last (pin : Bytes) (t : Transcript M) := (seeds pin t).2 ++ cell t.terminal

private def atKey (msgs : List Bytes) (i : Nat) := key (msgs[i]?.getD [])

noncomputable def issue (p : Parameters) (hist : MerklePrefix.History)
    (pin : Bytes) (res : GoldLate.Result) (msgs : List Bytes)
    (mask : Batch.Col (Residue res.sel.field))
    (ws : List (Batch.Col (Residue res.sel.field) × Residue res.sel.field)) :=
  let t := res.transcript
  batch p .late (atKey msgs) (atKey (seeds pin t).1) (key (last pin t))
    (GoldPaths.pairs p.late res) t.g t.shift mask ws
    (NativeMerkle.transcript res.sel.passed hist t) (GoldPaths.starts res)

noncomputable def plain (p : Parameters) (hash : Suite) (fuel : Nat)
    (hist : MerklePrefix.History) (pin : Bytes) (packet : GoldLate.Packet) (res : GoldLate.Result) :=
  let t := res.transcript
  let cols := MaskedMix.columns p.late t.outside (GoldLate.rows hist packet res) t.claimAt
  match GoldLate.quotientWeight hash fuel t with
  | none => []
  | some c => issue p hist pin res (common pin t) (GoldLate.mask hist packet res)
      (cols.zip (c :: t.weights))

noncomputable def padded (p : Parameters) (hash : Suite) (fuel : Nat)
    (hist : MerklePrefix.History) (nonce : Bytes) (P : Record.Plan) (raw compiled pin : Bytes)
    (packet : GoldLate.Packet) (res : GoldRotatedLate.Result) :=
  let t := res.late.transcript
  let cols := ScaledMix.columns p.late (spares P) t.outside res.scale
    (GoldRotatedLate.rows hist nonce packet res) (GoldRotatedLate.rotated hist nonce packet res)
    t.claimAt res.values
  match GoldRotatedLate.binding hash raw compiled pin (active P) (spares P) (scalarBytes P) packet with
  | none => []
  | some table =>
    let msg := GoldRotatedLate.message table t.outside res.scale t.claim res.values
    match GoldRotatedLate.extraWeights hash fuel res.late.sel.field msg,
        GoldLate.quotientWeight hash fuel t with
    | some w, some c => issue p hist pin res.late (common pin t ++ extra msg)
        (GoldRotatedLate.mask hist nonce packet res)
        (cols.zip (c :: (t.weights ++ GoldRotatedLate.coefficients w)))
    | _, _ => []

variable {p : Parameters} {hash : Suite} {fuel : Nat} {log : History p}
  {hist : MerklePrefix.History} {pin raw compiled nonce : Bytes} {packet : GoldLate.Packet}
  {P : Record.Plan}

theorem plain_recorded {res : GoldLate.Result}
    (logged : Recorded log (plain p hash fuel hist pin packet res)) :
    GoldPaths.LateCalls hash fuel log hist packet res := by
  intro c hit
  simp only [plain,hit] at logged
  exact calls logged

theorem padded_recorded {res : GoldRotatedLate.Result}
    (logged : Recorded log (padded p hash fuel hist nonce P raw compiled pin packet res)) :
    GoldRotation.Calls hash fuel log hist nonce P raw compiled pin packet res := by
  intro digest w c bind draw hit
  simp only [padded,bind,draw,hit] at logged
  exact calls logged


private theorem success {A B : Type} {a : A} {x : Except B A}
    (ok : x.toOption = some a) : x = .ok a := by
  cases x with
  | error _ => contradiction
  | ok _ => exact congrArg Except.ok (Option.some.inj ok)

private theorem common_reads {t : Transcript M} {c : Residue M}
    (first : GoldLate.quotientWeight hash fuel t = some c)
    (later : NativeFri.mix hash fuel M pin t.header t.shift t.claim = .ok t.weights) :
    (common pin t).mapM (NativeFri.challenge hash fuel M) = .ok (c :: t.weights) := by
  change (NativeFri.challenge hash fuel M (quotient t)).toOption = some c at first
  rw [common,List.mapM_cons,success first,List.mapM_map]
  change (do
    let a ← (Except.ok c : Except NativeFri.Error _)
    let b ← NativeFri.mix hash fuel M pin t.header t.shift t.claim
    return a::b) = _
  rw [later]
  rfl

private theorem plus_reads {msg : Bytes} {w : GoldRotatedLate.Weights M}
    (ok : GoldRotatedLate.extraWeights hash fuel M msg = some w) :
    (extra msg).mapM (NativeFri.challenge hash fuel M) =
      .ok (GoldRotatedLate.coefficients w) := by
  unfold GoldRotatedLate.extraWeights at ok
  dsimp only at ok
  obtain ⟨x,hx,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y,hy,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨z,hz,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  have row (i : UInt8) (a : Residue M × Residue M × Residue M)
      (hit : (do
         let u ← (NativeFri.challenge hash fuel M (msg++[i,0])).toOption
         let v ← (NativeFri.challenge hash fuel M (msg++[i,1])).toOption
         let w ← (NativeFri.challenge hash fuel M (msg++[i,2])).toOption
         return (u,v,w)) = some a) :
      (([0,1,2] : Bytes).map fun j => msg ++ [i,j]).mapM
        (NativeFri.challenge hash fuel M) = .ok [a.1,a.2.1,a.2.2] := by
    obtain ⟨u,hu,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨v,hv,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨w,hw,hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    simp only [List.map_cons,List.map_nil,List.mapM_cons,success hu,success hv,success hw]
    rfl
  rw [extra,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.mapM_append,List.mapM_append,row 0 x hx,row 1 y hy,row 2 z hz]
  rfl

private theorem fold_reads {start stop : Bytes} {rs : List Bytes} {bs : List (Residue M)}
    (ok : NativeFri.folds hash fuel M start rs = .ok (bs,stop)) :
    let addresses := chain M start (rs.zip bs)
    addresses.2 = stop ∧
    addresses.1.mapM (NativeFri.challenge hash fuel M) = .ok bs := by
  induction rs generalizing start bs stop with
  | nil =>
    rw [NativeFri.folds] at ok
    change Except.ok ([],start) = _ at ok
    cases ok
    exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    rw [NativeFri.folds] at ok
    cases hit : NativeFri.challenge hash fuel M (start ++ r) with
    | error _ => rw [hit] at ok; contradiction
    | ok b =>
      rw [hit] at ok
      change (do
        let (cs,last) ← NativeFri.folds hash fuel M (start ++ r ++ cell b) rs
        return (b::cs,last)) = _ at ok
      cases tail : NativeFri.folds hash fuel M (start ++ r ++ cell b) rs with
      | error _ =>
        rw [tail] at ok
        contradiction
      | ok v =>
        obtain ⟨cs,last⟩ := v
        have h := ih tail
        rw [tail] at ok
        change Except.ok (b::cs,last) = _ at ok
        cases ok
        rw [List.zip_cons_cons,chain]
        refine ⟨h.1,?_⟩
        dsimp only
        rw [List.mapM_cons,hit,h.2]
        rfl

-- Exact list equality prevents either a default address or a dropped
-- weight from supplying a semantic request.
private theorem weight_keys {F : Type} [Lean.Grind.Field F]
    {msgs : List Bytes} (xs : List F) (u : Batch.Col F) (ws : List (Batch.Col F × F))
    (len : msgs.length = ws.length) :
    (weights p .late (atKey msgs) xs u ws).map Draw.key = msgs.map key := by
  induction ws generalizing msgs u with
  | nil => simp at len; subst msgs; rfl
  | cons w ws ih =>
    obtain ⟨v,c⟩ := w
    cases msgs with
    | nil => simp at len
    | cons x msgs =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [weights,List.map_cons,List.map_cons]
      exact congrArg (key x :: ·) (ih (Batch.mix u v c) len)

private theorem fold_keys {k a w : Nat} (pass : PrimeCheck.test k a = some w)
    (arch : MerklePrefix.History) (g z final : NativeMerkle.R pass)
    (seed : Bytes) (rs : List (Bytes × NativeMerkle.R pass)) :
    (folds p .late (atKey (chain _ seed rs).1) g z
      (NativeMerkle.build pass arch g z final rs)).map Draw.key =
    (chain _ seed rs).1.map key := by
  induction rs generalizing seed g z with
  | nil => rfl
  | cons head rs ih =>
    obtain ⟨root,beta⟩ := head
    rw [NativeMerkle.build,folds,List.map_cons,chain,List.map_cons]
    exact congrArg (key (seed++root) :: ·)
      (ih (g*g) (z*z) (seed ++ root ++ cell beta))

private theorem issue_keys {res : GoldLate.Result} {msgs : List Bytes}
    {mask : Batch.Col (Residue res.sel.field)}
    {ws : List (Batch.Col (Residue res.sel.field) × Residue res.sel.field)}
    (len : msgs.length = ws.length) :
    (issue p hist pin res msgs mask ws).map Draw.key =
      (msgs ++ (seeds pin res.transcript).1 ++ [last pin res.transcript]).map key := by
  simp only [issue,batch,List.map_append,weight_keys _ _ _ len,NativeMerkle.transcript,seeds,
    fold_keys,List.map_cons,List.map_nil,Draw.key]

private theorem arity {A B C : Type} {f : A → Except C B} {xs : List A} {ys : List B}
    (read : xs.mapM f = .ok ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases read; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at read
    cases hit : f x with
    | error => rw [hit] at read; contradiction
    | ok v =>
      rw [hit] at read
      cases tail : xs.mapM f with
      | error => rw [tail] at read; contradiction
      | ok us => rw [tail] at read; cases read; exact congrArg Nat.succ (ih tail)

structure Reads (hash : Suite) (fuel : Nat) (pin : Bytes) (t : Transcript M)
    (msgs : List Bytes) (ws : List (Residue M)) : Prop where
  weights : msgs.mapM (NativeFri.challenge hash fuel M) = .ok ws
  folds : (seeds pin t).1.mapM (NativeFri.challenge hash fuel M) = .ok t.betas
  query : BatchBytes.exactRead (BatchBytes.many NativeFri.words 512)
    (hash.b3 (last pin t) (512*4)) = some t.draws

private theorem reads {t : Transcript M} {msgs : List Bytes} {ws : List (Residue M)} {stop : Bytes}
    (mix : msgs.mapM (NativeFri.challenge hash fuel M) = .ok ws)
    (betas : NativeFri.folds hash fuel M (NativeFri.start M pin t.header t.shift t.claim)
      t.roots = .ok (t.betas,stop))
    (path : BatchBytes.exactRead (BatchBytes.many NativeFri.words 512)
      (hash.b3 (stop ++ cell t.terminal) (512*4)) = some t.draws) :
    Reads hash fuel pin t msgs ws := by
  have hit := fold_reads betas
  exact ⟨mix,hit.2,by rw [last,seeds,hit.1]; exact path⟩

theorem plain_sources {res : GoldLate.Result} {active h bytes : Nat}
    (ok : GoldLate.verify hash fuel raw compiled pin active h bytes packet = some res) :
    let t := res.transcript
    ∃ c, GoldLate.quotientWeight hash fuel t = some c ∧
      Reads hash fuel pin t (common pin t) (c::t.weights) ∧
      (plain p hash fuel hist pin packet res).map Draw.key =
        (common pin t ++ (seeds pin t).1 ++ [last pin t]).map key := by
  obtain ⟨_,_,valid,_,_,derive⟩ := GoldLate.sources ok
  obtain ⟨_,_,_,_,_,_,mix,_,_,_,_,_,_,_,_,_,_,fold,bytes,_,query⟩ := NativeFri.sources derive
  rw [← bytes] at query
  unfold GoldLate.valid at valid
  obtain ⟨c,first,_⟩ := Option.bind_eq_some_iff.mp valid
  have draw := common_reads first mix
  refine ⟨c,first,reads draw fold query,?_⟩
  simp only [plain,first]
  apply issue_keys
  rw [List.length_zip,MaskedMix.width,← arity draw]
  rfl

theorem padded_sources {earlyRows : Nat} {res : GoldRotatedLate.Result}
    (ok : GoldRotatedLate.verify hash fuel raw compiled pin nonce (active P) (spares P)
      (scalarBytes P) earlyRows packet P = some res) :
    let t := res.late.transcript
    ∃ digest c w,
      let msg := GoldRotatedLate.message digest t.outside res.scale t.claim res.values
      let msgs := common pin t ++ extra msg
      GoldRotatedLate.binding hash raw compiled pin (active P) (spares P) (scalarBytes P)
        packet = some digest ∧
      hash.b3 msg 32 = t.header.table ∧
      GoldRotatedLate.extraWeights hash fuel res.late.sel.field msg = some w ∧
      GoldLate.quotientWeight hash fuel t = some c ∧
      Reads hash fuel pin t msgs (c::(t.weights ++ GoldRotatedLate.coefficients w)) ∧
      (padded p hash fuel hist nonce P raw compiled pin packet res).map Draw.key =
        (msgs ++ (seeds pin t).1 ++ [last pin t]).map key := by
  obtain ⟨_,_,_,table,bind,derive⟩ := GoldRotatedLate.sources ok
  have size := (GoldRotatedLate.derived derive).1
  obtain ⟨_,digest,mix,_,_,_,_,_,w,_,_,_,_,_,_,extras,fold,query,valid⟩ :=
    GoldRotatedLate.native_transcript derive
  unfold GoldRotatedLate.valid at valid
  obtain ⟨c,first,_⟩ := Option.bind_eq_some_iff.mp valid
  have main := common_reads first (success mix)
  rw [← size] at extras digest
  have draws :
      (common pin res.late.transcript ++ extra (GoldRotatedLate.message table
        res.late.transcript.outside res.scale res.late.transcript.claim res.values)).mapM
          (NativeFri.challenge hash fuel res.late.sel.field) =
        .ok (c :: (res.late.transcript.weights ++ GoldRotatedLate.coefficients w)) := by
    unfold GoldRotatedLate.Result.scale
    rw [List.mapM_append,main,plus_reads extras]
    rfl
  refine ⟨table,c,w,bind,digest,extras,first,reads draws (success fold) query,?_⟩
  simp only [padded,bind,extras,first,GoldRotatedLate.Result.scale]
  apply issue_keys
  rw [List.length_zip,ScaledMix.width,← arity draws]
  rfl

#print axioms plain_recorded
#print axioms padded_recorded
#print axioms plain_sources
#print axioms padded_sources
end No.GoldLateAgenda

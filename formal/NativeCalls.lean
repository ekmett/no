import NativeJournal

/- Ordinary calls, oldest first. Group reservations and prior Merkle
   declarations belong to the joint journal, before the first exposure.
   These traces record actual reads, including failed attempts. -/
namespace No.NativeCalls
open Encoding NativeJoint NativeFri PrimeField

structure Request where
  engine : Engine
  input : Bytes
  width : Nat

structure Entry where
  query : Request
  reply : Bytes

def Request.answer (q : Request) (h : Suite) := stream h q.engine q.input q.width
def Agrees (h : Suite) (es : List Entry) := ∀ e ∈ es, e.query.answer h = e.reply

inductive Program (A : Type) where
  | done (value : A)
  | ask (q : Request) (next : Bytes → Program A)

variable {A B : Type} {hash alt : Suite}

namespace Program
def run (hash : Suite) : Program A → List Entry × A
  | .done x => ([],x)
  | .ask q k =>
    let b := q.answer hash
    let (es,x) := run hash (k b)
    (⟨q,b⟩::es,x)

def value (hash : Suite) (p : Program A) := (run hash p).2

theorem agrees (p : Program A) : Agrees hash (run hash p).1 := by
  induction p with
  | done => simp [run,Agrees]
  | ask q k ih => exact List.forall_mem_cons.mpr ⟨rfl,ih _⟩

theorem replay (p : Program A) (same : Agrees alt (run hash p).1) :
    run alt p = run hash p := by
  induction p with
  | done => rfl
  | ask q k ih =>
    rw [run] at same ⊢
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp same
    change q.answer alt = q.answer hash at head
    rw [head,ih _ tail]
    rfl

def bind (p : Program A) (k : A → Program B) : Program B :=
  match p with
  | .done x => k x
  | .ask q f => .ask q fun b => bind (f b) k

instance : Monad Program where
  pure := .done
  bind := bind

theorem run_bind (hash : Suite) (p : Program A) (k : A → Program B) :
    run hash (p >>= k) =
      ((run hash p).1 ++ (run hash (k (run hash p).2)).1, (run hash (k (run hash p).2)).2) := by
  change run hash (bind p k) = _
  induction p with
  | done => rfl
  | ask q f ih => rw [bind,run,ih]; rfl

@[simp] theorem value_bind (hash : Suite) (p : Program A) (k : A → Program B) :
    value hash (p >>= k) = value hash (k (value hash p)) := by
  unfold value
  rw [run_bind]

@[simp] theorem value_pure (hash : Suite) (x : A) :
    value hash (pure x) = x := rfl

end Program

open NativeProjection (Selection)

private def unpack (b : Bytes) : Option (Nat × Nat) := do
  guard (b.length = 32)
  return (CandidateMask.key (decode (b.take 16)),decode (b.drop 16))

private def scan (pin : Bytes) : Nat → Nat → Program (Option Selection)
  | 0, _ => .done none
  | fuel+1, i =>
    .ask ⟨.shake,"No/projection/254/v1".toUTF8.data.toList ++ (pin ++ little 4 i),32⟩ fun b =>
      match unpack b with
      | none => .done none
      | some (k,a) =>
        match ok : PrimeCheck.test k a with
        | some w => .done (some ⟨i,k,a,w,ok⟩)
        | none => scan pin fuel (i+1)

private theorem scan_eq (hash : Suite) (pin : Bytes) (fuel i : Nat) :
    Program.value hash (scan pin fuel i) =
      NativeProjection.search (NativeProjection.candidate hash pin) fuel i := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    rw [scan,NativeProjection.search]
    change Program.value hash (match NativeProjection.candidate hash pin i with
      | none => .done none
      | some (k,a) =>
        match ok : PrimeCheck.test k a with
        | some w => .done (some ⟨i,k,a,w,ok⟩)
        | none => scan pin fuel (i+1)) = _
    cases NativeProjection.candidate hash pin i with
    | none => rfl
    | some pair =>
      obtain ⟨k,a⟩ := pair
      dsimp only
      split <;> split
      · rename_i x hx y hy
        obtain rfl := Option.some.inj (hx.symm.trans hy)
        rfl
      · grind
      · grind
      · exact ih _

def selector (pin : Bytes) := scan pin NativeProjection.limit 0

def select (hash : Suite) (pin : Bytes) := Program.run hash (selector pin)

theorem select_eq (hash : Suite) (pin : Bytes) :
    (select hash pin).2 = NativeProjection.select hash pin := scan_eq ..

theorem select_replay {pin : Bytes} (same : Agrees alt (select hash pin).1) :
    select alt pin = select hash pin := Program.replay _ same

abbrev Read := ExceptT Error Program

def eval (hash : Suite) (p : Read A) := Program.value hash p.run

@[simp] private theorem eval_bind (hash : Suite) (p : Read A) (k : A → Read B) :
    eval hash (p >>= k) = (eval hash p >>= fun a => eval hash (k a)) := by
  change Program.value hash (p.run >>= _) = _
  rw [Program.value_bind]
  unfold eval
  cases Program.value hash p.run <;> rfl

@[simp] private theorem eval_pure (hash : Suite) (x : A) :
    eval hash (pure x) = .ok x := rfl

@[simp] private theorem eval_error (hash : Suite) (e : Error) :
    eval hash (throw e : Read A) = .error e := rfl

private def require (x : Option A) : Read A := .mk (.done (NativeFri.requireSome x))

@[simp] private theorem eval_require (hash : Suite) (x : Option A) :
    eval hash (require x) = NativeFri.requireSome x := rfl

private def fetch (msg : Bytes) (n : Nat) : Read Bytes :=
  .mk (.ask ⟨.blake,msg,n⟩ fun b => .done (if b.length = n then .ok b else .error .badLength))

@[simp] private theorem eval_fetch (hash : Suite) (msg : Bytes) (n : Nat) :
    eval hash (fetch msg n) =
      (if (hash.b3 msg n).length = n then .ok (hash.b3 msg n) else .error .badLength) := rfl

def blocksAt (p : Modulus) (msg : Bytes) (offset : Nat) :
    Nat → Read (Residue p)
  | 0 => throw .exhausted
  | fuel+1 => do
    let bs ← fetch msg (offset+32)
    let x := decode (bs.drop offset) % 2^254
    if x < p.q then return (encoding p).cast x
    blocksAt p msg (offset+32) fuel

@[simp] theorem blocks_eq (hash : Suite) (p : Modulus) (msg : Bytes)
    (offset fuel : Nat) :
    eval hash (blocksAt p msg offset fuel) = draw hash p msg offset fuel := by
  induction fuel generalizing offset with
  | zero => rfl
  | succ fuel ih =>
    rw [blocksAt,draw,eval_bind,eval_fetch]
    congr 1
    funext bs
    dsimp only
    split <;> first | rfl | exact ih _

def point (fuel : Nat) (p : Modulus) (pin : Bytes)
    (header : Public) (z : Residue p) : List Nat → Read (Residue p)
  | [] => throw .outsideExhausted
  | j::js => do
    let msg := (NativeAddress.Address.outside (NativeAddress.scope pin header z) j).bytes
    let u ← blocksAt p msg 0 fuel
    if u ≠ 0 ∧ u^(header.size/4) ≠ 1 ∧ u^header.size ≠ z^header.size then return u
    point fuel p pin header z js

private def loop (hash : Suite) (fuel : Nat) (p : Modulus) (pin : Bytes)
    (header : Public) (z : Residue p) (js : List Nat) : Except Error (Residue p) := do
  for j in js do
    let msg := (NativeAddress.Address.outside (NativeAddress.scope pin header z) j).bytes
    let u ← challenge hash fuel p msg
    if u ≠ 0 ∧ u^(header.size/4) ≠ 1 ∧ u^header.size ≠ z^header.size then return u
  throw .outsideExhausted

@[simp] theorem point_eq (hash : Suite) (fuel : Nat) (p : Modulus) (pin : Bytes)
    (header : Public) (z : Residue p) :
    eval hash (point fuel p pin header z (List.range' 0 128)) =
      outsidePoint hash fuel p pin header z := by
  suffices ∀ js, eval hash (point fuel p pin header z js) = loop hash fuel p pin header z js by
    rw [this]
    unfold outsidePoint
    dsimp only
    rw [Std.Range.forIn_eq_forIn_range']
    rfl
  intro js
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [point,eval_bind,blocks_eq]
    unfold loop at ih ⊢
    rw [List.forIn_cons]
    dsimp only
    unfold challenge
    cases draw hash p (NativeAddress.Address.outside (NativeAddress.scope pin header z) i).bytes 0 fuel with
    | error e => rfl
    | ok x =>
      simp only [bind,Except.bind]
      split
      · rfl
      · exact ih

def weights (fuel : Nat) (p : Modulus) (sc : NativeAddress.Scope) (claim : Bytes) :
    List Nat → Read (List (Residue p))
  | [] => pure []
  | i::is => do
    let x ← blocksAt p (NativeAddress.Address.weight sc claim i).bytes 0 fuel
    let xs ← weights fuel p sc claim is
    return x::xs

@[simp] theorem weights_eq (hash : Suite) (fuel : Nat) (p : Modulus)
    (pin : Bytes) (head : Public) (z : Residue p) (c : Air.Row (Residue p)) :
    eval hash (weights fuel p (NativeAddress.scope pin head z) (NativeAddress.row c) (List.range 15)) =
      mix hash fuel p pin head z c := by
  suffices ∀ ids sc claim, eval hash (weights fuel p sc claim ids) =
      ids.mapM (fun i => challenge hash fuel p (NativeAddress.Address.weight sc claim i).bytes)
      from this (List.range 15) (NativeAddress.scope pin head z) (NativeAddress.row c)
  intro ids sc claim
  induction ids with
  | nil => rfl
  | cons i is ih =>
    rw [weights,List.mapM_cons]
    simp only [eval_bind,blocks_eq,ih,eval_pure]
    rfl

def rounds (fuel : Nat) (p : Modulus) (msg : Bytes) :
    List Bytes → Read (List (Residue p) × Bytes)
  | [] => pure ([],msg)
  | root::roots => do
    let beta ← blocksAt p (msg ++ root) 0 fuel
    let (rest,final) ← rounds fuel p (msg ++ root ++ NativeAddress.cell beta) roots
    return (beta::rest,final)

@[simp] theorem rounds_eq (hash : Suite) (fuel : Nat) (p : Modulus)
    (msg : Bytes) (roots : List Bytes) :
    eval hash (rounds fuel p msg roots) = folds hash fuel p msg roots := by
  induction roots generalizing msg with
  | nil => rfl
  | cons d ds ih =>
    rw [rounds,folds]
    simp only [eval_bind,blocks_eq,ih,eval_pure]
    rfl

variable {k a w : Nat}

def transcript (fuel : Nat) (passed : PrimeCheck.test k a = some w)
    (pin : Bytes) (text : String) (proof : Bytes) : Read (Transcript (checked passed)) := do
  if pin.length ≠ 32 then throw .malformed
  let p := checked passed
  let head ← require (parse text)
  let depth := head.size.log2 - 1
  let g := radix passed depth
  let z ← require (cosetShift p head.size)
  if z = 0 then throw .malformed
  let (c,b) ← require (BatchBytes.readRow p.q (encoding p).cast proof)
  let (rs,b) ← require (BatchBytes.many BatchBytes.block (depth-1) b)
  let (terminal,_) ← require (BatchBytes.readCell p.q (encoding p).cast b)
  let u ← point fuel p pin head z (List.range' 0 128)
  let ws ← weights fuel p (NativeAddress.scope pin head z) (NativeAddress.row c) (List.range 15)
  let roots := head.initial :: rs
  let (betas,msg) ← rounds fuel p (start p pin head z c) roots
  let bs ← fetch (msg ++ NativeAddress.cell terminal) (512*4)
  let draws ← require (BatchBytes.exactRead (BatchBytes.many words 512) bs)
  return ⟨head,c,g,z,u,ws,roots,betas,terminal,draws⟩

def derive (hash : Suite) (fuel : Nat) (passed : PrimeCheck.test k a = some w)
    (pin : Bytes) (text : String) (proof : Bytes) :=
  Program.run hash (transcript fuel passed pin text proof).run

private theorem eval_if (hash : Suite) (h : Prop) [Decidable h] (x y : Read A) :
    eval hash (if h then x else y) = if h then eval hash x else eval hash y := by split <;> rfl

theorem derive_eq (hash : Suite) (fuel : Nat) (passed : PrimeCheck.test k a = some w)
    (pin : Bytes) (text : String) (proof : Bytes) :
    (derive hash fuel passed pin text proof).2 = NativeFri.derive hash fuel passed pin text proof := by
  change eval hash (transcript ..) = _
  unfold transcript NativeFri.derive
  simp only [eval_if,eval_bind,eval_pure,eval_error,eval_require,eval_fetch,weights_eq,point_eq,rounds_eq]
  rfl

variable {fuel : Nat} {passed : PrimeCheck.test k a = some w} {pin proof : Bytes} {text : String}

theorem derive_replay (same : Agrees alt (derive hash fuel passed pin text proof).1) :
    derive alt fuel passed pin text proof = derive hash fuel passed pin text proof :=
  Program.replay _ same

theorem select_agrees : Agrees hash (select hash pin).1 := Program.agrees _
theorem derive_agrees : Agrees hash (derive hash fuel passed pin text proof).1 := Program.agrees _

private instance : DecidableEq Engine := by
  intro a b; cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; contradiction)
private instance : DecidableEq Request := by
  intro a b
  cases a; cases b
  rw [Request.mk.injEq]
  infer_instance

-- An exact ordered replay. Missing, out-of-order or extra requests
-- cause failure. A wrong output length reaches the verifier as in
-- the direct interpreter so that even a refusal can be replayed.
def Program.play : Program A → List Entry → Option A
  | .done x, [] => some x
  | .ask q k, e::es => if q = e.query then (k e.reply).play es else none
  | _, _ => none

theorem Program.play_run (p : Program A) :
    p.play (p.run hash).1 = some (p.run hash).2 := by
  induction p with
  | done => rfl
  | ask q k ih => simp only [run,play,if_true,ih]

theorem Program.complete {es : List Entry} {x : A} {p : Program A}
    (replayed : p.play es = some x) (agree : Agrees hash es) : p.run hash = (es,x) := by
  induction p generalizing es with
  | done y =>
    cases es with
    | nil => cases replayed; rfl
    | cons => contradiction
  | ask q k ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨msg,b⟩ := e
      rw [play] at replayed
      split at replayed
      · rename_i eq
        change q = msg at eq
        subst msg
        obtain ⟨issued,rest⟩ := List.forall_mem_cons.mp agree
        change q.answer hash = b at issued
        rw [run,issued,ih b replayed rest]
      · contradiction

def Asked (es : List Entry) (alg : Engine) (msg : Bytes) (n : Nat) :=
  ∃ e ∈ es, e.query = ⟨alg,msg,n⟩

-- Restrict the oracle to just those queries actually made.
-- Every successful nonempty request in the restricted run therefore
-- certifies membership in the trace, including its output width.
open Classical in
private noncomputable def restrict (hash : Suite) (es : List Entry) : Suite :=
  ⟨fun m n => if Asked es .blake m n then hash.b3 m n else [],
   fun m n => if Asked es .shake m n then hash.shake m n else []⟩

private theorem restricted {es : List Entry} (ok : Agrees hash es) :
    Agrees (restrict hash es) es := by
  rintro ⟨⟨alg,msg,n⟩,b⟩ hit
  have issued := ok _ hit
  have asked : Asked es alg msg n := ⟨_,hit,rfl⟩
  cases alg <;> simp only [Request.answer,stream,restrict,if_pos asked] <;> exact issued

private theorem asked {es : List Entry} {alg : Engine} {m : Bytes} {n : Nat}
    (len : (stream (restrict hash es) alg m n).length = n) (pos : 0 < n) :
    Asked es alg m n := by
  apply Classical.byContradiction
  intro missing
  cases alg <;> simp only [stream,restrict,if_neg missing,List.length_nil] at len <;> omega

theorem counters {root : PriorFixation.Pin} {s : Selection}
    (selected : NativeProjection.select hash root.val = some s)
    (i : PriorFixation.Counter) (le : i.val ≤ s.counter) :
    Asked (select hash root.val).1 .shake (PriorFixation.projection root i) 32 := by
  have ok : NativeProjection.select (restrict hash (select hash root.val).1) root.val = some s := by
    rw [← select_eq,select_replay (restricted select_agrees),select_eq,selected]
  obtain ⟨j,val,size,_⟩ := NativeAddress.candidates (NativeProjection.first ok) i.val le
  obtain rfl : i = j := Fin.ext val.symm
  exact asked (hash:=hash) size (by decide)

open NativeAddress
variable {t : Transcript (checked passed)}

private theorem covered (ok : NativeFri.derive hash fuel passed pin text proof = .ok t) :
    Framed (restrict hash (derive hash fuel passed pin text proof).1) fuel pin t := by
  apply framed (passed:=passed) (statement:=text) (proof:=proof)
  rw [← derive_eq,derive_replay (restricted derive_agrees),derive_eq,ok]

-- All visited XOF prefixes are present, up to and including the one
-- containing the first canonical residue.
def Prefixes (hash : Suite) (es : List Entry) (msg : Bytes) (fuel q : Nat) :=
  ∃ j < fuel, (∀ i ≤ j, Asked es .blake msg (i*32+32)) ∧
    (∀ i < j, q ≤ maskedBlock hash msg i) ∧ maskedBlock hash msg j < q

private theorem field {es : List Entry} {msg : Bytes} {p : Modulus} {x : Residue p}
    (ok : challenge (restrict hash es) fuel p msg = .ok x) : Prefixes hash es msg fuel p.q := by
  obtain ⟨j,small,sizes,bad,good⟩ := challenge_first ok
  have all (i) (le : i ≤ j) : Asked es .blake msg (i*32+32) :=
    asked (hash:=hash) (sizes i le) (by omega)
  have same (i) (le : i ≤ j) : maskedBlock hash msg i = maskedBlock (restrict hash es) msg i := by
    simp only [maskedBlock,restrict,if_pos (all i le)]
  refine ⟨j,small,all,fun i lt => ?_,?_⟩
  · rw [same i (Nat.le_of_lt lt)]; exact bad i lt
  · rw [same j (Nat.le_refl _),good]; exact val_lt ..

theorem outside_calls (ok : NativeFri.derive hash fuel passed pin text proof = .ok t) :
    let es := (derive hash fuel passed pin text proof).1
    let sc := scope pin t.header t.shift
    ∃ j < 128, ∀ i ≤ j, Prefixes hash es (Address.outside sc i).bytes fuel (checked passed).q := by
  obtain ⟨j,small,hit,_,earlier⟩ := (covered ok).point
  refine ⟨j,small,fun i le => ?_⟩
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact field hit
  · obtain ⟨_,prior,_⟩ := earlier i lt
    exact field prior

theorem weight_calls (ok : NativeFri.derive hash fuel passed pin text proof = .ok t) :
    ∀ i < 15, Prefixes hash (derive hash fuel passed pin text proof).1
      (Address.weight (scope pin t.header t.shift) (row t.claim) i).bytes fuel (checked passed).q := by
  intro i le
  obtain ⟨_,_,hit⟩ := (covered ok).mix.2 i le
  exact field hit

theorem path_call (ok : NativeFri.derive hash fuel passed pin text proof = .ok t) :
    Asked (derive hash fuel passed pin text proof).1 .blake (paths pin t).bytes (512*4) :=
  asked (hash:=hash) (covered ok).sampled.1 (by decide)

open NativeExposure (Event Issued FoldReads Schedule Ready Declared)

def Grouped (es : List Event) (calls : List Entry) :=
  ∀ sc c prior z n, (Address.fri sc c prior z).Valid →
    Asked calls .blake (Address.fri sc c prior z).bytes n →
    Issued es (Address.fri sc c prior z).bytes

variable {es : List Event}

-- It suffices to cover addresses at the actual parsed size.
def GroupedAt (es : List Event) (calls : List Entry) (n : Nat) :=
  ∀ (sc : Scope) c prior z len, sc.size = n → (Address.fri sc c prior z).Valid →
    Asked calls .blake (Address.fri sc c prior z).bytes len →
    Issued es (Address.fri sc c prior z).bytes

private theorem fold_reads {calls : List Entry} {M : Modulus} {sc c prior roots betas}
    (log : NativeAddress.Calls (restrict hash calls) fuel M sc c prior roots betas)
    (grouped : GroupedAt es calls sc.size) : FoldReads es sc c prior roots betas := by
  induction log with
  | done => trivial
  | step valid hit _ ih =>
    obtain ⟨_,_,reads,_⟩ := field hit
    exact ⟨grouped _ _ _ _ _ rfl valid (reads 0 (Nat.zero_le _)),ih⟩

-- First uses reserve groups in the surrounding history. No typed
-- answers or declarations are inserted by this implication.
theorem groups_at (read : readChecked hash fuel passed pin text proof = some t)
    (coveredCalls : GroupedAt es (derive hash fuel passed pin text proof).1 t.header.size) :
    FoldReads es (scope pin t.header t.shift) (row t.claim) [] t.roots t.betas ∧
      Issued es (paths pin t).bytes := by
  have ok := (checked_iff.mp read).1
  have log := covered ok
  exact ⟨fold_reads log.folds coveredCalls,coveredCalls _ _ _ _ _ rfl log.final (path_call ok)⟩

-- The declarations must already exist in the history preceding the
-- terminal exposure. They never come from a later successful read.
theorem declarations_at {raw : PriorFixation.History} {tree : MerklePrefix.History}
    (read : readChecked hash fuel passed pin text proof = some t)
    (order : Schedule hash raw tree es)
    (coveredCalls : GroupedAt es (derive hash fuel passed pin text proof).1 t.header.size) :
    ∃ e ∈ es, e.addr = paths pin t ∧ Declared e.tree t.header.table ∧
      ∀ d ∈ t.roots, Declared e.tree d := by
  obtain ⟨e,mem,eq⟩ := (groups_at read coveredCalls).2
  have same := NativeAddress.injective (order.valid e mem)
    (covered (checked_iff.mp read).1).final eq
  have ready := (order.roots e mem).1
  rw [same,paths,Ready] at ready
  refine ⟨e,mem,same,ready.1,?_⟩
  have len : (t.betas.map cell).length = t.roots.length :=
    by rw [List.length_map,(NativeMerkle.lengths read).1]
  intro d hit
  have hd : d ∈ (t.roots.zip (t.betas.map cell)).map Prod.fst := by
    rw [List.map_fst_zip (Nat.le_of_eq len.symm)]
    exact hit
  obtain ⟨x,contains,rfl⟩ := List.mem_map.mp hd
  exact ready.2 x contains

theorem groups (read : readChecked hash fuel passed pin text proof = some t)
    (coveredCalls : Grouped es (derive hash fuel passed pin text proof).1) :
    FoldReads es (scope pin t.header t.shift) (row t.claim) [] t.roots t.betas ∧
      Issued es (paths pin t).bytes :=
  groups_at read (fun _ _ _ _ _ _ => coveredCalls _ _ _ _ _)

theorem declarations {raw : PriorFixation.History} {tree : MerklePrefix.History}
    (read : readChecked hash fuel passed pin text proof = some t)
    (order : Schedule hash raw tree es)
    (coveredCalls : Grouped es (derive hash fuel passed pin text proof).1) :
    ∃ e ∈ es, e.addr = paths pin t ∧ Declared e.tree t.header.table ∧
      ∀ d ∈ t.roots, Declared e.tree d :=
  declarations_at read order (fun _ _ _ _ _ _ => coveredCalls _ _ _ _ _)

-- Bounds count actual interpreter requests, including those on failed
-- branches. A request for a longer XOF prefix is another call.
private theorem scan_count (hash : Suite) (pin : Bytes) (fuel i : Nat) :
    let entries := ((scan pin fuel i).run hash).1
    entries.length ≤ fuel ∧ ∀ e ∈ entries, e.query.width = 32 := by
  induction fuel generalizing i with
  | zero => exact ⟨Nat.le_refl _,fun _ hit => nomatch hit⟩
  | succ fuel ih =>
    rw [scan,Program.run]
    dsimp only
    rw [List.forall_mem_cons,List.length_cons,Nat.succ_le_succ_iff]
    split
    · exact ⟨Nat.zero_le _,rfl,fun _ hit => nomatch hit⟩
    · split
      · exact ⟨Nat.zero_le _,rfl,fun _ hit => nomatch hit⟩
      · exact ⟨(ih _).1,rfl,(ih _).2⟩

theorem selector_count (hash : Suite) (pin : Bytes) :
    ((selector pin).run hash).1.length ≤ NativeProjection.limit :=
  (scan_count hash pin NativeProjection.limit 0).1

theorem selector_width (hash : Suite) (pin : Bytes) :
    ∀ e ∈ ((selector pin).run hash).1, e.query.width = 32 :=
  (scan_count hash pin NativeProjection.limit 0).2

private def cost (hash : Suite) (p : Read A) := (p.run.run hash).1.length

private theorem bind_cost {p : Read A} {f : A → Read B} {n k : Nat}
    (first : cost hash p ≤ n)
    (next : ∀ x, eval hash p = .ok x → cost hash (f x) ≤ k) :
    cost hash (p >>= f) ≤ n+k := by
  change ((p.run >>= ExceptT.bindCont f).run hash).1.length ≤ _
  rw [Program.run_bind,List.length_append]
  apply Nat.add_le_add first
  cases answer : (p.run.run hash).2 with
  | error => exact Nat.zero_le _
  | ok x => exact next x answer

private theorem require_cost {o : Option A} {f : A → Read B} {k : Nat}
    (next : ∀ x, o = some x → cost hash (f x) ≤ k) :
    cost hash (require o >>= f) ≤ k := by
  cases o with
  | none => exact Nat.zero_le _
  | some x => exact next x rfl

theorem blocks_count (hash : Suite) (p : Modulus) (msg : Bytes) (offset fuel : Nat) :
    cost hash (blocksAt p msg offset fuel) ≤ fuel := by
  induction fuel generalizing offset with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    rw [blocksAt,Nat.add_comm fuel]
    apply bind_cost (n:=1)
    · exact Nat.le_refl _
    intro bs _
    dsimp only
    split
    · exact Nat.zero_le _
    · exact ih _

theorem point_count (hash : Suite) (fuel : Nat) (p : Modulus) (pin : Bytes)
    (head : Public) (z : Residue p) (js : List Nat) :
    cost hash (point fuel p pin head z js) ≤ js.length * fuel := by
  induction js with
  | nil => exact Nat.zero_le _
  | cons i js ih =>
    rw [point,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply bind_cost (blocks_count ..)
    intro u _
    split
    · exact Nat.zero_le _
    · exact ih

theorem weight_count (hash : Suite) (fuel : Nat) (p : Modulus)
    (sc : NativeAddress.Scope) (claim : Bytes) (js : List Nat) :
    cost hash (weights fuel p sc claim js) ≤ js.length * fuel := by
  induction js with
  | nil => exact Nat.zero_le _
  | cons i js ih =>
    rw [weights,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply bind_cost (blocks_count ..)
    intro x _
    exact bind_cost (k:=0) ih (fun _ _ => Nat.le_refl _)

theorem fold_count (hash : Suite) (fuel : Nat) (p : Modulus)
    (msg : Bytes) (rs : List Bytes) :
    cost hash (rounds fuel p msg rs) ≤ rs.length * fuel := by
  induction rs generalizing msg with
  | nil => exact Nat.zero_le _
  | cons d rs ih =>
    rw [rounds,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply bind_cost (blocks_count ..)
    intro beta _
    apply bind_cost (k:=0) (ih _)
    rintro ⟨_,_⟩ _
    exact Nat.le_refl _

private theorem pure_cost (x : A) (f : A → Read B) :
    cost hash (pure x >>= f) = cost hash (f x) := rfl

-- The public header limits the extension even when the supplied file
-- would later fail to link to the plan. Count each outside counter,
-- each of the fifteen coefficients and each fold up to the fuel cap.
theorem transcript_count (hash : Suite) (fuel : Nat) (pass : PrimeCheck.test k a = some w)
    (pin : Bytes) (text : String) (proof : Bytes) :
    ((transcript fuel pass pin text proof).run.run hash).1.length ≤
      128*fuel + (15*fuel + (16*fuel + 1)) := by
  change cost hash (transcript ..) ≤ _
  unfold transcript
  dsimp only
  split
  · exact Nat.zero_le _
  rw [pure_cost]
  apply require_cost
  intro head parsed
  have hi := (parse_size parsed).2.1
  have low := (parse_size parsed).1
  have depth : head.size.log2 ≤ 17 := by
    apply Nat.le_of_not_gt
    intro lt
    have := (Nat.le_log2 (by omega : head.size ≠ 0)).mp (show 18 ≤ head.size.log2 by omega)
    omega
  apply require_cost
  intro z _
  split
  · exact Nat.zero_le _
  rw [pure_cost]
  apply require_cost
  rintro ⟨claim,b⟩ _
  apply require_cost
  rintro ⟨rs,tail⟩ sized
  have count : (head.initial::rs).length ≤ 16 := by
    rw [List.length_cons,NativeMerkle.many_length sized]
    omega
  apply require_cost
  rintro ⟨terminal,_⟩ _
  apply bind_cost (point_count ..)
  intro u _
  apply bind_cost (weight_count ..)
  intro ws _
  apply bind_cost (Nat.le_trans (fold_count ..) (Nat.mul_le_mul_right fuel count))
  rintro ⟨betas,msg⟩ _
  apply bind_cost (n:=1) (k:=0)
  · exact Nat.le_refl _
  intro bytes _
  apply require_cost
  intro draws _
  exact Nat.le_refl _

#print axioms selector_width
#print axioms selector_count
#print axioms transcript_count
#print axioms Program.run_bind
#print axioms Program.play_run
#print axioms Program.complete
#print axioms select_eq
#print axioms select_replay
#print axioms derive_eq
#print axioms derive_replay
#print axioms counters
#print axioms outside_calls
#print axioms weight_calls
#print axioms path_call
#print axioms groups_at
#print axioms declarations_at
#print axioms groups
#print axioms declarations
end No.NativeCalls

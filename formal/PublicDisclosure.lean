import PublicPublish
import PublicGold
import SimulationBytePrivacy
import SimulationByteRun

/- Publish the designated values of a checked record, then specialize
   at those exact bytes. Fix the case before any oracle reads. A single
   public experiment covers every record with that disclosure. -/
namespace No.PublicDisclosure
open Encoding (Bytes)
open NativeCalls (Program Entry)
open NativeFri (Suite)
open NativeWorld (Tape hashes pool)
open NativeRaw (Support)
open GoldVerifierInput (Relation)
open GoldShared (Eventually PaddedSource)
open SingleRelease (Source Space)
open PublicStatement (Statement Satisfied read compile)
open PublicGold (accepts Refuses Fixed)
open SimulationVerify (View after accepted emitted)
open GoldFinish (Observer)
open LateMask (Close)
open Distance (count)
set_option exponentiation.threshold 520

variable {plan claims input : ByteArray} {relation : Relation ByteArray}
    {d : Statement} {text : String} {A B : Type}

-- The public case includes its actual order, decimal spelling and LF.
def disclose (plan : ByteArray) (relation : Relation ByteArray) (input : ByteArray) :=
  (PublicPublish.publish plan relation input).map String.toUTF8

-- The private residual assignment is supplied only to the writer.
-- The no-file path is classified separately by the exact public check.
def issue (plan : ByteArray) (relation : Relation ByteArray) (input : ByteArray)
    (h : Suite) (tape : Bytes) : Option Bytes := do
  let cs ← disclose plan relation input
  let .files p (some ys) ← (compile plan relation cs (some input)).toOption | failure
  GoldProducer.issue h .padded p ys tape

theorem unpublished (miss : disclose plan relation input = none) (h : Suite) (tape : Bytes) :
    issue plan relation input h tape = none := by simp [issue,miss]

variable (published : disclose plan relation input = some claims)
    (hit : read plan relation claims = some d)
    (sent : d.render = some text)

include published in
theorem checked :
    ∃ d, read plan relation claims = some d ∧ Satisfied plan relation claims ∧
      ∃ base xs ys, GoldWriterInput.parse plan input = .ok (base,xs) ∧
        Record.check d.base xs = true ∧ d.project xs = some ys ∧
        d.restore ys = some xs ∧ Record.check d.plan ys = true := by
  obtain ⟨line,yes,rfl⟩ := Option.map_eq_some_iff.mp published
  obtain ⟨_,base,xs,_,d,ys,_,parsed,_,_,_,ready,valid,projected,restore,_⟩ :=
    PublicPublish.linked yes
  exact ⟨d,ready,(PublicStatement.exact ready).mpr ⟨_,restore.2⟩,
    base,xs,ys,parsed,valid,projected,restore⟩

include published hit sent in
theorem converted :
    ∃ record, compile plan relation claims (some input) = .ok (.files text.toUTF8 (some record)) ∧
      ∀ h tape, issue plan relation input h tape =
        GoldProducer.issue h .padded text.toUTF8 record tape := by
  obtain ⟨_,got,_,base,xs,ys,parsed,_,projected,_⟩ := checked published
  cases Option.some.inj (got.symm.trans hit)
  have done := (PublicStatement.compile_iff hit sent).mpr ⟨base,xs,ys,parsed,projected,rfl⟩
  exact ⟨_,done,fun _ _ => by simp [issue,published,done,Except.toOption]⟩

def Stopped (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray) :=
  ∀ input, disclose plan relation input = some claims →
    ∀ h tape, issue plan relation input h tape = none

include hit in
private theorem no_files (absent : d.render = none) :
    Refuses plan relation claims ∧ Stopped plan relation claims := by
  have missing : ¬ ∃ s text, read plan relation claims = some s ∧ s.render = some text := by
    rintro ⟨s,t,ready,sent⟩
    cases Option.some.inj (ready.symm.trans hit)
    rw [absent] at sent
    contradiction
  refine ⟨PublicGold.unavailable missing,?_⟩
  intro v hv h tape
  simp only [issue,hv,Option.bind_eq_bind,Option.bind_some]
  cases result : compile plan relation claims (some v) with
  | error => rfl
  | ok output =>
    cases output with
    | direct => rfl
    | files p a =>
      obtain ⟨a,b,got,sent,_⟩ := PublicStatement.files result
      exact False.elim (missing ⟨a,b,got,sent⟩)

include hit in
private theorem unrenderable (pending : d.plan.gates ≠ []) (absent : d.render = none)
    (v : Option ByteArray) : ∃ msg, compile plan relation claims v = .error msg := by
  cases result : compile plan relation claims v with
  | error msg => exact ⟨msg,rfl⟩
  | ok output =>
    cases output with
    | direct =>
      obtain ⟨_,_,ready,empty⟩ := PublicStatement.direct_result.mp result
      cases Option.some.inj (ready.symm.trans hit)
      exact False.elim (pending empty)
    | files =>
      obtain ⟨_,_,ready,render,_⟩ := PublicStatement.files result
      cases Option.some.inj (ready.symm.trans hit)
      rw [absent] at render
      contradiction

include hit sent in
private theorem unsupported (no : GoldPaddedWriter.source 256 text = none) :
    Stopped plan relation claims := by
  intro v hv h tape
  obtain ⟨record,done,same⟩ := converted hv hit sent
  obtain ⟨_,parse,_⟩ := PublicGold.assignment hit sent done
  rw [same,GoldProducer.issue,GoldWriterInput.prepare,parse]
  simp [no,Except.toOption]

-- The public input files are fixed. A view includes both query logs
-- and program results, the optional file and the actual reader verdict.
def observe {P : Record.Plan} (src : Source P) (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A)
    (plan : ByteArray) (relation : Relation ByteArray) (claims input : ByteArray)
    (z : Tape × Bytes) : View B A :=
  let h := hashes z.1
  let first := before.run h
  let out := issue plan relation input h z.2
  let result := (after src probe first out).run h
  (first,out,result.1,result.2.1,(out.map (accepts plan relation claims .padded h)).getD false)

noncomputable section

def views {P : Record.Plan} (src : Source P) (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A) (space : Space P)
    (plan : ByteArray) (relation : Relation ByteArray) (claims input : ByteArray) :=
  (GoldPaddedRate.population P space.suites).map (observe src before probe plan relation claims input)

variable {before : Program B} {probe : List Entry × B → RawPrivacy.Observer A}
    {history : List Bytes} {obs : Observer} {s : Support} {h : Nat} {Q N : Nat}
    {early : NativeIdeal.Budget before Q} {later : SimulationVerify.ProbeBudget before probe N}

include hit sent in
private theorem replay (src : PaddedSource d.plan text) (space : Space d.plan)
    {record : ByteArray} (same : ∀ h tape, issue plan relation input h tape =
      GoldProducer.issue h .padded text.toUTF8 record tape) :
    views src.val before probe space plan relation claims input =
      GoldWire.observations src.val before probe text.toUTF8 record none space := by
  apply List.map_congr_left
  intro z _
  simp only [observe,GoldWire.observe,same,funext (PublicGold.reader hit sent .padded (hashes z.1))]

def margin (Q N old : Nat) :=
  3*2^256 + (3*2^254 + 2^256*(N + GoldFinish.perFile 256) + 2^256*(Q + old))

theorem margin_eq (Q N old : Nat) :
    margin Q N old = 3*2^254 + (Q + N + old + 23212055 + 3)*2^256 := by
  rw [margin,show GoldFinish.perFile 256 = 23212055 by decide]
  omega

def visible (claims : ByteArray) (text : String) (v : View B A) :=
  (claims,text.toUTF8,v)

private theorem missed (src : PaddedSource d.plan text) (space : Space d.plan)
    {record : ByteArray} (same : ∀ h tape, issue plan relation input h tape =
      GoldProducer.issue h .padded text.toUTF8 record tape) :
    count (views src.val before probe space plan relation claims input) (fun v => accepted v = false) =
    count (GoldPaddedRate.population d.plan space.suites) (fun z =>
      ¬ PublicGold.Delivered plan relation claims text record .padded (hashes z.1) z.2) := by
  rw [views,Proximity.count_map]
  apply congrArg (count _)
  funext z
  apply propext
  simp only [observe,accepted,same,PublicGold.Delivered]
  cases GoldProducer.issue (hashes z.1) .padded text.toUTF8 record z.2 <;> simp

-- A successful simulator draw has a coherent continuation and a
-- verdict from the public-case reader. Exhaustion still calls the probe.
include hit sent in
private theorem finite_seen (src : PaddedSource d.plan text) (space : Space d.plan)
    (f : RawManifest.Profile before (after src.val probe)) {v : View B A}
    (mem : v ∈ SimulationBytes.distribution src.val space f.N 256 before (after src.val probe)) :
    Fixed.Seen (d:=d) plan relation claims src.val probe v := by
  obtain ⟨x,_,inside⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp inside
  have eq (suite : Suite) : accepts plan relation claims .padded suite =
      GoldCRTReader.verify suite src.val.fuel .padded src.val.text := by
    rw [src.property.1,src.property.2]
    exact funext fun _ => (PublicGold.reader hit sent _ _ _).trans
      (GoldVerifierInput.plain_plan (GoldValues.plan_size (PublicStatement.render_ok sent).2.2.1) _)
  simp only [Fixed.Seen,eq,SimulationBytes.replay]
  exact SimulationBytes.verdict src.val _ _ _ before probe f (NativeWorld.xof x) _ _

def WriterBound (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)
    {d : Statement} {text : String} (src : PaddedSource d.plan text)
    (probe : List Entry × B → RawPrivacy.Observer A) (w : Nat) (out : List (View B A)) :=
  0 < out.length ∧
  2^256 * w * count out (fun v => accepted v = false) ≤
    GoldPaddedRate.price w (2^20+68) * out.length ∧
  ∀ v ∈ out, Fixed.Seen (d:=d) plan relation claims src.val probe v ∧ accepted v = emitted v

private theorem records (ok : Fixed plan relation claims d text history before probe obs early later s h)
    (src : PaddedSource d.plan text) (sat : Satisfied plan relation claims) :
    ∃ space : Space d.plan, space.support = s ∧ space.blocks = h ∧
      let f := SimulationVerify.profile src.val before probe early later
      let worlds := (pool s h).length
      let ideal := SimulationDemand.ideal f.N before (after src.val probe) src.val space
      0 < ideal.length ∧
      ∀ input, disclose plan relation input = some claims →
        let out := views src.val before probe space plan relation claims input
        out.length = (GoldPaddedRate.population d.plan (pool s h)).length ∧
        WriterBound (d:=d) plan relation claims src probe worlds out ∧
        Close 1 (margin Q N history.length) out ideal := by
  obtain ⟨space,rfl,rfl,all⟩ := ok.padded src
  obtain ⟨live,_,_,row⟩ := all sat
  refine ⟨space,rfl,rfl,live,?_⟩
  intro input published out
  obtain ⟨result,done,same⟩ := converted published ok.derived ok.rendered
  obtain ⟨pos,size,rate,near,trace⟩ := row input result done
  have eq : out = _ := replay (before:=before) (probe:=probe) ok.derived ok.rendered src space same
  have counted := missed (before:=before) (probe:=probe) (claims:=claims) src space same
  rw [← eq] at pos size near trace
  rw [SingleRelease.Space.suites] at counted
  rw [← counted,← size] at rate
  have cost : GoldWriterRelease.cost history
      (SimulationVerify.profile src.val before probe early later) 256 = margin Q N history.length := by
    simp only [GoldWriterRelease.cost,SimulationVerify.profile,margin,src.property.2]
    rfl
  rw [cost] at near
  exact ⟨size,⟨pos,rate,trace⟩,near⟩

-- All records in this statement are compared on the same allocation.
-- Expose the case file and the derived plan verbatim, never the two
-- private assignment files or a prover cursor.
def Privacy (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)
    {d : Statement} {text : String} (src : PaddedSource d.plan text)
    (before : Program B) (probe : List Entry × B → RawPrivacy.Observer A)
    (Q N prior : Nat) (s : Support) (h : Nat) :=
  ∃ space : Space d.plan, space.support = s ∧ space.blocks = h ∧
    let worlds := pool s h
    let budget := N + GoldFinish.perFile 256
    let exact := SimulationDemand.ideal budget before (after src.val probe) src.val space
    let sim := SimulationBytes.distribution src.val space budget 256 before (after src.val probe)
    let out := views src.val before probe space plan relation claims
    let showFile := visible (B:=B) (A:=A) claims text
    let e := margin Q N prior
    let total := e + 2*2^256
    0 < exact.length ∧ 0 < sim.length ∧
    (∀ v ∈ sim, Fixed.Seen (d:=d) plan relation claims src.val probe v) ∧
    2^512 * count sim SimulationVerify.rejected ≤ total * sim.length ∧
    2^512 * worlds.length * count sim (fun v => accepted v = false) ≤
      (2^256 * GoldPaddedRate.price worlds.length (2^20+68) + total * worlds.length) * sim.length ∧
    (∀ v, disclose plan relation v = some claims →
      (out v).length = (GoldPaddedRate.population d.plan worlds).length ∧
      WriterBound (d:=d) plan relation claims src probe worlds.length (out v) ∧
      Close 1 e (out v) exact ∧
      Close 1 total ((out v).map showFile) (sim.map showFile)) ∧
    ∀ left right, disclose plan relation left = some claims →
      disclose plan relation right = some claims →
      Close 1 (2*e) ((out left).map showFile) ((out right).map showFile)

theorem common (ok : Fixed plan relation claims d text history before probe obs early later s h)
    (src : PaddedSource d.plan text) (origin : ∃ v, disclose plan relation v = some claims) :
    Privacy (d:=d) plan relation claims src before probe Q N history.length s h := by
  obtain ⟨v,published⟩ := origin
  obtain ⟨_,_,sat,_⟩ := checked published
  obtain ⟨space,rfl,rfl,live,row⟩ := records ok src sat
  let f := SimulationVerify.profile src.val before probe early later
  have amount : f.N = N + GoldFinish.perFile 256 := by
    change N + GoldFinish.perFile src.val.fuel = _
    rw [src.property.2]
  change 0 < (SimulationDemand.ideal f.N before (after src.val probe) src.val space).length at live
  have step := (SimulationBytes.demand src.val f.N 256 before (after src.val probe) space (by decide)).symm
  obtain ⟨_,real,near⟩ := row v published
  have close := BatchHybrid.chain live near step
  have events := SimulationVerify.events real.1 (fun _ hv => (real.2.2 _ hv).2) close
  have rate := GoldShared.simulated_rate real.1 real.2.1 close
  refine ⟨space,rfl,rfl,?_⟩
  rw [← amount]
  refine ⟨live,SimulationBytes.positive ..,
    fun _ mem => finite_seen ok.derived ok.rendered src space f mem,events.1,rate,?_,?_⟩
  · intro input shown
    obtain ⟨len,valid,same⟩ := row input shown
    exact ⟨len,valid,same,(BatchHybrid.chain live same step).map _⟩
  · intro left right a b
    rw [Nat.two_mul]
    exact (BatchHybrid.chain live (row left a).2.2 (row right b).2.2.symm).map _

/-- The case file has already been published when these alternatives
    are determined. A direct check uses no proof file. Failure to render
    rejects proof submissions. Failure of padded admission prevents the
    padded writer from issuing a file. -/
def Result (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)
    (history : List Bytes) (before : Program B) (probe : List Entry × B → RawPrivacy.Observer A)
    (Q N : Nat) :=
  ∃ d, read plan relation claims = some d ∧ Satisfied plan relation claims ∧
    if d.plan.gates = [] then
      compile plan relation claims none = .ok .direct ∧
      Refuses plan relation claims ∧ Stopped plan relation claims
    else
      match d.render with
      | none =>
        (∀ v, ∃ msg, compile plan relation claims v = .error msg) ∧
        Refuses plan relation claims ∧ Stopped plan relation claims
      | some text =>
        compile plan relation claims none = .ok (.files text.toUTF8 none) ∧
        (∀ v, disclose plan relation v = some claims →
          ∃ record, compile plan relation claims (some v) =
            .ok (.files text.toUTF8 (some record))) ∧
        ((GoldPaddedWriter.source 256 text = none ∧ Stopped plan relation claims) ∨
          ∃ src : PaddedSource d.plan text,
            GoldPaddedWriter.source 256 text = some ⟨d.plan,src.val⟩ ∧
            Eventually (Privacy (d:=d) plan relation claims src before probe Q N history.length))

theorem bounded (origin : ∃ v, disclose plan relation v = some claims)
    (history : List Bytes) (before : Program B) (probe : List Entry × B → RawPrivacy.Observer A)
    (early : NativeIdeal.Budget before Q) (later : SimulationVerify.ProbeBudget before probe N) :
    Result plan relation claims history before probe Q N := by
  obtain ⟨input,found⟩ := origin
  obtain ⟨d,hit,sat,_⟩ := checked found
  refine ⟨d,hit,sat,?_⟩
  by_cases empty : d.plan.gates = []
  · rw [if_pos empty]
    have none : d.render = none := by
      cases result : d.render with
      | none => rfl
      | some _ => exact False.elim ((PublicStatement.render_ok result).1 empty)
    exact ⟨PublicStatement.direct_result.mpr ⟨rfl,d,hit,empty⟩,no_files hit none⟩
  rw [if_neg empty]
  cases sent : d.render with
  | none => exact ⟨unrenderable hit empty sent,no_files hit sent⟩
  | some text =>
    refine ⟨PublicStatement.exported hit sent,?_,?_⟩
    · intro v hv
      obtain ⟨record,done,_⟩ := converted hv hit sent
      exact ⟨_,done⟩
    cases source : GoldPaddedWriter.source 256 text with
    | none => exact .inl ⟨rfl,unsupported hit sent source⟩
    | some pair =>
      obtain ⟨P,src⟩ := pair
      have eq := GoldPaddedWriter.source_text source
      have parsed := src.parsed
      rw [eq.1] at parsed
      have same := Option.some.inj (parsed.symm.trans (PublicStatement.render_ok sent).2.2.1)
      subst P
      let observer : Observer := .done []
      obtain ⟨a,n,all⟩ := GoldShared.bounded observer history before probe early later parsed
      refine .inr ⟨⟨src,eq⟩,rfl,a,n,?_⟩
      intro support blocks sub room
      exact common ⟨hit,sent,all sub room⟩ ⟨src,eq⟩ ⟨_,found⟩

/-- The case bytes may be computed from a private record. They are
    fixed before the prelude runs or the suite and proof tapes are drawn. -/
theorem correct (origin : ∃ v, disclose plan relation v = some claims)
    (history : List Bytes) (before : Program B) (probe : List Entry × B → RawPrivacy.Observer A) :
    let f := RawManifest.plan before probe
    Result plan relation claims history before probe f.Q f.N := by
  obtain ⟨prior,later⟩ := SimulationVerify.budgets before probe (RawManifest.plan before probe)
  exact bounded origin history before probe prior later

-- Two different assignments disclose the square of a shared sum.
-- The sum and square were absent from the original plan.
#guard Id.run do
  let p := "NO-NAT-1 16\nv\nv\nk 10\nlt 0 2\nlt 1 2\n".toUTF8
  let src := "pair : nat -> nat -> type
pair x y = lt x 10 & lt y 10
  where
    public score = mul total total
    total = add x y
%query pair X Y"
  let a := "$values 1 6\n".toUTF8
  let b := "$values 2 5\n".toUTF8
  let rel := GoldVerifierInput.Relation.natural src.toUTF8
  let some cs := disclose p rel a | return false
  let .ok (.files l (some u)) := compile p rel cs (some a) | return false
  let .ok (.files r (some v)) := compile p rel cs (some b) | return false
  let some source := String.fromUTF8? l | return false
  return cs == "score=49\n".toUTF8 && disclose p rel b == some cs &&
    l == r && u != v && (GoldPaddedWriter.source 256 source).isSome &&
    (disclose p rel "$values 11 0\n".toUTF8).isNone

-- Exact check, with no proof file.
#guard Id.run do
  let p := "NO-NAT-1 16\nv\nk 10\nlt 0 1\n".toUTF8
  let rel := GoldVerifierInput.Relation.natural
    "digit : nat -> type\ndigit x = lt x 10\n%query digit public X".toUTF8
  let some cs := disclose p rel "$values 7\n".toUTF8 | return false
  let .ok .direct := compile p rel cs none | return false
  return cs == "1=7\n".toUTF8

-- Compilation succeeds but a positive divisor cap prevents padded issuance.
#guard Id.run do
  let p := "NO-NAT-1 256\nv\nv\nv\nk 9\neq 0 1\nlt 2 3\n".toUTF8
  let rel := GoldVerifierInput.Relation.natural
    "p : nat -> nat -> nat -> type\np x y z = not (ne x y) & lt z 9\n%query p X Y public Z".toUTF8
  let xs := "$values 2 2 3\n".toUTF8
  let some cs := disclose p rel xs | return false
  let .ok (.files file (some _)) := compile p rel cs (some xs) | return false
  let some text := String.fromUTF8? file | return false
  return (GoldPaddedWriter.source 256 text).isNone

#print axioms margin_eq
#print axioms unpublished
#print axioms checked
#print axioms converted
#print axioms common
#print axioms bounded
#print axioms correct
end
end No.PublicDisclosure

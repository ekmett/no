import GoldWriterScan
import GoldWriterHeader
import GoldWriterSpace
import GoldPaddedCursor

/- Keep each refusal as an ordinary outcome. Only the frame is
   observable. The byte cursor is private and can stop at any time. -/
namespace No.GoldWriterScan
open Encoding (Bytes decode)
open Distance (count total)
open ProverBytes (Draw tape)
open Sampling (draws)
open LateMask (B)
open GoldPaddedTape (scan)
noncomputable section
open Classical
set_option exponentiation.threshold 520

variable {A X : Type} {q : Nat}

def Dist (n e : Nat) (ideal : List A) (run : Bytes → A) :=
  ∀ m, n ≤ m → LateMask.Close 1 e ideal ((tape m).map run)

theorem dist_iff {n e : Nat} {ideal : List A} {run : Bytes → A} :
    Dist n e ideal run ↔
    ∀ event, Law n e (count ideal event) ideal.length (fun bs => event (run bs)) := by
  unfold Dist LateMask.Close Law
  simp only [List.length_map,Proximity.count_map,Nat.one_mul,Nat.mul_assoc,
    Nat.mul_comm,Nat.mul_left_comm]
  exact ⟨fun h f m le => h m le f,fun h m le f => h f m le⟩

theorem stage (d : Draw q) (pos : 0 < d.width) (half : d.span ≤ q+q)
    {L : Nat} (range : L ≤ 512) (k n e D : Nat)
    (ideal : List (Fin q) → List A) (run : List (Fin q) → Bytes → A)
    (law : ∀ xs ∈ draws (List.finRange q) k,
      (ideal xs).length = D ∧ Dist n e (ideal xs) (run xs))
    {goal : Bytes → A} (step : ∀ bs xs rest, scan d k bs = some (xs,rest) → goal bs = run xs rest) :
    Dist (d.width*words k L+n) (e+overhead L)
      ((draws (List.finRange q) k).flatMap ideal) goal := by
  apply dist_iff.mpr
  intro event
  have eq : ((draws (List.finRange q) k).flatMap ideal).length =
      (draws (List.finRange q) k).length * D := by
    rw [List.length_flatMap,List.map_congr_left (g:=fun _ => D)
      (by intro a mem; exact (law a mem).1),List.map_const',List.sum_replicate_nat]
  rw [eq,flat]
  apply through d pos half range k n e D (fun xs bs => event (run xs bs))
  · intro xs mem
    rw [← (law xs mem).1]
    refine ⟨?_,dist_iff.mp (law xs mem).2 event⟩
    rw [← Distance.filter_count]
    exact List.length_filter_le ..
  · intro bs xs rest hit yes
    rwa [step bs xs rest hit]

theorem fixed {n e : Nat} (a : A) (xs : List X) :
    Dist n e (xs.map fun _ => a) (fun _ => a) := by
  intro _ _ event
  simp only [Proximity.count_map,List.length_map]
  have h {Y : Type} (ys : List Y) :
      count ys (fun _ => event a) = if event a then ys.length else 0 := by
    induction ys with
    | nil => simp [count,total]
    | cons b ys ih =>
      rw [Distance.cons,ih]
      split <;> simp [Nat.add_comm]
  rw [h,h]
  split <;> grind

theorem gold {L : Nat} (range : L ≤ 512) (k : Nat)
    (value : List Goldilocks.F → A) {run : Bytes → A}
    (step : ∀ bs xs rest, scan ProverBytes.gold k bs = some (xs,rest) → run bs = value xs) :
    Dist (8*words k L) (overhead L) ((LateMask.ideal Goldilocks.modulus k).map value) run := by
  have h := stage ProverBytes.gold (by decide) (by decide) range k 0 0 1
    (fun xs => [value xs]) (fun xs _ => value xs)
    (fun xs _ => ⟨rfl,fixed (value xs) [()]⟩) (goal:=run) step
  rw [Nat.add_zero,Nat.zero_add] at h
  have eq (xs : List (List (Fin Goldilocks.p))) : (xs.flatMap fun x => [value x]) = xs.map value := by
    induction xs <;> simp_all only [List.flatMap_nil,List.map_nil,List.flatMap_cons, List.singleton_append,List.map_cons]
  erw [eq] at h
  exact h

open NativeFri (Suite)
open SingleRelease (Source)
open NativeProjection (Selection)
open GoldPaddedWriter (context start finish render)
open GoldPaddedTape (Prior)
open GoldWriterSpace (Table Supply bits tail)
open ProtectedBytes (firstCount remaining)
open LinkedComplete (Field)
open ProtectedPrefix (field outside)
open ProtectedCausal (base)
open SaltedBatch (Salts)

variable {P : Record.Plan} (hash : Suite) (c : Source P) (ws : List Nat)
  (t : Prior) (s : Supply P) (sel : Selection)

def branch (cs : List (Field sel)) (pads : List Goldilocks.F) : Option Bytes := do
  let p := context hash c t
  let z := start p P ws t
  let n := GoldPaddedWriter.native p P t ws sel cs
  let u ← outside p P sel z.root n.trace n.aux
  render hash c ws (sel:=sel) ⟨t,cs,u,pads⟩

def runTail (cs : List (Field sel)) (tape : Bytes) : Option Bytes :=
  (GoldPaddedTape.early P tape).bind fun x => branch hash c ws t sel cs x.1

def runNative (tape : Bytes) : Option Bytes :=
  let p := context hash c t
  (finish p P ws t (start p P ws t) sel tape).map Prod.fst

theorem ran {bs rest : Bytes} {cs : List (Field sel)}
    (read : GoldPaddedTape.native P sel bs = some (cs,rest)) :
    runNative hash c ws t sel bs = runTail hash c ws t sel cs rest := by
  let p := context hash c t
  let z := start p P ws t
  let n := GoldPaddedWriter.native p P t ws sel cs
  simp only [runNative,finish,runTail,read,Option.bind_eq_bind,Option.bind_some,branch,render]
  cases hit : outside p P sel z.root n.trace n.aux with
  | none =>
    cases last : GoldPaddedTape.early P rest <;> rfl
  | some u =>
    let claim := n.table.claim u
    let st := GoldPaddedWriter.fold p P z n u claim
    cases last : GoldPaddedTape.early P rest <;>
      cases ready : st.ok <;> cases spec : GoldPaddedMix.spec P sel u claim <;>
      dsimp only [st,claim,n,z,p] at ready spec <;>
      simp only [Option.bind_some,ready,spec,guard] <;> try rfl
    have erase (x : Option Bytes) (l : Bytes) :
        (x.bind fun b => some (b,l)).map Prod.fst = x := by cases x <;> rfl
    exact erase _ _

def need (P : Record.Plan) := 2*ProtectedPrefix.rows P + 3*GoldRequest.spares P
def later (P : Record.Plan) (L : Nat) :=
  32*words (need P) L + 8*words (remaining P) L
def budget (P : Record.Plan) (L : Nat) := 8*words (firstCount P) L + later P L

variable {L : Nat}

theorem selected (range : L ≤ 512) :
    Dist (later P L) (overhead L + overhead L)
      ((GoldWriterSpace.native P sel).flatMap fun cs =>
        (tail P).map (branch hash c ws t sel cs))
      (runNative hash c ws t sel) := by
  have half : (ProtectedBytes.native sel).span ≤ sel.field.q + sel.field.q := by
    change 2^254 ≤ sel.field.q + sel.field.q
    have min : 2^253 < sel.field.q := (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).1
    omega
  apply stage (ProtectedBytes.native sel) (by decide : 0 < 32) half range (need P)
    (8*words (remaining P) L) (overhead L) (tail P).length
    (fun xs => (tail P).map (branch hash c ws t sel xs)) (runTail hash c ws t sel)
  · intro cs _
    refine ⟨List.length_map ..,gold range (remaining P) (branch hash c ws t sel cs) ?_⟩
    intro bs pads rest hit
    have read : GoldPaddedTape.early P bs = some (pads,rest) := hit
    rw [runTail,read]
    rfl
  · exact fun _ _ _ read => ran hash c ws t sel read

def laterIdeal := (tail P).flatMap fun pads =>
  s.tables.map fun f => GoldPaddedWriter.ideal hash c ws t f pads

def runLater (bs : Bytes) : Option Bytes :=
  let p := context hash c t
  (field p P (start p P ws t).root).bind fun sel => runNative hash c ws t sel bs

theorem later_law (range : L ≤ 512) :
    Dist (later P L) (overhead L + overhead L) (laterIdeal hash c ws t s)
      (runLater hash c ws t) := by
  unfold laterIdeal runLater GoldPaddedWriter.ideal
  let p := context hash c t
  let z := start p P ws t
  dsimp only
  cases hit : field p P z.root with
  | none =>
    simp only [Option.bind_eq_bind,Option.bind_none]
    have h := fixed (n:=later P L) (e:=overhead L + overhead L) (A:=Option Bytes) none
      ((tail P).flatMap fun _ => s.tables)
    rwa [List.map_flatMap] at h
  | some sel =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    have relevant : GoldWriterSpace.Relevant sel := ⟨_,_,NativeProjection.first hit⟩
    obtain ⟨m,pos,proj⟩ := s.projects sel relevant
    have copy := ProtectedCounts.lift_copies (fun cs =>
        (tail P).map (branch hash c ws t sel cs)) proj
    rw [List.flatMap_map] at copy
    have order := MaskedView.swap (tail P) s.tables
      (fun pads f => branch hash c ws t sel (f sel) pads)
    intro width room
    exact ProtectedCounts.close_copies (selected hash c ws t sel range width room) pos
      (order.trans copy)

open GoldWriterHeader (Keys)
open OrdinaryPrivacy (RecordInput)
variable {xs : List Nat} {w : RecordInput P} (b : MerklePrefix.Pin)
  (keys : Keys) (salt : GoldWriterHeader.Salts P)

def drawsAt (salt : Salts) :=
  (bits P).flatMap fun bs => laterIdeal hash c ws ⟨keys.val,b,salt,bs⟩ s

def issue (xs : List Nat) (body : Bytes) :=
  (GoldPaddedWriter.prove hash c.fuel c.text xs
    (GoldWriterHeader.join b.val keys salt body)).map Prod.fst

theorem issued (range : L ≤ 512) (valid : Record.check P xs = true)
    (orig : SingleRelease.Original w xs) :
    Dist (budget P L) (3*overhead L)
      (drawsAt hash c w.r.words s b keys (SimulationStep.table P salt.val))
      (issue hash c b keys salt xs) := by
  rw [show 3*overhead L = overhead L + overhead L + overhead L by omega]
  apply stage ProverBytes.gold (by decide) (by decide) range (firstCount P)
    (later P L) (overhead L+overhead L) ((tail P).length*s.tables.length)
    (fun bits => laterIdeal hash c w.r.words
      ⟨keys.val,b,SimulationStep.table P salt.val,bits⟩ s)
    (fun bits => runLater hash c w.r.words ⟨keys.val,b,SimulationStep.table P salt.val,bits⟩)
  · intro _ _
    refine ⟨?_,later_law _ _ _ _ _ range⟩
    simp only [laterIdeal,List.length_flatMap,List.length_map,
      List.map_const',List.sum_replicate_nat]
  · intro bs bits rest hit
    let t : Prior := ⟨keys.val,b,SimulationStep.table P salt.val,bits⟩
    let p := context hash c t
    let z := start p P w.r.words t
    rw [issue,GoldPaddedWriter.prove_eq]
    simp only [GoldPaddedWriter.file,GoldPaddedWriter.beginProof,
      GoldPaddedWriter.prepare valid orig,Option.bind_eq_bind,Option.bind_some,
      GoldWriterHeader.prior b.property keys salt hit,runLater]
    cases field p P z.root <;> rfl

#print axioms stage
#print axioms ran
#print axioms selected
#print axioms later_law
#print axioms issued
end
end No.GoldWriterScan

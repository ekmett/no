import LinkedBatch
import GoldModulesProducer

/- Fix one public sibling snapshot and its padded plan. Each request
   may choose a private graph after seeing earlier releases and reads.
   Refusals remain in the transcript and consume an attempt. -/
namespace No.GoldModulesBatch
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target target valuesText)
open NativeCalls (Program)
open SingleRelease (Space)
open LinkedBatch

structure Case where
  snap : Snapshot
  t : Target snap
  built : target snap = some t
  src : GoldShared.PaddedSource t.tape t.text

def Case.fromSnapshot (snap : Snapshot) : Option Case :=
  match built : target snap with
  | none => none
  | some t => (paddedSource t.decoded).map fun src => ⟨snap,t,built,src⟩

theorem Case.roundtrip (c : Case) : Case.fromSnapshot c.snap = some c := by
  obtain ⟨snap,t,built,src⟩ := c
  dsimp only [Case.fromSnapshot]
  split
  · grind
  · rename_i _ hit
    cases Option.some.inj (built.symm.trans hit)
    rw [paddedSource_eq _ src]
    rfl

variable {A B : Type} (c : Case)

def Checked (graph : ByteArray) :=
  (GoldModulesWriter.project c.snap graph).isSome = true

def project (graph : ByteArray) : Option (List Nat) := do
  let (_,full) ← GoldModulesWriter.project c.snap graph
  GoldPlainReceipt.assignment full

theorem linked {graph : ByteArray} (ok : Checked c graph) :
    ∃ dag full xs, GoldSpine.Original graph dag ∧
      valuesText dag c.snap = some full ∧
      GoldModules.Projection dag full c.t xs ∧ project c graph = some xs := by
  obtain ⟨⟨_,full⟩,hit⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨dag,raw,_,values⟩ := GoldModulesWriter.project_iff.mp hit
  obtain ⟨t,xs,p⟩ := GoldModules.projected values
  cases Option.some.inj (p.built.symm.trans c.built)
  refine ⟨dag,full,xs,raw,values,p,?_⟩
  simp only [project,hit,Option.bind_eq_bind,Option.bind_some,p.spelling]
  exact (GoldValues.encoded c.t.decoded p.checked).2.2

def Case.link : Link where
  X := Snapshot
  publicData := c.snap
  P := c.t.tape
  text := c.t.text
  src := c.src
  ready := Checked c
  project := project c
  issue := fun graph h => GoldModulesWriter.issue h .padded c.snap graph
  read := GoldModules.read c.snap .padded
  writer := by
    intro graph ok
    obtain ⟨dag,full,xs,raw,values,p,read⟩ := linked c ok
    refine ⟨xs,read,p.checked,fun h tape => ?_⟩
    rw [← raw.2,GoldModulesWriter.issue_eq values p.plan,p.spelling]
    rfl
  reader := fun h b => GoldModules.verify_eq c.built h 256 .padded b

variable (r : Nat) (pre : Program B) (caller : Caller B A) (old : List Encoding.Bytes)

theorem adaptive (first : ∃ graph, Checked c graph) :
    let f := BatchManifest.plan r pre (BatchAdaptive.post (strategy c.link r caller))
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.t.tape, s.support = support ∧ s.blocks = horizon ∧
        BatchRelease.Logs f s ∧ BatchRelease.Stable c.src.val s ∧
        Privacy c.link s r pre caller (margin r f.Q f.N old.length)) :=
  LinkedBatch.adaptive c.link r pre caller old first

theorem audited (first : ∃ graph, Checked c graph) {Q N : Nat}
    (early : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → Calls (caller (pre.run h)) r N) :
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.t.tape, s.support = support ∧ s.blocks = horizon ∧
        Privacy c.link s r pre caller (margin r Q (N + r*GoldFinish.perFile 256) old.length)) :=
  LinkedBatch.audited c.link r pre caller old first early later

-- Swap linear arguments after a refusal. Two empty tapes produce
-- two visible refusals, with a different valid record at each request.
#guard Id.run do
  let snap : Snapshot := ⟨⟨"main",false,"%import lib\n%open lib\n%synth use : 1 x y : a. b\n"⟩,
    [⟨"lib",true,"Two choices\n\n> a : type\n> b : type\n> f : a -o a -o b\n"⟩]⟩
  let graph := fun i j => String.toUTF8 <| String.intercalate "\n" [
    "NO-LF-1","type","const lib::a 0","const lib::b 0","pi 1 1 2","pi 1 1 3",
    "arrow 1 1 2","arrow 1 1 5","const lib::f 6","var " ++ i,"app 7 8",
    "var " ++ j,"app 9 10","lam 11","lam 12","bind use 4 13",""]
  let some c := Case.fromSnapshot snap | return false
  let choose : Policy Unit := fun past => match past.2 with
    | [] => graph "1" "0"
    | [.release none] => graph "0" "1"
    | _ => ByteArray.empty
  let caller : Caller Unit Unit := fun _ => .attempt fun _ _ =>
    .attempt fun _ _ => .stop ()
  let h : NativeFri.Suite := ⟨fun _ n => List.replicate n 0,fun _ n => List.replicate n 0⟩
  let act := attempt c.link choose h []
  let out := GoldWriterBatch.execute (.done ()) (strategy c.link 2 caller) h [act,act]
  let [.release none,.release none] := out.2.1 | return false
  let some a := project c (choose (out.1,[])) | return false
  let some b := project c (choose (out.1,out.2.1.take 1)) | return false
  return a != b && out.2.2 == some ([false,false],some ()) && (project c (graph "0" "0")).isNone

#print axioms Case.roundtrip
#print axioms linked
#print axioms adaptive
#print axioms audited
end No.GoldModulesBatch

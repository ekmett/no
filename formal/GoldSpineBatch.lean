import LinkedBatch
import GoldSpineProducer

/- One original source file and its syntax path determine the public
   plan. A different raw graph can be supplied at each reached request.
   The public reader receives the source and a proof on emission. -/
namespace No.GoldSpineBatch
open Applications (Target target planText valuesText)
open NativeCalls (Program)
open SingleRelease (Space)
open LinkedBatch

structure Case where
  path : String
  input : ByteArray
  source : String
  original : GoldSpine.Original input source
  t : Target source path
  built : target source path = some t
  src : GoldShared.PaddedSource t.program.tape t.text

def Case.fromFile (path : String) (input : ByteArray) : Option Case :=
  match h : GoldSpine.decode input with
  | none => none
  | some source =>
    match built : target source path with
    | none => none
    | some t =>
      (paddedSource t.decoded).map fun src =>
        ⟨path,input,source,GoldSpine.decode_iff.mp h,t,built,src⟩

theorem Case.roundtrip (c : Case) : Case.fromFile c.path c.input = some c := by
  obtain ⟨path,input,source,original,t,built,src⟩ := c
  have hit := GoldSpine.decode_iff.mpr original
  dsimp only [Case.fromFile]
  split
  · grind
  · rename_i _ eq
    cases Option.some.inj (hit.symm.trans eq)
    split
    · grind
    · rename_i _ eq'
      cases Option.some.inj (built.symm.trans eq')
      rw [paddedSource_eq _ src]
      rfl

variable {A B : Type} (c : Case)

def Checked (graph : ByteArray) :=
  (GoldSpineWriter.project c.path c.input graph).isSome = true

def project (graph : ByteArray) : Option (List Nat) := do
  let (_,full) ← GoldSpineWriter.project c.path c.input graph
  GoldPlainReceipt.assignment full

-- Successful projection through the actual writer suffices. No added
-- assumption of source inhabitation or a supplied physical policy.
theorem linked {graph : ByteArray} (ok : Checked c graph) :
    ∃ dag full xs, GoldSpine.Original graph dag ∧
      valuesText dag c.source c.path = some full ∧
      GoldSpine.Projection dag full c.t xs ∧ project c graph = some xs := by
  obtain ⟨⟨text,full⟩,hit⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨src,dag,original,raw,_,values⟩ := GoldSpineWriter.project_iff.mp hit
  cases Option.some.inj (original.1.2.symm.trans c.original.1.2)
  obtain ⟨t,xs,p⟩ := GoldSpine.projected values
  cases Option.some.inj (p.built.symm.trans c.built)
  refine ⟨dag,full,xs,raw,values,p,?_⟩
  simp only [project,hit,Option.bind_eq_bind,Option.bind_some,p.spelling]
  exact (GoldValues.encoded c.t.decoded p.checked).2.2

def Case.link : Link where
  X := String × ByteArray
  publicData := (c.path,c.input)
  P := c.t.program.tape
  text := c.t.text
  src := c.src
  ready := Checked c
  project := project c
  issue := fun graph h => GoldSpineWriter.issue h .padded c.path c.input graph
  read := fun h b => GoldSpine.verify h 256 .padded c.input b c.path
  writer := by
    intro graph ok
    obtain ⟨dag,full,xs,raw,values,p,read⟩ := linked c ok
    refine ⟨xs,read,p.checked,fun h tape => ?_⟩
    have plan : planText c.source c.path = some c.t.text := by
      simp [planText,c.built]
    rw [← c.original.2,← raw.2,GoldSpineWriter.issue_eq values plan,p.spelling]
    rfl
  reader := fun h b => GoldSpine.verify_eq c.original c.built h 256 .padded b

variable (r : Nat) (pre : Program B) (caller : Caller B A) (old : List Encoding.Bytes)

theorem adaptive (first : ∃ graph, Checked c graph) :
    let f := BatchManifest.plan r pre (BatchAdaptive.post (strategy c.link r caller))
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.t.program.tape, s.support = support ∧ s.blocks = horizon ∧
        BatchRelease.Logs f s ∧ BatchRelease.Stable c.src.val s ∧
        Privacy c.link s r pre caller (margin r f.Q f.N old.length)) :=
  LinkedBatch.adaptive c.link r pre caller old first

theorem audited (first : ∃ graph, Checked c graph) {Q N : Nat}
    (early : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → Calls (caller (pre.run h)) r N) :
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.t.program.tape, s.support = support ∧ s.blocks = horizon ∧
        Privacy c.link s r pre caller (margin r Q (N + r*GoldFinish.perFile 256) old.length)) :=
  LinkedBatch.audited c.link r pre caller old first early later

-- Two different checked routes on the same literate source. Only
-- the path selects literate syntax. The graph is a raw table.
#guard Id.run do
  let source := "Two choices\n\n>a : type\n>b : type\n>f : a -o a -o b\n>%synth use : 1 x y : a. b\n".toUTF8
  let graph := fun i j => String.toUTF8 <| String.intercalate "\n" [
    "NO-LF-1","type","const a 0","const b 0","pi 1 1 2","pi 1 1 3",
    "arrow 1 1 2","arrow 1 1 5","const f 6","var " ++ i,"app 7 8",
    "var " ++ j,"app 9 10","lam 11","lam 12","bind use 4 13",""]
  let some c := Case.fromFile "use.lno" source | return false
  let some a := project c (graph "1" "0") | return false
  let some b := project c (graph "0" "1") | return false
  return a != b && (Case.fromFile "use.no" source).isNone &&
    (project c (graph "0" "0")).isNone

#print axioms Case.roundtrip
#print axioms linked
#print axioms adaptive
#print axioms audited
end No.GoldSpineBatch

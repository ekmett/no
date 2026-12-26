import GoldLFRelease
import GoldAdmissionBatch

/- Fix the original LF source, claim and padded route before the first
   request. A caller can stop, read or request a graph selected after
   earlier events, including refusals. -/
namespace No.GoldLFAdaptive
set_option autoImplicit false
open GoldAdmission (Route select Crossing)
open GoldLFAdmission (Source Origin compile issue read)
open LinkedBatch
open NativeCalls (Program)
open SingleRelease (Space)

structure Case where
  source : Source
  claim : GoldModules.Claim
  text : String
  built : compile source = some (claim,text)
  route : Route .padded text
  selected : select .padded text = some route

def Case.fromSource (s : Source) : Option Case := do
  let ⟨(claim,text),built⟩ ← (compile s).attach
  let ⟨r,selected⟩ ← (select .padded text).attach
  return ⟨s,claim,text,built,r,selected⟩

theorem Case.roundtrip (c : Case) : Case.fromSource c.source = some c := by
  have built : (compile c.source).attach = some ⟨_,c.built⟩ :=
    Option.attach_eq_some_iff.mpr c.built
  have selected : (select .padded c.text).attach = some ⟨_,c.selected⟩ :=
    Option.attach_eq_some_iff.mpr c.selected
  simp [Case.fromSource,built,selected]

variable {A B : Type} (c : Case)

def Checked (graph : ByteArray) := (GoldLFAdmission.project c.source graph).isSome = true

theorem linked {graph : ByteArray} (ok : Checked c graph) :
    ∃ full, GoldLFAdmission.project c.source graph = some (c.text,full) := by
  obtain ⟨⟨_,full⟩,hit⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨_,built⟩ := GoldLFAdmission.associated hit
  cases (Prod.mk.inj (Option.some.inj (c.built.symm.trans built))).2
  exact ⟨full,hit⟩

def Case.batch : GoldAdmissionBatch.Source where
  X := Source × GoldModules.Claim
  publicData := (c.source,c.claim)
  text := c.text
  route := c.route
  selected := c.selected
  ready := Checked c
  values := fun graph => (GoldLFAdmission.project c.source graph).map fun (_,full) => full.toUTF8
  issue := fun graph h => issue h .padded c.source graph
  read := read c.source .padded
  writer := by
    intro graph ok
    obtain ⟨full,hit⟩ := linked c ok
    exact ⟨full.toUTF8,by simp [hit],GoldLFAdmission.assignment hit c.route.parsed,
      fun h tape => GoldLFAdmission.issue_eq hit h .padded tape⟩
  reader := fun h b => (GoldLFAdmission.read_eq c.built .padded h b).trans
    (GoldAdmission.reader_eq c.selected h 256 b)

abbrev Case.link := c.batch.link

def Original (graph : ByteArray) (ys : List Nat) :=
  ∃ full xs, GoldLFAdmission.project c.source graph = some (c.text,full) ∧
    Origin c.source graph c.text full c.route.original xs ∧ Crossing c.route full.toUTF8 xs ys

variable {s : Space c.route.plan} {r : Nat} {pre : Program B}
    {k : BatchAdaptive.Strategy B A} {choose : Policy B}

-- Each reached request, including a refusal, uses the original graph
-- chosen just before its release. Stops need no graph.
theorem adapt (first : ∃ graph, Checked c graph) (allowed : Allowed c.link s r pre k choose) :
    ∃ ys : BatchPolicy.History B → List Nat,
      (∀ past, Record.check c.route.plan (ys past) = true) ∧
      (∀ out ∈ real c.link s r pre k choose, ∀ left packet right,
        out.2.1 = left ++ .release packet :: right →
        Original c (choose (out.1,left)) (ys (out.1,left))) ∧
      real c.link s r pre k choose =
        GoldWriterBatch.actual c.route.admitted.val s r pre k ys := by
  obtain ⟨ys,valid,projection,same⟩ := c.batch.adapt first allowed
  refine ⟨ys,valid,?_,same⟩
  intro out mem left packet right event
  have ok : Checked c (choose (out.1,left)) := allowed out mem left packet right event
  obtain ⟨full,hit⟩ := linked c ok
  obtain ⟨raw,xs,found,mapped⟩ := projection (out.1,left) ok
  simp [Case.batch,hit] at found
  subst raw
  exact ⟨full,xs,hit,GoldLFAdmission.attributed hit c.route.parsed mapped.parsed,mapped⟩

variable (r : Nat) (pre : Program B) (caller : Caller B A) (old : List Encoding.Bytes)

theorem adaptive (first : ∃ graph, Checked c graph) :
    let f := BatchManifest.plan r pre (BatchAdaptive.post (strategy c.link r caller))
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.route.plan, s.support = support ∧ s.blocks = horizon ∧
        BatchRelease.Logs f s ∧ BatchRelease.Stable c.route.admitted.val s ∧
        Privacy c.link s r pre caller (margin r f.Q f.N old.length)) :=
  c.batch.adaptive r pre caller old first

theorem audited (first : ∃ graph, Checked c graph) {Q N : Nat}
    (early : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → Calls (caller (pre.run h)) r N) :
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.route.plan, s.support = support ∧ s.blocks = horizon ∧
        Privacy c.link s r pre caller (margin r Q (N + r*GoldFinish.perFile 256) old.length)) :=
  c.batch.audited r pre caller old first early later

-- The wide alternative makes this a lowered case. After a refusal,
-- change the graph and stop after the second attempt.
#guard Id.run do
  let src := "p : nat -> type\nq : nat -> type\nup : q 1\ndown : q 1\n" ++
    "a : p 1\nb : p 1\nc : p 1\nd : p 1\nmake : " ++
    String.join (List.replicate 125 "p 1 -o ") ++ "q 1\n%synth use : q 1"
  let some c := Case.fromSource (.file "use.no" src.toUTF8) | return false
  let graph := fun name => String.toUTF8 <| String.intercalate "\n" [
    "NO-LF-1","type","const nat 0","arrow w 1 0","const q 2","num 1","app 3 4",
    "const " ++ name ++ " 5","bind use 5 6",""]
  let choose : Policy Unit := fun past => match past.2 with
    | [] => graph "up"
    | [.release none] => graph "down"
    | _ => ByteArray.empty
  let caller : Caller Unit Unit := fun _ => .attempt fun _ _ =>
    .attempt fun _ _ => .stop ()
  let h : NativeFri.Suite := ⟨fun _ _ => [],fun _ _ => []⟩
  let act := attempt c.link choose h []
  let out := GoldWriterBatch.execute (.done ()) (strategy c.link 2 caller) h [act,act]
  let [.release none,.release none] := out.2.1 | return false
  let some a := c.batch.project (choose (out.1,[])) | return false
  let some b := c.batch.project (choose (out.1,out.2.1.take 1)) | return false
  return c.route.lowered && a != b && out.2.2 == some ([false,false],some ()) &&
    (c.batch.project (graph "a")).isNone

#print axioms Case.roundtrip
#print axioms linked
#print axioms adapt
#print axioms adaptive
#print axioms audited
end No.GoldLFAdaptive

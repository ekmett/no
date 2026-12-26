import PublicDisclosure
import LinkedBatch

/- The private file is a full original assignment. Require precisely
   the preselected public bytes at each reached release prefix. -/
namespace No.PublicBatch
open GoldVerifierInput (Relation)
open PublicDisclosure (disclose issue)
open BatchPolicy (History)
open BatchAdaptive (Strategy)
open NativeCalls (Program)
open SingleRelease (Space)
export LinkedBatch (Policy Client Caller Result View Calls margin margin_eq visible
  attempt accepts strategy audit online audit_eq real AtRequests Allowed Recorded
  released Rejected Honest honest simulated Simulated counted Privacy bounded)

-- Derive the public statement before choosing a padded writer.
structure Statement where
  plan : ByteArray
  relation : Relation ByteArray
  claims : ByteArray
  d : PublicStatement.Statement
  text : String
  derived : PublicStatement.read plan relation claims = some d
  rendered : d.render = some text

def Statement.fromFiles (plan : ByteArray) (relation : GoldVerifierInput.Relation ByteArray)
    (claims : ByteArray) : Option Statement :=
  match hit : PublicStatement.read plan relation claims with
  | none => none
  | some d =>
    match sent : d.render with
    | none => none
    | some text =>
      some ⟨plan,relation,claims,d,text,hit,sent⟩

theorem Statement.roundtrip (c : Statement) :
    Statement.fromFiles c.plan c.relation c.claims = some c := by
  obtain ⟨plan,rel,claims,d,text,derived,rendered⟩ := c
  dsimp only [Statement.fromFiles]
  split
  · grind
  · rename_i d2 eq
    cases Option.some.inj (derived.symm.trans eq)
    split
    · grind
    · rename_i str eq2
      cases Option.some.inj (rendered.symm.trans eq2)
      rfl

variable (c : Statement)

def Published (input : ByteArray) :=
  disclose c.plan c.relation input = some c.claims

-- Reconstruct the residual input from the same bytes the CLI reads.
def project (input : ByteArray) : Option (List Nat) := do
  let (_,xs) ← (GoldWriterInput.parse c.plan input).toOption
  c.d.project xs

theorem linked {input} (pub : Published c input) :
    ∃ xs ys, project c input = some ys ∧ c.d.restore ys = some xs ∧
      Record.check c.d.base xs = true ∧ Record.check c.d.plan ys = true ∧
      PublicStatement.compile c.plan c.relation c.claims (some input) =
        .ok (.files c.text.toUTF8 (some (GoldValues.encode ys))) := by
  obtain ⟨d,hit,_,base,xs,ys,parsed,checked,made,back,yes⟩ := PublicDisclosure.checked pub
  cases Option.some.inj (hit.symm.trans c.derived)
  exact ⟨xs,ys,by simp [project,parsed,Except.toOption,made],back,checked,yes,
    (PublicStatement.compile_iff c.derived c.rendered).mpr ⟨_,_,_,parsed,made,rfl⟩⟩

structure Case extends Statement where
  src : GoldShared.PaddedSource d.plan text

instance : Coe Case Statement := ⟨Case.toStatement⟩

def Case.fromFiles (plan : ByteArray) (relation : Relation ByteArray)
    (claims : ByteArray) : Option Case := do
  let c ← Statement.fromFiles plan relation claims
  let src ← LinkedBatch.paddedSource (PublicStatement.render_ok c.rendered).2.2.1
  return ⟨c,src⟩

theorem Case.roundtrip (c : Case) :
    Case.fromFiles c.plan c.relation c.claims = some c := by
  simp only [Case.fromFiles,c.toStatement.roundtrip,Option.bind_eq_bind,Option.bind_some,
    LinkedBatch.paddedSource_eq _ c.src]
  rfl

variable {A B : Type} (c : Case)

def Case.link : LinkedBatch.Link where
  X := ByteArray
  publicData := c.claims
  P := c.d.plan
  text := c.text
  src := c.src
  ready := Published c
  project := project c
  issue := issue c.plan c.relation
  read := PublicGold.accepts c.plan c.relation c.claims .padded
  writer := by
    intro v pub
    obtain ⟨_,ys,read,_,_,yes,done⟩ := linked c pub
    refine ⟨ys,read,yes,fun h tape => ?_⟩
    unfold Published at pub
    simp [issue,pub,done,Except.toOption]
  reader := by
    intro h b
    have len := GoldValues.plan_size (PublicStatement.render_ok c.rendered).2.2.1
    rw [PublicGold.reader c.derived c.rendered,GoldWire.read,GoldVerifierInput.plain_plan len]

instance : Coe Case LinkedBatch.Link := ⟨Case.link⟩

variable {s : Space c.d.plan} {r : Nat} {pre : Program B} {k : Strategy B A}
    {choose : Policy B}

-- The proof-only extension to unused histories has no effect on a
-- public transcript. At every admissible choice the physical writer
-- receives the record produced by specializing the original file.
theorem adapt (first : ∃ v, Published c v) (allowed : Allowed c s r pre k choose) :
    ∃ xs : History B → List Nat,
      (∀ past, Record.check c.d.plan (xs past) = true) ∧
      (∀ past, Published c (choose past) →
        project c (choose past) = some (xs past) ∧
        PublicStatement.compile c.plan c.relation c.claims (some (choose past)) =
          .ok (.files c.text.toUTF8 (some (GoldValues.encode (xs past))))) ∧
      real c s r pre k choose = GoldWriterBatch.actual c.src.val s r pre k xs := by
  obtain ⟨xs,valid,read,same⟩ := LinkedBatch.adapt c.link first allowed
  refine ⟨xs,valid,?_,same⟩
  intro past pub
  obtain ⟨_,ys,hit,_,_,_,done⟩ := linked c pub
  have eq : project c (choose past) = some (xs past) := read past pub
  rw [Option.some.inj (hit.symm.trans eq)] at done
  exact ⟨eq,done⟩

variable (r : Nat) (pre : Program B) (caller : Caller B A) (old : List Encoding.Bytes)

theorem adaptive (first : ∃ v, Published c v) :
    let f := BatchManifest.plan r pre (BatchAdaptive.post (strategy c r caller))
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.d.plan, s.support = support ∧ s.blocks = horizon ∧
        BatchRelease.Logs f s ∧ BatchRelease.Stable c.src.val s ∧
        Privacy c s r pre caller (margin r f.Q f.N old.length)) :=
  LinkedBatch.adaptive c.link r pre caller old first

theorem audited (first : ∃ v, Published c v) {Q N : Nat}
    (early : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → Calls (caller (pre.run h)) r N) :
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.d.plan, s.support = support ∧ s.blocks = horizon ∧
        Privacy c s r pre caller (margin r Q (N + r*GoldFinish.perFile 256) old.length)) :=
  LinkedBatch.audited c.link r pre caller old first early later

-- Two checked assignments publish only the same square. The second
-- input is chosen after a refusal and a read. A third attempt is
-- over cap and cannot invoke the deliberately invalid fallback.
#guard Id.run do
  let p := "NO-NAT-1 16\nv\nv\nk 10\nlt 0 2\nlt 1 2\n".toUTF8
  let src := "pair : nat -> nat -> type
pair x y = lt x 10 & lt y 10
  where
    public score = mul total total
    total = add x y
%query pair X Y"
  let r := GoldVerifierInput.Relation.natural src.toUTF8
  let cs := "score=49\n".toUTF8
  let some d := Case.fromFiles p r cs | return false
  let left := "$values 1 6\n".toUTF8
  let right := "$values 2 5\n".toUTF8
  let choose : Policy Unit := fun past => match past.2 with
    | [] => left
    | [.release none,.read _] => right
    | _ => ByteArray.empty
  let ask : NativeCalls.Request := ⟨.blake,[7],1⟩
  let caller : Caller Unit Unit := fun _ => .attempt fun _ _ =>
    .ask ask fun _ => .attempt fun _ _ => .attempt fun _ _ => .stop ()
  let h : NativeFri.Suite := ⟨fun _ n => List.replicate n 0,fun _ n => List.replicate n 0⟩
  let single := attempt d choose h []
  let capped := GoldWriterBatch.execute (.done ()) (strategy d 0 caller) h []
  let out := GoldWriterBatch.execute (.done ()) (strategy d 2 caller) h [single,single]
  let [.release none,.read entry,.release none] := out.2.1 | return false
  return PublicDisclosure.disclose p r left == some cs &&
    PublicDisclosure.disclose p r right == some cs &&
    capped.2.1.isEmpty && capped.2.2 == some ([],none) &&
    out.2.2 == some ([false,false],none) && entry.reply == [0]

#print axioms Statement.roundtrip
#print axioms Case.roundtrip
#print axioms linked
#print axioms adapt
#print axioms adaptive
#print axioms audited
end No.PublicBatch

import PublicBatch
import PublicAdmissionSound
import GoldAdmissionRelease

/- A marked case fixes the original files and the exact claim bytes.
   Select the effective route from its rendered residual before any
   observations. Only the original private file may vary by request. -/
namespace No.GoldAdmissionAdaptive
set_option autoImplicit false
open GoldAdmission (Route select fits Crossing)
open GoldVerifierInput (Relation)
open PublicBatch (Statement Published)
open LinkedBatch
open NativeCalls (Program)
open SingleRelease (Space)

structure Case extends Statement where
  route : Route .padded text
  selected : select .padded text = some route

def Case.fromFiles (plan : ByteArray) (relation : Relation ByteArray)
    (claims : ByteArray) : Option Case := do
  let c ← Statement.fromFiles plan relation claims
  let ⟨r,h⟩ ← (select .padded c.text).attach
  return ⟨c,r,h⟩

theorem Case.roundtrip (c : Case) :
    Case.fromFiles c.plan c.relation c.claims = some c := by
  simp only [Case.fromFiles,c.toStatement.roundtrip,Option.bind_eq_bind,Option.bind_some,
    c.selected,Option.attach]
  rfl

variable {A B : Type} (c : Case)

def project (input : ByteArray) : Option (List Nat) :=
  (PublicBatch.project c.toStatement input).bind c.route.encode

-- The effective record refers to the projection of the parsed private
-- input. Restoring that projection recovers the full original record.
def Original (input : ByteArray) (zs : List Nat) :=
  ∃ base xs ys, GoldWriterInput.parse c.plan input = .ok (base,xs) ∧
    Record.check c.d.base xs = true ∧ c.d.project xs = some ys ∧
    c.d.restore ys = some xs ∧ Record.check c.d.plan ys = true ∧
    PublicStatement.compile c.plan c.relation c.claims (some input) =
      .ok (.files c.text.toUTF8 (some (GoldValues.encode ys))) ∧
    Crossing c.route (GoldValues.encode ys) ys zs

theorem linked {input : ByteArray} (pub : Published c.toStatement input) :
    ∃ zs, project c input = some zs ∧ Original c input zs ∧
      Record.check c.route.plan zs = true ∧ ∀ h tape,
        PublicAdmission.issue h .padded c.plan c.relation input tape =
          GoldProducer.issue h .padded c.route.text.toUTF8 (GoldValues.encode zs) tape := by
  obtain ⟨_,_,_,_,_,_,done⟩ := PublicBatch.linked c.toStatement pub
  obtain ⟨base,xs,ys,_,parsed,out,back,yes,checked,_,_,_,eq⟩ :=
    PublicGold.original c.derived c.rendered done
  rw [eq] at done
  have plan := (PublicStatement.render_ok c.rendered).2.2.1
  have written := GoldValues.accepted (GoldValues.plan_size plan) (Utf8.roundtrip c.text)
    plan checked
  have same := Option.some.inj (plan.symm.trans c.route.parsed)
  obtain ⟨us,zs,mapped⟩ := GoldAdmission.crossing c.selected
    (values := GoldValues.encode ys) ⟨ys,written,by rw [← same]; exact checked⟩
  cases (Prod.mk.inj (Except.ok.inj (mapped.parsed.symm.trans written))).2
  refine ⟨zs,by simp [project,PublicBatch.project,parsed,Except.toOption,out,mapped.mapped],
    ⟨base,xs,_,parsed,yes,out,back,checked,done,mapped⟩,mapped.checked,?_⟩
  intro h tape
  obtain ⟨_,hit,claims⟩ := Option.map_eq_some_iff.mp pub
  rw [← claims] at done
  exact (PublicAdmission.issue_eq hit done).trans (mapped.writer h tape)

def Case.link : Link where
  X := ByteArray
  publicData := c.claims
  P := c.route.plan
  text := c.route.text
  src := c.route.admitted
  ready := Published c.toStatement
  project := project c
  issue := fun v h => PublicAdmission.issue h .padded c.plan c.relation v
  read := PublicAdmission.accepts c.plan c.relation c.claims .padded
  writer := by
    intro v pub
    obtain ⟨zs,read,_,valid,same⟩ := linked c pub
    exact ⟨zs,read,valid,same⟩
  reader := fun _ _ => PublicAdmission.verify_eq c.derived c.rendered c.selected

variable {s : Space c.route.plan} {r : Nat} {pre : Program B}
    {k : BatchAdaptive.Strategy B A} {choose : Policy B}

theorem adapt (first : ∃ v, Published c.toStatement v)
    (allowed : Allowed c.link s r pre k choose) :
    ∃ zs : BatchPolicy.History B → List Nat,
      (∀ past, Record.check c.route.plan (zs past) = true) ∧
      (∀ past, Published c.toStatement (choose past) →
        Original c (choose past) (zs past)) ∧
      real c.link s r pre k choose =
        GoldWriterBatch.actual c.route.admitted.val s r pre k zs := by
  obtain ⟨zs,valid,read,same⟩ := LinkedBatch.adapt c.link first allowed
  refine ⟨zs,valid,?_,same⟩
  intro past pub
  obtain ⟨_,found,original,_⟩ := linked c pub
  exact Option.some.inj (found.symm.trans (read past pub)) ▸ original

-- The simulated population is shared across policies. Refusals remain
-- visible events, consuming one of the caller's permitted attempts.
theorem adaptive (r : Nat) (pre : Program B) (caller : Caller B A)
    (old : List Encoding.Bytes) (first : ∃ v, Published c.toStatement v) :
    let f := BatchManifest.plan r pre (BatchAdaptive.post (strategy c.link r caller))
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.route.plan, s.support = support ∧ s.blocks = horizon ∧
        BatchRelease.Logs f s ∧ BatchRelease.Stable c.route.admitted.val s ∧
        Privacy c.link s r pre caller (margin r f.Q f.N old.length)) :=
  LinkedBatch.adaptive c.link r pre caller old first

-- Existing admitted cases retain the same projection and reader.
-- On every published input the writer agrees for every tape.
theorem previous (c : PublicBatch.Case) :
    ∃ a : Case, a.toStatement = c.toStatement ∧
      Case.fromFiles c.plan c.relation c.claims = some a ∧
      a.route.lowered = false ∧ a.link.P = c.link.P ∧
      a.link.text = c.link.text ∧ a.link.project = c.link.project ∧
      a.link.read = c.link.read ∧
      ∀ v, Published c v → a.link.issue v = c.link.issue v := by
  have fit : fits c.d.plan := Bool.and_eq_true_iff.mpr ⟨c.src.val.supported,
    decide_eq_true ⟨c.src.val.limits.native,c.src.val.limits.early⟩⟩
  have parsed := (PublicStatement.render_ok c.rendered).2.2.1
  obtain ⟨r,sel,low⟩ := GoldAdmission.select_zero parsed fit (eq_of_beq c.src.val.zero)
  rcases r.policy with ⟨_,_,plan,text,enc⟩|other
  · have eq := Option.some.inj (r.parsed.symm.trans parsed)
    let a : Case := ⟨c.toStatement,r,sel⟩
    refine ⟨a,rfl,a.roundtrip,low,plan.trans eq,text,?_,?_,?_⟩
    · funext input
      change (PublicBatch.project c input).bind r.encode = PublicBatch.project c input
      simp [enc]
    · funext h b
      rw [a.link.reader,c.link.reader]
      refine (GoldAdmission.reader_eq sel h 256 b).symm.trans ?_
      rw [GoldAdmission.reader_native sel low,GoldVerifierInput.reader_eq]
      rfl
    · intro v pub
      obtain ⟨values,done,old⟩ := PublicDisclosure.converted pub c.derived c.rendered
      obtain ⟨_,hit,same⟩ := Option.map_eq_some_iff.mp pub
      rw [← same] at done
      funext h tape
      refine (PublicAdmission.issue_eq hit done).trans ?_
      rw [GoldAdmission.issue,GoldAdmission.writer_native (GoldWire.canonical parsed).1 sel low]
      exact (old h tape).symm
  · simp [low] at other

-- Distinct products share a public lower bound. Changing only the
-- bound changes the publication and blocks the old projection.
#guard Id.run do
  let plan := "NO-NAT-1 256\nv\nv\nv\nv\nv\nmul 0 1 4\neq 4 2\nlt 3 2\n".toUTF8
  let src := "product : nat -> nat -> nat -> nat -> type
product a b c d = not (ne (mul a b) c) & lt d c
%query product X Y Z public D"
  let rel := GoldVerifierInput.Relation.natural src.toUTF8
  let cs := "4=7\n".toUTF8
  let some c := Case.fromFiles plan rel cs | return false
  let left := "$values 6 7 42 7 42\n".toUTF8
  let right := "$values 3 8 24 7 24\n".toUTF8
  let other := "$values 3 8 24 6 24\n".toUTF8
  let some xs := project c left | return false
  let some ys := project c right | return false
  return c.route.lowered && xs != ys && Record.check c.route.plan xs &&
    Record.check c.route.plan ys && PublicDisclosure.disclose plan rel left == some cs &&
    PublicDisclosure.disclose plan rel right == some cs &&
    PublicDisclosure.disclose plan rel other == some "4=6\n".toUTF8 && (project c other).isNone

#print axioms Case.roundtrip
#print axioms linked
#print axioms adapt
#print axioms adaptive
#print axioms previous
end No.GoldAdmissionAdaptive

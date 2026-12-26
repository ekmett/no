import GoldLateHonest
import ProtectedSuite

/- Varying the salted leaf oracle leaves the native scalar FRI stream
   unchanged at fixed public inputs and mixed vector. This includes
   failed samplers and every prefix requested on a retry. -/
namespace No.ProtectedSuite.Agrees
open Encoding PrimeField
open NativeProjection (Selection)
open GoldLateHonest (header Tape)

private def digest (hash : NativeFri.Suite) (msg : Bytes) :=
  ((if (hash.b3 msg 32).length = 32 then Except.ok (hash.b3 msg 32)
    else Except.error NativeFri.Error.badLength).toOption).getD []

def fri (msg : Bytes) := tag "No/fri/radix2/half/v4" <+: msg

private theorem start (p : Modulus) (pin : Bytes) (head : NativeFri.Public)
    (s : Residue p) (a : Air.Row (Residue p)) :
    fri (NativeFri.start p pin head s a) := by
  unfold NativeFri.start
  simp only [List.append_assoc]
  exact List.prefix_append _ _

private theorem append {a : Bytes} (ha : fri a) (b : Bytes) : fri (a ++ b) :=
  List.IsPrefix.trans ha (List.prefix_append _ _)

variable {base full : NativeFri.Suite} (eq : Agrees base full)
include eq

omit eq in
private theorem fixed_digest {msg : Bytes} (same : full.b3 msg 32 = base.b3 msg 32) :
    digest full msg = digest base msg := by
  simp only [digest,same]

theorem digests {A : Type} (p : Modulus) (size width : Nat) (row : A → Bytes) :
    NativeFri.digests full p size width row = NativeFri.digests base p size width row := by
  let leaf := tag "No/merkle/row/v1" ++ little 32 p.q ++ little 8 size ++ little 8 width
  rw [NativeFri.digests,NativeFri.digests]
  congr 1
  · funext pair
    obtain ⟨i,r⟩ := pair
    change digest full (leaf ++ little 8 i ++ row r) =
      digest base (leaf ++ little 8 i ++ row r)
    apply fixed_digest
    simp only [leaf,List.append_assoc]
    exact eq.tagged _ (by unfold Reserved; decide) _ _
  · funext x y
    split
    · change digest full (tag "No/merkle/node/v1" ++ x ++ y) =
        digest base (tag "No/merkle/node/v1" ++ x ++ y)
      apply fixed_digest
      rw [List.append_assoc]
      exact eq.tagged _ (by unfold Reserved; decide) _ _
    · rfl

theorem scheme (p : Modulus) (pin table : Bytes) (l : Nat) :
    GoldLateHonest.scheme full p pin table l = GoldLateHonest.scheme base p pin table l := by
  simp only [GoldLateHonest.scheme,CausalFri.hashes,NativeFri.commitments,header,eq.digests]

-- Native draws only read their own tagged streams and scalar tree.
-- This also permits changes to the early cubic challenges.
def FixedFRI (base full : NativeFri.Suite) :=
  ∀ m, fri m → ∀ n, full.b3 m n = base.b3 m n

theorem fixed : FixedFRI base full :=
  fun _ => eq.preserve "No/fri/radix2/half/v4" (by unfold Reserved; decide)

section
omit eq
variable (same : FixedFRI base full)
include same

private theorem play {p : Modulus} (fuel : Nat) (h : HonestFri.Hashes (Residue p))
    (g s : Residue p) (msg : Bytes) (prior : fri msg)
    {r : Nat} {v : Residue p → Residue p} (strategy : CausalFri.Strategy (Residue p) r v) :
    CausalFri.play full fuel h g s msg strategy = CausalFri.play base fuel h g s msg strategy ∧
    ∀ t final, CausalFri.play base fuel h g s msg strategy = .ok (t,final) → fri final := by
  induction strategy generalizing g s msg with
  | last =>
    rw [CausalFri.play,CausalFri.play]
    exact ⟨rfl,fun _ _ hit => by cases hit; exact prior⟩
  | @step r v _ _ more ih =>
    let d := HonestFri.root (h.scalar (r+2)) (HonestFri.atIndex g s v) (r+2)
    have first := append prior d
    have draw_eq := NativeFri.challenge_eq (same _ first) fuel p
    rw [CausalFri.play,CausalFri.play]
    dsimp only
    rw [draw_eq]
    cases draw : NativeFri.challenge base fuel p (msg ++ d) with
    | error e =>
      exact ⟨rfl,fun _ _ hit => by contradiction⟩
    | ok b =>
      obtain ⟨agree,tagged⟩ := ih b (g*g) (s*s) _ (append first (CausalFri.emit p b))
      unfold d at agree tagged
      simp only [Except.bind,Bind.bind]
      rw [agree]
      refine ⟨rfl,?_⟩
      intro t final hit
      cases ran : CausalFri.play base fuel h (g*g) (s*s) (msg ++ d ++ CausalFri.emit p b)
          (more b) with
      | error e =>
        unfold d at ran
        rw [ran] at hit
        contradiction
      | ok pair =>
        obtain ⟨tail,seed⟩ := pair
        unfold d at ran
        rw [ran] at hit
        cases hit
        exact tagged _ _ ran

variable (tree : ∀ p pin table l, GoldLateHonest.scheme full p pin table l =
  GoldLateHonest.scheme base p pin table l)
include tree

private theorem run_spec (fuel : Nat) (sel : Selection) (pin table : Bytes) (l : Nat)
    (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
    (V : Residue sel.field → Residue sel.field) :
    GoldLateHonest.run full fuel sel pin table l g shift claim V =
      GoldLateHonest.run base fuel sel pin table l g shift claim V ∧
    ∀ t final, GoldLateHonest.run base fuel sel pin table l g shift claim V =
      some (t,final) → fri final := by
  unfold GoldLateHonest.run
  rw [tree]
  split
  · rename_i fit
    let plan := Classical.choice (CausalFri.strategy (r:=l+1)
      (checked_odd sel.passed) fit.choose_spec.1)
    let h := GoldLateHonest.scheme base sel.field pin table l
    obtain ⟨played,tagged⟩ := play same fuel h g shift _ (start _ pin (header table l) shift claim) plan
    refine ⟨congrArg Except.toOption played,fun t final ok => tagged t final ?_⟩
    have success {A B : Type} {v : Except B A} {a : A} (hit : v.toOption = some a) :
        v = .ok a := by cases v <;> simp_all [Except.toOption]
    exact success ok
  · exact ⟨rfl,fun _ _ hit => by contradiction⟩

theorem draw_of (fuel : Nat) (sel : Selection) (pin table : Bytes) (l : Nat)
    (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
    (V : Residue sel.field → Residue sel.field) :
    GoldLateHonest.draw full fuel sel pin table l g shift claim V =
      GoldLateHonest.draw base fuel sel pin table l g shift claim V := by
  obtain ⟨stable,tagged⟩ := run_spec same tree fuel sel pin table l g shift claim V
  unfold GoldLateHonest.draw
  rw [stable]
  cases hit : GoldLateHonest.run base fuel sel pin table l g shift claim V with
  | none => rfl
  | some pair =>
    obtain ⟨t,seed⟩ := pair
    have final := append (tagged _ _ hit) (CausalFri.emit sel.field (HonestFri.terminal t))
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [same _ final]

end

theorem run (fuel : Nat) (sel : Selection) (pin table : Bytes) (l : Nat)
    (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
    (V : Residue sel.field → Residue sel.field) :
    GoldLateHonest.run full fuel sel pin table l g shift claim V =
      GoldLateHonest.run base fuel sel pin table l g shift claim V :=
  (run_spec eq.fixed eq.scheme fuel sel pin table l g shift claim V).1

theorem draw (fuel : Nat) (sel : Selection) (pin table : Bytes) (l : Nat)
    (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
    (V : Residue sel.field → Residue sel.field) :
    GoldLateHonest.draw full fuel sel pin table l g shift claim V =
      GoldLateHonest.draw base fuel sel pin table l g shift claim V :=
  draw_of eq.fixed eq.scheme fuel sel pin table l g shift claim V

omit eq in
private theorem tagged_fold {A : Type} (add : A → Bytes) (xs : List A) (msg : Bytes)
    (tagged : fri msg) :
    fri (xs.foldl (fun a x => a ++ add x) msg) := by
  induction xs generalizing msg with
  | nil => exact tagged
  | cons x xs ih => exact ih _ (append tagged _)

omit eq in
theorem draw_message_of (same : FixedFRI base full) {p : Modulus} (pin : Bytes) (t : NativeFri.Transcript p)
    (suffix : Bytes) (n : Nat) :
    full.b3 (GoldRotatedLate.drawMessage pin t ++ suffix) n =
      base.b3 (GoldRotatedLate.drawMessage pin t ++ suffix) n := by
  apply same
  apply append
  unfold GoldRotatedLate.drawMessage
  apply append
  simp only [List.append_assoc]
  exact tagged_fold (fun b : Bytes × Residue p => b.1 ++ CausalFri.emit p b.2)
    _ _ (start _ _ _ _ _)

theorem draw_message {p : Modulus} (pin : Bytes) (t : NativeFri.Transcript p)
    (suffix : Bytes) (n : Nat) :
    full.b3 (GoldRotatedLate.drawMessage pin t ++ suffix) n =
      base.b3 (GoldRotatedLate.drawMessage pin t ++ suffix) n :=
  draw_message_of eq.fixed pin t suffix n

theorem query {p : Modulus} (pin : Bytes) (t : NativeFri.Transcript p) :
    GoldLateHonest.query full pin t = GoldLateHonest.query base pin t := by
  have stable := eq.draw_message pin t [] (512*4)
  rw [List.append_nil] at stable
  rw [GoldLateHonest.query,GoldLateHonest.query,stable]

theorem transcript (sel : Selection) (pin table : Bytes) (l : Nat)
    (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
    (V : Residue sel.field → Residue sel.field) (tape : Tape sel.field (l+1))
    (u : Residue sel.field) (weights : List (Residue sel.field)) :
    GoldLateHonest.transcript full sel pin table l g shift claim V tape u weights =
      GoldLateHonest.transcript base sel pin table l g shift claim V tape u weights := by
  simp only [GoldLateHonest.transcript,eq.scheme,eq.query]

theorem mix (fuel : Nat) (p : Modulus) (pin : Bytes) (head : NativeFri.Public)
    (shift : Residue p) (claim : Air.Row (Residue p)) :
    NativeFri.mix full fuel p pin head shift claim = NativeFri.mix base fuel p pin head shift claim := by
  unfold NativeFri.mix
  dsimp only
  apply congrArg (fun f => (List.range 15).mapM f)
  funext i
  apply NativeFri.challenge_eq
  intro n
  simp only [List.append_assoc]
  exact eq.tagged "No/quotient/mix/v2" (by unfold Reserved; decide) _ _

-- For the total simulation, even a refused draw takes exactly the
-- same fallback path. The whole scalar tree, including its untouched
-- siblings, is unchanged when only the on-domain vector agrees.
theorem folded (fuel : Nat) (sel : Selection) (pin table : Bytes) (l : Nat)
    (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
    {V W : Residue sel.field → Residue sel.field}
    (same : ∀ x ∈ CausalFri.extension (2^l) g shift, V x = W x) :
    let f := fun suite v =>
      let tape := ProtectedDraws.Stream.ofOption
        (GoldLateHonest.draw suite fuel sel pin table l g shift claim v)
      GoldLateHonest.folded sel l g shift v tape
    f full V = f base W := by
  dsimp only [GoldLateHonest.folded]
  rw [eq.draw,GoldLateHonest.draw_congr same]
  exact GoldLateHonest.fold_congr (checked_odd sel.passed) _ same

theorem scalar (fuel : Nat) (sel : Selection) (pin table : Bytes) (l : Nat)
    (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
    {V W : Residue sel.field → Residue sel.field}
    (same : ∀ x ∈ CausalFri.extension (2^l) g shift, V x = W x) :
    let build := fun suite v =>
      let tape := ProtectedDraws.Stream.ofOption
        (GoldLateHonest.draw suite fuel sel pin table l g shift claim v)
      let h := GoldLateHonest.scheme suite sel.field pin table l
      HonestFri.scalar h tape.ids g shift (GoldLateHonest.folded sel l g shift v tape)
    build full V = build base W := by
  have layers := eq.folded fuel sel pin table l g shift claim same
  dsimp only at layers ⊢
  rw [layers,eq.scheme,eq.draw,GoldLateHonest.draw_congr same]

#print axioms scheme
#print axioms draw_of
#print axioms draw_message_of
#print axioms run
#print axioms draw
#print axioms draw_message
#print axioms transcript
#print axioms mix
#print axioms folded
#print axioms scalar
end No.ProtectedSuite.Agrees

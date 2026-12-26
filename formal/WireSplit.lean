import MatrixCheck
import ChangeCount

/- The disclosure uses original declaration indices. It must be bound to
   the same integer opening. Neither a field equality nor an authenticated
   terminal evaluation establishes that binding. -/
namespace No.WireSplit
open WireOpening Wiring
variable {p : Record.Plan} {F K A : Type} [Lean.Grind.Field F] {q : Nat}

-- A public computation may fill additional entries only after proving
-- their integer values against the same record.
abbrev Known := Nat → Option Nat

def Agrees (r : Fixed p) (known : Known) :=
  ∀ i x, known i = some x → Record.values r.words i = x

abbrev Disclosure := List (Nat × Nat)

-- Only supplied variable slots can be disclosed. Literal and affine
-- coordinates are already handled by WireOpening.query. The compact
-- replay's additional product destinations stay on the private side.
def eligible (p : Record.Plan) (i : Nat) :=
  p.slots[i]? = some none ∧ i ∉ (Boundary.definitions .opening p).map AffineTape.Def.z

instance (p i) : Decidable (eligible p i) := by unfold eligible; infer_instance

def supplied (p : Record.Plan) (shown : Disclosure) : Known :=
  fun i => if eligible p i then shown.lookup i else none

def Matches (r : Fixed p) (shown : Disclosure) :=
  ∀ i x, (i,x) ∈ shown → eligible p i ∧ Record.values r.words i = x

theorem Matches.agrees {r : Fixed p} {shown} (bound : Matches r shown) :
    Agrees r (supplied p shown) := by
  intro i x hit
  unfold supplied at hit
  split at hit
  · obtain ⟨l,t,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    exact (bound i x (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self)).2
  · contradiction

-- The old query bias stays in claims. Specialize only the dot product
-- so the new bias is precisely the additional public contribution.
def splitForm (p : Record.Plan) (cast : Nat → F) (known : Known) (a : Form F) :=
  AffineTape.specialize p.slots.length (fun i => (known i).isSome)
    (fun i => cast ((known i).getD 0)) {a with bias := 0}

variable {r : Fixed p} {known : Known} {i : Nat}

theorem coordinate (p : Record.Plan) (cast : Nat → F) (known : Known) (a : Form F) (i) :
    (splitForm p cast known a).coeff i = if (known i).isSome then 0 else a.coeff i := rfl

theorem cut (cast : Nat → F) (shown : Disclosure) (a : Form F)
    (privateSlot : i ∈ Boundary.cutOrder p) :
    (splitForm p cast (supplied p shown) a).coeff i = a.coeff i := by
  have off : ¬eligible p i := fun yes => yes.2 ((Boundary.mem_cutOrder p i).mp privateSlot).1
  simp [coordinate,supplied,off]

theorem excluded (cast : Nat → F) (known : Known) (n : Nat) (rs : List F)
    (u : F) (j : Extraction.Slot)
    (off : (known i).isSome ∨ fixed p i ∨ i ∈ (Boundary.definitions .affine p).map AffineTape.Def.z) :
    (splitForm p cast known (query cast p n rs u j)).coeff i = 0 := by
  rw [coordinate]
  split
  · rfl
  · exact support cast p n rs u j i (off.resolve_left (by assumption))

theorem splitKnown (e : Air.Encoding F q) {known : Known} (r : Fixed p)
    (bound : ∀ i x, known i = some x → Record.values r.words i = x) (a : Form F) :
    let parts := splitForm p e.cast known a
    linear e.cast (coefficients e.cast p a) r.bytes =
      parts.bias + linear e.cast (coefficients e.cast p parts) r.bytes := by
  intro parts
  have pins (i) (hit : (known i).isSome = true) :
      (e.cast ∘ Record.values r.words) i = e.cast ((known i).getD 0) := by
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hit
    rw [Function.comp_apply,bound i x hx,hx]
    rfl
  have eq := AffineTape.specialize_eval p.slots.length (fun i => (known i).isSome)
    (fun i => e.cast ((known i).getD 0)) (e.cast ∘ Record.values r.words)
    (e.cast ∘ Record.values r.words) {a with bias := 0} pins (fun _ _ => rfl)
  rw [bytes_dot r.toBounded e,bytes_dot r.toBounded e]
  simpa only [eval,Lean.Grind.AddCommMonoid.zero_add] using eq.symm

variable [DecidableEq F] (s : PaddingMask.Schedule F)

def parts (cast : Nat → F) (p : Record.Plan) (known : Known) (u : F) (j : Extraction.Slot) :=
  splitForm p cast known (query cast p s.n s.active u j)

-- A private reader is only queried at nonzero residual coefficients.
-- Even the callbacks retain the original slot number.
def remaining (p : Record.Plan) (part : Form F) (read : Nat → F) :=
  dot (fun i => if part.coeff i = 0 then 0 else read i) part.coeff p.slots.length

def Reads (cast : Nat → F) (r : Fixed p) (known : Known) (read : Nat → F) :=
  ∀ i < p.slots.length, (known i).isSome = false → fixed p i = false →
    i ∉ (Boundary.definitions .affine p).map AffineTape.Def.z →
      read i = cast (Record.values r.words i)

theorem remaining_eq (e : Air.Encoding F q) {read : Nat → F}
    (agree : Reads e.cast r known read) (u : F) (j : Extraction.Slot) :
    let a := parts s e.cast p known u j
    remaining p a read = linear e.cast (coefficients e.cast p a) r.bytes := by
  intro a
  rw [remaining,bytes_dot r.toBounded e]
  have same (i) (lt : i < p.slots.length) (nz : a.coeff i ≠ 0) :
      read i = e.cast (Record.values r.words i) := by
    have off := fun h => nz (excluded e.cast known s.n s.active u j (i:=i) h)
    exact agree i lt (Bool.eq_false_iff.mpr (fun hit => off (.inl hit)))
      (Bool.eq_false_iff.mpr (fun hit => off (.inr (.inl hit)))) (fun hit => off (.inr (.inr hit)))
  suffices ∀ n ≤ p.slots.length,
      dot (fun i => if a.coeff i = 0 then 0 else read i) a.coeff n =
        dot (e.cast ∘ Record.values r.words) a.coeff n from this _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro le
    rw [dot,dot,ih (by omega),Function.comp_apply]
    split
    · grind
    · rw [same n le (by assumption)]

def restore (cast : Nat → F) (p : Record.Plan) (known : Known) (u : F) (a : Reply F) : Reply F :=
  let bias := fun j => (parts s cast p known u j).bias
  ⟨bias .x + a.x,bias .y + a.y,bias .z + a.z⟩

def masked (cast : Nat → F) (p : Record.Plan) (known : Known)
    (read : Nat → F) (coins : s.Coins) (u : F) : Reply F :=
  let value := fun j k =>
    remaining p (parts s cast p known u j) read +
      Opening.interpolate s.n (s.noise coins k) s.roots u
  ⟨value .x .x,value .y .y,value .z .z⟩

theorem restored (e : Air.Encoding F q) (bound : Agrees r known)
    {read : Nat → F} (agree : Reads e.cast r known read) (coins : s.Coins) (u : F) :
    restore s e.cast p known u (masked s e.cast p known read coins u) =
      MaskedWire.respond s (Rows.Witness.ofFixed r) e.cast coins u := by
  simp only [restore,masked,MaskedWire.respond,Rows.direct_full,direct,Reply.get,
    remaining_eq s e agree,request]
  have eq (j) := splitKnown e r bound (query e.cast p s.n s.active u j)
  rw [eq .x,eq .y,eq .z]
  simp only [parts,Lean.Grind.Semiring.add_assoc]

-- In either direction, restoring the known contributions is injective.
-- The same test of the restored reply therefore also detects a wrong
-- residual reply, subject to the original verifier's assumptions.
theorem reply_iff (e : Air.Encoding F q) (bound : Agrees r known)
    {read : Nat → F} (agree : Reads e.cast r known read) (coins : s.Coins) (u : F)
    (reply : Reply F) :
    restore s e.cast p known u reply = MaskedWire.respond s (Rows.Witness.ofFixed r) e.cast coins u ↔
      reply = masked s e.cast p known read coins u := by
  rw [← restored s e bound agree]
  generalize masked s e.cast p known read coins u = other
  cases reply; cases other
  simp only [restore,Reply.mk.injEq]
  grind

theorem check (e : Air.Encoding F q) (bound : Agrees r known)
    {read : Nat → F} (agree : Reads e.cast r known read) (coins : s.Coins) (u : F)
    (auth : PublicCheck.Authenticator F K A) (key : K) (h : Nat) (claim : Extraction.Slot → F)
    (packet : PublicCheck.Packet F A) (path : List F) :
    let restoredReply := restore s e.cast p known u (masked s e.cast p known read coins u)
    let ordinary := MaskedWire.respond s (Rows.Witness.ofFixed r) e.cast coins u
    let rowPlan := Rows.full p
    PublicCheck.verify s auth key rowPlan e.cast (PublicMatrix.depth p h) u claim
        restoredReply packet path =
      PublicCheck.verify s auth key rowPlan e.cast (PublicMatrix.depth p h) u claim
        ordinary packet path ∧
    MatrixCheck.verify s auth key rowPlan h e.cast u claim restoredReply packet path =
      MatrixCheck.verify s auth key rowPlan h e.cast u claim ordinary packet path := by
  rw [restored s e bound agree]
  exact ⟨rfl,rfl⟩

-- Public inputs 5 and 4 are listed out of order. Slot 4 is used twice,
-- and a literal contributes to the old bias. Products 2 and 7 depend
-- on a private operand. Their declarations straddle the public inputs.
private def examplePlan : Record.Plan :=
  ⟨16,[none,some 3,none,none,none,none,none,none],
    [.add 4 4 3,.add 3 1 6,.mul 6 0 2,.mul 2 5 7]⟩

#guard
  let p := examplePlan
  let shown := supplied p [(5,6),(4,4),(5,6)]
  let cast := fun x : Nat => (x : Rat)
  let sched : PaddingMask.Schedule Rat := ⟨[1,-1],[],[],fun _ => (0,1),[],[]⟩
  let read : Nat → Rat := fun i => match i with
    | 0 => 5
    | 2 => 55
    | 7 => 330
    | _ => 777
  let bs := Encoding.message 1 (List.replicate 32 0) (List.replicate 32 0)
    [5,3,55,8,4,6,11,330]
  let partialReply := masked sched cast p shown read (fun _ => 0) 3
  let full := restore sched cast p shown 3 partialReply
  let directReply := direct cast p 2 [1,-1] 3 bs
  let response := fun a => Extraction.slots.map (claims cast p 2 [1,-1] 3 a)
  -- With 0 and 4 public, the first product can instead be checked
  -- publicly. Keep slot 5 and its downstream product 7 private.
  let known := fun product i => [(4,4),(0,5),(2,product)].lookup i
  let hidden : Nat → Rat := fun i => if i == 5 then 6 else if i == 7 then 330 else 777
  let rest := fun product => masked sched cast p (known product) hidden (fun _ => 0) 3
  let rebuilt := fun product => restore sched cast p (known product) 3 (rest product)
  (supplied p [(2,55)] 2).isNone && (supplied p [(7,330)] 7).isNone &&
    [partialReply.x,partialReply.y,partialReply.z] == [-55,10,-220] &&
    response full == [-33,4,-220,0,1] && response full == response directReply &&
    [(rest 55).x,(rest 55).y,(rest 55).z] == [0,-6,-330] &&
    response (rebuilt 55) == response directReply && response (rebuilt 56) != response directReply

#print axioms coordinate
#print axioms cut
#print axioms excluded
#print axioms Matches.agrees
#print axioms splitKnown
#print axioms remaining_eq
#print axioms restored
#print axioms reply_iff
#print axioms check
end No.WireSplit

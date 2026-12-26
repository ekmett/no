import GoldProtocol
import GoldRoleSeparation
import GoldPublication

/- Public BLAKE3 preimages on the two experimental Gold routes.
   A role records serialized bytes. Width, modulus and coordinate
   metadata here denote their wire encodings. -/
namespace No.GoldOuterRole
open GoldRoleSeparation Encoding MerklePrefix GoldProtocol

inductive Kind where
  | selector (m : Mode)
  | profile (m : Mode)
  | trace
  | pair (m : Mode)
  | packet
  | context
  | columns
  | draw
  deriving DecidableEq

def Kind.prefix : Kind → Bytes
  | .selector .plain => tag "No/gold/early-masked/v1"
  | .selector .padded => tag "No/gold/early-masked/v3"
  | .profile .plain => tag "No/gold/late-profile/v1"
  | .profile .padded => tag "No/gold/late-profile/v3"
  | .trace => tag "No/trace/residual/v1"
  | .pair .plain => tag "No/gold/masked-pair/v1"
  | .pair .padded => tag "No/gold/masked-pair/v3"
  | .packet => tag "No/gold/late-packet/v1"
  | .context => tag "No/gold/late-commitment/v3"
  | .columns => tag "No/gold/rotated-columns/v3"
  | .draw => tag "No/fri/radix2/half/v4"

private theorem tagged (k : Kind) : k.prefix ∈ tags .outer := by
  cases k <;> (try rename_i m; cases m) <;> decide

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
private theorem separate (k l : Kind) :
    k.prefix <+: l.prefix ∨ l.prefix <+: k.prefix → k = l := by
  cases k <;> cases l <;> repeat' first | (rename_i m; cases m) | decide

abbrev Block (n : Nat) := {bs : Bytes // bs.length = n}

inductive Role where
  | selector (m : Mode) (source compiled nonce : Pin) (metadata : Bytes) (early : Pin)
  | profile (m : Mode) (source compiled : Pin) (count : Block 8)
  | trace (integer : Pin) (active : Block 8) (root : Pin)
  | pair (m : Mode) (profile trace : Pin) (spares : Block 8) (mask : Pin)
  | packet (integer trace mask initial : Pin) (proof : Bytes)
  | context (integer : Pin) (geometry : Block 136) (trace mask initial : Pin)
      (native : Bytes) (reply : Block 96) (draw : Pin)
  | columns (pair : Pin) (scalars : Block 320)
  | draw (integer : Pin) (geometry : Block 80) (columns : Pin)
      (claim : Block 160) (layers : Bytes) (terminal : Pin)

def Role.kind : Role → Kind
  | .selector m .. => .selector m
  | .profile m .. => .profile m
  | .trace .. => .trace
  | .pair m .. => .pair m
  | .packet .. => .packet
  | .context .. => .context
  | .columns .. => .columns
  | .draw .. => .draw

def cat {n} (a : Block n) (b : Bytes) := a.val ++ b
def endWith {n} (b : Bytes) (a : Block n) := b ++ a.val

def Role.body : Role → Bytes
  | .selector _ s c n b e => cat s (cat c (cat n (endWith b e)))
  | .profile _ s c n => cat s (cat c n.val)
  | .trace i n r => cat i (cat n r.val)
  | .pair _ p t h m => cat p (cat t (cat h m.val))
  | .packet i t m a b => cat i (cat t (cat m (cat a (little 8 b.length ++ b))))
  | .context i g t m a n r d => cat i (cat g (cat t (cat m (cat a (endWith (endWith n r) d)))))
  | .columns b c => cat b c.val
  | .draw i g d c l s => cat i (cat g (cat d (cat c
      (endWith l s ++ tag "No/gold/late-draw/v3"))))

def Role.bytes (r : Role) := r.kind.prefix ++ r.body

def Role.Valid : Role → Prop
  | .draw _ _ _ _ l _ => l.length % 64 = 0
  | _ => True

private theorem cat_eq {n} {x y : Block n} {a b : Bytes} :
    cat x a = cat y b ↔ x = y ∧ a = b := by
  constructor
  · intro h
    obtain ⟨p,q⟩ := List.append_inj h (x.property.trans y.property.symm)
    exact ⟨Subtype.ext p,q⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem end_eq {n} {x y : Block n} {a b : Bytes} :
    endWith a x = endWith b y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    obtain ⟨p,q⟩ := List.append_inj' h (x.property.trans y.property.symm)
    exact ⟨p,Subtype.ext q⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem packet_eq {a b : Bytes} :
    little 8 a.length ++ a = little 8 b.length ++ b ↔ a = b :=
  ⟨fun h => (List.append_inj h (by simp [little_length])).2,by rintro rfl; rfl⟩

theorem injective {x y : Role} (same : x.bytes = y.bytes) : x = y := by
  have id := separate x.kind y.kind (List.prefix_or_prefix_of_prefix
    (show x.kind.prefix <+: x.bytes from ⟨x.body,rfl⟩)
    (show y.kind.prefix <+: x.bytes from ⟨y.body,same.symm⟩))
  have eq : x.body = y.body := List.append_inj_right same (congrArg (fun k => k.prefix.length) id)
  cases x <;> cases y <;> simp only [Role.kind] at id <;> try contradiction
  all_goals
    simp only [Role.body,cat_eq,end_eq,packet_eq,List.append_cancel_right_eq] at eq
    grind

private theorem regular {k : Kind} (h : k ≠ .draw) (g : k ≠ .columns) (n : Nat) :
    Framing .outer k.prefix n := by
  have ne (x : Kind) (no : k ≠ x) : k.prefix ≠ x.prefix := by
    intro eq
    exact no (separate k x (Or.inl (eq ▸ List.prefix_refl _)))
  simp [Framing,show k.prefix ≠ tag "No/fri/radix2/half/v4" from ne _ h,
    show k.prefix ≠ tag "No/gold/rotated-columns/v3" from ne _ g]

theorem issued {r : Role} (valid : r.Valid) : Issued .outer r.bytes := by
  refine ⟨_,tagged r.kind,⟨r.body,rfl⟩,?_⟩
  cases r <;> try exact regular (by intro h; contradiction) (by intro h; contradiction) _
  · rename_i b c
    have len : (tag "No/gold/rotated-columns/v3").length = 26 := by decide
    simp [Role.bytes,Role.kind,Role.body,Kind.prefix,cat,Framing,b.property,c.property,len,
      show tag "No/gold/rotated-columns/v3" ≠ tag "No/fri/radix2/half/v4" by decide]
  · rename_i i g d c l t
    change l.length % 64 = 0 at valid
    simp [Role.bytes,Role.kind,Role.body,Kind.prefix,cat,endWith,Framing,
      i.property,g.property,d.property,c.property,t.property,
      show (tag "No/fri/radix2/half/v4").length = 21 by decide,
      show (tag "No/gold/late-draw/v3").length = 20 by decide]
    omega

-- Direct links in the public digest chain. Fold roots and authentication
-- paths inside variable payloads have their own declaration schedules.
def Role.references : Role → List Pin
  | .selector _ s c _ _ e => [s,c,e]
  | .profile _ s c _ => [s,c]
  | .trace i _ r => [i,r]
  | .pair _ p t _ m => [p,t,m]
  | .packet i t m a _ => [i,t,m,a]
  | .context i _ t m a _ _ d => [i,t,m,a,d]
  | .columns b _ => [b]
  | .draw i _ c .. => [i,c]

theorem bound (r : Role) : r.references.length ≤ 5 := by cases r <;> simp [Role.references]

private def Has (key : Pin) (msg : Bytes) := ∃ a b : Bytes, msg = a ++ key.val ++ b
private theorem lone (k : Pin) : Has k k.val := ⟨[],[],by simp⟩
private theorem left (k : Pin) (xs : Bytes) : Has k (k.val ++ xs) := ⟨[],xs,by simp⟩
private theorem right (k : Pin) (xs : Bytes) : Has k (xs ++ k.val) := ⟨xs,[],by simp⟩
private theorem skip {k : Pin} {xs ys : Bytes} (h : Has k ys) : Has k (xs ++ ys) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨xs ++ a,b,by simp⟩

theorem contains (r : Role) : r.references ⊆ GoldPublication.windows r.bytes := by
  intro k member
  suffices Has k r.body by
    obtain ⟨a,b,h⟩ := skip (xs:=r.kind.prefix) this
    rw [Role.bytes,h]
    exact GoldPublication.contains ..
  cases r <;> simp only [Role.references,List.mem_cons,List.not_mem_nil,or_false] at member
  all_goals
    simp only [Role.body,cat,endWith]
    repeat' rcases member with rfl | member
    all_goals try subst k
    repeat' first | exact lone _ | exact left .. | exact right .. | apply skip

-- A partial inverse for reasoning about matching messages. It reserves
-- at most five references. The window scan is a computable superset.
open Classical in
noncomputable def read (bs : Bytes) : Option Role :=
  if found : ∃ r : Role, r.Valid ∧ r.bytes = bs then some found.choose else none

noncomputable def references (bs : Bytes) := ((read bs).map Role.references).getD []

theorem read_iff {r : Role} {bs : Bytes} :
    read bs = some r ↔ r.Valid ∧ r.bytes = bs := by
  unfold read
  split
  · rename_i found
    constructor
    · intro h
      cases h
      exact found.choose_spec
    · intro ok
      exact congrArg some (injective (found.choose_spec.2.trans ok.2.symm))
  · rename_i absent
    exact ⟨by intro h; contradiction,fun ok => False.elim (absent ⟨r,ok⟩)⟩

theorem reserved (bs : Bytes) :
    (references bs).length ≤ 5 ∧ references bs ⊆ GoldPublication.windows bs := by
  unfold references
  cases h : read bs with
  | none => simp
  | some r =>
    rw [← (read_iff.mp h).2]
    exact ⟨bound r,contains r⟩

theorem resolved {hist pre later : History} {pins : List Pin} {r : Role} {key : Pin}
    (valid : r.Valid) (safe : Safe hist) (cut : hist = later ++ pins.map Event.declare ++ pre)
    (marked : key ∈ pins) (logged : Event.digest r.bytes key ∈ hist) :
    (GoldPublication.find pre key).bind read = some r := by
  rw [GoldPublication.resolved safe cut marked logged]
  exact read_iff.mpr ⟨valid,rfl⟩

#print axioms injective
#print axioms issued
#print axioms contains
#print axioms resolved
end No.GoldOuterRole

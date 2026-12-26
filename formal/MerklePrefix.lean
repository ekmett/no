import BatchBytes
import PriorFixation

/- Field Merkle reads under a classical ideal hash log. The verifier's
   root and domain are fixed before the relevant challenge. The log
   includes arbitrary other digest inputs and all verifier queries. -/
namespace No.MerklePrefix
open Classical Encoding FreshDraw Merkle.Batch
abbrev Pin := PriorFixation.Pin

def parent (x y : Bytes) :=
  "No/merkle/node/v1".toUTF8.data.toList ++ (x ++ y)

def residual (integer : Pin) (active : Fin (256^8)) (raw : Pin) :=
  "No/trace/residual/v1".toUTF8.data.toList ++
    (integer.val ++ (little 8 active.val ++ raw.val))

-- Width counts base-field residues. The default frame uses the late
-- prime and 32-byte cells. Other codecs can supply their own prefix
-- through the width field and their own number of 16-bit limbs.
def nativeHeader (q height width : Nat) :=
  "No/merkle/row/v1".toUTF8.data.toList ++
    (little 32 q ++ (little 8 (2^height) ++ little 8 width))

structure Format (A : Type) where
  q : Nat
  height : Nat
  width : Nat
  header : Bytes := nativeHeader q height width
  limbs : Nat := 16
  fits : q < 2^(16*limbs)
  size : 2^height < 256^8
  columns : width < 256^8
  repr : A → List Nat
  arity : ∀ x, (repr x).length = width
  cells : ∀ x, ∀ c ∈ repr x, c < q
  unique : ∀ x y, repr x = repr y → x = y
  zero : A
  blank : repr zero = List.replicate width 0

variable {A : Type}

def Format.leaf (f : Format A) (i : Nat) (x : A) :=
  f.header ++ (little 8 i ++ Encoding.cells f.limbs (f.repr x))

theorem Format.unique_leaf {f : Format A} {i : Nat} {x y : A}
    (eq : f.leaf i x = f.leaf i y) : x = y := by
  have fits (x) (a) (ha : a ∈ f.repr x) : a < 2^(16*f.limbs) :=
    Nat.lt_trans (f.cells x a ha) f.fits
  apply f.unique
  apply cells_injective ((f.arity x).trans (f.arity y).symm) (fits _) (fits _)
  simpa only [Format.leaf,List.append_cancel_left_eq] using eq

-- Authentication requires an injective leaf encoding at each index.
-- The node preimage must end in its two child digests, independently
-- of any tree-specific domain tag.
structure Schema (A : Type) where
  height : Nat
  leaf : Nat → A → Bytes
  unique_leaf : ∀ {i x y}, leaf i x = leaf i y → x = y
  nodeTag : Bytes
  zero : A

def Format.schema (f : Format A) : Schema A where
  height := f.height
  leaf := f.leaf
  unique_leaf := Format.unique_leaf
  nodeTag := "No/merkle/node/v1".toUTF8.data.toList
  zero := f.zero

theorem Format.schema_height (f : Format A) : f.schema.height = f.height := rfl

instance : Coe (Format A) (Schema A) := ⟨Format.schema⟩

def node (tag x y : Bytes) := tag ++ (x ++ y)

def Schema.hashes (f : Schema A) (hash : Bytes → Pin) : Digests A Bytes :=
  ⟨fun p => (hash (f.leaf p.1 p.2)).val, fun x y =>
    if x.length = 32 ∧ y.length = 32 then (hash (node f.nodeTag x y)).val else []⟩

abbrev Format.hashes (f : Format A) := f.schema.hashes

-- The cell codec is shared with the byte reader. Keep conversion
-- between field elements and canonical unsigned residues explicit.
structure Codec (F : Type) where
  q : Nat
  repr : F → Nat
  cast : Nat → F
  fits : q < 256^32
  range : ∀ x, repr x < q
  roundtrip : ∀ x, cast (repr x) = x
  zero : repr (cast 0) = 0

variable {F : Type}

private theorem Codec.unique (c : Codec F) {x y} (eq : c.repr x = c.repr y) : x = y :=
  (c.roundtrip x).symm.trans ((congrArg c.cast eq).trans (c.roundtrip y))

def Codec.scalar (c : Codec F) (height : Nat) (size : 2^height < 256^8) : Format F where
  q := c.q
  height := height
  width := 1
  fits := c.fits
  size := size
  columns := by decide
  repr := fun x => [c.repr x]
  arity := fun _ => rfl
  cells := by simp [c.range]
  unique := by simpa using fun x y => @Codec.unique _ c x y
  zero := c.cast 0
  blank := by simp [c.zero]

def Codec.trace (c : Codec F) (height : Nat) (size : 2^height < 256^8) :
    Format (Air.Row F) where
  q := c.q
  height := height
  width := 5
  fits := c.fits
  size := size
  columns := by decide
  repr := fun r => [c.repr r.x,c.repr r.y,c.repr r.z,c.repr r.add,c.repr r.mul]
  arity := fun _ => rfl
  cells := by simp [c.range]
  unique := by
    intro x y eq
    cases x
    cases y
    simp only [List.cons.injEq] at eq
    obtain ⟨a,b,d,e,f,_⟩ := eq
    simp [c.unique a,c.unique b,c.unique d,c.unique e,c.unique f]
  zero := ⟨c.cast 0,c.cast 0,c.cast 0,c.cast 0,c.cast 0⟩
  blank := by simp [c.zero,List.replicate]

inductive Event where
  | digest (m : Bytes) (d : Pin)
  | declare (root : Pin)

abbrev History := List Event

-- The last two 32-byte blocks cover both node children and the
-- rightmost digest in a wrapped residual commitment.
private noncomputable def lastBlock (m : Bytes) : Pin :=
  if h : ∃ p : Pin, ∃ stem, m = stem ++ p.val then h.choose
  else ⟨List.replicate 32 0,by simp⟩

private theorem last_block (stem : Bytes) (d : Pin) : lastBlock (stem ++ d.val) = d := by
  have h : ∃ p : Pin, ∃ s, stem ++ d.val = s ++ p.val := ⟨d,stem,rfl⟩
  rw [lastBlock,dif_pos h]
  obtain ⟨s,eq⟩ := h.choose_spec
  apply Subtype.ext
  exact (List.append_inj_right eq (by
    have len := congrArg List.length eq
    simp [d.property,h.choose.property] at len
    exact len)).symm

private noncomputable def targets : Event → List Pin
  | .declare p => [p]
  | .digest m d => [d, lastBlock m, lastBlock (m.take (m.length - 32))]

private theorem children (tag : Bytes) (l r d : Pin) :
    l ∈ targets (.digest (node tag l.val r.val) d) ∧
    r ∈ targets (.digest (node tag l.val r.val) d) := by
  have eq : node tag l.val r.val = (tag ++ l.val) ++ r.val := (List.append_assoc ..).symm
  rw [eq]
  have cut : ((tag ++ l.val) ++ r.val).length - 32 = (tag ++ l.val).length := by
    simp [r.property]; omega
  simp only [targets,cut,last_block,List.take_left]
  simp

private theorem wrapped (p a r d) : r ∈ targets (.digest (residual p a r) d) := by
  unfold residual
  rw [← List.append_assoc,← List.append_assoc]
  simp only [targets,last_block]; simp

def Required (h : History) (d : Pin) := ∃ e ∈ h, d ∈ targets e

-- History is newest first. A chronological prefix is a list suffix.
structure Safe (h : History) : Prop where
  unique : ∀ {m n d}, Event.digest m d ∈ h → Event.digest n d ∈ h → m = n
  prior : ∀ {later pre : History} {m d}, h = later ++ pre →
    Required pre d → Event.digest m d ∈ h → Event.digest m d ∈ pre

private theorem Safe.push {h e} (safe : Safe h)
    (ok : ∀ m d, e = .digest m d → e ∈ h ∨ ¬Required h d) : Safe (e::h) := by
  have back {m d} (mem : Event.digest m d ∈ e::h)
      (need : Required h d) : Event.digest m d ∈ h := by
    obtain eq | hit := List.mem_cons.mp mem
    · exact eq.symm ▸ (ok m d eq.symm).resolve_right (fun f => f need)
    · exact hit
  constructor
  · intro m n d left right
    rcases List.mem_cons.mp left with eq|old
    · rcases List.mem_cons.mp right with eq'|old'
      · exact (Event.digest.inj (eq.trans eq'.symm)).1
      · exact safe.unique (back left ⟨_,old',List.mem_cons_self⟩) old'
    · exact safe.unique old (back right ⟨_,old,List.mem_cons_self⟩)
  · intro later pre m d eq need mem
    cases later with
    | nil => simpa [← show e::h = pre from eq] using mem
    | cons x xs =>
      have tail := (List.cons.inj eq).2
      apply safe.prior tail need
      apply back mem
      obtain ⟨e,seen,hit⟩ := need
      rw [tail]
      exact ⟨e,List.mem_append_right _ seen,hit⟩

variable {Ω : Type}

-- An adaptive history of whole hash inputs. Root declarations are made
-- before the corresponding challenge reads. Splits can reveal other
-- information subject to the conditional law at each fresh address.
inductive Run (oracle : Bytes → Ω → Pin) (log : Ω → History) :
    List Ω → History → Nat → Nat → Prop where
  | done {s h d c} (finish : ∀ ω ∈ s, log ω = h) : Run oracle log s h d c
  | split {s l r h d c} (all : s.Perm (l ++ r))
      (left : Run oracle log l h d c) (right : Run oracle log r h d c) :
      Run oracle log s h d c
  | declare {s h d c root} (next : Run oracle log s (.declare root::h) d c) :
      Run oracle log s h d (c+1)
  | replay {s h d c m a} (seen : Event.digest m a ∈ h)
      (next : Run oracle log s (.digest m a::h) d c) :
      Run oracle log s h d c
  | digest {s h d c m} (new : ∀ a, Event.digest m a ∉ h)
      (law : Fresh s (oracle m) (2^256))
      (next : ∀ a, Run oracle log (s.filter fun ω => decide (oracle m ω = a))
        (.digest m a::h) d c) :
      Run oracle log s h (d+1) c

variable {oracle : Bytes → Ω → Pin} {log : Ω → History}
  {s : List Ω} {h : History} {d c : Nat}

private def budget (n d c : Nat) := d*(n+c) + 3*(d*(d-1)/2)

private theorem pay (n d c : Nat) :
    budget n (d+1) c = (n+c) + budget (n+3) d c := by
  have tri : (d+1)*d = d*(d-1)+2*d := by
    cases d with
    | zero => rfl
    | succ d =>
      simp only [Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul]
      rw [Nat.mul_succ]
      omega
  simp only [budget,Nat.add_sub_cancel,tri,Nat.succ_mul d,Nat.mul_add]
  omega

private theorem Run.account (game : Run oracle log s h d c)
    {paid : List Pin} (cover : ∀ x, Required h x → x ∈ paid) (safe : Safe h) :
    Account (fun ω => ¬Safe (log ω)) (Charge (2^256)) s (budget paid.length d c) := by
  induction game generalizing paid with
  | done finish =>
    apply Account.stop
    intro ω mem
    rw [finish ω mem]
    exact not_not.mpr safe
  | split all _ _ l r => exact .split all (l cover safe) (r cover safe)
  | @declare s h d c root _ ih =>
    have same : budget paid.length d (c+1) = budget (root::paid).length d c := by
      simp [budget,Nat.add_assoc,Nat.add_comm]
    rw [same]
    apply ih _ (safe.push fun _ _ eq => by cases eq)
    rintro x ⟨e,he,mem⟩
    rcases List.mem_cons.mp he with rfl|old
    · exact List.mem_cons.mpr (.inl (by simpa [targets] using mem))
    · exact List.mem_cons_of_mem _ (cover _ ⟨e,old,mem⟩)
  | replay seen _ ih =>
    apply ih _ (safe.push fun _ _ _ => .inl seen)
    rintro x ⟨e,he,mem⟩
    rcases List.mem_cons.mp he with rfl|old
    · exact cover _ ⟨_,seen,mem⟩
    · exact cover _ ⟨_,old,mem⟩
  | @digest s h d c m _ law _ ih =>
    generalize hit_def : (fun ω => oracle m ω ∈ paid) = hit
    rw [pay]
    apply Account.fresh (event:=hit)
    · refine ⟨paid.length,2^256,Nat.two_pow_pos _,?_,?_⟩
      · rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      · rw [← hit_def]
        exact PriorFixation.targetsCost law paid
    apply PriorFixation.partitionAnswers (oracle m)
    intro a
    by_cases bad : a ∈ paid
    · apply Account.stop
      intro ω mem
      obtain ⟨mem,eq⟩ := List.mem_filter.mp mem
      have ok := of_decide_eq_true (List.mem_filter.mp mem).2
      rw [← hit_def] at ok
      exact False.elim (ok (show oracle m ω ∈ paid from (of_decide_eq_true eq).symm ▸ bad))
    · have same : (s.filter fun ω => decide (¬hit ω)).filter (fun ω => decide (oracle m ω = a)) =
          s.filter (fun ω => decide (oracle m ω = a)) := by
        rw [List.filter_filter]
        congr 1
        funext ω
        by_cases eq : oracle m ω = a <;> simp [← hit_def,eq,bad]
      rw [same]
      apply ih a (paid:=targets (.digest m a) ++ paid)
      · rintro x ⟨e,he,mem⟩
        rcases List.mem_cons.mp he with rfl|old
        · exact List.mem_append_left _ mem
        · exact List.mem_append_right _ (cover _ ⟨e,old,mem⟩)
      · apply safe.push
        rintro _ _ eq
        cases eq
        exact .inr fun req => bad (cover _ req)

/-- Each fresh hash pays for earlier outputs, the last two blocks of
    each earlier fresh input, and the roots already declared. Repeated
    hash reads contribute no new targets. Both budgets include verifier
    work, discarded trials and all choices of table or fold root. -/
theorem bound {D R} (game : Run oracle log s [] D R) :
    2^256 * Distance.count s (fun ω => ¬Safe (log ω)) ≤
      (D*R + 3*(D*(D-1)/2)) * s.length := by
  simpa only [budget,List.length_nil,Nat.zero_add] using
    Account.mixed (game.account (paid:=[]) (by simp [Required]) (by constructor <;> simp))

-- Expanded tables and every fold authenticate a raw root. A residual
-- table authenticates the hash of the raw root with the public context.
inductive Kind where
  | raw
  | residual (integer : Pin) (active : Fin (256^8))

def Committed (h : History) (kind : Kind) (root raw : Pin) :=
  match kind with
  | .raw => root = raw
  | .residual integer active => Event.digest (residual integer active raw) root ∈ h

-- The only nodes reachable in this relation are those joined to the
-- fixed root by actual queried messages. No demands on unopened siblings.
private def Reach (tag : Bytes) (pre : History) (kind : Kind) (root : Pin) :
    Nat → Nat → Bytes → Prop
  | 0, _, b => ∃ raw, Committed pre kind root raw ∧ b = raw.val
  | n+1, i, b => ∃ l r p : Pin, Reach tag pre kind root n (i/2) p.val ∧
      Event.digest (node tag l.val r.val) p ∈ pre ∧
      b = if i % 2 = 0 then l.val else r.val

private def Opened (f : Schema A) (pre : History) (kind : Kind) (root : Pin)
    (i : Nat) (x : A) :=
  ∃ d : Pin, Reach f.nodeTag pre kind root f.height i d.val ∧ Event.digest (f.leaf i x) d ∈ pre

-- Classical completion at declaration time. The hash of this completed
-- vector need not be the declared root.
noncomputable def table (f : Schema A) (pre : History) (kind : Kind) (root : Pin) (i : Nat) :=
  if h : ∃ x, Opened f pre kind root i x then h.choose else f.zero

variable {pre later : History} {kind : Kind} {root raw : Pin}

private theorem reachable_unique {tag : Bytes}
    (unique : ∀ {m n d}, Event.digest m d ∈ pre → Event.digest n d ∈ pre → m = n)
    {n i x y} (a : Reach tag pre kind root n i x) (b : Reach tag pre kind root n i y) : x = y := by
  induction n generalizing i x y with
  | zero =>
    obtain ⟨r,ha,rfl⟩ := a
    obtain ⟨s,hb,rfl⟩ := b
    cases kind with
    | raw => exact congrArg Subtype.val (ha.symm.trans hb)
    | residual integer active =>
      have eq := unique ha hb
      simpa only [residual,List.append_cancel_left_eq] using eq
  | succ n ih =>
    obtain ⟨l,r,d,da,ha,rfl⟩ := a
    obtain ⟨l',r',d',db,hb,rfl⟩ := b
    have eq : d = d' := Subtype.ext (ih da db)
    subst d'
    obtain ⟨left,right⟩ := List.append_inj (List.append_inj_right (unique ha hb) rfl)
      (l.property.trans l'.property.symm)
    rw [left,right]

private theorem at_table {f : Schema A} {i x}
    (safe : Safe h) (cut : h = later ++ pre) (found : Opened f pre kind root i x) :
    table f pre kind root i = x := by
  have unique {m n d} (a : Event.digest m d ∈ pre) (b : Event.digest n d ∈ pre) : m = n :=
    safe.unique (cut.symm ▸ List.mem_append_right later a) (cut.symm ▸ List.mem_append_right later b)
  have ok : ∃ y, Opened f pre kind root i y := ⟨x,found⟩
  rw [table,dif_pos ok]
  obtain ⟨d,a,ha⟩ := ok.choose_spec
  obtain ⟨d',b,hb⟩ := found
  have same : d = d' := Subtype.ext (reachable_unique unique a b)
  subst d'
  exact f.unique_leaf (unique ha hb)

-- Logging covers only the requested indexed leaves and the ordered
-- child pairs actually hashed by the receiver. Path digests are opaque
-- 32-byte blocks. An unconsumed suffix can contain arbitrary values.
def Recorded (f : Schema A) (h : History) (hash : Bytes → Pin)
    (ids : List Nat) (rows : List A) (path : List Bytes) :=
  Logged (f.hashes hash)
    (fun i x => Event.digest (f.leaf i x) (hash (f.leaf i x)) ∈ h)
    (fun x y => x.length = 32 ∧ y.length = 32 ∧
      Event.digest (node f.nodeTag x y) (hash (node f.nodeTag x y)) ∈ h)
    f.height ids rows path

/-- Any accepted batch agrees with the same function of the root,
    public parameters and history as of the declaration. No later
    challenges or queries enter the definition of this table. -/
theorem authenticated {f : Schema A} {hash : Bytes → Pin} {ids rows path tail}
    (safe : Safe h) (cut : h = later ++ pre) (declared : Event.declare root ∈ pre)
    (commit : Committed h kind root raw) (logged : Recorded f h hash ids rows path)
    (accepted : recover (f.hashes hash) f.height ids rows path = some (raw.val,tail)) :
    CheckedPaths.Matches ids ((ordered ids).zip rows) (table f pre kind root) := by
  let inv := fun n i b => Reach f.nodeTag pre kind root n i b ∧
    ∀ p : Pin, b = p.val → Required pre p
  have need : Required pre root := ⟨_,declared,List.mem_cons_self⟩
  have top : inv 0 0 raw.val := by
    cases kind with
    | raw =>
      refine ⟨⟨raw,commit,rfl⟩,fun p eq => ?_⟩
      have same : root = p := commit.trans (Subtype.ext eq)
      exact same ▸ need
    | residual integer active =>
      have early := safe.prior cut need commit
      refine ⟨⟨raw,early,rfl⟩,fun p eq => ?_⟩
      have same : raw = p := Subtype.ext eq
      subst p
      exact ⟨_,early,wrapped ..⟩
  intro i hit
  have step (n i : Nat) (x y : Bytes)
      (seen : x.length = 32 ∧ y.length = 32 ∧
        Event.digest (node f.nodeTag x y) (hash (node f.nodeTag x y)) ∈ h)
      (ok : inv n i ((f.hashes hash).node x y)) :
      inv (n+1) (2*i) x ∧ inv (n+1) (2*i+1) y := by
    simp only [Schema.hashes,seen.1,seen.2.1,and_self,if_true] at ok
    let l : Pin := ⟨x,seen.1⟩
    let r : Pin := ⟨y,seen.2.1⟩
    let d := hash (node f.nodeTag x y)
    have early := safe.prior cut (ok.2 d rfl) seen.2.2
    obtain ⟨left,right⟩ := children f.nodeTag l r d
    constructor
    · refine ⟨⟨l,r,d,by simpa using ok.1,early,by simp [l]⟩,fun p eq => ?_⟩
      have same : l = p := Subtype.ext eq
      subst p
      exact ⟨_,early,left⟩
    · refine ⟨⟨l,r,d,by rw [show (2*i+1)/2 = i by omega]; exact ok.1,early,by simp [r]⟩,fun p eq => ?_⟩
      have same : r = p := Subtype.ext eq
      subst p
      exact ⟨_,early,right⟩
  obtain ⟨x,hx,seen,ok⟩ := recover_logged logged accepted inv top step hit
  have early := safe.prior cut (ok.2 (hash (f.leaf i x)) rfl) seen
  rw [hx,at_table (x:=x) safe cut ⟨_,ok.1,early⟩]

-- Same comparison as BatchBytes.verify. The residual wrapper is
-- another observed hash call. Bare roots need no extra log entry.
def Kind.wrap (kind : Kind) (hash : Bytes → Pin) (b : Bytes) : Bytes :=
  match kind with
  | .raw => b
  | .residual p a =>
    if fit : b.length = 32 then (hash (MerklePrefix.residual p a ⟨b,fit⟩)).val else []

def Kind.recorded (kind : Kind) (h : History) (hash : Bytes → Pin) (b : Bytes) :=
  match kind with
  | .raw => True
  | .residual p a => ∀ fit : b.length = 32,
    let m := MerklePrefix.residual p a ⟨b,fit⟩
    Event.digest m (hash m) ∈ h

theorem batch {f : Schema A} {hash : Bytes → Pin} {ids} {p : BatchBytes.Batch A}
    (safe : Safe h) (cut : h = later ++ pre) (declared : Event.declare root ∈ pre)
    (logged : Recorded f h hash ids p.rows p.path)
    (wrapped : ∀ b, p.root (f.hashes hash) f.height ids = some b → kind.recorded h hash b)
    (checked : (p.root (f.hashes hash) f.height ids).map (kind.wrap hash) = some root.val) :
    CheckedPaths.Matches ids (p.index ids) (table f pre kind root) := by
  obtain ⟨b,read,eq⟩ := Option.map_eq_some_iff.mp checked
  have commit : ∃ raw : Pin, b = raw.val ∧ Committed h kind root raw := by
    specialize wrapped b read
    cases kind with
    | raw => exact ⟨root,eq,rfl⟩
    | residual integer active =>
      rw [Kind.wrap] at eq
      split at eq
      · rename_i fit
        have same : hash (residual integer active ⟨b,fit⟩) = root := Subtype.ext eq
        refine ⟨⟨b,fit⟩,rfl,?_⟩
        exact same ▸ wrapped fit
      · have len := root.property
        rw [← eq] at len
        contradiction
  obtain ⟨raw,rfl,ok⟩ := commit
  apply authenticated (tail:=[]) safe cut declared ok logged
  cases e : recover (f.hashes hash) f.height ids p.rows p.path with
  | none => simp [BatchBytes.Batch.root,e] at read
  | some result =>
    obtain ⟨_,_ | _⟩ := result <;> simp [BatchBytes.Batch.root,e] at read ⊢
    exact read

#print axioms batch
#print axioms authenticated
#print axioms bound
end No.MerklePrefix

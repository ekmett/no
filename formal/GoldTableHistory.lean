import GoldMix
import GoldMerkleRoles

/- Merkle events required by an accepted Goldilocks table replay.
   This list is a membership test against the enclosing history. It
   asserts no timing or freshness for those events on its own. -/
namespace No.GoldTableHistory
open Encoding MerklePrefix GoldTables

def roots (keys : Roots) (p : Packet) : List Pin :=
  keys.first :: keys.last :: (keys.mask.toList ++ p.fri.commitments.map Prod.fst)

def calls (p : Packet) : History :=
  p.fri.calls ++ p.first.calls ++ p.last.calls ++ p.mask.calls

def events (keys : Roots) (p : Packet) : History :=
  (roots keys p).map Event.declare ++ calls p

-- The table interpreter in NativeMerkle.points cuts its argument at
-- the first declaration of its own root. A common history therefore
-- works even when declarations overlap across accepted files.
def prefixes (hist : History) : Prefixes := ⟨hist,hist,hist,fun _ => hist⟩

variable {hist : History} {keys : Roots} {p : Packet}

private theorem issued (ls : List GoldFri.Layer)
    (seen : ∀ d ∈ ls.map Prod.fst, Event.declare d ∈ hist) :
    GoldFri.Issued (prefixes hist).folds hist ls := by
  induction ls with
  | nil => trivial
  | cons head tail ih =>
    obtain ⟨root,beta⟩ := head
    exact ⟨⟨[],rfl⟩,seen _ List.mem_cons_self,
      ih (fun _ h => seen _ (List.mem_cons_of_mem _ h))⟩

theorem logged (inc : events keys p ⊆ hist) : Logged keys (prefixes hist) hist p := by
  have declared : ∀ d ∈ roots keys p, Event.declare d ∈ hist :=
    fun _ mem => inc (List.mem_append_left _ (List.mem_map_of_mem mem))
  have entries : calls p ⊆ hist := fun _ mem => inc (List.mem_append_right _ mem)
  have both {l r : History} (sub : l ++ r ⊆ hist) : l ⊆ hist ∧ r ⊆ hist :=
    ⟨fun _ m => sub (List.mem_append_left _ m),fun _ m => sub (List.mem_append_right _ m)⟩
  obtain ⟨prev,mask⟩ := both entries
  obtain ⟨prev,last⟩ := both prev
  obtain ⟨fri,first⟩ := both prev
  refine ⟨⟨⟨[],rfl⟩,declared _ List.mem_cons_self⟩,
    ⟨⟨[],rfl⟩,declared _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,?_,?_,
    first,last,mask,fri⟩
  · intro d eq
    exact ⟨⟨[],rfl⟩, declared _ (by simp [roots,eq])⟩
  · exact issued _ (fun _ mem => declared _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ mem))))

private def Digests (hash : Bytes → Pin) (es : History) :=
  ∀ e ∈ es, ∃ m, e = Event.digest m (hash m) ∧ GoldRoleSeparation.Issued .merkle m

variable {A : Type} {digest : Bytes → Pin}

private theorem Digests.append {xs ys : History} (x : Digests digest xs) (y : Digests digest ys) :
    Digests digest (xs ++ ys) := by
  intro e h
  exact (List.mem_append.mp h).elim (x e) (y e)

private theorem collected (reader : BatchBytes.Reader A) (schema : Schema A)
    (hash : Bytes → Pin) (root : Pin) (ids : List Nat) (input : Bytes) :
    GoldMerkleRoles.Framed schema → Digests hash (MerkleCalls.receive reader schema hash root ids input).1 := by
  intro framed
  unfold MerkleCalls.receive
  split
  · simp [Digests]
  · rename_i batch rest _
    intro e mem
    obtain ⟨m,rfl⟩ := (MerkleCalls.program schema .raw ids batch).emitted hash e mem
    exact ⟨m,rfl,GoldMerkleRoles.tagged framed hash ids batch mem⟩

private theorem receive (c : GoldMerkle.Code A) (k : Nat) (fit : k ≤ 32)
    (hash : Bytes → Pin) (root : Pin) (ids : List Nat) (input : Bytes) :
    Digests hash (GoldMerkle.receive c k fit hash root ids input).1 := by
  unfold GoldMerkle.receive
  split
  · simp [Digests]
  · exact collected _ _ _ _ _ _ (GoldMerkleRoles.gold c k fit)

-- The input to each leaf hash still includes its tree identity and
-- salt. Projection forgets those bytes only in the returned rows.
private theorem received (nonce : Option Bytes) (tree : SaltedMerkle.Tree) (f : Format A)
    (reader : BatchBytes.Reader A) (hash : Bytes → Pin) (root : Pin)
    (ids : List Nat) (input : Bytes) :
    GoldMerkleRoles.Framed f.schema → Digests hash (SaltedMerkle.receive nonce tree f reader hash root ids input).1 := by
  intro framed
  cases nonce with
  | none => exact collected reader f.schema hash root ids input framed
  | some n =>
    rw [SaltedMerkle.receive]
    split
    · exact collected (SaltedMerkle.read reader) _ hash root ids input (GoldMerkleRoles.salted n tree f)
    · simp [Digests]

private theorem batches {ids : List Nat} {terminal : GoldCubic.E} {ls : List GoldFri.Layer}
    {b : Bytes} {r : GoldFri.Read}
    (ok : GoldFri.batches digest ids terminal ls b = some r) : Digests digest r.calls := by
  induction ls generalizing b r with
  | nil =>
    cases ok
    simp [Digests]
  | cons head tail ih =>
    obtain ⟨root,beta⟩ := head
    rw [GoldFri.batches] at ok
    split at ok <;> try contradiction
    rename_i fit
    obtain ⟨⟨_,more⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest,read,done⟩ := Option.bind_eq_some_iff.mp ok
    cases done
    exact (ih read).append (receive GoldMerkle.cubic _ fit digest root
      (Merkle.Batch.paired (tail.length+1) ids) b)

variable {hash : GoldFri.Hash} {n : Nat} {context proof tail : Bytes}

private def answer (hash : GoldFri.Hash) (m : Bytes) := NativeMerkle.pin (hash m 32)

private theorem table {nonce : Option Bytes} {tree : SaltedMerkle.Tree}
    {c : GoldMerkle.Code A} {k : Nat} {ids : List Nat}
    {root : Pin} {op : Opening A}
    (ok : GoldTables.table hash nonce tree c k root ids proof = some (op,tail)) :
    Digests (answer hash) op.calls := by
  unfold GoldTables.table at ok
  split at ok <;> try contradiction
  rename_i fit
  obtain ⟨⟨rows,rest⟩,_,done⟩ := Option.bind_eq_some_iff.mp ok
  cases done
  exact received nonce tree (c.format _ fit) c.read (answer hash) root ids proof (GoldMerkleRoles.gold c _ fit)

private theorem replay (ok : GoldTables.readChecked hash n context keys proof = some p) :
    Digests (answer hash) (calls p) := by
  obtain ⟨⟨fri,s⟩,selected,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨x,t⟩,hx,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨y,u⟩,hy,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨z,v⟩,hz,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ok
  cases done
  obtain ⟨_,_,_,_,_,_,checked⟩ := GoldFri.extracted selected
  have fr : Digests (answer hash) fri.calls := batches (GoldFri.replayed checked).2.1
  refine ((fr.append (table hx)).append (table hy)).append ?_
  unfold blind at hz
  split at hz
  · cases hz; simp [Digests]
  · exact table hz

variable {s : GoldMix.Spec} {reserve : Nat} {late : Bytes}

-- No declaration can be synthesized by reading an authentication path.
-- Each event records the pin derived from the corresponding hash call.
private theorem parsed (ok : GoldMix.readChecked hash reserve s late keys proof = some p) :
    Digests (answer hash) (calls p) := by
  obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨pkt,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ok
  cases done
  exact replay read

theorem emitted (ok : GoldMix.readChecked hash reserve s late keys proof = some p) :
    ∀ e ∈ calls p, ∃ msg, e = Event.digest msg (NativeMerkle.pin (hash msg 32)) := by
  intro e mem
  obtain ⟨msg,eq,_⟩ := parsed ok e mem
  exact ⟨msg,eq⟩

theorem tagged (ok : GoldMix.readChecked hash reserve s late keys proof = some p) :
    GoldMerkleRoles.Tagged (calls p) := by
  intro m d mem
  obtain ⟨msg,eq,role⟩ := parsed ok _ mem
  exact (Event.digest.inj eq).1.symm ▸ role

-- Equivalently, supply just the raw inputs to BLAKE3 and the root
-- declarations. The enclosing history may already contain a repeated read.
private def message : Event → Option Bytes
  | .digest m _ => some m
  | .declare _ => none

def messages (p : Packet) := (calls p).filterMap message

theorem logged_of_raw (ok : GoldMix.readChecked hash reserve s late keys proof = some p)
    (declared : ∀ d ∈ roots keys p, Event.declare d ∈ hist)
    (recorded : ∀ m ∈ messages p, Event.digest m (NativeMerkle.pin (hash m 32)) ∈ hist) :
    Logged keys (prefixes hist) hist p := by
  apply logged
  intro e mem
  rcases List.mem_append.mp mem with decl | call
  · obtain ⟨root,seen,rfl⟩ := List.mem_map.mp decl
    exact declared _ seen
  · obtain ⟨m,rfl⟩ := emitted ok _ call
    exact recorded _ (List.mem_filterMap.mpr ⟨_,call,rfl⟩)

private theorem declared_mem {h : History} {root : Pin} (ok : Declared h hist root) :
    Event.declare root ∈ hist := by
  obtain ⟨⟨later,rfl⟩,mem⟩ := ok
  exact List.mem_append_right _ mem

private theorem issued_mem {pre : Nat → History} {ls : List GoldFri.Layer}
    (ok : GoldFri.Issued pre hist ls) :
    ∀ d ∈ ls.map Prod.fst, Event.declare d ∈ hist := by
  induction ls with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨root,beta⟩ := head
    obtain ⟨prior,mem,rest⟩ := ok
    exact List.forall_mem_cons.mpr ⟨declared_mem ⟨prior,mem⟩,ih rest⟩

-- No extraneous event is required, even when an opening is repeated.
theorem required {pre : Prefixes} (ok : Logged keys pre hist p) :
    events keys p ⊆ hist := by
  intro e mem
  rcases List.mem_append.mp mem with decl | call
  · obtain ⟨root,seen,rfl⟩ := List.mem_map.mp decl
    simp only [roots,List.mem_cons,List.mem_append,Option.mem_toList] at seen
    rcases seen with rfl | rfl | mask | layer
    · exact declared_mem ok.first
    · exact declared_mem ok.last
    · exact declared_mem (ok.mask _ mask)
    · exact issued_mem ok.issued _ layer
  · simp only [calls,List.mem_append] at call
    rcases call with ((fri|first)|last)|mask
    · exact ok.friCalls fri
    · exact ok.firstCalls first
    · exact ok.lastCalls last
    · exact ok.maskCalls mask

theorem raw_iff {suite : NativeFri.Suite} (proper : NativeMerkle.Proper suite)
    (ok : GoldMix.readChecked suite.b3 reserve s late keys proof = some p) :
    Logged keys (prefixes hist) hist p ↔
      (∀ d ∈ roots keys p, Event.declare d ∈ hist) ∧
      ∀ msg ∈ messages p, Event.digest msg (NativeMerkle.digest proper msg) ∈ hist := by
  have digest_eq (m : Bytes) : NativeMerkle.pin (suite.b3 m 32) = NativeMerkle.digest proper m := by
    simp [NativeMerkle.pin,NativeMerkle.digest,proper m]
  constructor
  · intro inc
    refine ⟨fun _ m => required inc (List.mem_append_left _ (List.mem_map_of_mem m)),?_⟩
    intro msg read
    obtain ⟨event,mem,eq⟩ := List.mem_filterMap.mp read
    obtain ⟨m,rfl⟩ := emitted ok _ mem
    cases eq
    rw [← digest_eq]
    exact required inc (List.mem_append_right _ mem)
  · rintro ⟨decl,calls⟩
    exact logged_of_raw ok decl fun msg mem => by rw [digest_eq]; exact calls msg mem

-- A common history has the same oracle at each signed domain as any
-- chronological prefix already containing the corresponding declaration.
theorem stable {F : Type} [Lean.Grind.Field F] {prior : History} {root : Pin}
    (decl : Declared prior hist root) (c : GoldMerkle.Code A) (k : Nat) (fit : k ≤ 32)
    (g shift : F) :
    GoldMerkle.oracle c k fit hist root g shift = GoldMerkle.oracle c k fit prior root g shift := by
  obtain ⟨⟨later,rfl⟩,mem⟩ := decl
  have pin : NativeMerkle.pin root.val = root := by simp [NativeMerkle.pin,root.property]
  exact NativeMerkle.stable (b:=root.val) (by rwa [pin]) later _ _ _ _

theorem stable_table {prior : History} {root : Pin}
    (decl : Declared prior hist root) (nonce : Option Bytes) (tree : SaltedMerkle.Tree)
    (c : GoldMerkle.Code A) (P : Nat) (fit : EarlyGeometry.depth P ≤ 30) :
    GoldTables.fixed nonce tree c P fit hist root =
      GoldTables.fixed nonce tree c P fit prior root := by
  obtain ⟨⟨later,rfl⟩,mem⟩ := decl
  exact GoldTables.stable mem later nonce tree c P fit

theorem folds {pre : Nat → History} {ls : List GoldFri.Layer}
    (issued : GoldFri.Issued pre hist ls) (terminal g shift : GoldCubic.E) :
    GoldFri.transcript (prefixes hist).folds terminal ls g shift =
      GoldFri.transcript pre terminal ls g shift := by
  induction ls generalizing g shift with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨root,beta⟩ := head
    obtain ⟨before,mem,rest⟩ := issued
    rw [GoldFri.transcript,GoldFri.transcript]
    split
    · rename_i fit
      have decl : Declared (pre (tail.length+2)) hist root := ⟨before,mem⟩
      rw [ih rest]
      simp only [prefixes,stable decl GoldMerkle.cubic _ fit]
    · rfl

theorem unchanged {pre : Prefixes} (inc : Logged keys pre hist p)
    {P : Nat} (fit : EarlyGeometry.depth P ≤ 30) :
    GoldMix.committed P fit (prefixes hist) keys = GoldMix.committed P fit pre keys ∧
    maskAt P fit (prefixes hist) keys = maskAt P fit pre keys ∧
    GoldFri.transcript (prefixes hist).folds p.fri.terminal p.fri.commitments =
      GoldFri.transcript pre.folds p.fri.terminal p.fri.commitments := by
  refine ⟨?_,?_,by funext g shift; exact folds inc.issued _ g shift⟩
  · simp only [GoldMix.committed,prefixes,stable_table inc.first,stable_table inc.last]
  · unfold maskAt
    cases eq : keys.mask with
    | none => rfl
    | some root => exact stable_table (inc.mask root eq) _ _ _ _ _

#print axioms emitted
#print axioms tagged
#print axioms logged
#print axioms logged_of_raw
#print axioms raw_iff
#print axioms unchanged
end No.GoldTableHistory

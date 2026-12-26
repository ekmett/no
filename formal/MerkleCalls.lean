import NativeMerkle

/- A batch is first routed by the existing receiver with symbolic
   digests. Only the resulting opening can request bytes. This changes
   the order of work on malformed inputs, preserving all return values. -/
namespace No.MerkleCalls
open Encoding MerklePrefix Merkle.Batch
variable {A B : Type}

-- One instruction per 32-byte BLAKE3 digest, with its continuation.
inductive Program (A : Type) where
  | done (result : A)
  | ask (msg : Bytes) (next : Pin → Program A)

def Program.bind (p : Program A) (f : A → Program B) : Program B :=
  match p with
  | .done x => f x
  | .ask msg next => .ask msg fun d => (next d).bind f

def Program.run (hash : Bytes → Pin) : Program A → History × A
  | .done x => ([],x)
  | .ask msg next =>
    let d := hash msg
    let result := run hash (next d)
    (.digest msg d :: result.1,result.2)

theorem Program.sequence (hash : Bytes → Pin) (p : Program A) (f : A → Program B) :
    (p.bind f).run hash =
      let first := p.run hash
      let last := (f first.2).run hash
      (first.1 ++ last.1,last.2) := by
  induction p with
  | done => rfl
  | ask msg next ih => rw [bind,run,ih]; rfl

private def read (msg : Bytes) : Program Bytes := .ask msg fun d => .done d.val

abbrev Shape (A : Type) := Merkle.Opening (Nat × A) Bytes
def symbolic (A : Type) : Digests A (Shape A) := ⟨.cell,.branch⟩

def evaluate (f : Schema A) : Shape A → Program Bytes
  | .closed d => .done d
  | .cell (i,x) => read (f.leaf i x)
  | .branch left right =>
    (evaluate f left).bind fun x => (evaluate f right).bind fun y =>
      if x.length = 32 ∧ y.length = 32 then read (node f.nodeTag x y) else .done []

def wrap (kind : Kind) (raw : Bytes) : Program Bytes :=
  match kind with
  | .raw => .done raw
  | .residual pin used =>
    if fit : raw.length = 32 then read (residual pin used ⟨raw,fit⟩) else .done []

-- Supplied path digests are opaque. A failed structural check has
-- no opening to evaluate. If recovery leaves a suffix, the receiver
-- discards the root without issuing the residual wrapper request.
def program (f : Schema A) (kind : Kind) (ids : List Nat) (p : BatchBytes.Batch A) :
    Program (Option Bytes) :=
  match recover (symbolic A) f.height ids p.rows (p.path.map .closed) with
  | none => .done none
  | some (shape,tail) =>
    (evaluate f shape).bind fun raw =>
      if tail.isEmpty then (wrap kind raw).bind (fun d => .done (some d))
      else .done none

-- The output records are chronological. The joint journal stores
-- newest first. Only a matching digest reply can answer a request.
def collect (f : Schema A) (hash : Bytes → Pin) (kind : Kind)
    (ids : List Nat) (p : BatchBytes.Batch A) : History × Option Bytes :=
  (program f kind ids p).run hash

theorem eval_eq (f : Schema A) (hash : Bytes → Pin) (shape : Shape A) :
    ((evaluate f shape).run hash).2 = Merkle.digest (f.hashes hash) shape := by
  induction shape with
  | closed => rfl
  | cell x => cases x; rfl
  | branch left right l r =>
    simp only [evaluate,Program.sequence,l,r,Merkle.digest]
    simp only [Schema.hashes]
    split <;> rfl

theorem wrap_eq (kind : Kind) (hash : Bytes → Pin) (raw : Bytes) :
    ((wrap kind raw).run hash).2 = kind.wrap hash raw := by
  cases kind with
  | raw => rfl
  | residual => simp only [wrap,Kind.wrap]; split <;> rfl

private theorem route_eq (f : Schema A) (hash : Bytes → Pin)
    (ids : List Nat) (p : BatchBytes.Batch A) :
    recover (f.hashes hash) f.height ids p.rows p.path =
      (recover (symbolic A) f.height ids p.rows (p.path.map .closed)).map
        (Prod.map (Merkle.digest (f.hashes hash)) (List.map (Merkle.digest (f.hashes hash)))) := by
  have eq := map_recover (h:=symbolic A) (g:=f.hashes hash) (f:=Merkle.digest (f.hashes hash))
    (fun _ _ => rfl) (fun _ => rfl) f.height ids p.rows (p.path.map .closed)
  simpa [List.map_map,Function.comp_def,Merkle.digest] using eq

theorem erase (f : Schema A) (hash : Bytes → Pin) (kind : Kind)
    (ids : List Nat) (p : BatchBytes.Batch A) :
    (collect f hash kind ids p).2 =
      (p.root (f.hashes hash) f.height ids).map (kind.wrap hash) := by
  rw [collect,program,BatchBytes.Batch.root,route_eq]
  cases result : recover (symbolic A) f.height ids p.rows (p.path.map .closed) with
  | none => rfl
  | some pair =>
    obtain ⟨shape,tail⟩ := pair
    cases tail with
    | nil => simp only [Program.sequence,eval_eq,wrap_eq,List.isEmpty_nil,if_true]; rfl
    | cons _ _ => rw [Program.sequence]; rfl

variable {f : Schema A} {hist : History} {hash : Bytes → Pin}
  {ids : List Nat} {p : BatchBytes.Batch A} {kind : Kind} {b : Bytes}

private def Covered (f : Schema A) (hash : Bytes → Pin) (hist : History) (shape : Shape A) :=
  (Merkle.digest (f.hashes hash) shape).length = 32 ∧ ((evaluate f shape).run hash).1 ⊆ hist

private theorem children {x y : Shape A} (ok : Covered f hash hist (.branch x y)) :
    let a := Merkle.digest (f.hashes hash) x
    let b := Merkle.digest (f.hashes hash) y
    (a.length = 32 ∧ b.length = 32 ∧ Event.digest (node f.nodeTag a b) (hash (node f.nodeTag a b)) ∈ hist) ∧
    Covered f hash hist x ∧ Covered f hash hist y := by
  intro a b
  obtain ⟨len,reads⟩ := ok
  have width : a.length = 32 ∧ b.length = 32 := by
    change (if a.length = 32 ∧ b.length = 32 then (hash (node f.nodeTag a b)).val else []).length = 32 at len
    split at len
    · assumption
    · contradiction
  simp only [evaluate,Program.sequence,eval_eq] at reads
  rw [if_pos width] at reads
  exact ⟨⟨width.1,width.2,reads (List.mem_append_right _
    (List.mem_append_right _ List.mem_cons_self))⟩,
    ⟨width.1,fun _ m => reads (List.mem_append_left _ m)⟩,
    ⟨width.2,fun _ m => reads (List.mem_append_right _ (List.mem_append_left _ m))⟩⟩

private theorem batch {shape : Shape A}
    (ok : recover (symbolic A) f.height ids p.rows (p.path.map .closed) = some (shape,[]))
    (top : Covered f hash hist shape) :
    Recorded f hist hash ids p.rows p.path := by
  have recorded := logged_map (g:=f.hashes hash) (f:=Merkle.digest (f.hashes hash))
    (N:=fun a b => a.length = 32 ∧ b.length = 32 ∧
      Event.digest (node f.nodeTag a b) (hash (node f.nodeTag a b)) ∈ hist)
    (L:=fun i x => Event.digest (f.leaf i x) (hash (f.leaf i x)) ∈ hist)
    (P:=Covered f hash hist) (h:=symbolic A) (fun _ _ => rfl)
    (fun _ _ h => (children h).1) (fun _ _ h => (children h).2)
    (fun _ => rfl) (fun _ _ h => h.2 List.mem_cons_self) ok top
  simpa [List.map_map,Function.comp_def,Merkle.digest] using recorded

private theorem wrapper {raw : Bytes}
    (width : (kind.wrap hash raw).length = 32)
    (inc : ((wrap kind raw).run hash).1 ⊆ hist) :
    raw.length = 32 ∧ kind.recorded hist hash raw := by
  cases kind with
  | raw => exact ⟨width,trivial⟩
  | residual p a =>
    simp only [Kind.wrap] at width
    split at width
    · rename_i valid
      rw [wrap,dif_pos valid] at inc
      exact ⟨valid,fun _ => inc List.mem_cons_self⟩
    · contradiction

/-- The collector supplies the leaf, parent and residual-wrapper
    evidence. The declaration of the expected root belongs to an earlier
    part of the protocol. Its timing is not inferred from this batch. -/
theorem recorded (width : b.length = 32) (included : (collect f hash kind ids p).1 ⊆ hist)
    (checked : (p.root (f.hashes hash) f.height ids).map (kind.wrap hash) = some b) :
    Recorded f hist hash ids p.rows p.path ∧
    ∀ d, p.root (f.hashes hash) f.height ids = some d → kind.recorded hist hash d := by
  obtain ⟨d,read,rfl⟩ := Option.map_eq_some_iff.mp checked
  rw [collect,program] at included
  rw [BatchBytes.Batch.root,route_eq] at read
  cases ok : recover (symbolic A) f.height ids p.rows (p.path.map .closed) with
  | none => rw [ok] at read; contradiction
  | some ans =>
    obtain ⟨shape,tail⟩ := ans
    cases tail with
    | cons => rw [ok] at read; contradiction
    | nil =>
      rw [ok] at read included
      cases read
      simp only [Program.sequence,List.isEmpty_nil,if_true,eval_eq,Program.run,
        List.append_nil] at included
      obtain ⟨len,wrapOk⟩ := wrapper width (fun _ h => included (List.mem_append_right _ h))
      refine ⟨batch ok ⟨len,fun _ h => included (List.mem_append_left _ h)⟩,?_⟩
      intro d same
      rw [BatchBytes.Batch.root,route_eq,ok] at same
      cases same
      exact wrapOk

theorem calls {suite : NativeFri.Suite} (valid : NativeMerkle.Proper suite)
    (width : b.length = 32) (declared : Event.declare (NativeMerkle.pin b) ∈ hist)
    (included : (collect f (NativeMerkle.digest valid) kind ids p).1 ⊆ hist)
    (checked : (p.root (f.hashes (NativeMerkle.digest valid)) f.height ids).map
      (kind.wrap (NativeMerkle.digest valid)) = some b) :
    NativeMerkle.Calls valid hist f kind b ids p :=
  ⟨width,declared,recorded width included checked⟩

section
open CheckedPaths
variable {G : Type} [Lean.Grind.Field G] {suite : NativeFri.Suite}

-- The verifier supplies a set of addresses. readBatch sorts, removes
-- duplicates and consumes only the corresponding rows and sibling path.
-- The first component records the actual receiver hash calls.
def receive (reader : BatchBytes.Reader A) (f : Schema A) (hash : Bytes → Pin) (root : Pin)
    (ids : List Nat) (input : Bytes) : History × Option (Rows A × Bytes) :=
  match BatchBytes.readBatch reader f.height ids input with
  | none => ([],none)
  | some (batch,rest) =>
    let result := MerkleCalls.collect f hash .raw ids batch
    (result.1, if result.2 = some root.val then some (batch.index ids,rest) else none)

theorem authenticated {reader : BatchBytes.Reader A} {f : Schema A} {root : Pin}
    {ids : List Nat} {input tail : Bytes} {rows : Rows A} {g s : G}
    {pre later : History} (valid : NativeMerkle.Proper suite)
    (safe : Safe (later ++ pre)) (decl : Event.declare root ∈ pre)
    (sep : (Coset.points (2^f.height) g s).Nodup) (range : InRange f.height ids)
    (calls : (receive reader f (NativeMerkle.digest valid) root ids input).1 ⊆ later ++ pre)
    (ok : (receive reader f (NativeMerkle.digest valid) root ids input).2 = some (rows,tail)) :
    Matches ids rows (fun i => NativeMerkle.points pre f .raw root.val g s (s*g^i)) := by
  unfold receive at ok calls
  split at ok <;> try contradiction
  rename_i batch rest read
  rw [read] at calls
  dsimp only at ok calls
  split at ok <;> try contradiction
  rename_i passed
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
  have pin : NativeMerkle.pin root.val = root := by
    simp [NativeMerkle.pin,root.property]
  have declared : Event.declare (NativeMerkle.pin root.val) ∈ pre := by rwa [pin]
  rw [MerkleCalls.erase] at passed
  have logged := MerkleCalls.calls valid root.property (List.mem_append_right later declared)
    calls passed
  have hit := NativeMerkle.calls_match (g:=g) (s:=s) safe sep range logged passed
  rw [NativeMerkle.stable declared later] at hit
  exact hit

end

theorem collected (width : b.length = 32) (ok : (collect f hash kind ids p).2 = some b) :
    let log := (collect f hash kind ids p).1
    Recorded f log hash ids p.rows p.path ∧
    ∀ d, p.root (f.hashes hash) f.height ids = some d → kind.recorded log hash d :=
  recorded width (fun _ mem => mem) ((erase ..).symm.trans ok)

-- Replay has no hash function. Missing input stops the program before
-- its continuation. A present record must match the entire input.
private def lookup (msg : Bytes) : History → Option Pin
  | [] => none
  | .digest m d :: tail => if msg = m then some d else lookup msg tail
  | .declare _ :: tail => lookup msg tail

def Program.replay (hist : History) : Program A → Option A
  | .done x => some x
  | .ask msg next => match lookup msg hist with
    | none => none
    | some d => (next d).replay hist

def Agrees (hist : History) (hash : Bytes → Pin) :=
  ∀ msg d, Event.digest msg d ∈ hist → d = hash msg

private theorem lookup_ok {msg : Bytes} {d : Pin}
    (hit : lookup msg hist = some d) : Event.digest msg d ∈ hist := by
  induction hist with
  | nil => contradiction
  | cons e es ih =>
    cases e with
    | declare => exact List.mem_cons_of_mem _ (ih hit)
    | digest m value =>
      rw [lookup] at hit
      split at hit
      · rename_i eq; cases hit; rw [eq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hit)

private theorem lookup_exists {msg : Bytes} (hit : Event.digest msg (hash msg) ∈ hist) :
    ∃ d, lookup msg hist = some d := by
  induction hist with
  | nil => contradiction
  | cons e es ih =>
    cases e with
    | declare => exact ih ((List.mem_cons.mp hit).resolve_left (by simp))
    | digest m value =>
      rw [lookup]
      split
      · exact ⟨_,rfl⟩
      · rename_i ne
        exact ih ((List.mem_cons.mp hit).resolve_left (by simp [ne]))

theorem Program.emitted (p : Program A) (hash : Bytes → Pin) :
    ∀ e ∈ (p.run hash).1, ∃ msg, e = Event.digest msg (hash msg) := by
  induction p with
  | done => simp [run]
  | ask msg next ih =>
    exact List.forall_mem_cons.mpr ⟨⟨msg,rfl⟩,ih _⟩

theorem Program.agrees (p : Program A) (hash : Bytes → Pin) : Agrees (p.run hash).1 hash := by
  intro msg d mem
  obtain ⟨m,eq⟩ := p.emitted hash _ mem
  obtain ⟨rfl,rfl⟩ := Event.digest.inj eq
  rfl

theorem Program.replay_iff (p : Program A) (known : Agrees hist hash) (x : A) :
    p.replay hist = some x ↔ (p.run hash).1 ⊆ hist ∧ (p.run hash).2 = x := by
  induction p with
  | done => simp [replay,run]
  | ask msg next ih =>
    rw [replay,run]
    cases hit : lookup msg hist with
    | none =>
      constructor
      · intro eq; contradiction
      · intro included
        obtain ⟨_,someDigest⟩ := lookup_exists (included.1 List.mem_cons_self)
        rw [hit] at someDigest
        contradiction
    | some d =>
      have mem := lookup_ok hit
      have eq := known msg d mem
      subst d
      exact (ih _).trans (by simp [mem,List.cons_subset])

theorem Program.self (p : Program A) (hash : Bytes → Pin) :
    p.replay (p.run hash).1 = some (p.run hash).2 :=
  (p.replay_iff (p.agrees hash) _).mpr ⟨fun _ mem => mem,rfl⟩

theorem Program.reverse (p : Program A) (hash : Bytes → Pin) :
    p.replay (p.run hash).1.reverse = some (p.run hash).2 := by
  have agree : Agrees (p.run hash).1.reverse hash := by
    intro msg d mem
    exact p.agrees hash msg d (List.mem_reverse.mp mem)
  exact (p.replay_iff agree _).mpr ⟨fun _ mem => List.mem_reverse.mpr mem,rfl⟩

theorem replay_calls {suite : NativeFri.Suite} (valid : NativeMerkle.Proper suite)
    (known : Agrees hist (NativeMerkle.digest valid)) (width : b.length = 32)
    (declared : Event.declare (NativeMerkle.pin b) ∈ hist)
    (ran : (program f kind ids p).replay hist = some (some b)) :
    NativeMerkle.Calls valid hist f kind b ids p ∧
    (p.root (f.hashes (NativeMerkle.digest valid)) f.height ids).map
      (kind.wrap (NativeMerkle.digest valid)) = some b := by
  obtain ⟨included,checked⟩ := (Program.replay_iff _ known _).mp ran
  have accepted := (erase f (NativeMerkle.digest valid) kind ids p).symm.trans checked
  exact ⟨calls valid width declared included accepted,accepted⟩

-- A deliberately constant answer checks that replay keys on the input.
-- The right child consumes one opaque left sibling. Two opened children
-- instead share the parent and consume no path.
private def sample : Format (Fin 17) where
  q := 17
  height := 1
  width := 1
  fits := by decide
  size := by decide
  columns := by decide
  repr x := [x.val]
  arity _ := rfl
  cells x y h := by simp at h; exact h.symm ▸ x.isLt
  unique := by intro x y h; exact Fin.ext (List.cons.inj h).1
  zero := 0
  blank := rfl

#guard
  let d : Pin := ⟨List.replicate 32 0,by simp⟩
  let hash := fun _ : Bytes => d
  let kind := Kind.residual d ⟨1,by decide⟩
  let sibling := List.replicate 32 (1 : UInt8)
  let input : BatchBytes.Batch (Fin 17) := ⟨[7],[sibling]⟩
  let run := collect sample.schema hash kind [1,1] input
  let messages := fun log : History => log.filterMap fun e => match e with
    | .digest m _ => some m
    | .declare _ => none
  let request := program sample kind [1,1] input
  messages run.1 == [sample.leaf 1 7,parent sibling d.val,residual d ⟨1,by decide⟩ d] &&
    run.2 == some d.val && request.replay run.1.reverse == some run.2 &&
    (request.replay run.1.tail).isNone && (request.replay run.1.dropLast).isNone &&
    messages (collect sample.schema hash .raw [1,0,1] ⟨[3,7],[]⟩).1 ==
      [sample.leaf 0 3,sample.leaf 1 7,parent d.val d.val] &&
    (collect sample.schema hash kind [2] input).1.isEmpty &&
    (collect sample.schema hash kind [1] ⟨[7],[]⟩).2.isNone &&
    (collect sample.schema hash kind [1] ⟨[7],[sibling,sibling]⟩).2.isNone &&
    messages (collect sample.schema hash kind [1] ⟨[7],[[]]⟩).1 == [sample.leaf 1 7]

#print axioms erase
#print axioms collected
#print axioms calls
#print axioms Program.replay_iff
#print axioms Program.emitted
#print axioms Program.self
#print axioms Program.reverse
#print axioms replay_calls

-- A symbolic branch issues at most one request after both children.
-- Invalid digest widths suppress this last request.
private theorem branch_count (f : Schema A) (hash : Bytes → Pin) (x y : Shape A) :
    ((evaluate f (.branch x y)).run hash).1.length ≤
      ((evaluate f x).run hash).1.length + ((evaluate f y).run hash).1.length + 1 := by
  simp only [evaluate,Program.sequence,List.length_append]
  split <;> simp [read,Program.run] <;> omega

-- Even for rejected inputs, structural failure costs no requests,
-- recovered openings fit a full binary tree, and wrapping costs at most one.
theorem count (f : Schema A) (hash : Bytes → Pin) (kind : Kind)
    (ids : List Nat) (p : BatchBytes.Batch A) :
    (collect f hash kind ids p).1.length ≤ 2^(f.height+1) := by
  unfold collect program
  cases ok : recover (symbolic A) f.height ids p.rows (p.path.map .closed) with
  | none => exact Nat.zero_le _
  | some pair =>
    obtain ⟨shape,tail⟩ := pair
    let cost (x : Shape A) := ((evaluate f x).run hash).1.length
    have width := recover_cost (h:=symbolic A) cost (branch_count f hash)
      (by rintro ⟨i,x⟩; exact Nat.le_refl _) (by
        intro x hit
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
        rfl) ok
    rw [Program.sequence,List.length_append]
    apply Nat.le_trans _ width
    apply Nat.add_le_add_left
    split
    · rw [Program.sequence,List.length_append,Program.run,List.length_nil,Nat.add_zero]
      cases kind with
      | raw => exact Nat.zero_le _
      | residual => simp only [wrap]; split <;> simp [read,Program.run]
    · exact Nat.zero_le _

#print axioms count
end No.MerkleCalls

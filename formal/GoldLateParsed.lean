import GoldLateReferences

/- The descriptor's own bytes determine the stage. An accepted run
   additionally determines every field of the shared native scope,
   and which digest the extra rotated-column draws use. -/
namespace No.GoldLateRoles
open Encoding NativeAddress
open GoldLateRegistry (Descriptor stage)
open GoldLateAgenda (chain)
open LinkedRetry (Parameters Stage)
open GoldRequest (active spares scalarBytes)
variable {M : PrimeField.Modulus} {p : Parameters}

abbrev Rotation := Bytes × Bytes × Bytes

def Canonical (pin : Bytes) (t : NativeFri.Transcript M) (rot : Option Rotation) :
    Role → Prop
  | .outside .. => False
  | .quotient table u c =>
    table = t.header.table ∧ u = cell t.outside ∧ c = row t.claim
  | .weight s c _ | .fri s c .. =>
    s = scope pin t.header t.shift ∧ c = row t.claim
  | .extra table u scale c vs _ _ =>
    rot = some (table,scale,vs) ∧ u = cell t.outside ∧ c = row t.claim

def Parsed (pin : Bytes) (t : NativeFri.Transcript M) (rot : Option Rotation)
    (st : Stage) (msg : Bytes) :=
  ∃ a, parse msg = some a ∧ a.stage = st ∧ Canonical pin t rot a

structure Framing (pin : Bytes) (t : NativeFri.Transcript M) : Prop where
  valid : (scope pin t.header t.shift).Valid
  size : NativeOwnership.Size t.header.size
  width : ∀ root ∈ t.roots, root.length = 32
  length : (t.roots.zip t.betas).length = t.header.size.log2-1

variable {pin : Bytes} {t : NativeFri.Transcript M} {rot : Option Rotation}

theorem common (good : Framing pin t) :
    ∀ msg ∈ GoldLateAgenda.common pin t, Parsed pin t rot (.weight .late) msg := by
  intro msg h
  rcases List.mem_cons.mp h with rfl|later
  · refine ⟨.quotient t.header.table (cell t.outside) (row t.claim),
      parse_iff.mpr ⟨?_,rfl⟩,rfl,rfl,rfl,rfl⟩
    exact ⟨good.valid.2.2.2.2,little_length ..,row_length _⟩
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp later
  exact ⟨.weight (scope pin t.header t.shift) (row t.claim) i,
    parse_iff.mpr ⟨⟨⟨good.valid,row_length _,List.mem_range.mp mem⟩,good.size⟩,rfl⟩,rfl,rfl,rfl⟩

def rotated (table : Bytes) (r : GoldRotatedLate.Result) : Rotation :=
  (table,cell r.scale,GoldRotatedLate.threeBytes r.values)

theorem extra (pin : Bytes) (r : GoldRotatedLate.Result) {table : Bytes} (width : table.length = 32) :
    let t := r.late.transcript
    ∀ msg ∈ GoldLateAgenda.extra (GoldRotatedLate.message table t.outside r.scale t.claim r.values),
      Parsed pin t (some (rotated table r)) (.weight .late) msg := by
  intro t msg h
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  refine ⟨.extra table (cell t.outside) (cell r.scale) (row t.claim)
    (GoldRotatedLate.threeBytes r.values) i j,parse_iff.mpr ⟨?_,rfl⟩,rfl,rfl,rfl,rfl⟩
  have small (x : UInt8) (mem : x ∈ ([0,1,2] : Bytes)) : x < 3 := by
    simp at mem
    rcases mem with rfl|rfl|rfl <;> decide
  refine ⟨width,little_length ..,little_length ..,row_length _,?_,small i hi,small j hj⟩
  change (cell (r.values .x) ++ (cell (r.values .y) ++ (cell (r.values .z) ++ []))).length = 96
  simp [cell,little_length]

-- At each fold the prior (digest, beta) blocks are complete. The last
-- block is a bare root until all rounds have been visited, when the
-- same 32 bytes instead encode the terminal scalar.
private theorem chain_roles (good : Framing pin t)
    (prior : Pairs) (xs : List (Bytes × PrimeField.Residue M))
    (done : Blocks prior) (width : ∀ z ∈ xs, z.1.length = 32)
    (depth : prior.length + xs.length = t.header.size.log2-1) :
    let s := scope pin t.header t.shift
    let next := chain M (s.base (row t.claim) ++ flatten prior) xs
    (∀ msg ∈ next.1, Parsed pin t rot (.fold .late) msg) ∧
      Parsed pin t rot (.paths .late) (next.2 ++ cell t.terminal) := by
  induction xs generalizing prior with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at depth
    refine ⟨by simp [chain],.fri (scope pin t.header t.shift) (row t.claim) prior
      (.terminal (cell t.terminal)),parse_iff.mpr ⟨?_,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨⟨good.valid,row_length _,done,little_length ..,depth⟩,good.size⟩
  | cons item xs ih =>
    obtain ⟨d,b⟩ := item
    obtain ⟨hd,rest⟩ := List.forall_mem_cons.mp width
    change d.length = 32 at hd
    rw [List.length_cons] at depth
    let more := prior ++ [(d,cell b)]
    have blocks : Blocks more := by
      unfold Blocks more
      rw [List.forall_mem_append]
      exact ⟨done,by simp [hd,cell,little_length]⟩
    have later := ih more blocks rest (by simp [more]; omega)
    simp only [chain,List.forall_mem_cons]
    have app : flatten more = flatten prior ++ d ++ cell b := by
      simp [more,flatten,List.append_assoc]
    simp only [app,← List.append_assoc] at later
    refine ⟨⟨?_,later.1⟩,later.2⟩
    exact ⟨.fri _ _ prior (.root d),parse_iff.mpr
      ⟨⟨⟨good.valid,row_length _,done,hd,show prior.length < t.header.size.log2-1 by omega⟩,
        good.size⟩,rfl⟩,rfl,rfl,rfl⟩

theorem fri (good : Framing pin t) :
    (∀ msg ∈ (GoldLateAgenda.seeds pin t).1, Parsed pin t rot (.fold .late) msg) ∧
    Parsed pin t rot (.paths .late) (GoldLateAgenda.last pin t) := by
  have widths (z) (hz : z ∈ t.roots.zip t.betas) : z.1.length = 32 :=
    good.width z.1 (List.of_mem_zip hz).1
  simpa only [GoldLateAgenda.seeds,GoldLateAgenda.last,NativeAddress.base,
    show flatten [] = [] from rfl,List.append_nil] using
    chain_roles (rot:=rot) good [] _ (by simp [Blocks]) widths (by simp [good.length])

open GoldLateRegistry (F Frame folds requests)
variable {s : NativeProjection.Selection} {fuel : Nat}

private theorem weight_roles (f : Frame s) (prior ws : List (F s)) (msgs : List Bytes)
    (seen : ∀ msg ∈ msgs, Parsed pin t rot (.weight .late) msg) :
    ∀ d ∈ GoldLateRegistry.weights p fuel f prior msgs ws, Parsed pin t rot (stage d) d.msg := by
  induction msgs generalizing prior ws with
  | nil => simp [GoldLateRegistry.weights]
  | cons msg msgs ih =>
    cases ws with
    | nil => simp [GoldLateRegistry.weights]
    | cons w ws =>
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp seen
      rw [GoldLateRegistry.weights,List.forall_mem_cons]
      exact ⟨first,ih _ _ rest⟩

private theorem fold_roles (g z : F s) (xs : List (Bytes × F s)) (msgs : List Bytes)
    (seen : ∀ msg ∈ msgs, Parsed pin t rot (.fold .late) msg) :
    ∀ d ∈ folds p fuel s g z msgs xs, Parsed pin t rot (stage d) d.msg := by
  induction msgs generalizing g z xs with
  | nil => simp [folds]
  | cons msg msgs ih =>
    cases xs with
    | nil => simp [folds]
    | cons pair xs =>
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp seen
      rw [folds,List.forall_mem_cons]
      exact ⟨first,ih _ _ _ rest⟩

theorem request_roles {r : GoldLate.Result} (good : Framing pin r.transcript)
    (f : Frame r.sel) (ws : List (F r.sel)) (msgs : List Bytes)
    (seen : ∀ msg ∈ msgs, Parsed pin r.transcript rot (.weight .late) msg) :
    ∀ d ∈ requests p fuel pin r f msgs ws,
      Parsed pin r.transcript rot (stage d) d.msg := by
  obtain ⟨fold,paths⟩ := fri (rot:=rot) good
  rw [requests,List.forall_mem_append,List.forall_mem_append,List.forall_mem_singleton]
  exact ⟨⟨weight_roles _ _ _ _ seen,fold_roles _ _ _ _ fold⟩,paths⟩

private theorem root_widths {n b ds tail}
    (read : BatchBytes.many BatchBytes.block n b = some (ds,tail)) :
    ∀ x ∈ ds, x.length = 32 := by
  induction n generalizing b ds with
  | zero => cases read; simp
  | succ n ih =>
    obtain ⟨⟨_,_⟩,first,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨_,_⟩,later,ok⟩ := Option.bind_eq_some_iff.mp rest
    cases ok
    exact List.forall_mem_cons.mpr ⟨(BatchBytes.block_iff.mp first).1,ih later⟩

variable {hash : NativeFri.Suite} {raw compiled nonce : Bytes} {packet : GoldLate.Packet}
    {P : Record.Plan} {h bytes earlyRows : Nat}

theorem plain_frame {r : GoldLate.Result} {n : Nat}
    (ok : GoldLate.verify hash fuel raw compiled pin n h bytes packet = some r) :
    Framing pin r.transcript := by
  obtain ⟨_,_,_,_,_,derived⟩ := GoldLate.sources ok
  obtain ⟨_,head,_,_,_,_,_,_,_,_,_,_,_,_,blocks,roots,_⟩ := NativeFri.sources derived
  obtain ⟨aligned,len⟩ := NativeMerkle.derived_lengths derived
  refine ⟨(NativeAddress.framed derived).valid,NativeFri.parse_size head,?_,?_⟩
  · rw [roots]
    exact List.forall_mem_cons.mpr ⟨(NativeFri.parse_widths head).2,root_widths blocks⟩
  · rw [List.length_zip,aligned,Nat.min_self,len]

theorem plain {r : GoldLate.Result} {n : Nat}
    (ok : GoldLate.verify hash fuel raw compiled pin n h bytes packet = some r) :
    ∀ d ∈ GoldLateRegistry.plain p hash fuel pin packet r,
      Parsed pin r.transcript none (stage d) d.msg := by
  obtain ⟨_,hit,_⟩ := GoldLateAgenda.plain_sources (p:=p) (hist:=[]) ok
  simp only [GoldLateRegistry.plain,hit]
  exact request_roles (plain_frame ok) _ _ _ (common (plain_frame ok))

private theorem digest_width {size : Nat} {table : Bytes} {t : NativeFri.Transcript s.field}
    {v : PaddingMask.Column → F s}
    (ok : GoldRotatedLate.derive hash fuel s pin nonce table size h packet = some (t,v)) :
    t.header.table.length = 32 := by
  unfold GoldRotatedLate.derive at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,digest,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  obtain ⟨_,test,eq⟩ := Option.bind_eq_some_iff.mp digest
  cases eq
  simpa [guard] using test

theorem padded_frame {r : GoldRotatedLate.Result}
    (ok : GoldRotatedLate.verify hash fuel raw compiled pin nonce (active P) (spares P)
      (scalarBytes P) earlyRows packet P = some r) :
    Framing pin r.late.transcript := by
  obtain ⟨_,_,_,_,_,derive⟩ := GoldRotatedLate.sources ok
  obtain ⟨_,first,_,_,_,_,_,_,_,_,_,_,_,_,_,pre,_⟩ := GoldRotatedLate.derived derive
  obtain ⟨_,_,_,_,blocks,roots,_,aligned⟩ := pre
  obtain ⟨lo,hi,power,_⟩ := GoldRotatedLate.domain ok
  have low : 3 ≤ r.late.transcript.header.size.log2 := (Nat.le_log2 (by omega)).mpr lo
  unfold GoldRotatedLate.verify at ok
  obtain ⟨_,sizes,_⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard] at sizes
  have pinLen : pin.length = 32 := by grind
  have init : packet.initial.length = 32 := by grind
  refine ⟨⟨pinLen,little_length ..,little_length ..,?_,digest_width derive⟩,
    ⟨lo,hi,power⟩,?_,?_⟩
  · change r.late.transcript.header.size < 256^8
    omega
  · rw [roots,first]
    exact List.forall_mem_cons.mpr ⟨init,root_widths blocks⟩
  · rw [List.length_zip,aligned,Nat.min_self,roots,List.length_cons,NativeMerkle.many_length blocks]
    omega

private theorem pair_width {table : Bytes}
    (ok : GoldRotatedLate.binding hash raw compiled pin (active P) (spares P) (scalarBytes P)
      packet = some table) : table.length = 32 := by
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,test,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  simpa [guard] using test

-- The extra nine draws reference the paired binding B. The main mix,
-- quotient, folds and paths reference H, the digest of all eight claims.
theorem padded {r : GoldRotatedLate.Result}
    (ok : GoldRotatedLate.verify hash fuel raw compiled pin nonce (active P) (spares P)
      (scalarBytes P) earlyRows packet P = some r) :
    let t := r.late.transcript
    ∃ table,
      GoldRotatedLate.binding hash raw compiled pin (active P) (spares P) (scalarBytes P)
        packet = some table ∧
      hash.b3 (GoldRotatedLate.message table t.outside r.scale t.claim r.values) 32 =
        t.header.table ∧
      ∀ d ∈ GoldLateRegistry.padded p hash fuel nonce P raw compiled pin packet r,
        Parsed pin t (some (rotated table r)) (stage d) d.msg := by
  obtain ⟨table,c,w,bind,digest,draw,hit,_⟩ :=
    GoldLateAgenda.padded_sources (p:=p) (hist:=[]) ok
  refine ⟨table,bind,digest,?_⟩
  simp only [GoldLateRegistry.padded,bind,draw,hit]
  apply request_roles (padded_frame ok)
  exact List.forall_mem_append.mpr ⟨common (padded_frame ok),extra _ _ (pair_width bind)⟩

#print axioms fri
#print axioms plain_frame
#print axioms plain
#print axioms padded_frame
#print axioms padded
end No.GoldLateRoles

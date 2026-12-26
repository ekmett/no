import PublicSupport
import GoldLateSuite

/- Public finite dependence of the ordinary late oracle calls.
   Message lengths are bounded independently of every field value,
   chosen polynomial, successful challenge and failed retry. -/
namespace No.PublicSupport
open Encoding PrimeField
open NativeProjection (Selection)
open GoldLateHonest (header Tape)
open NativeFri (Suite Transcript)

structure LateShape {p : Modulus} (l : Nat) (t : Transcript p) : Prop where
  table : t.header.table.length = 32
  initial : t.header.initial.length = 32
  layers : t.roots.length ≤ l+1
  width : ∀ x ∈ t.roots, x.length = 32

variable {base full : Suite} {L l fuel : Nat} {sel : Selection} {pin table : Bytes}
    {p : Modulus}

private theorem sized (proper : NativeMerkle.Proper base) (p : Modulus) (pin table : Bytes)
    (l k : Nat) : HonestFri.Sized ((GoldLateHonest.scheme base p pin table l).scalar k) :=
  NativeHeader.sized proper _ _ _ _

theorem lateShape (proper : NativeMerkle.Proper base)
    {g shift : Residue sel.field} {claim : Air.Row (Residue sel.field)}
    {V : Residue sel.field → Residue sel.field} {tape : Tape sel.field (l+1)}
    {u : Residue sel.field} {ws : List (Residue sel.field)} (ht : table.length = 32) :
    LateShape l (GoldLateHonest.transcript base sel pin table l g shift claim V tape u ws) := by
  let h := GoldLateHonest.scheme base sel.field pin table l
  let t := GoldLateHonest.folded sel l g shift V tape
  have size := sized proper sel.field pin table l
  refine ⟨ht,?_,?_,HonestFri.later_roots size g shift t⟩
  · exact FriSize.node_width (size ((HonestFri.betas t).length+1))
      (HonestFri.atIndex g shift (Sampling.values t)) 0 _
  · change (HonestFri.roots h g shift t).length ≤ _
    rw [(HonestFri.dimensions h [] g shift t).2.2]
    unfold t GoldLateHonest.folded
    by_cases fit : Composition.Fits (CausalFri.extension (2^l) g shift) (2^tape.betas.length-1) V
    · rw [(FoldedScaled.fold_ok (odd:=checked_odd sel.passed) fit).1,tape.depth]; exact Nat.le_refl _
    · rw [FoldedScaled.fold,dif_neg fit]; exact Nat.zero_le _

namespace Agree

private def tag (s : String) := s.toUTF8.data.toList
private def ask (hash : Suite) (msg : Bytes) (n : Nat) :=
  let out := hash.b3 msg n
  if out.length = n then Except.ok out else Except.error NativeFri.Error.badLength

variable (eq : Agree L base full)
include eq

private theorem digest {m : Bytes} (hm : m.length ≤ L) (small : 32 ≤ L) :
    (ask full m 32).toOption.getD [] = (ask base m 32).toOption.getD [] := by
  unfold ask; rw [eq.b3 m _ hm small]

theorem digests {A : Type} (p : Modulus) (size width : Nat) (row : A → Bytes)
    (room : 4096 ≤ L) (len : ∀ a, (row a).length ≤ 160) :
    NativeFri.digests full p size width row = NativeFri.digests base p size width row := by
  let leaf := tag "No/merkle/row/v1" ++ little 32 p.q ++ little 8 size ++ little 8 width
  rw [NativeFri.digests,NativeFri.digests]
  congr 1
  · funext pair
    obtain ⟨i,r⟩ := pair
    exact eq.digest (m:=leaf ++ little 8 i ++ row r) (by
      have := len r
      have cap : (tag "No/merkle/row/v1").length ≤ 64 := by decide
      simp only [leaf,List.length_append,little_length]; omega) (by omega)
  · funext x y
    split
    · rename_i live
      exact eq.digest (m:=tag "No/merkle/node/v1" ++ x ++ y) (by
        have cap : (tag "No/merkle/node/v1").length ≤ 64 := by decide
        simp only [List.length_append]; omega) (by omega)
    · rfl

omit eq in
private theorem row_length {p : Modulus} (claim : Air.Row (Residue p)) :
    (BatchBytes.rowBytes (CausalFri.emit p) claim).length = 160 := by
  simp [BatchBytes.rowBytes,CausalFri.emit,little_length]

theorem scheme (p : Modulus) (pin table : Bytes) (l : Nat) (room : 4096 ≤ L) :
    GoldLateHonest.scheme full p pin table l = GoldLateHonest.scheme base p pin table l := by
  unfold GoldLateHonest.scheme CausalFri.hashes NativeFri.commitments
  dsimp only [header]
  congr 1
  · funext k
    exact eq.digests p (2^k) 1 (CausalFri.emit p) room
      (fun a => Nat.le_trans (Nat.le_of_eq (little_length ..)) (by decide))
  · exact eq.digests p _ 5 (BatchBytes.rowBytes (CausalFri.emit p)) room
      (fun a => Nat.le_trans (Nat.le_of_eq (row_length a)) (by decide))

omit eq in
private theorem start_len (M : Modulus) (pin : Bytes) (head : NativeFri.Public)
    (shift : Residue M) (claim : Air.Row (Residue M))
    (hp : pin.length=32) (ht : head.table.length=32) :
    (NativeFri.start M pin head shift claim).length ≤ 512 := by
  change (tag "No/fri/radix2/half/v4" ++ pin ++ little 32 M.q ++ CausalFri.emit M shift ++
    little 8 head.size ++ little 8 512 ++ head.table ++
    BatchBytes.rowBytes (CausalFri.emit M) claim).length ≤ _
  simp only [List.length_append,hp,ht,little_length,row_length]
  rw [CausalFri.emit,little_length]; decide

private theorem play {p : Modulus} (fuel : Nat) (h : HonestFri.Hashes (Residue p))
    (g s : Residue p) (msg : Bytes)
    (size : ∀ k, HonestFri.Sized (h.scalar k)) (calls : fuel*32 ≤ L)
    {r : Nat} {v : Residue p → Residue p} (strategy : CausalFri.Strategy (Residue p) r v)
    (space : msg.length + 64*r + 64 ≤ L) :
    CausalFri.play full fuel h g s msg strategy = CausalFri.play base fuel h g s msg strategy ∧
    ∀ t final, CausalFri.play base fuel h g s msg strategy = .ok (t,final) → final.length + 64 ≤ L := by
  induction strategy generalizing g s msg with
  | last =>
    rw [CausalFri.play,CausalFri.play]
    exact ⟨rfl,fun _ _ hit => by cases hit; omega⟩
  | @step r v _ _ more ih =>
    let d := HonestFri.root (h.scalar (r+2)) (HonestFri.atIndex g s v) (r+2)
    have width : d.length = 32 := FriSize.node_width (size _) _ _ _
    have same := eq.challenge fuel p (msg ++ d) (by rw [List.length_append]; omega) (by omega)
    rw [CausalFri.play,CausalFri.play]
    dsimp only
    rw [same]
    cases draw : NativeFri.challenge base fuel p (msg ++ d) with
    | error e =>
      exact ⟨rfl,fun _ _ hit => by contradiction⟩
    | ok b =>
      obtain ⟨agree,tagged⟩ := ih b (g*g) (s*s) (msg ++ d ++ CausalFri.emit p b)
        (by simp only [List.length_append,CausalFri.emit,little_length]; omega)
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

private theorem run_spec (fuel : Nat) (sel : Selection) (pin table : Bytes) (l : Nat)
    (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
    (V : Residue sel.field → Residue sel.field)
    (room : 4096 + fuel*32 + 64*(l+1) ≤ L)
    (hp : pin.length = 32) (ht : table.length = 32) :
    GoldLateHonest.run full fuel sel pin table l g shift claim V =
      GoldLateHonest.run base fuel sel pin table l g shift claim V ∧
    ∀ t final, GoldLateHonest.run base fuel sel pin table l g shift claim V =
      some (t,final) → final.length + 64 ≤ L := by
  unfold GoldLateHonest.run
  rw [eq.scheme _ _ _ _ (by omega)]
  split
  · rename_i fit
    let plan := Classical.choice (CausalFri.strategy (r:=l+1)
      (checked_odd sel.passed) fit.choose_spec.1)
    let h := GoldLateHonest.scheme base sel.field pin table l
    have len := start_len _ pin (header table l) shift claim hp ht
    obtain ⟨same,tagged⟩ := eq.play fuel h g shift
      (NativeFri.start sel.field pin (header table l) shift claim)
      (sized (fun _ => eq.left.size .blake _ _) _ _ _ _) (by omega) plan (by omega)
    refine ⟨congrArg Except.toOption same,fun t final ok => tagged t final ?_⟩
    have success {A B : Type} {v : Except B A} {a : A} (hit : v.toOption = some a) :
        v = .ok a := by cases v <;> simp_all [Except.toOption]
    exact success ok
  · exact ⟨rfl,fun _ _ hit => by contradiction⟩

theorem run (fuel : Nat) (sel : Selection) (pin table : Bytes) (l : Nat)
    (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
    (V : Residue sel.field → Residue sel.field)
    (room : 4096 + fuel*32 + 64*(l+1) ≤ L)
    (hp : pin.length = 32) (ht : table.length = 32) :
    GoldLateHonest.run full fuel sel pin table l g shift claim V =
      GoldLateHonest.run base fuel sel pin table l g shift claim V :=
  (eq.run_spec fuel sel pin table l g shift claim V room hp ht).1

theorem draw (fuel : Nat) (sel : Selection) (pin table : Bytes) (l : Nat)
    (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
    (V : Residue sel.field → Residue sel.field)
    (room : 4096 + fuel*32 + 64*(l+1) ≤ L)
    (hp : pin.length = 32) (ht : table.length = 32) :
    GoldLateHonest.draw full fuel sel pin table l g shift claim V =
      GoldLateHonest.draw base fuel sel pin table l g shift claim V := by
  obtain ⟨same,tagged⟩ := eq.run_spec fuel sel pin table l g shift claim V room hp ht
  unfold GoldLateHonest.draw
  rw [same]
  cases hit : GoldLateHonest.run base fuel sel pin table l g shift claim V with
  | none => rfl
  | some pair =>
    obtain ⟨t,seed⟩ := pair
    have final := tagged _ _ hit
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [eq.b3 _ _ (by simp only [List.length_append,CausalFri.emit,little_length]; omega) (by omega)]

theorem mix (fuel : Nat) (p : Modulus) (pin : Bytes) (head : NativeFri.Public)
    (shift : Residue p) (claim : Air.Row (Residue p))
    (room : 4096 + fuel*32 ≤ L) (hp : pin.length=32) (ht : head.table.length=32) :
    NativeFri.mix full fuel p pin head shift claim = NativeFri.mix base fuel p pin head shift claim := by
  unfold NativeFri.mix
  dsimp only
  apply congrArg (fun f => (List.range 15).mapM f)
  funext i
  apply eq.challenge _ _ _ _ (by omega)
  change (tag "No/quotient/mix/v2" ++ pin ++ little 32 p.q ++ head.table ++
    little 8 head.size ++ CausalFri.emit p shift ++
    BatchBytes.rowBytes (CausalFri.emit p) claim ++ [i.toUInt8]).length ≤ _
  simp only [List.length_append,hp,ht,little_length,row_length,List.length_singleton]
  rw [CausalFri.emit,little_length]
  exact Nat.le_trans (by decide : _ ≤ 4096) (by omega)

theorem quotientWeight {M : Modulus} (fuel : Nat) (t : Transcript M)
    (room : 4096 + fuel*32 ≤ L) (ht : t.header.table.length=32) :
    GoldLate.quotientWeight full fuel t = GoldLate.quotientWeight base fuel t := by
  apply congrArg Except.toOption
  apply eq.challenge _ _ _ _ (by omega)
  change (tag "No/audit/masked-quotient/v1" ++ t.header.table ++ CausalFri.emit M t.outside ++
    BatchBytes.rowBytes (CausalFri.emit M) t.claim).length ≤ _
  simp only [List.length_append,ht,row_length]
  rw [CausalFri.emit,little_length]
  exact Nat.le_trans (by decide : _ ≤ 4096) (by omega)

omit eq in
private theorem three {M : Modulus} (v : PaddingMask.Column → Residue M) :
    (GoldRotatedLate.threeBytes v).length = 96 := by
  change (CausalFri.emit M (v .x) ++ (CausalFri.emit M (v .y) ++
    (CausalFri.emit M (v .z) ++ []))).length = 96
  simp [CausalFri.emit,little_length]

omit eq in
private theorem rot_len {M : Modulus} {table : Bytes} (u r : Residue M)
    (claim : Air.Row (Residue M)) (values : PaddingMask.Column → Residue M)
    (ht : table.length = 32) :
    (GoldRotatedLate.message table u r claim values).length = 378 := by
  change (tag "No/gold/rotated-columns/v3" ++ table ++ CausalFri.emit M u ++
    CausalFri.emit M r ++ BatchBytes.rowBytes (CausalFri.emit M) claim ++
    GoldRotatedLate.threeBytes values).length = _
  simp only [List.length_append,row_length,three,ht]
  rw [CausalFri.emit,CausalFri.emit,little_length,little_length]
  rfl

theorem rotated_digest {M : Modulus} (table : Bytes) (u r : Residue M)
    (claim : Air.Row (Residue M)) (values : PaddingMask.Column → Residue M)
    (room : 4096 ≤ L) (ht : table.length=32) :
    full.b3 (GoldRotatedLate.message table u r claim values) 32 =
      base.b3 (GoldRotatedLate.message table u r claim values) 32 :=
  eq.b3 _ _ (by rw [rot_len _ _ _ _ ht]; omega) (by omega)

theorem extraWeights (fuel : Nat) (M : Modulus) (table : Bytes)
    (u r : Residue M) (claim : Air.Row (Residue M)) (values : PaddingMask.Column → Residue M)
    (room : 4096 + fuel*32 ≤ L) (ht : table.length=32) :
    let msg := GoldRotatedLate.message table u r claim values
    GoldRotatedLate.extraWeights full fuel M msg =
      GoldRotatedLate.extraWeights base fuel M msg := by
  intro msg
  have len : msg.length = 378 := rot_len _ _ _ _ ht
  have one (i j : UInt8) := eq.challenge fuel M (msg ++ [i,j]) (by simp [len]; omega) (by omega)
  simp only [GoldRotatedLate.extraWeights,one]

omit eq in
private theorem seed_len (rs : List (Bytes × Residue p)) (seed : Bytes)
    (width : ∀ pair ∈ rs, pair.1.length = 32) :
    (rs.foldl (fun a pair => (a ++ pair.1) ++ CausalFri.emit p pair.2) seed).length =
      seed.length + 64*rs.length := by
  induction rs generalizing seed with
  | nil => simp
  | cons pair rs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp width
    rw [List.foldl_cons,ih _ rest]
    simp only [List.length_append,CausalFri.emit,little_length,List.length_cons,first]
    omega

omit eq in
private theorem message_len {t : Transcript p} (shape : LateShape l t)
    (hp : pin.length=32) :
    (GoldRotatedLate.drawMessage pin t).length ≤ 544+64*(l+1) := by
  let start := NativeFri.start p pin t.header t.shift t.claim
  have first : start.length ≤ 512 := start_len _ _ _ _ _ hp shape.table
  have layers := shape.layers
  have len := seed_len (t.roots.zip t.betas) start fun pair mem =>
    shape.width _ (List.of_mem_zip mem).1
  change ((t.roots.zip t.betas).foldl
    (fun a pair => (a ++ pair.1) ++ CausalFri.emit p pair.2) start ++
    CausalFri.emit p t.terminal).length ≤ _
  rw [List.length_append,len,List.length_zip,CausalFri.emit,little_length]
  omega

theorem draw_message {p : Modulus} (pin : Bytes) (t : Transcript p)
    (suffix : Bytes) (n : Nat) {l : Nat} (room : 4096 + 64*(l+1) ≤ L)
    (hp : pin.length=32) (shape : LateShape l t) (tail : suffix.length ≤ 64) (read : n ≤ 2048) :
    full.b3 (GoldRotatedLate.drawMessage pin t ++ suffix) n =
      base.b3 (GoldRotatedLate.drawMessage pin t ++ suffix) n := by
  apply eq.b3 _ _ _ (by omega)
  have := message_len shape hp
  rw [List.length_append]; omega

theorem query {p : Modulus} (pin : Bytes) (t : Transcript p)
    {l : Nat} (room : 4096 + 64*(l+1) ≤ L) (hp : pin.length=32) (shape : LateShape l t) :
    GoldLateHonest.query full pin t = GoldLateHonest.query base pin t := by
  have stable := eq.draw_message pin t [] (512*4) room hp shape (by decide) (by decide)
  rw [List.append_nil] at stable
  rw [GoldLateHonest.query,GoldLateHonest.query,stable]

theorem transcript (sel : Selection) (pin table : Bytes) (l : Nat)
    (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
    (V : Residue sel.field → Residue sel.field) (tape : Tape sel.field (l+1))
    (u : Residue sel.field) (weights : List (Residue sel.field))
    (room : 4096 + 64*(l+1) ≤ L) (hp : pin.length=32) (ht : table.length=32) :
    GoldLateHonest.transcript full sel pin table l g shift claim V tape u weights =
      GoldLateHonest.transcript base sel pin table l g shift claim V tape u weights := by
  have ok := lateShape (g:=g) (shift:=shift) (claim:=claim) (V:=V) (tape:=tape)
    (u:=u) (ws:=weights) (pin:=pin) (base:=base) (fun _ => eq.left.size .blake _ _) ht
  unfold GoldLateHonest.transcript
  rw [eq.scheme _ _ _ _ (by omega)]
  dsimp only
  congr 1
  exact congrArg (fun a => a.getD []) (eq.query _ _ room hp ok)

omit eq in
private theorem digest_bind {m : Bytes} {f g : Bytes → Option Bytes}
    (same : full.b3 m 32 = base.b3 m 32)
    (next : ∀ d, d.length = 32 → f d = g d) :
    ((do guard ((full.b3 m 32).length = 32); pure (full.b3 m 32) : Option Bytes) >>= f) =
    ((do guard ((base.b3 m 32).length = 32); pure (base.b3 m 32) : Option Bytes) >>= g) := by
  rw [same]
  by_cases width : (base.b3 m 32).length = 32
  · simpa [guard,width] using next _ width
  simp [guard,width]; rfl

omit eq in
private theorem same_digest {m : Bytes} (same : full.b3 m 32 = base.b3 m 32) :
    (do guard ((full.b3 m 32).length = 32); pure (full.b3 m 32) : Option Bytes) =
    (do guard ((base.b3 m 32).length = 32); pure (base.b3 m 32) : Option Bytes) := by rw [same]

omit eq in
private theorem prefix_len {t : Transcript p} (shape : LateShape l t)
    (values : PaddingMask.Column → Residue p) :
    (GoldRotatedLate.nativePrefix t values).length ≤ 288 + 32*(l+1) := by
  have flat (xs : List Bytes) (width : ∀ x ∈ xs, x.length=32) :
      xs.flatten.length = 32*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨a,b⟩ := List.forall_mem_cons.mp width
      rw [List.flatten_cons,List.length_append,a,ih b,List.length_cons]; omega
  have ht := flat t.roots.tail fun _ mem => shape.width _ (List.mem_of_mem_tail mem)
  have count := shape.layers
  change (GoldRotatedLate.threeBytes values ++ BatchBytes.rowBytes (CausalFri.emit p) t.claim ++
    t.roots.tail.flatten ++ CausalFri.emit p t.terminal).length ≤ _
  simp only [List.length_append,three,row_length,ht,List.length_tail]
  rw [CausalFri.emit,little_length]
  omega

theorem late_context (pin : Bytes) (active h bytes earlyRows : Nat)
    (packet : GoldLate.Packet) (plan : Record.Plan) (sel : Selection)
    (t : Transcript sel.field) (values : PaddingMask.Column → Residue sel.field)
    {l : Nat} (room : 4096+64*(l+1) ≤ L) (hp : pin.length=32)
    (tr : packet.trace.length=32) (ma : packet.mask.length=32)
    (ini : packet.initial=t.header.initial) (shape : LateShape l t) :
    GoldRotatedLate.context full pin active h bytes earlyRows packet plan sel t values =
      GoldRotatedLate.context base pin active h bytes earlyRows packet plan sel t values := by
  unfold GoldRotatedLate.context
  apply congrArg (fun f => (GoldRequest.deriveScalar plan h sel t values).bind f)
  funext request
  apply digest_bind
  · exact eq.draw_message pin t (tag "No/gold/late-draw/v3") 32 room hp shape (by decide) (by decide)
  · intro d len
    dsimp only
    apply same_digest
    apply eq.b3 _ _ _ (by omega)
    let fields := [active,h,bytes,active+h,earlyRows].flatMap (little 8)
    let replies := [PaddingMask.Column.x,.y,.z].flatMap fun j => little 32 (request.reply j)
    have a : fields.length = 40 := by simp [fields,little_length]
    have b : replies.length = 96 := by simp [replies,little_length]
    have c := prefix_len shape values
    let rot := GoldRotatedLate.rotation sel t.header.size t.shift
    change (tag "No/gold/late-commitment/v3" ++ pin ++ fields ++ little 32 sel.field.q ++
      CausalFri.emit sel.field t.outside ++ CausalFri.emit sel.field rot ++ packet.trace ++
      packet.mask ++ packet.initial ++ GoldRotatedLate.nativePrefix t values ++ replies ++ d).length ≤ _
    have tagSize : (tag "No/gold/late-commitment/v3").length ≤ 64 := by decide
    simp only [List.length_append,hp,a,b,tr,ma,ini,shape.initial,CausalFri.emit,little_length,len]
    omega

-- For the total simulation, even a refused draw takes exactly the
-- same fallback path. The whole scalar tree, including its untouched
-- siblings, is unchanged when only the on-domain vector agrees.
theorem folded (fuel : Nat) (sel : Selection) (pin table : Bytes) (l : Nat)
    (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
    {V W : Residue sel.field → Residue sel.field}
    (same : ∀ x ∈ CausalFri.extension (2^l) g shift, V x = W x)
    (room : 4096 + fuel*32 + 64*(l+1) ≤ L)
    (hp : pin.length=32) (ht : table.length=32) :
    let f := fun suite v =>
      let tape := ProtectedDraws.Stream.ofOption
        (GoldLateHonest.draw suite fuel sel pin table l g shift claim v)
      GoldLateHonest.folded sel l g shift v tape
    f full V = f base W := by
  dsimp only [GoldLateHonest.folded]
  rw [eq.draw _ _ _ _ _ _ _ _ _ room hp ht,GoldLateHonest.draw_congr same]
  exact GoldLateHonest.fold_congr (checked_odd sel.passed) _ same

theorem scalar (fuel : Nat) (sel : Selection) (pin table : Bytes) (l : Nat)
    (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
    {V W : Residue sel.field → Residue sel.field}
    (same : ∀ x ∈ CausalFri.extension (2^l) g shift, V x = W x)
    (room : 4096 + fuel*32 + 64*(l+1) ≤ L)
    (hp : pin.length=32) (ht : table.length=32) :
    let build := fun suite v =>
      let tape := ProtectedDraws.Stream.ofOption
        (GoldLateHonest.draw suite fuel sel pin table l g shift claim v)
      let h := GoldLateHonest.scheme suite sel.field pin table l
      HonestFri.scalar h tape.ids g shift (GoldLateHonest.folded sel l g shift v tape)
    build full V = build base W := by
  have layers := eq.folded fuel sel pin table l g shift claim same room hp ht
  dsimp only at layers ⊢
  rw [layers,eq.scheme _ _ _ _ (by omega),eq.draw _ _ _ _ _ _ _ _ _ room hp ht,GoldLateHonest.draw_congr same]

end Agree

-- The budget precedes the selected field, table roots, claims and
-- mixed evaluations. It covers every tape, even a fallback tape.
def lateLimit (fuel l : Nat) := 4096 + fuel*32 + 64*(l+1)

theorem late_bound (fuel l : Nat) :
    ∃ L, ∀ (base full : Suite), Agree L base full →
      ∀ (sel : Selection) (pin table : Bytes), pin.length = 32 → table.length = 32 →
      ∀ (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
        (V : Residue sel.field → Residue sel.field),
        GoldLateHonest.draw full fuel sel pin table l g shift claim V =
          GoldLateHonest.draw base fuel sel pin table l g shift claim V ∧
        ∀ (tape : Tape sel.field (l+1)) (u : Residue sel.field) (ws : List (Residue sel.field)),
          GoldLateHonest.transcript full sel pin table l g shift claim V tape u ws =
            GoldLateHonest.transcript base sel pin table l g shift claim V tape u ws := by
  refine ⟨lateLimit fuel l,?_⟩
  intro base full eq sel pin table hp ht g shift claim V
  refine ⟨eq.draw _ _ _ _ _ _ _ _ _ (Nat.le_refl _) hp ht,?_⟩
  intro tape u ws
  exact eq.transcript _ _ _ _ _ _ _ _ _ _ _
    (by unfold lateLimit; omega) hp ht

#print axioms lateShape
#print axioms Agree.scheme
#print axioms Agree.run
#print axioms Agree.draw
#print axioms Agree.scalar
#print axioms Agree.transcript
#print axioms Agree.mix
#print axioms Agree.quotientWeight
#print axioms Agree.extraWeights
#print axioms Agree.rotated_digest
#print axioms Agree.late_context
#print axioms late_bound
end No.PublicSupport

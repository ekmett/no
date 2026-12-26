import NativeProjection
import WireOpening
import SingleRun
import Link

/- Conditional reduction in the selected field. One already fixed
   integer message supplies the byte table. The terminal opening is
   an interface assumption. Partial sums and replies may leak data. -/
namespace No.WireSumcheck
open WireOpening Polynomial Wiring SingleRun FreshDraw Classical
variable {F Ω : Type} [Lean.Grind.Field F] {q d n : Nat} {p : Record.Plan}

abbrev Vector (F : Type) := Nat → F
abbrev Prover (F : Type) := List F → F → F
abbrev Opening (F : Type) := List F → F → Prop

-- Adjacent pairs first, hence the low address bit first. At a Boolean
-- point this selects the corresponding cell in physical byte order.
def evaluate (v : Vector F) (path : List F) := path.foldl No.interpolate v 0

def bytes (r : Fixed p) (cast : Nat → F) : Vector F :=
  fun i => (r.bytes[i]?.map fun b => cast b.toNat).getD 0

def vector (cs : List F) : Vector F := fun i => cs[i]?.getD 0

def combine (a b : F) (z : Reply F) := z.x + a*z.y + b*z.z

def weights (cast : Nat → F) (p : Record.Plan) (n : Nat) (rs : List F) (u a b : F) :
    Vector F :=
  let w := fun j => vector (request cast p n rs u j)
  fun i => w .x i + a*w .y i + b*w .z i

private theorem head_dot (w v : Vector F) (k : Nat) :
    dot w v (k+1) = v 0 * w 0 + dot (fun i => w (i+1)) (fun i => v (i+1)) k := by
  induction k with
  | zero => simp [dot] <;> grind
  | succ k ih => rw [dot,ih,dot]; grind

theorem linear_dot (cast : Nat → F) (bs : Encoding.Bytes) (cs : List F)
    (k : Nat) (fit : bs.length ≤ k) (size : cs.length = bs.length) :
    dot (fun i => (bs[i]?.map fun b => cast b.toNat).getD 0) (vector cs) k =
      linear cast cs bs := by
  induction k generalizing bs cs with
  | zero => simp at fit; subst bs; cases cs <;> rfl
  | succ k ih =>
    rw [head_dot]
    cases bs with
    | nil =>
      cases cs with
      | nil =>
        specialize ih [] [] (by simp) rfl
        simp [vector,linear] at ih ⊢
        change dot (fun _ => 0) (fun _ => 0) k = (0 : F) at ih
        rw [ih]; grind
      | cons => contradiction
    | cons b bs =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        rw [linear]
        exact congrArg (c * cast b.toNat + ·) (ih bs cs (Nat.le_of_succ_le_succ fit)
          (Nat.succ.inj size))

variable {rs : List F} {u : F} {r : Fixed p} {e : Air.Encoding F q}

theorem batch (r : Fixed p) (e : Air.Encoding F q) (fit : r.bytes.length ≤ 2^d)
    (n : Nat) (rs : List F) (u a b : F) :
    dot (bytes r e.cast) (weights e.cast p n rs u a b) (2^d) =
      combine a b (direct e.cast p n rs u r.bytes) := by
  let v := bytes r e.cast
  let w := fun j => vector (request e.cast p n rs u j)
  have eq (k) : dot v (weights e.cast p n rs u a b) k =
      dot v (w .x) k + a * dot v (w .y) k + b * dot v (w .z) k := by
    induction k with
    | zero => simp only [dot]; grind
    | succ k ih => simp only [dot,ih]; unfold weights w; grind
  have atSlot (j) : dot v (w j) (2^d) =
      linear e.cast (request e.cast p n rs u j) r.bytes :=
    linear_dot _ _ _ _ fit (size r.toBounded e.cast _)
  rw [eq,atSlot,atSlot,atSlot]
  rfl

-- One honest round sums the products on the remaining Boolean cube.
def round (v w : Vector F) (d : Nat) (x : F) :=
  dot (No.interpolate v x) (No.interpolate w x) (2^d)

theorem degree (v w : Vector F) (d : Nat) : Degree 2 (round v w d) := by
  have one (v : Vector F) (i : Nat) : Degree 1 (fun x => No.interpolate v x i) :=
    .step _ (.constant _)
  have all (k) : Degree 2 (fun x => dot (No.interpolate v x) (No.interpolate w x) k) := by
    induction k with
    | zero => exact const 2 _
    | succ k ih => exact ih.add ((one w k).mul (one v k))
  exact all _

theorem endpoints (v w : Vector F) (d : Nat) :
    round v w d 0 + round v w d 1 = dot v w (2^(d+1)) := by
  have eq (k) : dot (No.interpolate v 0) (No.interpolate w 0) k +
      dot (No.interpolate v 1) (No.interpolate w 1) k = dot v w (2*k) := by
    induction k with
    | zero => simp [dot] <;> grind
    | succ k ih =>
      rw [Nat.mul_succ,dot,dot,dot,dot,← ih]
      simp only [No.interpolate]
      grind
  rw [Nat.pow_succ']
  exact eq _

-- The strategy sees only the earlier challenges when it fixes the
-- next polynomial. The verifier folds only the public coefficients.
def Check (auth : Opening F) (prove : Prover F) (w : Vector F) (target : F) :
    List F → Prop
  | [] => ∃ y, auth [] y ∧ target = w 0 * y
  | x :: xs =>
    Degree 2 (prove []) ∧ target = prove [] 0 + prove [] 1 ∧
    Check (fun path => auth (x :: path)) (fun path => prove (x :: path))
      (No.interpolate w x) (prove [] x) xs

def honest (v w : Vector F) : Nat → Prover F
  | 0, _ => fun _ => 0
  | d+1, [] => round v w d
  | d+1, x :: xs => honest (No.interpolate v x) (No.interpolate w x) d xs

theorem honest_check (v w : Vector F) {auth : Opening F}
    (opens : ∀ path, path.length = d → auth path (evaluate v path))
    (xs : List F) (len : xs.length = d) :
    Check auth (honest v w d) w (dot v w (2^d)) xs := by
  induction xs generalizing d auth v w with
  | nil =>
    subst d
    exact ⟨_,opens [] rfl,by simp [dot,evaluate] <;> grind⟩
  | cons x xs ih =>
    subst d
    refine ⟨degree ..,(endpoints ..).symm,?_⟩
    exact ih _ _ (fun path h => opens (x::path) (by simp [h])) rfl

-- A fresh draw for each prefix. Reveal can refine the history even
-- among tapes producing the same point. The commitment oracle remains
-- tied to the same prior bytes at every adaptively reached terminal.
def Draws (q : Nat) : Nat → List Ω → (Ω → List F) → Prop
  | 0, s, path => ∀ ω ∈ s, path ω = []
  | d+1, s, path =>
    ∃ x : Ω → F, Fresh s x q ∧ Reveal x (fun h a =>
      h ⊆ s ∧ (∀ ω ∈ h, path ω = a :: (path ω).tail) ∧ Draws q d h (fun ω => (path ω).tail)) s

variable {s : List Ω} {path : Ω → List F} {out : Ω → Bool} {b : Prices}

omit [Lean.Grind.Field F] in
theorem reveal {x : Ω → F} {next : List Ω → F → Prop} {k : Nat}
    (tree : Reveal x next s) (rest : ∀ h a, next h a → Covered b out h k) :
    Covered b out s k := by
  induction tree with
  | split perm _ _ l r => exact .split perm l r
  | answer _ move => exact rest _ _ move

omit [Lean.Grind.Field F] in
private theorem charged {x : Ω → F} {bad : F → Prop} {k : Nat}
    (fresh : Fresh s x q) (pos : 0 < q) (price : b.N = q)
    (few : ∀ xs : List F, xs.Nodup → (∀ a ∈ xs, bad a) → xs.length ≤ k) :
    Charge b.N s (fun ω => bad (x ω)) k :=
  ⟨k,q,pos,by rw [price,Nat.mul_comm]; exact Nat.le_refl _,rare fresh few⟩

-- A degree-bounded path whose final equation is public once the
-- authenticated terminal opening is supplied.
def PathCheck (D : Nat) (finish : Opening F) (prove : Prover F) (target : F) :
    List F → Prop
  | [] => finish [] target
  | x :: xs =>
    Degree D (prove []) ∧ target = prove [] 0 + prove [] 1 ∧
    PathCheck D (fun path => finish (x :: path)) (fun path => prove (x :: path))
      (prove [] x) xs

-- The state computes the honest sum after each folded coordinate.
theorem path_game {S : Type} {D : Nat} (step : S → F → S) (total : S → Nat → F)
    (degree : ∀ s d, Degree D (fun x => total (step s x) d))
    (endpoints : ∀ s d, total (step s 0) d + total (step s 1) d = total s (d+1))
    (init : S) (prove : Prover F) {finish : Opening F}
    {target : F} (wrong : target ≠ total init d)
    (bound : ∀ xs y, xs.length = d → finish xs y → y = total (xs.foldl step init) 0)
    (draws : Draws q d s path) (pos : 0 < q) (price : b.N = q)
    (accept : ∀ ω ∈ s, out ω = true → PathCheck D finish prove target (path ω)) :
    Covered b out s (D*d) := by
  induction d generalizing init prove finish s path target with
  | zero =>
    apply Account.stop
    intro ω mem yes
    have ok := accept ω mem yes
    rw [draws ω mem,PathCheck] at ok
    exact wrong (bound _ _ rfl ok)
  | succ d ih =>
    obtain ⟨x,fresh,tree⟩ := draws
    by_cases legal : Degree D (prove []) ∧ target = prove [] 0 + prove [] 1
    case neg =>
      apply reveal tree
      intro h a move
      apply Account.stop
      intro ω mem yes
      have ok := accept ω (move.1 mem) yes
      rw [move.2.1 ω mem,PathCheck] at ok
      exact legal ⟨ok.1,ok.2.1⟩
    let bad := fun a => prove [] a = total (step init a) d
    have few : ∀ xs : List F, xs.Nodup → (∀ a ∈ xs, bad a) → xs.length ≤ D := by
      intro xs nd all
      apply Nat.le_of_not_gt
      intro many
      have eq := (legal.1.sub (degree init d)).zeros xs nd many
        (fun a h => by rw [show prove [] a = _ from all a h]; grind)
      apply wrong
      rw [legal.2,← endpoints init d]
      have := eq 0
      have := eq 1
      grind
    rw [Nat.mul_succ,Nat.add_comm]
    apply branch tree bad (charged fresh pos price few)
    intro h a move safe
    apply ih (step init a) (fun xs => prove (a::xs))
      (finish:=fun xs => finish (a::xs)) (target:=prove [] a) safe _ move.2.2
    · intro ω mem yes
      have ok := accept ω (move.1 mem) yes
      rw [move.2.1 ω mem,PathCheck] at ok
      exact ok.2.2
    · intro xs y len ok
      exact bound (a::xs) y (by simp [len]) ok

private theorem path_check {w : Vector F} {prove : Prover F} {auth : Opening F}
    {target : F} {xs : List F} (ok : Check auth prove w target xs) :
    PathCheck 2 (fun path y => ∃ z, auth path z ∧ y = evaluate w path * z) prove target xs := by
  induction xs generalizing w prove auth target with
  | nil => exact ok
  | cons x xs ih =>
    rw [Check] at ok
    exact ⟨ok.1,ok.2.1,ih ok.2.2⟩

private theorem fold_pair (xs : List F) (v w : Vector F) :
    xs.foldl (fun (s : Vector F × Vector F) x =>
      (No.interpolate s.1 x,No.interpolate s.2 x)) (v,w) =
      (xs.foldl No.interpolate v,xs.foldl No.interpolate w) := by
  induction xs generalizing v w with
  | nil => rfl
  | cons _ _ ih => exact ih _ _

private theorem game (v w : Vector F) (prove : Prover F) {auth : Opening F}
    {target : F} (wrong : target ≠ dot v w (2^d))
    (bound : ∀ xs y, xs.length = d → auth xs y → y = evaluate v xs)
    (draws : Draws q d s path) (pos : 0 < q) (price : b.N = q)
    (accept : ∀ ω ∈ s, out ω = true → Check auth prove w target (path ω)) :
    Covered b out s (2*d) := by
  apply path_game (S:=Vector F × Vector F)
    (fun s x => (No.interpolate s.1 x,No.interpolate s.2 x)) (fun s k => dot s.1 s.2 (2^k))
    (fun a => degree a.1 a.2) (fun a => endpoints a.1 a.2)
    (v,w) prove (finish:=fun xs y => ∃ z, auth xs z ∧ y = evaluate w xs * z)
    wrong _ draws pos price (fun ω mem yes => path_check (accept ω mem yes))
  rintro xs y len ⟨z,hit,rfl⟩
  rw [fold_pair,bound _ _ len hit]
  simp only [dot,evaluate]
  grind

abbrev Requests (F : Type) := F → F → Vector F
abbrev Strategy (F : Type) := F → F → Prover F

-- Both batching draws follow the reply. Round messages may depend on
-- both draws, then on the entire prefix of sumcheck challenges.
def Verify (auth : Opening F) (request : Requests F) (reply : Reply F) (prove : Strategy F) :
    List F → Prop
  | a :: c :: xs => Check auth (prove a c) (request a c) (combine a c reply) xs
  | _ => False

theorem complete {auth : Opening F} (r : Fixed p) (e : Air.Encoding F q)
    (fit : r.bytes.length ≤ 2^d) {reply : Reply F}
    (answers : Answers r e.cast n rs u reply)
    (opens : ∀ xs, xs.length = d → auth xs (evaluate (bytes r e.cast) xs)) :
    ∃ prove, ∀ path, path.length = d+2 →
      Verify auth (weights e.cast p n rs u) reply prove path := by
  have eq : reply = direct e.cast p n rs u r.bytes := by
    have h := answers .x (by simp)
    have i := answers .y (by simp)
    have j := answers .z (by simp)
    cases reply
    simp [direct,Reply.get] at h i j ⊢
    exact ⟨h,i,j⟩
  refine ⟨fun a c => honest (bytes r e.cast) (weights e.cast p n rs u a c) d,?_⟩
  rintro (_|⟨a,_|⟨c,xs⟩⟩) len <;> simp at len
  rw [Verify,eq,← batch r e fit]
  exact honest_check _ _ opens _ len

omit [Lean.Grind.Field F] in
theorem one {pred : F → Prop} {x : Ω → F}
    (fresh : Fresh s x q) (pos : 0 < q) (price : b.N = q)
    (unique : ∀ a c, pred a → pred c → a = c) :
    Charge b.N s (fun ω => pred (x ω)) 1 := by
  apply charged fresh pos price
  rintro (_|⟨a,_|⟨c,xs⟩⟩) sep all
  · simp
  · simp
  have eq := unique a c (all a (by simp)) (all c (by simp))
  simp [eq] at sep

-- A false triple can collapse to the correct linear combination at
-- one of the two draws. Subsequent checks receive the remaining budget.
theorem batch_game {k : Nat} {reply correct : Reply F} (wrong : reply ≠ correct)
    (pos : 0 < q) (price : b.N = q) (draws : Draws q (d+2) s path)
    (rest : ∀ h a c, h ⊆ s →
      (∀ ω ∈ h, path ω = a :: c :: (path ω).tail.tail) →
      Draws q d h (fun ω => (path ω).tail.tail) →
      combine a c reply ≠ combine a c correct → Covered b out h k) :
    Covered b out s (1+k) := by
  obtain ⟨x,fresh,tree⟩ := draws
  by_cases last : reply.z = correct.z
  · let hit := fun a => reply.x + a*reply.y = correct.x + a*correct.y
    have unique : ∀ a c, hit a → hit c → a = c := by
      unfold hit
      cases reply; cases correct
      simp at last wrong ⊢
      grind
    apply branch tree hit (one fresh pos price unique)
    rintro h a ⟨sub,start,y,_,next⟩ safe
    apply reveal next
    rintro t c ⟨inside,more,tail⟩
    apply rest t a c (fun _ mem => sub (inside mem)) _ tail
    · unfold combine
      unfold hit at safe
      grind
    intro ω mem
    exact (start ω (inside mem)).trans (congrArg (a :: ·) (more ω mem))
  · apply reveal tree
    rintro h a ⟨sub,start,y,fresh,next⟩
    let hit := fun c => combine a c reply = combine a c correct
    have unique : ∀ x y, hit x → hit y → x = y := by unfold hit combine; grind
    apply branch next hit (one fresh pos price unique)
    rintro t c ⟨inside,more,tail⟩ safe
    apply rest t a c (fun _ mem => sub (inside mem)) _ tail safe
    intro ω mem
    exact (start ω (inside mem)).trans (congrArg (a :: ·) (more ω mem))

-- If the third coordinate differs, charge only the second draw.
-- Otherwise the first draw alone can cancel the discrepancy. Each
-- subsequent quadratic can repair a wrong running sum at two points.
theorem reduction {auth : Opening F} {v : Vector F} {request : Requests F}
    {reply correct : Reply F} {prove : Strategy F}
    (dots : ∀ a c, dot v (request a c) (2^d) = combine a c correct)
    (wrong : reply ≠ correct)
    (bound : ∀ xs y, xs.length = d → auth xs y → y = evaluate v xs)
    (pos : 0 < q) (draws : Draws q (d+2) s path)
    (accept : ∀ ω ∈ s, out ω = true → Verify auth request reply prove (path ω)) :
    q * Distance.count s (fun ω => out ω = true) ≤ (1+2*d) * s.length := by
  let b : Prices := ⟨q,0,0,1,q,pos,Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)⟩
  suffices Covered b out s (1+2*d) from Account.mixed this
  have rest (h : List Ω) (a c : F) (sub : h ⊆ s)
      (start : ∀ ω ∈ h, path ω = a :: c :: (path ω).tail.tail)
      (tail : Draws q d h (fun ω => (path ω).tail.tail))
      (bad : combine a c reply ≠ combine a c correct) : Covered b out h (2*d) := by
    rw [← dots] at bad
    apply game v (request a c) (prove a c) bad bound tail pos rfl
    intro ω mem yes
    have ok := accept ω (sub mem) yes
    rw [start ω mem,Verify] at ok
    exact ok
  exact batch_game wrong pos rfl draws rest

-- Prior names the exact bytes bound by the trusted commitment before
-- field selection. A terminal check must authenticate their evaluation
-- even on an adaptive path. No hash or commitment is implemented here.
theorem sound (prior : Encoding.Bytes → Prop) (r : Fixed p) (fixed : prior r.bytes)
    (e : Air.Encoding F q) (fit : r.bytes.length ≤ 2^d) {auth : Opening F}
    (binding : ∀ m : Encoding.Bytes, prior m → ∀ xs y, xs.length = d → auth xs y →
      y = evaluate (fun i => (m[i]?.map fun b => e.cast b.toNat).getD 0) xs)
    {reply : Reply F} {prove : Strategy F}
    (wrong : ¬Answers r e.cast n rs u reply)
    (pos : 0 < q) (draws : Draws q (d+2) s path)
    (accept : ∀ ω ∈ s, out ω = true →
      Verify auth (weights e.cast p n rs u) reply prove (path ω)) :
    q * Distance.count s (fun ω => out ω = true) ≤ (1+2*d) * s.length := by
  apply reduction (batch r e fit n rs u) _ (binding _ fixed) pos draws accept
  rintro rfl
  exact wrong (direct_answers r e.cast n rs u)

-- A correct triple and the public offsets imply the exact residual
-- comparison used in NativeProjection, under its usual layout checks.
open NativeProjection PrimeField in
theorem native (r : Fixed p) (sel : Selection) (t : NativeFri.Transcript sel.field)
    (reply : Reply (Residue sel.field)) :
    let used := (ForwardSweep.active .residual p).length
    let m := NativeProjection.size used
    let rs := (roots sel used).take used
    let e := encoding sel.field
    Layout .residual used t.header → t.outside^m ≠ 1 →
    Answers r e.cast m rs t.outside reply →
    t.claimAt = claims e.cast p m rs t.outside reply →
    link sel .residual p r.bytes t = true := by
  intro used m rs e layout away answers agree
  let pad := (roots sel used).drop used
  have ⟨_,_,fit,small,width⟩ := layout
  have cert : Extraction.Roots m (rs ++ pad) := by
    unfold rs pad
    rw [List.take_append_drop]
    change Extraction.Roots m (Coset.points m (radix sel.passed (depth used)) 1)
    unfold m
    rw [width]
    exact Coset.trace_roots (checked_odd sel.passed) (checked_radix sel.passed small)
  have len : (roots sel used).length = m := by
    have h := cert.length
    unfold rs pad at h
    rwa [List.take_append_drop] at h
  have count : rs.length = used := by unfold rs; rw [List.length_take,len,Nat.min_eq_left fit]
  let rows := (PreparedProjection.pack .residual p e.cast r.bytes).read
  have read : rows = (Residual.active (Boundary.residuals p)).map
      (Wiring.gather (e.cast ∘ Record.values r.words)) := PreparedProjection.readback ..
  have size : rs.length = rows.length := by rw [read,List.length_map,count]; rfl
  obtain ⟨table,order⟩ := ForwardSweep.prescribe
    (rows:=rows ++ List.replicate pad.length (Air.idle 0 0 0)) cert.distinct (by simp [size])
  have printed := (ForwardSweep.evaluate_eq size cert away table order).1
  have padding : m - used = pad.length := by
    have h := cert.length
    rw [List.length_append,count] at h
    omega
  have full : (rs ++ pad).map table = Residual.table p (e.cast ∘ Record.values r.words) m := by
    rw [order,read,Residual.table,List.length_map,← padding]; rfl
  rw [← replies r e count cert.length table full answers,← agree] at printed
  simp only [link,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨layout,away⟩,?_⟩
  change (match ForwardSweep.evaluate rows m t.outside rs with
    | none => false
    | some f => Extraction.slots.all fun j => decide (f j = t.claimAt j)) = true
  rw [printed]
  simp

-- Same prior bytes, now addressed by declaration. Decode each original
-- little-endian block before casting it into the selected field.
def words (p : Record.Plan) (cast : Nat → F) (m : Encoding.Bytes) : Vector F :=
  fun i => if i < p.slots.length then cast (PreparedProjection.word p m i) else 0

def wordWeights (cast : Nat → F) (p : Record.Plan) (n : Nat) (rs : List F) (u : F) :
    Requests F := fun a b i =>
  let c := fun j => (query cast p n rs u j).coeff i
  if i < p.slots.length then c .x + a*c .y + b*c .z else 0

-- No compaction or relabeling. Even at omitted destinations and
-- literal slots the authenticated vector retains the original word.
theorem zero_weight (cast : Nat → F) (n : Nat) (rs : List F) (u a b : F) (i : Nat)
    (off : WireOpening.fixed p i ∨ i ∈ (Boundary.definitions .affine p).map AffineTape.Def.z) :
    wordWeights cast p n rs u a b i = 0 := by
  simp only [wordWeights,support cast p n rs u _ i off]
  split <;> grind

theorem word_batch (r : Fixed p) (e : Air.Encoding F q) (fit : p.slots.length ≤ 2^d)
    (n : Nat) (rs : List F) (u a b : F) :
    dot (words p e.cast r.bytes) (wordWeights e.cast p n rs u a b) (2^d) =
      combine a b (direct e.cast p n rs u r.bytes) := by
  let v := e.cast ∘ Record.values r.words
  let w := fun j => (query e.cast p n rs u j).coeff
  have eq (k) : dot (words p e.cast r.bytes) (wordWeights e.cast p n rs u a b) k =
      let l := min k p.slots.length
      dot v (w .x) l + a * dot v (w .y) l + b * dot v (w .z) l := by
    induction k with
    | zero => simp only [Nat.zero_min,dot]; grind
    | succ k ih =>
      rw [dot,ih]
      by_cases live : k < p.slots.length
      · simp only [Nat.min_eq_left (Nat.le_of_lt live),Nat.min_eq_left live,
          words,wordWeights,if_pos live,PreparedProjection.word_eq _ live,dot,
          v,w,Function.comp_apply]
        grind
      · have hi : p.slots.length ≤ k := by omega
        simp only [Nat.min_eq_right hi,Nat.min_eq_right (Nat.le_succ_of_le hi),
          wordWeights,if_neg live]
        grind
  rw [eq]
  simp only [Nat.min_eq_right fit,direct,combine,request,bytes_dot]
  rfl

theorem word_complete {auth : Opening F} (r : Fixed p) (e : Air.Encoding F q)
    (fit : p.slots.length ≤ 2^d) (n : Nat) (rs : List F) (u : F)
    (opens : ∀ xs, xs.length = d → auth xs (evaluate (words p e.cast r.bytes) xs)) :
    ∃ prove, ∀ path, path.length = d+2 → Verify auth (wordWeights e.cast p n rs u)
      (direct e.cast p n rs u r.bytes) prove path := by
  refine ⟨fun a c => honest (words p e.cast r.bytes) (wordWeights e.cast p n rs u a c) d,?_⟩
  rintro (_|⟨a,_|⟨c,xs⟩⟩) len <;> simp at len
  rw [Verify,← word_batch r e fit]
  exact honest_check _ _ opens _ len

-- A terminal byte-MLE interface alone does not imply this binding
-- premise. Authenticate the folded decoded words of that same message.
theorem word_sound (prior : Encoding.Bytes → Prop) (r : Fixed p) (fixed : prior r.bytes)
    (e : Air.Encoding F q) (fit : p.slots.length ≤ 2^d) {auth : Opening F}
    (binding : ∀ m, prior m → ∀ xs y, xs.length = d → auth xs y →
      y = evaluate (words p e.cast m) xs)
    {reply : Reply F} {prove : Strategy F}
    (wrong : ¬Answers r e.cast n rs u reply)
    (pos : 0 < q) (draws : Draws q (d+2) s path)
    (accept : ∀ ω ∈ s, out ω = true →
      Verify auth (wordWeights e.cast p n rs u) reply prove (path ω)) :
    q * Distance.count s (fun ω => out ω = true) ≤ (1+2*d) * s.length := by
  apply reduction (word_batch r e fit n rs u) _ (binding _ fixed) pos draws accept
  rintro rfl
  exact wrong (direct_answers r e.cast n rs u)

#print axioms zero_weight
#print axioms word_batch
#print axioms word_complete
#print axioms word_sound

-- Low bit first, including the first padded address.
#guard
  let v := vector ([3,7,11] : List Rat)
  [[0,0],[1,0],[0,1],[1,1]].map (evaluate v) == [3,7,11,0]

#print axioms batch
#print axioms degree
#print axioms endpoints
#print axioms complete
#print axioms path_game
#print axioms batch_game
#print axioms reduction
#print axioms sound
#print axioms native
end No.WireSumcheck

import Encoding
import ForwardSweep
import SignedPlan

/- Public linear requests on the bytes of one prior integer opening.
   The requester knows the plan, field, ordered domain and outside point.
   Correct answers are an interface obligation. No commitment scheme,
   extraction theorem or sublinear evaluation algorithm is assumed here. -/
namespace No.WireOpening
open Encoding Record Wiring AffineTape

-- Both layouts require constants, original widths and every read address.
structure Bounded (p : Plan) where
  inputs : List Nat
  words : List Nat
  limbs : Nat
  planHash : Bytes
  nonce : Bytes
  hashSize : planHash.length = 32
  nonceSize : nonce.length = 32
  width : p.width = 16*limbs
  ready : prepare p inputs = some words

-- The residual layout additionally checks the omitted definitions
-- and all comparisons. Active multiplications need not hold yet.
structure Fixed (p : Plan) extends Bounded p where
  omitted : Accept ((Boundary.definitions .affine p).map Def.gate) (values words)
  comparisons : ∀ g ∈ p.gates, Air.side (values words) g

variable {p : Plan}

def Bounded.bytes (r : Bounded p) := message r.limbs r.planHash r.nonce r.words

-- Byte equality is stronger than digest equality. A digest alone
-- supplies neither this premise nor a prior choice of witness.
theorem Bounded.unique {a b : Bounded p} (samePlan : a.planHash = b.planHash)
    (same : a.bytes = b.bytes) :
    a.nonce = b.nonce ∧ a.words = b.words ∧ a.inputs = b.inputs := by
  have width : a.limbs = b.limbs := by have := a.width; have := b.width; omega
  apply unique_opening a.width a.ready b.ready a.nonceSize b.nonceSize
  simpa only [Bounded.bytes,← width,← samePlan] using same

variable {F : Type} [Lean.Grind.Field F]

-- Expand a coefficient into low-byte-first weights for a single word.
def block (cast : Nat → F) : Nat → F → List F
  | 0, _ => []
  | k+1, c => c :: block cast k (c * cast 256)

def linear (cast : Nat → F) : List F → Bytes → F
  | c :: cs, b :: bs => c * cast b.toNat + linear cast cs bs
  | _, _ => 0

theorem zero_cast {q} (e : Air.Encoding F q) : e.cast 0 = 0 := by
  have h := e.add 0 0
  simp only [Nat.add_zero] at h
  grind

theorem block_eval {q} (e : Air.Encoding F q) (w : F) (bs tail : Bytes)
    (later : List F) :
    linear e.cast (block e.cast bs.length w ++ later) (bs ++ tail) =
      w * e.cast (decode bs) + linear e.cast later tail := by
  induction bs generalizing w with
  | nil => simp [block,decode,zero_cast e] <;> grind
  | cons b bs ih =>
    simp only [List.length_cons,block,List.cons_append,linear,decode,ih,e.add,e.mul]
    grind

theorem dot_first (w c : Nat → F) (n : Nat) :
    dot w c (n+1) = c 0*w 0 + dot (fun i => w (i+1)) (fun i => c (i+1)) n := by
  induction n with
  | zero => simp [dot] <;> grind
  | succ n ih => rw [dot,ih,dot]; grind

def weights (cast : Nat → F) (bytes n : Nat) (c : Nat → F) :=
  (List.range n).flatMap fun i => block cast bytes (c i)

private theorem cells_eval {q k} (e : Air.Encoding F q) (xs : List Nat) (c : Nat → F)
    (fit : ∀ x ∈ xs, x < 2^(16*k)) :
    linear e.cast (weights e.cast (2*k) xs.length c) (cells k xs) =
      dot (e.cast ∘ values xs) c xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := List.forall_mem_cons.mp fit
    have bound : x < 256^(2*k) := by rw [Nat.pow_mul 256]; simpa only [Nat.pow_mul 2] using hx
    have first (tail : List F) :=
      block_eval e (c 0) (little (2*k) x) (cells k xs) tail
    simp only [little_length,roundtrip bound,cells] at first
    simp only [weights,List.length_cons,List.range_succ_eq_map,List.flatMap_cons,
      List.flatMap_map,cells,two_bytes]
    rw [first,dot_first]
    have more := ih (fun i => c (i+1)) rest
    simpa [values,weights,cells,Function.comp_def] using congrArg (c 0 * e.cast x + ·) more

-- No bytes of the header enter any query, although they are present
-- in the very same committed message. Only its public length is used.
def headerSize := (message 0 [] [] []).length + 32 + 32

def coefficients (cast : Nat → F) (p : Plan) (a : Form F) :=
  List.replicate headerSize (0 : F) ++ weights cast (p.width / 8) p.slots.length a.coeff

private theorem header_zero (cast : Nat → F) (bs tail : Bytes) (later : List F) :
    linear cast (List.replicate bs.length 0 ++ later) (bs ++ tail) = linear cast later tail := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,List.replicate_succ,List.cons_append,List.cons_append,linear,ih]
    grind

theorem framed (r : Bounded p) :
    let head := message r.limbs r.planHash r.nonce []
    head.length = headerSize ∧ r.bytes = head ++ cells r.limbs r.words := by
  simp [headerSize,Bounded.bytes,message,cells,r.hashSize,r.nonceSize,Nat.add_assoc]

private theorem constant_sum (xs : List Nat) (k : Nat) :
    (xs.map fun _ => k).sum = xs.length*k := by
  induction xs <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem block_length (cast : Nat → F) (k) (a : F) : (block cast k a).length = k := by
  induction k generalizing a <;> simp_all [block]

private theorem length_weights (cast : Nat → F) (bytes n : Nat) (c : Nat → F) :
    (weights cast bytes n c).length = n * bytes := by
  simp [weights,List.length_flatMap,block_length,constant_sum]

theorem message_size (r : Bounded p) :
    r.bytes.length = headerSize + p.slots.length * (p.width / 8) := by
  obtain ⟨len,frame⟩ := framed r
  have width : p.width/8 = 2*r.limbs := by have h := r.width; omega
  rw [frame,List.length_append,len,width]
  simp [cells,List.length_flatMap,two_bytes,little_length,constant_sum,(prepare_iff.mp r.ready).1.width]

theorem size (r : Bounded p) (cast : Nat → F) (a : Form F) :
    (coefficients cast p a).length = r.bytes.length := by
  rw [coefficients,List.length_append,List.length_replicate,length_weights,message_size]

theorem bytes_dot {q} (r : Bounded p) (e : Air.Encoding F q) (a : Form F) :
    linear e.cast (coefficients e.cast p a) r.bytes =
      dot (e.cast ∘ values r.words) a.coeff p.slots.length := by
  obtain ⟨len,frame⟩ := framed r
  obtain ⟨b,fit⟩ := prepare_iff.mp r.ready
  have width : p.width/8 = 2*r.limbs := by have h := r.width; omega
  rw [coefficients,← len,width,frame,header_zero,← b.width]
  exact cells_eval e _ _ (by rw [← r.width]; exact fit.1)

-- Only the public row sequence and the field-dependent interpolation
-- weights enter the transposed gather.
def scatterRows (gs : List Gate) (n : Nat) (rs : List F) (u : F) (j : Extraction.Slot) : Form F :=
  Wiring.pull (fun t => ResidualSweep.column j t.2) (fun t => weight n u t.1)
    (rs.zip (Residual.active gs)) ⟨0,fun _ => 0⟩

def scatter (p : Plan) (n : Nat) (rs : List F) (u : F) (j : Extraction.Slot) : Form F :=
  scatterRows (Boundary.residuals p) n rs u j

def fixed (p : Plan) (i : Nat) := (p.slots[i]?.join).isSome

def query (cast : Nat → F) (p : Plan) (n : Nat) (rs : List F) (u : F) (j : Extraction.Slot) :=
  pullback p.slots.length (fixed p) (fun i => cast (p.slots[i]?.join.getD 0))
    (Boundary.definitions .affine p) (scatter p n rs u j)

theorem support (cast : Nat → F) (p : Plan) (n) (rs : List F) (u j i)
    (excluded : fixed p i ∨ i ∈ (Boundary.definitions .affine p).map Def.z) :
    (query cast p n rs u j).coeff i = 0 := by
  simp only [query,pullback,specialize]
  split
  · rfl
  · exact removed (Boundary.ordered .affine p) _ _ (excluded.resolve_left ‹_›)

private theorem scope (r : Fixed p) :
    ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length := by
  obtain ⟨b,fit⟩ := prepare_iff.mp r.ready
  rw [← b.width]
  exact fit.2

private theorem eval_query {q} (r : Fixed p) (e : Air.Encoding F q) (n) (rs : List F) (u j) :
    eval p.slots.length (e.cast ∘ values r.words) (query e.cast p n rs u j) =
      eval p.slots.length (e.cast ∘ values r.words) (scatter p n rs u j) := by
  have lit : ∀ i, fixed p i → e.cast (values r.words i) = e.cast (p.slots[i]?.join.getD 0) := by
    intro i hi
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hi
    rw [Scalar.constant (prepare_iff.mp r.ready).1 (Option.join_eq_some_iff.mp hx), hx]
    rfl
  have eq := (replay_iff (Boundary.ordered .affine p) (values r.words) _).mp
    ⟨fun _ _ => rfl,r.omitted⟩
  rw [query,pullback_eval (fixed := fixed p) e (Boundary.region p (scope r)) _ _ lit,← eq]

private theorem gather_weights (width n : Nat) (w : Nat → F) (u : F) (j : Extraction.Slot)
    (rs : List F) (table : F → Air.Row F) (rows : List (Air.Row Source)) (a : Form F)
    (scope : ∀ r ∈ rows, inScope width (ResidualSweep.column j r))
    (agree : rs.map table = rows.map (Wiring.gather w)) :
    eval width w (pull (fun t => ResidualSweep.column j t.2) (fun t => weight n u t.1)
      (rs.zip rows) a) =
      eval width w a + Opening.barycentric n (Extraction.column table j) rs u := by
  induction rs generalizing rows a with
  | nil => simp [pull,Opening.barycentric] <;> grind
  | cons x rs ih =>
    cases rows with
    | nil => simp at agree
    | cons r rows =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp scope
      obtain ⟨first,rest⟩ := List.cons.inj agree
      unfold pull at ih ⊢
      rw [List.zip_cons_cons,List.foldl_cons,ih _ _ tail rest,
        eval_step _ _ _ head,Opening.barycentric]
      simp only [weight]
      have here : Extraction.column table j x = Wiring.read w (ResidualSweep.column j r) := by
        cases j <;> simp [Extraction.column,first,ResidualSweep.column,gather]
      rw [here]
      grind

theorem eval_zero (width : Nat) (w : Nat → F) (a : Form F)
    (zero : ∀ i, a.coeff i = 0) : eval width w a = a.bias := by
  have gone (n : Nat) : dot w a.coeff n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [dot,ih,zero]; grind
  rw [eval,gone]; grind

-- Only the ordered rows, their scope and zero padding enter this step.
theorem scatter_expected {n width : Nat} (gs : List Gate) (w : Nat → F)
    (bound : ∀ g ∈ gs, ∀ i ∈ g.reads, i < width)
    {rs pad : List F} (count : rs.length = (Residual.active gs).length)
    (length : (rs ++ pad).length = n) (table : F → Air.Row F)
    (rows : (rs ++ pad).map table = (Residual.active gs).map (Wiring.gather w) ++
      List.replicate (n - (Residual.active gs).length) (Air.idle 0 0 0))
    (u : F) (j : Extraction.Slot) :
    eval width w (scatterRows gs n rs u j) =
      Extraction.expected n (rs ++ pad) table u j := by
  have room : n - (Residual.active gs).length = pad.length := by
    rw [List.length_append] at length
    omega
  rw [List.map_append,room] at rows
  obtain ⟨body,zeros⟩ := List.append_inj rows (by simp [count])
  have padding : pad.map (Extraction.column table j) = List.replicate pad.length 0 := by
    have h := congrArg (List.map fun r => Extraction.column (fun _ => r) j 0) zeros
    cases j <;> simpa [Extraction.column,List.map_map] using h
  have good (row) (hr : row ∈ Residual.active gs) :
      inScope width (ResidualSweep.column j row) := by
    obtain ⟨g,hg,lay⟩ := List.mem_filterMap.mp hr
    cases eq : ResidualSweep.column j row with
    | wire i =>
      exact bound g hg i (ResidualSweep.operand j lay eq)
    | _ => trivial
  rw [scatterRows,gather_weights _ _ _ _ _ _ table _ _ good body,
    eval_zero _ _ _ (fun _ => rfl),Extraction.expected,ResidualSweep.pad_zero _ _ _ _ _ padding]
  dsimp
  grind

theorem expected {q n} (r : Fixed p) (e : Air.Encoding F q)
    {rs pad : List F} (count : rs.length = (Residual.active (Boundary.residuals p)).length)
    (length : (rs ++ pad).length = n) (table : F → Air.Row F)
    (rows : (rs ++ pad).map table = Residual.table p (e.cast ∘ values r.words) n)
    (u : F) (j : Extraction.Slot) :
    eval p.slots.length (e.cast ∘ values r.words) (query e.cast p n rs u j) =
      Extraction.expected n (rs ++ pad) table u j := by
  rw [eval_query r]
  exact scatter_expected (Boundary.residuals p) _
    (fun g hg => scope r g ((Residual.covers (Boundary.partition .affine p) g).mpr (.inr hg)))
    count length table (by simpa only [Residual.table,List.length_map] using rows) u j

private theorem public_scatter (rows : List (Air.Row Source)) (rs : List F)
    (n : Nat) (u : F) (j : Extraction.Slot) (a : Form F)
    (independent : ∀ r ∈ rows, ∀ i, ResidualSweep.column j r ≠ .wire i)
    (zero : ∀ i, a.coeff i = 0) (i : Nat) :
    (pull (fun t => ResidualSweep.column j t.2) (fun t => weight n u t.1)
      (rs.zip rows) a).coeff i = 0 := by
  induction rows generalizing rs a with
  | nil => simpa [pull] using zero i
  | cons r rows ih =>
    cases rs with
    | nil => exact zero i
    | cons x rs =>
      obtain ⟨fixed,rest⟩ := List.forall_mem_cons.mp independent
      unfold pull at ih ⊢
      rw [List.zip_cons_cons,List.foldl_cons]
      apply ih rs _ rest
      intro k
      dsimp only
      cases h : ResidualSweep.column j r with
      | wire v => exact (fixed v h).elim
      | _ => exact zero k

theorem selector_for (gs : List Gate) (ds : List Def) (cast : Nat → F)
    (p : Plan) (n) (rs : List F) (u j)
    (isSelector : j = Extraction.Slot.add ∨ j = .mul) (i) :
    (pullback p.slots.length (fixed p) (fun k => cast (p.slots[k]?.join.getD 0))
      ds (scatterRows gs n rs u j)).coeff i = 0 := by
  have initial : ∀ k, (scatterRows gs n rs u j).coeff k = 0 := by
    apply public_scatter _ _ _ _ _ _ _ (fun _ => rfl)
    intro r hr k
    obtain ⟨g,_,lay⟩ := List.mem_filterMap.mp hr
    cases g <;> simp [layout] at lay
    all_goals subst r; rcases isSelector with rfl|rfl <;> simp [ResidualSweep.column,Extraction.column]
  have back_zero (params : Nat → F) (ds : List Def) :
      ∀ k, (reversePass params ds (scatterRows gs n rs u j)).coeff k = 0 := by
    unfold reversePass
    induction ds with
    | nil => exact initial
    | cons d ds ih =>
      intro k
      cases op : d.op <;> simp [back,op,step,bump,ih] <;> grind
  simp [pullback,specialize,back_zero]

theorem selector (cast : Nat → F) (p : Plan) (n) (rs : List F) (u j)
    (isSelector : j = Extraction.Slot.add ∨ j = .mul) (i) :
    (query cast p n rs u j).coeff i = 0 :=
  selector_for _ _ cast p n rs u j isSelector i

-- Only three scalar replies are private. The verifier computes the
-- affine bias of each data column and both selector sums itself.
structure Reply (F : Type) where
  x : F
  y : F
  z : F

def Reply.get (a : Reply F) : Extraction.Slot → F
  | .x => a.x
  | .y => a.y
  | .z => a.z
  | _ => 0

def request (cast : Nat → F) (p : Plan) (n : Nat) (rs : List F) (u : F)
    (j : Extraction.Slot) := coefficients cast p (query cast p n rs u j)

def claims (cast : Nat → F) (p : Plan) (n : Nat) (rs : List F) (u : F) (a : Reply F) :=
  fun j => (query cast p n rs u j).bias + a.get j

-- This relation specifies what the missing authentication must ensure.
-- It mentions only a public coefficient vector and the bytes of the
-- fixed record. In particular, it does not assume any trace consistency.
def Answers (r : Fixed p) (cast : Nat → F) (n : Nat) (rs : List F) (u : F) (a : Reply F) :=
  ∀ j ∈ [Extraction.Slot.x,.y,.z], a.get j = linear cast (request cast p n rs u j) r.bytes

-- Reference responses read the entire message. They evaluate the public
-- requests on the disclosed message, without hashing or sampling.
def direct (cast : Nat → F) (p : Plan) (n : Nat) (rs : List F) (u : F) (bs : Bytes) :
    Reply F :=
  let apply := fun j => linear cast (request cast p n rs u j) bs
  ⟨apply .x,apply .y,apply .z⟩

theorem direct_answers (r : Fixed p) (cast : Nat → F) (n rs u) :
    Answers r cast n rs u (direct cast p n rs u r.bytes) := by
  intro j h
  cases j <;> first | rfl | simp at h

theorem replies {q n} (r : Fixed p) (e : Air.Encoding F q)
    {rs pad : List F} (count : rs.length = (Residual.active (Boundary.residuals p)).length)
    (len : (rs ++ pad).length = n) (table : F → Air.Row F)
    (rows : (rs ++ pad).map table = Residual.table p (e.cast ∘ values r.words) n)
    {u a} (ok : Answers r e.cast n rs u a) :
    claims e.cast p n rs u a = Extraction.expected n (rs ++ pad) table u := by
  funext j
  rw [← expected r e count len table rows]
  by_cases flag : j = .add ∨ j = .mul
  · rw [eval_zero _ _ _ (selector e.cast p n rs u j flag)]
    rcases flag with rfl|rfl <;> simp [claims,Reply.get] <;> grind
  · have data : j ∈ [Extraction.Slot.x,.y,.z] := by cases j <;> simp_all
    rw [claims,ok _ data,request,bytes_dot]
    rfl

-- One prior record fixes the inputs across all characteristics. The
-- committed evaluation oracle t is fixed across all outside points.
-- Replies depend on the field, layout, domain and challenge.
def Frequent (K : Type) [Lean.Grind.Field K] (r : Fixed p) (q : Nat) :=
  ∃ (e : Air.Encoding K q) (n : Nat) (rs pad pairs us : List K)
      (t : K → Air.Row K) (reply : K → Reply K),
    (2:K) ≠ 0 ∧ rs.length = (Residual.active (Boundary.residuals p)).length ∧
    Extraction.Roots n (rs ++ pad) ∧ pairs.length = 2*n ∧
    Extraction.Domain n (Combined.domain pairs) ∧
    us.Nodup ∧ n ≤ us.length ∧
    (∀ u ∈ us, u^n ≠ 1 ∧ ∀ x ∈ Combined.domain pairs, x ≠ u) ∧
    ∀ u ∈ us, Answers r e.cast n rs u (reply u) ∧
      SampledTrace.Heavy n pairs t u (claims e.cast p n rs u (reply u))

def FrequentAt (r : Fixed p) (q : Nat) :=
  ∃ (K : Type) (field : Lean.Grind.Field K), @Frequent _ K field r q

-- Construct the linked column and its prescribed order. The oracle
-- premises above do not supply either, or the result of any ring check.
theorem linked {r : Fixed p} {q} (pass : FrequentAt r q) :
    SampledTrace.FrequentAt (Boundary.residuals p) (values r.words) q := by
  obtain ⟨K,field,e,n,rs,pad,pairs,us,t,reply,odd,count,roots,arity,domain,
    unique,many,away,heavy⟩ := pass
  let v := values r.words
  let f := fun i => v i % q
  let rows := Residual.table p (e.cast ∘ v) n
  have fits : (Residual.active (Boundary.residuals p)).length ≤ n := by
    rw [← count,← roots.length,List.length_append]
    omega
  obtain ⟨table,order⟩ := ForwardSweep.prescribe (rows := rows) roots.distinct
    (roots.length.trans (Residual.table_size fits (e.cast ∘ v)).symm)
  refine ⟨K,field,e,f,List.replicate (n-rs.length) (Air.idle 0 0 0),
    n,rs ++ pad,pairs,us,table,t,odd,fun _ _ _ _ => rfl,?_,?_,?_,
    roots,arity,domain,unique,many,away,?_⟩
  · intro g hg
    exact r.comparisons g ((Residual.covers (Boundary.partition .affine p) g).mpr (.inr hg))
  · have same : e.cast ∘ f = e.cast ∘ v :=
      funext fun _ => (e.eq _ _).mpr (Nat.mod_mod _ _)
    rw [same,count,order]
    simp only [rows,Residual.table,List.length_map]
    rw [Residual.active,Wiring.layout_agrees]
  · intro row h
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact ⟨rfl,rfl⟩
  · intro u hu
    obtain ⟨auth,checked⟩ := heavy u hu
    rw [← replies r e count roots.length table order auth]
    exact checked

theorem accepted {r : Fixed p} {qs}
    (distinct : List.Nodup qs) (cert : ∀ q ∈ qs, Candidates.Certified q)
    (passes : ∀ q ∈ qs, FrequentAt r q)
    (many : (Bridge.bits p.width (Boundary.residuals p) - 1) / 253 < qs.length) :
    check p r.inputs = true := by
  obtain ⟨sep,large⟩ := Candidates.bounds distinct cert
  exact Residual.frequent r.ready r.omitted sep large (fun q h => linked (passes q h)) many

-- Signed bias belongs to the original integer encoding. It is unrelated
-- to the public field bias from substituting literals in a query. Only
-- the original slots, never the wider scratch, are decoded as signed.
theorem signed {s : SignedPlan.Plan} (wf : s.WellFormed) {r : Fixed (SignedPlan.ring s)} {qs}
    (distinct : List.Nodup qs) (cert : ∀ q ∈ qs, Candidates.Certified q)
    (passes : ∀ q ∈ qs, FrequentAt r q)
    (many : (Bridge.bits (SignedPlan.ring s).width (Boundary.residuals (SignedPlan.ring s)) - 1)
      / 253 < qs.length) :
    ∃ xs, Binds s.slots (r.inputs.take (s.slots.count none)) xs ∧
      (∀ x ∈ xs, Signed.Fits s.k (Signed.decode s.k x) ∧ Signed.encode s.k (Signed.decode s.k x) = x) ∧
      ∀ g ∈ s.gates, SignedPlan.holds (Signed.decode s.k ∘ values xs) g :=
  SignedPlan.accepted wf (accepted distinct cert passes many)

-- An actual disclosed opening gives a reference implementation.
-- This fold assembles preimage bytes for the model, not a hash state.
def collect (k : Nat) (digest nonce : Bytes) (matchesPin : Bytes → Bool) :
    ForwardSweep.Digest Bytes :=
  ⟨message k digest nonce [],fun acc x => acc ++ limbBytes k x,matchesPin⟩

theorem collected (k : Nat) (digest nonce : Bytes) (pin : Bytes → Bool)
    (xs : List Nat) :
    xs.foldl (collect k digest nonce pin).absorb (collect k digest nonce pin).initial =
      message k digest nonce xs := by
  have go (ys : List Nat) (acc : Bytes) :
      ys.foldl (fun a x => a ++ limbBytes k x) acc = acc ++ cells k ys := by
    induction ys generalizing acc with
    | nil => simp [cells]
    | cons y ys ih => rw [List.foldl_cons,ih]; simp [cells]
  simp [collect,go,message,cells]

def Bounded.fixed (r : Bounded p) (valid : check p r.inputs = true) : Fixed p :=
  ⟨r,((Residual.check_iff .affine r.ready).mp valid).1,by
    obtain ⟨_,b,_,all⟩ := check_iff.mp valid
    rw [b.unique (prepare_iff.mp r.ready).1] at all
    intro g hg
    have it := all g hg
    cases g <;> first | trivial | exact it⟩

-- A successful pin comparison on a disclosed compact record identifies
-- one matching preimage after replay. It does not supply a prior record
-- for other challenges. In this direction every integer gate was checked.
theorem disclosed {q k n} (e : Air.Encoding F q) {digest nonce : Bytes} (pin : Bytes → Bool)
    (hashSize : digest.length = 32) (nonceSize : nonce.length = 32)
    (width : p.width = 16*k) {exactSlots field data}
    (exactOk : ExactSweep.validate p exactSlots = true)
    (fieldOk : SlotSweep.check p field = true)
    {rs pad : List F} (count : rs.length = (Residual.active (Boundary.residuals p)).length)
    (roots : Extraction.Roots n (rs ++ pad)) {u : F} (away : u^n ≠ 1)
    {log result} (ok : ForwardSweep.openings .residual p exactSlots field data
      e.cast (collect k digest nonce pin) n u rs = some (log,result)) :
    ∃ r : Fixed p, r.planHash = digest ∧ r.nonce = nonce ∧ pin r.bytes ∧
      Boundary.reconstruct p data = some r.inputs ∧ check p r.inputs = true ∧
      log.Nodup ∧ (∀ i, i ∈ log ↔ ExactSweep.used (Boundary.residuals p) i) ∧
      claims e.cast p n rs u (direct e.cast p n rs u r.bytes) = result := by
  obtain ⟨inputs,xs,decoded,ready,valid,pinned,unique,used,opening⟩ :=
    ForwardSweep.streamed_opening e _ exactOk fieldOk count roots away ok
  let record : Bounded p := ⟨inputs,xs,k,digest,nonce,hashSize,nonceSize,width,ready⟩
  let r := record.fixed valid
  rw [collected] at pinned
  refine ⟨r,rfl,rfl,pinned,decoded,valid,unique,used,?_⟩
  let rows := Residual.table p (e.cast ∘ values xs) n
  have space : (Residual.active (Boundary.residuals p)).length ≤ n := by
    rw [← count,← roots.length,List.length_append]
    omega
  obtain ⟨table,order⟩ := ForwardSweep.prescribe (rows := rows) roots.distinct
    (roots.length.trans (Residual.table_size space (e.cast ∘ values xs)).symm)
  rw [replies r e count roots.length table order (direct_answers r e.cast n rs u)]
  exact (opening table (by
    have eq : n - (Residual.active (Boundary.residuals p)).length = pad.length := by
      rw [← roots.length,List.length_append]; omega
    rw [order]
    simp only [rows,Residual.table,List.length_map,eq]
    rfl)).1.symm

-- Rational controls for the request arithmetic. The active rows are
-- a private product and an equality. The shared term 3*x occurs twice
-- in a sum, followed by a public offset. The wire x crosses a byte.
private def control : Plan :=
  ⟨16,[none,some 3,none,none,none,none],
   [.mul 1 0 2,.add 2 2 3,.add 3 1 4,.mul 4 0 5,.eq 5 4]⟩

private def sample (xs : List Nat) (u : Rat) :=
  let bs := message 1 (List.replicate 32 19) (List.replicate 32 47) xs
  let cast := fun x : Nat => (x : Rat)
  let ans := direct cast control 2 [1,-1] u bs
  Extraction.slots.map (claims cast control 2 [1,-1] u ans)

-- A wrong product still defines a column query. Exact comparison with
-- the response alone does not establish a ring gate.
#guard !check control [257,771,1542,1545,13]
#guard sample [257,3,771,1542,1545,13] 3 == [3077,514,-1519,-1,2]
#guard sample [257,3,771,1542,1545,13] (-3) == [-1519,-257,3077,2,-1]

-- Without checking the omitted equations, these two different records
-- yield the same responses. Changing the nonlinear cut does not.
#guard check control [1,3,6,9,9] && !check control [1,4,6,9,9]
#guard sample [1,3,3,6,9,9] 3 == sample [1,3,4,6,9,9] 3 &&
  sample [1,3,3,6,9,9] 3 != sample [1,3,3,6,9,8] 3

-- Compute an independent gather on the lowered signed product
-- (-2) * 1 = -2. The unsigned codes use bias 128. The 16-bit
-- intermediate slots include the public correction term and guards.
#guard Id.run do
  let s : SignedPlan.Plan := ⟨8,[none,none,none],[.mul 0 1 2]⟩
  let some mid := SignedPlan.expand s [126,129,126] | return false
  let some full := Compare.expand (SignedPlan.compile s) mid | return false
  let p := SignedPlan.ring s
  let some words := prepare p full | return false
  let cast := fun x : Nat => (x : Rat)
  let rows := (Boundary.residuals p).filterMap (Air.lower (cast ∘ values words))
  let n := rows.length.nextPowerOfTwo
  let rs := (List.range rows.length).map fun i : Nat => (i+1 : Rat)
  let bs := message 1 (List.replicate 32 11) (List.replicate 32 99) words
  let z : Rat := -2
  let reply := direct cast p n rs z bs
  for j in Extraction.slots do
    let sum := (rs.zip rows).foldl (fun x (t,row) =>
      x + weight n z t * Extraction.column (fun _ => row) j 0) 0
    if sum != claims cast p n rs z reply j then return false
  return true

#print axioms Bounded.unique
#print axioms size
#print axioms bytes_dot
#print axioms support
#print axioms scatter_expected
#print axioms expected
#print axioms selector_for
#print axioms selector
#print axioms direct_answers
#print axioms replies
#print axioms linked
#print axioms accepted
#print axioms signed
#print axioms disclosed
end No.WireOpening

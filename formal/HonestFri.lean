import BatchBytes
import Streaming

/- Completeness of the native FRI byte verifier. First construct the
   low-degree composition and its honest sequence of polynomials. Then
   serialize their evaluation oracles in the receiver's batch order. -/
namespace No.HonestFri
open Polynomial Composition Extraction Sampling CheckedPaths Encoding BatchBytes

variable {F : Type} [Lean.Grind.Field F]

-- Divide out the same distinct trace roots from the numerator and
-- from X^n-1. Only polynomial functions are required.
theorem factor {n : Nat} {v : F → F} {rs : List F} (deg : Degree n v)
    (sep : rs.Nodup) (zero : ∀ x ∈ rs, v x = 0) :
    ∃ p, Degree (n-rs.length) p ∧ ∀ x, v x = Streaming.factors rs x * p x := by
  induction rs generalizing n v with
  | nil => exact ⟨_,deg,by intro; rw [Streaming.factors]; grind⟩
  | cons a rs ih =>
    obtain ⟨p,hp,split⟩ := deg.split a
    obtain ⟨fresh,sep⟩ := List.nodup_cons.mp sep
    obtain ⟨atA,rest⟩ := List.forall_mem_cons.mp zero
    have zeros : ∀ x ∈ rs, p x = 0 := by
      intro x hx
      have ne : x ≠ a := by intro eq; subst x; contradiction
      have := rest x hx
      have := split x
      grind
    obtain ⟨q,hq,eq⟩ := ih hp sep zeros
    rw [List.length_cons,Nat.add_comm,← Nat.sub_sub]
    exact ⟨q,hq,by intro x; rw [split,atA,eq,Streaming.factors]; grind⟩

variable {n : Nat} {rs xs : List F} {a : F → Air.Row F} {u : F}

-- Divide any bounded numerator vanishing on the trace subgroup.
-- The same argument covers both the native and early table equations.
theorem divide {d : Nat} {v : F → F} (deg : Degree d v) (roots : Roots n rs)
    (zero : ∀ x ∈ rs, v x = 0) (dom : Domain n xs) :
    Fits xs (d-n) (fun x => v x / (x^n-1)) := by
  obtain ⟨p,hp,num⟩ := factor deg roots.distinct zero
  obtain ⟨r,hr,den⟩ := factor ((power n).sub (const n (1 : F))) roots.distinct
    (fun x hx => by rw [roots.roots x hx]; grind)
  rw [roots.length] at hp hr
  rw [Nat.sub_self] at hr
  cases hr with
  | constant c =>
    refine ⟨_,hp.scale (1/c),?_⟩
    intro x hx
    have ne := dom.coset x hx
    dsimp only
    rw [num]
    have := den x
    grind

theorem quotient_degree (deg : Air.TraceDegree a n) (roots : Roots n rs)
    (valid : Air.Valid (rs.map a)) (dom : Domain n xs) :
    Fits xs (2*n-1) (quotient n a) := by
  obtain ⟨p,hp,eq⟩ := divide (Air.numerator_degree deg) roots
    (fun x hx => valid _ (List.mem_map.mpr ⟨x,hx,rfl⟩)) dom
  exact ⟨p,hp.weaken (by omega),eq⟩

def claims (a : F → Air.Row F) (u : F) := fun j => column a j u

theorem parts_degree (deg : Air.TraceDegree a n) (dom : Domain n xs)
    (outside : ∀ x ∈ xs, x ≠ u) (j : Slot) :
    ∀ v ∈ parts n u a (claims a u) j, Fits xs (2*n-1) v := by
  have low : Degree (n-1) (column a j) := by
    cases j
    · exact deg.x
    · exact deg.y
    · exact deg.z
    · exact deg.add
    · exact deg.mul
  simp only [parts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨⟨_,low.weaken (by omega),fun _ _ => rfl⟩,
    ⟨_,((power n).mul low).weaken (by have := dom.size; omega),fun _ _ => rfl⟩,?_⟩
  obtain ⟨p,hp,eq⟩ := low.split u
  refine ⟨p,hp.weaken (by omega),?_⟩
  intro x hx
  rw [claims,eq]
  have := outside x hx
  grind

theorem mix_degree {d : Nat} {base : F → F} {ws : List (Batch.Col F × F)}
    (first : Fits xs d base) (rest : ∀ v ∈ ws.map Prod.fst, Fits xs d v) :
    Fits xs d (Batch.sum base ws) := by
  induction ws generalizing base with
  | nil => exact first
  | cons pair ws ih =>
    rw [List.map_cons,List.forall_mem_cons] at rest
    obtain ⟨p,hp,onDomain⟩ := rest.1
    exact ih (first.add ⟨_,hp.scale pair.2,fun x hx => by rw [onDomain x hx]⟩) rest.2

theorem composition (deg : Air.TraceDegree a n) (roots : Roots n rs)
    (valid : Air.Valid (rs.map a)) (dom : Domain n xs) (outside : ∀ x ∈ xs, x ≠ u)
    {ws : List (Batch.Col F × F)} (cols : ws.map Prod.fst = components n u a (claims a u)) :
    Fits xs (2*n-1) (Batch.sum (quotient n a) ws) := by
  apply mix_degree (quotient_degree deg roots valid dom)
  intro v hv
  rw [cols] at hv
  obtain ⟨j,_,part⟩ := List.mem_flatMap.mp hv
  exact parts_degree deg dom outside j v part

def betas : Transcript F → List F
  | .constant _ => []
  | .step _ beta t => beta :: betas t

theorem chain {v : F → F} {bs} (rounds : Fri.Rounds v bs) :
    ∃ t, values t = v ∧ betas t = bs ∧ ∀ x, x ≠ 0 → accepts t x := by
  induction rounds with
  | last c => exact ⟨.constant c,rfl,rfl,fun _ _ => trivial⟩
  | @next p q b bs fold _ ih =>
    obtain ⟨t,rfl,rfl,all⟩ := ih
    exact ⟨.step p b t,rfl,rfl,fun x nx => ⟨fold x nx,all (x*x) (by grind)⟩⟩

variable {g s : F} {ws : List (Batch.Col F × F)}

-- The fold equations hold everywhere off zero. The initial polynomial
-- only needs to equal the rational composition on the extension domain.
def Honest (a : F → Air.Row F) (n : Nat) (ws : List (Batch.Col F × F)) (xs : List F)
    (t : Transcript F) :=
  (∀ x ∈ xs, values t x = Batch.sum (quotient n a) ws x) ∧ ∀ x, x ≠ 0 → accepts t x

theorem transcript (odd : (2 : F) ≠ 0) (deg : Air.TraceDegree a n) (roots : Roots n rs)
    (valid : Air.Valid (rs.map a)) (dom : Domain n xs) (outside : ∀ x ∈ xs, x ≠ u)
    (cols : ws.map Prod.fst = components n u a (claims a u)) (bs : List F)
    (rate : 2^bs.length = 2*n) :
    ∃ t, betas t = bs ∧ Honest a n ws xs t := by
  obtain ⟨p,hp,same⟩ := composition deg roots valid dom outside cols
  obtain ⟨t,rfl,rfl,all⟩ := chain (Fri.complete odd bs (by rw [rate]; exact hp))
  exact ⟨t,rfl,same,all⟩

open Merkle.Batch

-- Only require the prescribed output size for hashes on real inputs.
structure Sized {A : Type} (h : Digests A Bytes) : Prop where
  leaf : ∀ i x, (h.leaf (i,x)).length = 32
  node : ∀ x y : Bytes, x.length = 32 → y.length = 32 → (h.node x y).length = 32

variable {A : Type}

private theorem width {h : Digests A Bytes} (size : Sized h) (row : Nat → A)
    (start k : Nat) : (Merkle.root h (segment row start k)).length = 32 := by
  induction k generalizing start with
  | zero => exact size.leaf _ _
  | succ _ ih => exact size.node _ _ (ih _) (ih _)

def root (h : Digests A Bytes) (row : Nat → A) (k : Nat) :=
  Merkle.root h (segment row 0 k)

-- The closed form of Merkle.Batch.produce is independent of cache depth.
def packetFor (h : Digests A Bytes) (row : Nat → A) (k : Nat) (ids : List Nat) :
    Packet A Bytes :=
  ⟨root h row k,(ordered ids).map row,
    (route 0 k (ordered ids)).map fun p => atNode h row p.1 p.2⟩

def opened (h : Digests A Bytes) (row : Nat → A) (k : Nat) (ids : List Nat) :
    BatchBytes.Batch A :=
  let p := packetFor h row k ids
  ⟨p.rows,p.path⟩

def payload (emit : A → Bytes) (p : BatchBytes.Batch A) :=
  p.rows.flatMap emit ++ p.path.flatten

theorem decode_batch {h : Digests A Bytes} (size : Sized h) {read : Reader A}
    {emit : A → Bytes} (cell : ∀ x, RoundTrip read emit x)
    (row : Nat → A) (k : Nat) (ids : List Nat) :
    RoundTrip (readBatch read k ids) (payload emit) (opened h row k ids) := by
  intro tail
  have path : ∀ x ∈ (packetFor h row k ids).path, x.length = 32 := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact width size row _ _
  simpa only [encode,List.flatMap_id] using
    batch_roundtrip (read := read) (emit := emit) (height := k) (ids := ids)
      (packetFor h row k ids) (by simp [packetFor]) (by simp [packetFor])
      (fun x _ => cell x) path tail

theorem recovers {h : Digests A Bytes} {ids k} (row : Nat → A)
    (range : InRange k ids) (live : ∃ i, i ∈ ids) :
    (opened h row k ids).root h k ids = some (root h row k) := by
  have sent : produce h row k 2 ids = some (packetFor h row k ids) := packet h row _ _ range
  have ok := recover_prefix h row range live sent []
  rw [List.append_nil] at ok
  simp only [BatchBytes.Batch.root,opened,ok,Option.bind_eq_bind,Option.bind_some]
  rfl

private theorem matches_map (row : Nat → A) (ks : List Nat) :
    Matches ks (ks.zip (ks.map row)) row := by
  induction ks with
  | nil => intro i h; contradiction
  | cons k ks ih =>
    intro i hi
    by_cases eq : i = k
    · simp [eq]
    · have ne : (i == k) = false := by simp [eq]
      simpa [List.lookup,ne] using ih i (by simpa [eq] using hi)

theorem indexed {h : Digests A Bytes} {k ids} {row : Nat → A} :
    Matches ids ((opened h row k ids).index ids) row :=
  fun i hi => matches_map row (ordered ids) i (mem_ordered.mpr hi)

-- Both the table and the initial scalar oracle have 2^(r+1) leaves
-- for r folds. The proof omits the two public roots.
structure Hashes (F : Type) where
  scalar : Nat → Digests F Bytes
  trace : Digests (Air.Row F) Bytes
  wrap : Bytes → Bytes

def atIndex (g s : F) (v : F → A) (i : Nat) := v (s*g^i)

def commitment (h : Hashes F) (g s : F) (t : Transcript F) :=
  let k := (betas t).length+1
  root (h.scalar k) (atIndex g s (values t)) k

def statement (h : Hashes F) (g s : F) (a : F → Air.Row F) (t : Transcript F) :
    Commitments F where
  initial := commitment h g s t
  table := h.wrap (root h.trace (atIndex g s a) ((betas t).length+1))
  scalar := h.scalar
  trace := h.trace
  wrap := h.wrap

def roots (h : Hashes F) (g s : F) : Transcript F → List Bytes
  | .constant _ => []
  | .step v b t => commitment h g s (.step v b t) :: roots h (g*g) (s*s) t

def terminal : Transcript F → F
  | .constant c => c
  | .step _ _ t => terminal t

def scalar (h : Hashes F) (ids : List Nat) (g s : F) : Transcript F → Layers F
  | .constant c => .last c
  | .step v b t =>
    let k := (betas t).length+1
    let p := opened (h.scalar (k+1)) (atIndex g s v) (k+1) (paired k ids)
    .step (commitment h g s (.step v b t)) b p (scalar h ids (g*g) (s*s) t)

def batches (emit : F → Bytes) : Layers F → Bytes
  | .last _ => []
  | .step _ _ p tail => payload emit p ++ batches emit tail

def make (h : Hashes F) (ids : List Nat) (g s u : F) (a : F → Air.Row F) (t : Transcript F) :
    Proof F :=
  let k := (betas t).length
  ⟨a u,scalar h ids g s t,opened h.trace (atIndex g s a) (k+1) (paired k ids)⟩

def write (emit : F → Bytes) (h : Hashes F) (ids : List Nat) (g s u : F)
    (a : F → Air.Row F) (t : Transcript F) : Bytes :=
  let p := make h ids g s u a t
  rowBytes emit p.claim ++ (roots h g s t).tail.flatten ++ emit (terminal t) ++
    batches emit p.layers ++ payload (rowBytes emit) p.table

variable {h : Hashes F} {ids : List Nat} {t : Transcript F}

theorem dimensions (h : Hashes F) (ids : List Nat) (g s : F) (t : Transcript F) :
    (scalar h ids g s t).rounds = (betas t).length ∧
    depth ((scalar h ids g s t).openings ids) = (betas t).length ∧
    (roots h g s t).length = (betas t).length := by
  induction t generalizing g s with
  | constant => exact ⟨rfl,rfl,rfl⟩
  | step _ _ _ ih =>
    obtain ⟨a,b,c⟩ := ih (g*g) (s*s)
    simp only [scalar,Layers.rounds,betas,List.length_cons,Layers.openings,depth,roots,a,b,c]
    simp

theorem pair_live (k : Nat) (live : ∃ i, i ∈ ids) : ∃ i, i ∈ paired k ids := by
  obtain ⟨i,hi⟩ := live
  exact ⟨i%2^k,List.mem_flatMap.mpr ⟨i,hi,by simp⟩⟩

theorem authenticated (h : Hashes F) (g s : F) (t : Transcript F)
    (live : ∃ i, i ∈ ids) :
    (scalar h ids g s t).authenticate h.scalar ids = true ∧
    Auth ids g s t ((scalar h ids g s t).openings ids) := by
  induction t generalizing g s with
  | constant => exact ⟨rfl,.last⟩
  | step v b t ih =>
    obtain ⟨len,dep,_⟩ := dimensions h ids (g*g) (s*s) t
    obtain ⟨checked,auth⟩ := ih (g*g) (s*s)
    simp only [scalar,Layers.authenticate,Layers.openings,len,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨recovers _ (paired_range _ _) (pair_live _ live),checked⟩,.step ?_ auth⟩
    rw [dep]
    exact indexed

theorem later_roots (size : ∀ k, Sized (h.scalar k)) (g s : F) (t : Transcript F) :
    ∀ x ∈ roots h g s t, x.length = 32 := by
  induction t generalizing g s with
  | constant => simp [roots]
  | step _ _ _ ih =>
    rw [roots,List.forall_mem_cons]
    exact ⟨width (size _) _ _ _,ih _ _⟩

private theorem blocks {xs : List Bytes} (sizes : ∀ x ∈ xs, x.length = 32) (tail : Bytes) :
    many block xs.length (xs.flatten ++ tail) = some (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp sizes
    have read (b : Bytes) : block (x ++ b) = some (x,b) := block_iff.mpr ⟨here,rfl⟩
    simp [many,read,ih rest]

variable {q : Nat} {cast : Nat → F} {emit : F → Bytes}

theorem read_layers (size : ∀ k, Sized (h.scalar k))
    (cell : ∀ x, RoundTrip (readCell q cast) emit x) (g s : F) (t : Transcript F)
    (ids : List Nat) (tail : Bytes) :
    readLayers (readCell q cast) ids (terminal t) ((roots h g s t).zip (betas t))
      (batches emit (scalar h ids g s t) ++ tail) = some (scalar h ids g s t,tail) := by
  induction t generalizing g s with
  | constant => rfl
  | step v b t ih =>
    have len := (dimensions h ids (g*g) (s*s) t).2.2
    simp [roots,betas,terminal,scalar,batches,readLayers,len,decode_batch (size _) cell _ _ _ _,ih]

-- An enclosing proof can append another batch. The reader leaves
-- its bytes untouched, including when query addresses are repeated.
theorem read_write (size : ∀ k, Sized (h.scalar k)) (trace : Sized h.trace)
    (cell : ∀ x, RoundTrip (readCell q cast) emit x)
    (nonempty : betas t ≠ []) (ids : List Nat) (g s u : F) (a : F → Air.Row F) (tail : Bytes) :
    proof q cast (commitment h g s t) (betas t) ids (write emit h ids g s u a t ++ tail) =
      some (make h ids g s u a t,tail) := by
  have full : commitment h g s t :: (roots h g s t).tail = roots h g s t := by
    cases t with
    | constant => exact absurd rfl nonempty
    | step => rfl
  have rootsRead (b : Bytes) :
      many block ((betas t).length-1) ((roots h g s t).tail.flatten ++ b) =
        some ((roots h g s t).tail,b) := by
    have lengths : ∀ x ∈ (roots h g s t).tail, x.length = 32 :=
      fun x hx => later_roots size _ _ _ x (List.mem_of_mem_tail hx)
    simpa only [List.length_tail,(dimensions h ids g s t).2.2] using blocks lengths b
  have rows := row_roundtrip cell
  have last := decode_batch trace rows (atIndex g s a) ((betas t).length+1)
    (paired (betas t).length ids) tail
  simp only [proof,write,make,guard,List.append_assoc,
    rows _ _,rootsRead,cell _ _,full,read_layers size cell,last,Option.bind_eq_bind,
    Option.bind_some]
  simp [nonempty]

-- The final batch ends exactly at EOF. In particular the closing table
-- uses the first round's paired indices again, even for repeated draws.
theorem roundtrip (size : ∀ k, Sized (h.scalar k)) (trace : Sized h.trace)
    (cell : ∀ x, RoundTrip (readCell q cast) emit x)
    (nonempty : betas t ≠ []) (ids : List Nat) (g s u : F) (a : F → Air.Row F) :
    exactRead (proof q cast (commitment h g s t) (betas t) ids) (write emit h ids g s u a t) =
      some (make h ids g s u a t) := by
  apply exact_iff.mpr
  simpa only [List.append_nil] using read_write size trace cell nonempty ids g s u a []

variable [DecidableEq F]

-- The same honest transcript works for every list of masked draws.
-- Draws may occur repeatedly and in any order.
theorem accepted (size : ∀ k, Sized (h.scalar k)) (trace : Sized h.trace)
    (cell : ∀ x, RoundTrip (readCell q cast) emit x)
    (dom : Domain n (Combined.domain (Coset.points (2*n) g s))) (cert : g^(2*n) = -1)
    (cols : ws.map Prod.fst = components n u a (claims a u))
    (honest : Honest a n ws (Combined.domain (Coset.points (2*n) g s)) t)
    (rate : 2^(betas t).length = 2*n)
    (live : ∃ i, i ∈ ids) (masked : ∀ i ∈ ids, i < 2*n) :
    verify q cast (statement h g s a t) (betas t) ids g s n u (ws.map Prod.snd)
      (write emit h ids g s u a t) = true := by
  have nonempty : betas t ≠ [] := by
    intro empty
    simp [empty] at rate
    omega
  have parsed := roundtrip size trace cell nonempty ids g s u a
  obtain ⟨len,dep,_⟩ := dimensions h ids g s t
  obtain ⟨ok,auth⟩ := authenticated h g s t live
  have read : (make h ids g s u a t).raw (statement h g s a t) ids =
      some (root h.trace (atIndex g s a) ((betas t).length+1)) := by
    simp only [Proof.raw,make,len,statement]
    exact recovers _ (paired_range _ _) (pair_live _ live)
  have claimsEq : (make h ids g s u a t).claimAt = claims a u := by
    funext j
    cases j <;> rfl
  unfold verify
  rw [show (statement h g s a t).initial = commitment h g s t from rfl,parsed]
  simp only [read,Option.map_some,Bool.and_eq_true,decide_eq_true_eq,claimsEq]
  refine ⟨⟨ok,rfl⟩,?_⟩
  simp only [make,len]
  have rate' : bound t + 1 = 2*n := by rw [auth.rate,dep,rate]
  apply (check_iff auth _ rate' cert masked cols).mpr
  · intro i hi
    have pos : s*g^i ∈ Coset.points (2*n) g s :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr (masked i hi),rfl⟩
    have left := List.mem_append_left ((Coset.points (2*n) g s).map (fun x => -x)) pos
    have right : -(s*g^i) ∈ Combined.domain (Coset.points (2*n) g s) :=
      List.mem_append_right _ (List.mem_map.mpr ⟨_,pos,rfl⟩)
    exact ⟨honest.2 _ (dom.nonzero _ left),honest.1 _ left,honest.1 _ right⟩
  · rw [dep]
    exact indexed

-- Specialize to the radix-two, rate-four extension. The five columns
-- agree with valid rows at the trace roots generated by g^4. The output
-- transcript (hence every commitment) is fixed before the 512 draws.
theorem complete {k : Nat} (rows : n = 2*2^k) (odd : (2 : F) ≠ 0)
    (cert : g^(2*n) = -1) (shift : s ≠ 0) (disjoint : s^(4*n) ≠ 1)
    (deg : Air.TraceDegree a n) (valid : Air.Valid ((Coset.points n (g^4) 1).map a))
    (outside : ∀ x ∈ Combined.domain (Coset.points (2*n) g s), x ≠ u)
    (size : ∀ j, Sized (h.scalar j)) (trace : Sized h.trace)
    (repr : F → Nat) (fit : q ≤ 256^32) (small : ∀ x, repr x < q)
    (inverse : ∀ x, cast (repr x) = x)
    (weights bs : List F) (count : weights.length = 15) (rate : 2^bs.length = 2*n) :
    let terms := (components n u a (claims a u)).zip weights
    ∃ t, betas t = bs ∧ Honest a n terms (Combined.domain (Coset.points (2*n) g s)) t ∧
      ∀ words : List Word32, words.length = 512 →
        let ids := picked bs.length words
        verify q cast (statement h g s a t) bs ids g s n u weights
          (write (fun x => little 32 (repr x)) h ids g s u a t) = true := by
  have width : 2^(k+2) = 2*n := by rw [Nat.pow_succ,Nat.pow_succ]; omega
  have root : (g^4)^(2^k) = -1 := by
    rw [Coset.power_power,show 4*2^k = 2*n by omega,cert]
  have rs : Roots n (Coset.points n (g^4) 1) := by
    rw [rows]
    exact Coset.trace_roots odd root
  have dom : Domain n (Combined.domain (Coset.points (2*n) g s)) := by
    have ext := Coset.extension odd (show g^(2^(k+2)) = -1 by rw [width,cert]) shift
      (by rw [width,show 2*(2*n) = 4*n by omega]; exact disjoint)
    rw [width,← rows] at ext
    exact ext
  let terms := (components n u a (claims a u)).zip weights
  have length : (components n u a (claims a u)).length = weights.length := by rw [count]; rfl
  have cols : terms.map Prod.fst = components n u a (claims a u) :=
    List.map_fst_zip (Nat.le_of_eq length)
  have snd : terms.map Prod.snd = weights := List.map_snd_zip (Nat.le_of_eq length.symm)
  obtain ⟨t,rfl,all⟩ := transcript odd deg rs valid dom outside cols bs rate
  refine ⟨t,rfl,all,?_⟩
  intro words len
  have live : ∃ i, i ∈ picked (betas t).length words := by
    cases words with
    | nil => contradiction
    | cons x xs => exact ⟨_,List.mem_map.mpr ⟨x,List.mem_cons_self,rfl⟩⟩
  have masked : ∀ i ∈ picked (betas t).length words, i < 2*n := by
    rw [← rate]
    exact picked_lt _ _
  have ok := accepted size trace (fun x => cell_roundtrip fit (small x) (inverse x))
    dom cert cols all rate live masked
  rw [snd] at ok
  exact ok

#print axioms divide
#print axioms quotient_degree
#print axioms composition
#print axioms transcript
#print axioms roundtrip
#print axioms accepted
#print axioms complete
end No.HonestFri

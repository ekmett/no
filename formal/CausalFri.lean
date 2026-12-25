import HonestFri
import NativeFri

/- The honest prover commits the current layer before asking for its
   challenge. Branches of the strategy are indexed by that challenge,
   with the same current polynomial for every possible response. -/
namespace No.CausalFri
open Encoding Polynomial HonestFri PrimeField
variable {F : Type} [Lean.Grind.Field F]

inductive Strategy (F : Type) [Lean.Grind.Field F] : Nat → (F → F) → Type where
  | last (c : F) : Strategy F 0 (fun _ => c)
  | step {r : Nat} (v : F → F) (next : F → F → F)
      (fold : ∀ b x, x ≠ 0 → Fri.pair b x (v x) (v (-x)) = next b (x*x))
      (more : ∀ b, Strategy F r (next b)) : Strategy F (r+1) v

private theorem strategy (odd : (2 : F) ≠ 0) {r : Nat} {v : F → F}
    (deg : Degree (2^r-1) v) : Nonempty (Strategy F r v) := by
  induction r generalizing v with
  | zero => cases deg; exact ⟨.last _⟩
  | succ r ih =>
    have pos := Nat.two_pow_pos r
    rw [Nat.pow_succ,show 2^r*2-1 = 2*(2^r-1)+1 by omega] at deg
    have divide := Fri.honest_fold odd deg
    exact ⟨.step v (fun b => (divide b).choose) (fun b => (divide b).choose_spec.2)
      (fun b => Classical.choice (ih (divide b).choose_spec.1))⟩

variable {n r : Nat} {g s u : F} {a : F → Air.Row F}
open Extraction

def terms (n : Nat) (u : F) (a : F → Air.Row F) (weights : List F) :=
  (components n u a (claims a u)).zip weights

def extension (n : Nat) (g s : F) := Combined.domain (Coset.points (2*n) g s)

-- Choose one strategy from just the domain, trace, outside point and
-- weights. There is no challenge list or hash sampler in this statement.
theorem prepare {k : Nat} (rows : n = 2*2^k) (odd : (2 : F) ≠ 0)
    (cert : g^(2*n) = -1) (shift : s ≠ 0) (disjoint : s^(4*n) ≠ 1)
    (deg : Air.TraceDegree a n) (valid : Air.Valid ((Coset.points n (g^4) 1).map a))
    (outside : ∀ x ∈ extension n g s, x ≠ u)
    {weights : List F} (count : weights.length = 15) (rate : 2^r = 2*n) :
    Domain n (extension n g s) ∧ ∃ v, Nonempty (Strategy F r v) ∧ ∀ x ∈ extension n g s,
      v x = Batch.sum (quotient n a) (terms n u a weights) x := by
  have width : 2^(k+2) = 2*n := by rw [Nat.pow_succ,Nat.pow_succ]; omega
  have root : (g^4)^(2^k) = -1 := by
    rw [Coset.power_power,show 4*2^k = 2*n by omega,cert]
  have rs : Roots n (Coset.points n (g^4) 1) := by
    rw [rows]
    exact Coset.trace_roots odd root
  have dom : Domain n (extension n g s) := by
    have ext := Coset.extension odd (show g^(2^(k+2)) = -1 by rw [width,cert]) shift
      (by rw [width,show 2*(2*n) = 4*n by omega]; exact disjoint)
    rw [width,← rows] at ext
    exact ext
  have cols : (terms n u a weights).map Prod.fst = components n u a (claims a u) :=
    List.map_fst_zip (by rw [count]; exact Nat.le_refl _)
  obtain ⟨v,degree,same⟩ := composition deg rs valid dom outside cols
  exact ⟨dom,v,strategy odd (by rw [rate]; exact degree),same⟩

variable {p : Modulus}

def emit (p : Modulus) (x : Residue p) := little 32 (val p x)

-- At a nonterminal node the root passed to challenge contains no
-- information from the continuation selected by its response.
def play (hash : NativeFri.Suite) (fuel : Nat) (h : Hashes (Residue p))
    (g s : Residue p) (msg : Bytes) :
    {r : Nat} → {v : Residue p → Residue p} → Strategy (Residue p) r v →
      Except NativeFri.Error (Sampling.Transcript (Residue p) × Bytes)
  | _, _, .last c => .ok (.constant c,msg)
  | r+1, _, .step v _ _ more => do
    let d := root (h.scalar (r+2)) (atIndex g s v) (r+2)
    let b ← NativeFri.challenge hash fuel p (msg ++ d)
    let (tail,final) ← play hash fuel h (g*g) (s*s) (msg ++ d ++ emit p b) (more b)
    return (.step v b tail,final)

variable {hash : NativeFri.Suite} {fuel : Nat}

-- A strategy can stop early only if the native sampler failed.
theorem stopped {h : Hashes (Residue p)} {g s : Residue p} {msg : Bytes}
    {v : Residue p → Residue p} {plan : Strategy (Residue p) r v}
    {e : NativeFri.Error} (ran : play hash fuel h g s msg plan = .error e) :
    ∃ input, NativeFri.challenge hash fuel p input = .error e := by
  induction plan generalizing g s msg with
  | last => rw [play] at ran; contradiction
  | @step r v next fold more ih =>
    rw [play] at ran
    dsimp only at ran
    cases draw : NativeFri.challenge hash fuel p
        (msg ++ root (h.scalar (r+2)) (atIndex g s v) (r+2)) with
    | error err =>
      rw [draw] at ran
      obtain rfl := Except.error.inj ran
      exact ⟨_,draw⟩
    | ok b =>
      rw [draw] at ran
      let input := msg ++ root (h.scalar (r+2)) (atIndex g s v) (r+2) ++ emit p b
      change (play hash fuel h (g*g) (s*s) input (more b) >>= _) = .error e at ran
      cases rest : play hash fuel h (g*g) (s*s) input (more b) with
      | error err =>
        rw [rest] at ran
        obtain rfl := Except.error.inj ran
        exact ih b rest
      | ok pair => rw [rest] at ran; contradiction

theorem replay {h : Hashes (Residue p)} {g s : Residue p} {msg final : Bytes}
    {v : Residue p → Residue p} {plan : Strategy (Residue p) r v}
    {t : Sampling.Transcript (Residue p)} (ran : play hash fuel h g s msg plan = .ok (t,final)) :
    (betas t).length = r ∧ Sampling.values t = v ∧
    (∀ x, x ≠ 0 → Sampling.accepts t x) ∧
    NativeFri.folds hash fuel p msg (roots h g s t) = .ok (betas t,final) := by
  induction plan generalizing g s msg t final with
  | last c =>
    rw [play] at ran
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
    exact ⟨rfl,rfl,fun _ _ => trivial,rfl⟩
  | @step r v next fold more ih =>
    let d := root (h.scalar (r+2)) (atIndex g s v) (r+2)
    rw [play] at ran
    dsimp only at ran
    cases draw : NativeFri.challenge hash fuel p (msg ++ d) with
    | error e =>
      unfold d at draw
      rw [draw] at ran
      contradiction
    | ok b =>
      have chosen := draw
      unfold d at chosen
      rw [chosen] at ran
      change (play hash fuel h (g*g) (s*s) (msg ++ d ++ emit p b) (more b) >>= _) =
        .ok (t,final) at ran
      cases rest : play hash fuel h (g*g) (s*s) (msg ++ d ++ emit p b) (more b) with
      | error e => rw [rest] at ran; contradiction
      | ok pair =>
        obtain ⟨tail,last⟩ := pair
        rw [rest] at ran
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
        obtain ⟨len,head,all,ok⟩ := ih b rest
        refine ⟨by simp [betas,len],rfl,?_,?_⟩
        · intro x nz
          exact ⟨by rw [head]; exact fold b x nz,all (x*x) (by grind)⟩
        · have first : commitment h g s (.step v b tail) = d := by
            simp [commitment,betas,len,Sampling.values,d]
          rw [roots,first,NativeFri.folds]
          dsimp only
          rw [draw]
          change (NativeFri.folds hash fuel p (msg ++ d ++ emit p b) (roots h (g*g) (s*s) tail)
              >>= _) = _
          rw [ok]
          rfl

private theorem decode_lt (b : Bytes) : decode b < 256^b.length := by
  induction b with
  | nil => decide
  | cons x xs ih =>
    have : x.toNat < 256 := x.toNat_lt
    rw [decode,List.length_cons,Nat.pow_succ]
    omega

-- Every 2048-byte response yields 512 words. Repetition places no
-- restriction on the contents of that response.
private theorem query_words {b : Bytes} {m : Nat} (len : b.length = m*4) :
    ∃ xs, BatchBytes.many NativeFri.words m b = some (xs,[]) ∧ xs.length = m := by
  induction m generalizing b with
  | zero =>
    have eq : b = [] := List.eq_nil_of_length_eq_zero len
    subst b
    exact ⟨[],rfl,rfl⟩
  | succ m ih =>
    have width : (b.take 4).length = 4 := by rw [List.length_take]; omega
    have small := decode_lt (b.take 4)
    rw [width] at small
    let x : CheckedPaths.Word32 := ⟨decode (b.take 4),small⟩
    have read : NativeFri.words b = some (x,b.drop 4) := by
      simp [NativeFri.words,width,guard,x,show decode (b.take 4) < 2^32 from small]
    obtain ⟨xs,rest,count⟩ := ih (b := b.drop 4) (by rw [List.length_drop]; omega)
    exact ⟨x::xs,by simp [BatchBytes.many,read,rest],by simp [count]⟩

def hashes (hash : NativeFri.Suite) (p : Modulus) (integer : Bytes) (head : NativeFri.Public) :
    Hashes (Residue p) :=
  let c := NativeFri.commitments hash p integer head
  ⟨c.scalar,c.trace,c.wrap⟩

-- Assume only the output width of a 32-byte XOF request.
private theorem sized {A : Type} (width : ∀ msg, (hash.b3 msg 32).length = 32)
    (p : Modulus) (n k : Nat) (f : A → Bytes) : Sized (NativeFri.digests hash p n k f) := by
  have len (msg : Bytes) :
      ((if (hash.b3 msg 32).length = 32 then
          Except.ok (ε := NativeFri.Error) (hash.b3 msg 32)
        else .error .badLength).toOption.getD []).length = 32 := by simp [width,Except.toOption]
  constructor
  · intro i x
    unfold NativeFri.digests
    dsimp only
    exact len _
  · intro x y hx hy
    simp only [NativeFri.digests,hx,hy,and_self,if_true]
    exact len _

-- The native reader consumes the claim, subsequent roots and terminal
-- once before replaying the complete proof through BatchBytes.verify.
private theorem root_sizes {h : Hashes F} (size : ∀ k, Sized (h.scalar k))
    (g s : F) (t : Sampling.Transcript F) :
    (roots h g s t).length = (betas t).length ∧
    ∀ x ∈ roots h g s t, x.length = 32 := by
  induction t generalizing g s with
  | constant => simp [roots,betas]
  | step v b t ih =>
    have width (k : Nat) (row : Nat → F) (start height : Nat) :
        (Merkle.root (h.scalar k) (Merkle.Batch.segment row start height)).length = 32 := by
      induction height generalizing start with
      | zero => exact (size k).leaf _ _
      | succ _ step => exact (size k).node _ _ (step _) (step _)
    obtain ⟨len,all⟩ := ih (g*g) (s*s)
    rw [roots,betas,List.length_cons,List.length_cons,len,List.forall_mem_cons]
    exact ⟨rfl,width _ _ _ _,all⟩

private theorem read_roots {ds : List Bytes} (sizes : ∀ x ∈ ds, x.length = 32) (b : Bytes) :
    BatchBytes.many BatchBytes.block ds.length (ds.flatten ++ b) = some (ds,b) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp sizes
    have read (tail : Bytes) : BatchBytes.block (d ++ tail) = some (d,tail) :=
      BatchBytes.block_iff.mpr ⟨here,rfl⟩
    simp [BatchBytes.many,read,ih rest]

variable {k j w : Nat} {tested : PrimeCheck.test k j = some w}
    {integer : Bytes} {text : String} {head : NativeFri.Public}

private theorem advance {A B : Type} {x : Except NativeFri.Error A}
    {f : A → Except NativeFri.Error B} {y : Except NativeFri.Error B} (a : A)
    (ok : x = .ok a) (rest : f a = y) : (x >>= f) = y := by rw [ok]; exact rest

private theorem derived {g s u : Residue (checked tested)} {weights : List (Residue (checked tested))}
    {claim : Air.Row (Residue (checked tested))} {t : Sampling.Transcript (Residue (checked tested))}
    {h : Hashes (Residue (checked tested))} {final : Bytes}
    (integerSize : integer.length = 32) (parsed : NativeFri.parse text = some head)
    (gen : g = radix tested (head.size.log2-1))
    (shift : NativeFri.cosetShift (checked tested) head.size = some s) (nz : s ≠ 0)
    (outside : NativeFri.outsidePoint hash fuel (checked tested) integer head s = .ok u)
    (mix : NativeFri.mix hash fuel (checked tested) integer head s claim = .ok weights)
    (first : head.initial = commitment h g s t) (len : (betas t).length = head.size.log2-1)
    (nonempty : betas t ≠ []) (size : ∀ k, Sized (h.scalar k))
    (folds : NativeFri.folds hash fuel (checked tested)
      (NativeFri.start (checked tested) integer head s claim) (roots h g s t) =
        .ok (betas t,final))
    (stream : (hash.b3 (final ++ emit (checked tested) (terminal t)) (512*4)).length = 512*4) :
    let p := checked tested
    ∃ draws, draws.length = 512 ∧
      BatchBytes.exactRead (BatchBytes.many NativeFri.words 512)
        (hash.b3 (final ++ emit p (terminal t)) (512*4)) = some draws ∧
      ∀ b : Bytes,
        let bytes := BatchBytes.rowBytes (emit p) claim ++ (roots h g s t).tail.flatten ++
          emit p (terminal t) ++ b
        NativeFri.derive hash fuel tested integer text bytes =
          .ok ⟨head,claim,g,s,u,weights,roots h g s t,betas t,terminal t,draws⟩ := by
  let p := checked tested
  have cell (x : Residue p) : BatchBytes.RoundTrip (BatchBytes.readCell p.q (encoding p).cast)
      (emit p) x := BatchBytes.cell_roundtrip (checked_fits tested).width (val_lt p x) (cast_val p x)
  obtain ⟨length,all⟩ := root_sizes size g s t
  have read (tail : Bytes) : BatchBytes.many BatchBytes.block (head.size.log2-1-1)
      ((roots h g s t).tail.flatten ++ tail) = some ((roots h g s t).tail,tail) := by
    rw [← len,← length,← List.length_tail]
    exact read_roots (fun x hx => all _ (List.mem_of_mem_tail hx)) _
  have full : head.initial :: (roots h g s t).tail = roots h g s t := by
    rw [first]
    cases t with
    | constant => exact absurd rfl nonempty
    | step => rfl
  obtain ⟨draws,ok,count⟩ := query_words stream
  refine ⟨draws,count,BatchBytes.exact_iff.mpr ok,?_⟩
  intro b
  unfold NativeFri.derive
  simp only [integerSize,ne_eq,not_true_eq_false,if_false,parsed,List.append_assoc]
  refine advance PUnit.unit rfl ?_
  refine advance head rfl ?_
  dsimp only
  rw [shift]
  refine advance s rfl ?_
  dsimp only
  rw [if_neg nz]
  refine advance PUnit.unit rfl ?_
  rw [BatchBytes.row_roundtrip cell _ _]
  refine advance (claim,_) rfl ?_
  dsimp only
  rw [read]
  refine advance (_,_) rfl ?_
  dsimp only
  rw [cell _ _]
  refine advance (_,_) rfl ?_
  dsimp only
  refine advance u outside ?_
  refine advance weights mix ?_
  dsimp only
  rw [full]
  refine advance (betas t,final) folds ?_
  dsimp only
  refine advance (hash.b3 (final ++ emit p (terminal t)) (512*4)) ?_ ?_
  · exact if_pos stream
  rw [BatchBytes.exact_iff.mpr ok]
  refine advance draws rfl ?_
  rw [gen]
  rfl

-- The header is checked against the two commitments that can already
-- be computed before any fold challenge. In particular its first root
-- depends on v and r, with no access to later branches of the strategy.
def PublicRoots (h : Hashes F) (head : NativeFri.Public) (r : Nat) (g s : F)
    (a : F → Air.Row F) (v : F → F) :=
  head.initial = root (h.scalar (r+1)) (atIndex g s v) (r+1) ∧
  head.table = h.wrap (root h.trace (atIndex g s a) (r+1))

-- All choices below are after the strategy has been fixed. In
-- particular, successful sampling only requires availability of the
-- outside point, weights, the visited fold challenges and XOF bytes.
def Runs (tested : PrimeCheck.test k j = some w) (n r : Nat)
    (g s u : Residue (checked tested)) (a : Residue (checked tested) → Air.Row (Residue (checked tested)))
    (weights : List (Residue (checked tested))) (v : Residue (checked tested) → Residue (checked tested))
    (plan : Strategy (Residue (checked tested)) r v) : Prop :=
  let p := checked tested
  ∀ (hash : NativeFri.Suite) (fuel : Nat) (integer : Bytes) (text : String)
      (head : NativeFri.Public) (t : Sampling.Transcript (Residue p)) (final : Bytes),
    let h := hashes hash p integer head
    integer.length = 32 → NativeFri.parse text = some head →
    n = head.size/4 → r = head.size.log2-1 → g = radix tested r →
    NativeFri.cosetShift p head.size = some s →
    PublicRoots h head r g s a v →
    NativeFri.outsidePoint hash fuel p integer head s = .ok u →
    NativeFri.mix hash fuel p integer head s (a u) = .ok weights →
    play hash fuel h g s (NativeFri.start p integer head s (a u)) plan = .ok (t,final) →
    (∀ msg, (hash.b3 msg 32).length = 32) →
    (hash.b3 (final ++ emit p (terminal t)) (512*4)).length = 512*4 →
    ∃ draws : List CheckedPaths.Word32, draws.length = 512 ∧
      BatchBytes.exactRead (BatchBytes.many NativeFri.words 512)
        (hash.b3 (final ++ emit p (terminal t)) (512*4)) = some draws ∧
      let ids := CheckedPaths.picked r draws
      NativeFri.readChecked hash fuel tested integer text (write (emit p) h ids g s u a t) =
        some ⟨head,a u,g,s,u,weights,roots h g s t,betas t,terminal t,draws⟩

-- One strategy works for all choices of sampler. Its correctness
-- requires no assumptions of randomness or injectivity.
theorem complete {m : Nat} {g s u : Residue (checked tested)}
    {a : Residue (checked tested) → Air.Row (Residue (checked tested))}
    {weights : List (Residue (checked tested))}
    (rows : n = 2*2^m) (cert : g^(2*n) = -1) (nz : s ≠ 0) (disjoint : s^(4*n) ≠ 1)
    (deg : Air.TraceDegree a n) (valid : Air.Valid ((Coset.points n (g^4) 1).map a))
    (outside : ∀ x ∈ extension n g s, x ≠ u)
    (count : weights.length = 15) (rate : 2^r = 2*n) :
    ∃ v, (∀ x ∈ extension n g s, v x = Batch.sum (quotient n a) (terms n u a weights) x) ∧
      ∃ plan : Strategy (Residue (checked tested)) r v, Runs tested n r g s u a weights v plan := by
  let p := checked tested
  obtain ⟨dom,v,⟨plan⟩,same⟩ :=
    prepare rows (checked_odd tested) cert nz disjoint deg valid outside count rate
  refine ⟨v,same,plan,?_⟩
  intro hash fuel integer text head t final
  dsimp only
  intro integerSize parsed quarter rounds gen shift bound out mix ran width stream
  let h := hashes hash p integer head
  obtain ⟨len,first,all,folds⟩ := replay ran
  have whole : head.initial = commitment h g s t := by
    rw [commitment,len,first]
    exact bound.1
  have nonempty : betas t ≠ [] := by
    intro nil
    simp [nil] at len
    rw [← len] at rate
    simp at rate
    omega
  have size (k) : Sized (h.scalar k) := sized width p _ _ _
  have trace : Sized h.trace := sized width p _ _ _
  obtain ⟨draws,drawCount,decoded,read⟩ := derived integerSize parsed (gen.trans (by rw [rounds]))
    shift nz out mix whole (len.trans rounds) nonempty size folds stream
  let ids := CheckedPaths.picked r draws
  refine ⟨draws,drawCount,decoded,NativeFri.checked_iff.mpr ⟨?_,?_⟩⟩
  · let frame := make h ids g s u a t
    have eq := read (batches (emit p) frame.layers ++ payload (BatchBytes.rowBytes (emit p)) frame.table)
    simpa only [write,frame,make,List.append_assoc] using eq
  have live : ∃ i, i ∈ ids := by
    have ds : ids.length = 512 := by simp [ids,CheckedPaths.picked,drawCount]
    cases eq : ids with
    | nil => rw [eq] at ds; contradiction
    | cons => exact ⟨_,List.mem_cons_self⟩
  have masked : ∀ i ∈ ids, i < 2*n := by rw [← rate]; exact CheckedPaths.picked_lt _ _
  have length : (components n u a (claims a u)).length = weights.length := by rw [count]; rfl
  have cols : (terms n u a weights).map Prod.fst = components n u a (claims a u) :=
    List.map_fst_zip (Nat.le_of_eq length)
  have snd : (terms n u a weights).map Prod.snd = weights := List.map_snd_zip (Nat.le_of_eq length.symm)
  have honest : Honest a n (terms n u a weights) (extension n g s) t :=
    ⟨by rw [first]; exact same,all⟩
  have cell (x : Residue p) : BatchBytes.RoundTrip (BatchBytes.readCell p.q (encoding p).cast)
      (emit p) x := BatchBytes.cell_roundtrip (checked_fits tested).width (val_lt p x) (cast_val p x)
  have ok := accepted size trace cell dom cert cols honest (by rw [len,rate]) live masked
  have commitments : statement h g s a t = NativeFri.commitments hash p integer head := by
    unfold statement
    rw [← whole,len,← bound.2]
    rfl
  rw [snd,commitments] at ok
  simp only [NativeFri.Transcript.valid,NativeFri.Transcript.ids,← rounds,← quarter]
  exact ok

#print axioms prepare
#print axioms stopped
#print axioms replay
#print axioms complete
end No.CausalFri

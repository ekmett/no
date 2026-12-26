import FoldedScaled
import ProtectedDraws
import NativeHeader
import GoldRotatedLate

/- Derive the selected-prime FRI transcript from the mixed vector alone.
   The first layer needs no salt or witness. Every fold is committed
   before its challenge and the constant precedes the 512 path draws. -/
namespace No.GoldLateHonest
open Encoding PrimeField
open NativeProjection (Selection)
open HonestFri Sampling
noncomputable section

abbrev Tape (p : Modulus) := ProtectedDraws.Stream (Residue p)

-- The rotated digest already binds all eight claims. The initial mixed
-- root is absorbed by play, so it is absent from NativeFri.start.
def header (table : Bytes) (l : Nat) : NativeFri.Public := ⟨none,4*2^l,table,[]⟩

def scheme (hash : NativeFri.Suite) (p : Modulus) (pin table : Bytes) (l : Nat) :=
  CausalFri.hashes hash p pin (header table l)

def run (hash : NativeFri.Suite) (fuel : Nat) (sel : Selection) (pin table : Bytes) (l : Nat)
    (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
    (V : Residue sel.field → Residue sel.field) :=
  open Classical in
  if fit : Composition.Fits (CausalFri.extension (2^l) g shift) (2^(l+1)-1) V then
    let plan := Classical.choice
      (CausalFri.strategy (r:=l+1) (checked_odd sel.passed) fit.choose_spec.1)
    (CausalFri.play hash fuel (scheme hash sel.field pin table l) g shift
      (NativeFri.start sel.field pin (header table l) shift claim) plan).toOption
  else none

def draw (hash : NativeFri.Suite) (fuel : Nat) (sel : Selection) (pin table : Bytes) (l : Nat)
    (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
    (V : Residue sel.field → Residue sel.field) : Option (Tape sel.field (l+1)) := do
  let (t,seed) ← run hash fuel sel pin table l g shift claim V
  let block := hash.b3 (seed ++ CausalFri.emit sel.field (terminal t)) (512*4)
  let words ← BatchBytes.exactRead (BatchBytes.many NativeFri.words 512) block
  let ids := CheckedPaths.picked (l+1) words
  if depth : (betas t).length = l+1 then
    if count : ids.length = 512 then return ⟨betas t,ids,depth,count⟩
    else failure
  else failure

section Agreement
variable {F : Type} [Lean.Grind.Field F]

omit [Lean.Grind.Field F] in
private theorem segment_eq {u v : Nat → F} {j k : Nat}
    (same : ∀ i, j ≤ i → i < j+2^k → u i = v i) :
    Merkle.Batch.segment u j k = Merkle.Batch.segment v j k := by
  induction k generalizing j with
  | zero => simp [Merkle.Batch.segment,same j (by omega) (by simp)]
  | succ k ih =>
    rw [Nat.pow_succ] at same
    rw [Merkle.Batch.segment,Merkle.Batch.segment]
    exact congr (congrArg Merkle.Tree.branch (ih (fun i a b => same i a (by omega))))
      (ih (fun i a b => same i (by omega) (by omega)))

-- Distinct extensions off the coset cannot affect any root or endpoint.
theorem same (h : Hashes F) {g shift : F} {t other : Transcript F}
    (eq : betas t = betas other) (cert : g^(2^(betas t).length) = -1)
    (agree : ∀ x ∈ Coset.points (2*2^(betas t).length) g shift,
      values t x = values other x ∧ accepts t x ∧ accepts other x) :
    roots h g shift t = roots h g shift other ∧ terminal t = terminal other := by
  induction t generalizing g shift other with
  | constant c =>
    cases other with
    | step => contradiction
    | constant d =>
      have hit : shift * g^0 ∈ Coset.points (2*2^(betas (.constant c)).length) g shift :=
        List.mem_map.mpr ⟨0,List.mem_range.mpr (by simp [betas]),rfl⟩
      exact ⟨rfl,(agree _ hit).1⟩
  | step v b t ih =>
    cases other with
    | constant => contradiction
    | step w d rest =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      let m := 2*2^(betas t).length
      have width : 2^(betas (.step v b t)).length = m := Nat.pow_succ' ..
      rw [width] at cert agree
      have head : commitment h g shift (.step v b t) = commitment h g shift (.step w b rest) := by
        have len : (betas (.step v b t)).length = (betas (.step w b rest)).length := by
          simp [betas,tail]
        unfold commitment root
        rw [← len]
        dsimp only
        apply congrArg (Merkle.root _)
        apply segment_eq
        intro i _ lt
        rw [Nat.zero_add,Nat.pow_succ',width] at lt
        exact (agree _ (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩)).1
      have next (x) (hx : x ∈ Coset.points m (g*g) (shift*shift)) :
          values t x = values rest x ∧ accepts t x ∧ accepts rest x := by
        rw [← Coset.square_half] at hx
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        have lo : y ∈ Coset.points (2*m) g shift := by
          rw [Coset.opposite _ cert]
          exact List.mem_append_left _ hy
        have hi : -y ∈ Coset.points (2*m) g shift := by
          rw [Coset.opposite _ cert]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩)
        obtain ⟨pos,⟨left,good⟩,right,both⟩ := agree _ lo
        have neg := (agree _ hi).1
        exact ⟨left.symm.trans ((congr (congrArg (Fri.pair b y) pos) neg).trans right),good,both⟩
      obtain ⟨rootsEq,last⟩ := ih tail (Coset.squared_certificate cert) next
      rw [roots,roots,head,rootsEq]
      exact ⟨rfl,last⟩
end Agreement

variable {hash : NativeFri.Suite} {fuel l : Nat} {sel : Selection} {pin table : Bytes}
  {g shift : Residue sel.field} {claim : Air.Row (Residue sel.field)}
  {V : Residue sel.field → Residue sel.field} {tape : Tape sel.field (l+1)}

def folded (sel : Selection) (l : Nat) (g shift : Residue sel.field)
    (V : Residue sel.field → Residue sel.field) (tape : Tape sel.field (l+1)) :=
  FoldedScaled.fold (checked_odd sel.passed) (CausalFri.extension (2^l) g shift) V tape.betas

private theorem ran {t : Transcript (Residue sel.field)} {seed : Bytes}
    (ok : run hash fuel sel pin table l g shift claim V = some (t,seed)) :
    let xs := CausalFri.extension (2^l) g shift
    let h := scheme hash sel.field pin table l
    let start := NativeFri.start sel.field pin (header table l) shift claim
    Composition.Fits xs (2^(l+1)-1) V ∧ (betas t).length = l+1 ∧
    (∀ x ∈ xs, values t x = V x) ∧ (∀ x, x ≠ 0 → accepts t x) ∧
    NativeFri.folds hash fuel sel.field start (roots h g shift t) = .ok (betas t,seed) := by
  unfold run at ok
  split at ok
  · rename_i fit
    have success {A B : Type} {v : Except B A} {a : A} (hit : v.toOption = some a) : v = .ok a := by
      cases v <;> simp_all [Except.toOption]
    obtain ⟨len,head,all,folds⟩ := CausalFri.replay (success ok)
    exact ⟨fit,len,by rw [head];exact fit.choose_spec.2,all,folds⟩
  · contradiction

theorem replay
    (cert : g^(2*2^l) = -1) (nz : shift ≠ 0)
    (hit : draw hash fuel sel pin table l g shift claim V = some tape) :
    let t := folded sel l g shift V tape
    let h := scheme hash sel.field pin table l
    let start := NativeFri.start sel.field pin (header table l) shift claim
    betas t = tape.betas ∧ (∀ x ∈ CausalFri.extension (2^l) g shift, values t x = V x) ∧
    (∀ x, x ≠ 0 → accepts t x) ∧
    ∃ seed words,
      NativeFri.folds hash fuel sel.field start (roots h g shift t) = .ok (tape.betas,seed) ∧
      BatchBytes.exactRead (BatchBytes.many NativeFri.words 512)
        (hash.b3 (seed ++ CausalFri.emit sel.field (terminal t)) (512*4)) = some words ∧
      CheckedPaths.picked (l+1) words = tape.ids := by
  obtain ⟨⟨actual,seed⟩,seen,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨words,read,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨low,len,start,all,calls⟩ := ran seen
  have count := NativeMerkle.many_length (BatchBytes.exact_iff.mp read)
  have ids : (CheckedPaths.picked (l+1) words).length = 512 := by
    simp [CheckedPaths.picked,count]
  dsimp only at hit
  rw [dif_pos len,dif_pos ids] at hit
  cases hit
  have fit : Composition.Fits (CausalFri.extension (2^l) g shift) (2^(betas actual).length-1) V :=
    by rw [len]; exact low
  obtain ⟨bs,agree,passes⟩ := FoldedScaled.fold_ok (odd:=checked_odd sel.passed) fit
  intro t h first
  have eq : betas actual = betas t := bs.symm
  have root : g^(2^(betas actual).length) = -1 := by rw [len,Nat.pow_succ',cert]
  have pair := same h eq root (by
    intro x hx
    have ne := Coset.nonzero root (checked_odd sel.passed) nz x hx
    rw [len,Nat.pow_succ',Coset.opposite _ cert] at hx
    exact ⟨(start x hx).trans (agree x hx).symm,all x ne,passes x ne⟩)
  refine ⟨bs,agree,passes,seed,words,?_,?_,rfl⟩
  · rw [← pair.1]; exact calls
  · rw [← pair.2]; exact read

-- Extension is a function of the on-domain values. Proof irrelevance
-- keeps both the selected interpolant and its strategy unchanged.
private theorem choose_eq {A : Type} {P Q : A → Prop}
    (same : P = Q) (a : ∃ x, P x) (b : ∃ x, Q x) : a.choose = b.choose := by
  cases same
  rfl

private theorem pred_eq {F : Type} [Lean.Grind.Field F] {xs : List F}
    {V W : F → F} (d : Nat) (equal : ∀ x ∈ xs, V x = W x) :
    (fun v => Polynomial.Degree d v ∧ ∀ x ∈ xs, v x = V x) =
      (fun v => Polynomial.Degree d v ∧ ∀ x ∈ xs, v x = W x) := by
  funext v
  exact propext (and_congr_right fun _ => ⟨fun h x hit => (h x hit).trans (equal _ hit),
    fun h x hit => (h x hit).trans (equal _ hit).symm⟩)

theorem run_congr {W : Residue sel.field → Residue sel.field}
    (equal : ∀ x ∈ CausalFri.extension (2^l) g shift, V x = W x) :
    run hash fuel sel pin table l g shift claim V = run hash fuel sel pin table l g shift claim W := by
  let xs := CausalFri.extension (2^l) g shift
  let d := 2^(l+1)-1
  have pred := pred_eq d equal
  have equiv : Composition.Fits xs d V ↔ Composition.Fits xs d W := by
    unfold Composition.Fits
    rw [pred]
  unfold run
  by_cases fit : Composition.Fits xs d V
  · have other := equiv.mp fit
    rw [dif_pos fit,dif_pos other]
    have eq := choose_eq pred fit other
    let h := scheme hash sel.field pin table l
    let start := NativeFri.start sel.field pin (header table l) shift claim
    have step (x y : Residue sel.field → Residue sel.field)
        (a : Polynomial.Degree d x) (b : Polynomial.Degree d y) (e : x = y) :
        CausalFri.play hash fuel h g shift start
          (Classical.choice (CausalFri.strategy (r:=l+1) (checked_odd sel.passed) a)) =
        CausalFri.play hash fuel h g shift start
          (Classical.choice (CausalFri.strategy (r:=l+1) (checked_odd sel.passed) b)) := by
      cases e
      rfl
    exact congrArg Except.toOption (step _ _ fit.choose_spec.1 other.choose_spec.1 eq)
  · rw [dif_neg fit,dif_neg (mt equiv.mpr fit)]

theorem draw_congr {W : Residue sel.field → Residue sel.field}
    (equal : ∀ x ∈ CausalFri.extension (2^l) g shift, V x = W x) :
    draw hash fuel sel pin table l g shift claim V =
      draw hash fuel sel pin table l g shift claim W := by
  rw [draw,draw,run_congr equal]

-- For a fitted vector the only possible refusal, assuming the query
-- block has its advertised length, is a field sampler failure.
theorem complete
    (fit : Composition.Fits (CausalFri.extension (2^l) g shift) (2^(l+1)-1) V)
    (width : ∀ msg, (hash.b3 msg (512*4)).length = 512*4) :
    (∃ tape, draw hash fuel sel pin table l g shift claim V = some tape) ∨
    ∃ msg e, NativeFri.challenge hash fuel sel.field msg = .error e := by
  let plan := Classical.choice (CausalFri.strategy (r:=l+1)
    (checked_odd sel.passed) fit.choose_spec.1)
  let h := scheme hash sel.field pin table l
  let start := NativeFri.start sel.field pin (header table l) shift claim
  cases ran : CausalFri.play hash fuel h g shift start plan with
  | error e =>
    obtain ⟨m,err⟩ := CausalFri.stopped ran
    exact .inr ⟨m,e,err⟩
  | ok pair =>
    obtain ⟨t,seed⟩ := pair
    have played : run hash fuel sel pin table l g shift claim V = some (t,seed) := by
      rw [run,dif_pos fit]
      exact congrArg Except.toOption ran
    have len := (CausalFri.replay ran).1
    obtain ⟨words,read,count⟩ := CausalFri.query_words (m:=512)
      (width (seed ++ CausalFri.emit sel.field (terminal t)))
    have ids : (CheckedPaths.picked (l+1) words).length = 512 := by
      simp [CheckedPaths.picked,count]
    left
    refine ⟨⟨betas t,CheckedPaths.picked (l+1) words,len,ids⟩,?_⟩
    rw [draw,played]
    simp only [Option.bind_eq_bind,Option.bind_some,BatchBytes.exact_iff.mpr read,
      dif_pos len,dif_pos ids]
    rfl

theorem decode
    (width : NativeMerkle.Proper hash)
    (cert : g^(2*2^l) = -1) (nz : shift ≠ 0)
    (hit : draw hash fuel sel pin table l g shift claim V = some tape) (tail : Bytes) :
    let p := sel.field
    let t := folded sel l g shift V tape
    let h := scheme hash p pin table l
    let cells := scalar h tape.ids g shift t
    BatchBytes.readLayers (BatchBytes.readCell p.q (encoding p).cast) tape.ids (terminal t)
      ((roots h g shift t).zip tape.betas)
      (batches (CausalFri.emit p) cells ++ tail) = some (cells,tail) ∧
    cells.authenticate h.scalar tape.ids = true ∧
    CheckedPaths.layers tape.ids g shift (cells.openings tape.ids) = true := by
  intro p t h cells
  obtain ⟨bs,_,passes,_⟩ := replay cert nz hit
  have live : ∃ i, i ∈ tape.ids := List.exists_mem_of_ne_nil _ (by
    intro empty
    have := tape.count
    rw [empty] at this
    contradiction)
  obtain ⟨verified,auth⟩ := authenticated h g shift t live
  refine ⟨?_,verified,(CheckedPaths.layers_iff auth).mpr ?_⟩
  · have sized (k) : Sized (h.scalar k) := NativeHeader.sized width p _ _ _
    have round (x : Residue p) :
        BatchBytes.RoundTrip (BatchBytes.readCell p.q (encoding p).cast) (CausalFri.emit p) x :=
      BatchBytes.cell_roundtrip (checked_fits sel.passed).width (val_lt p x) (cast_val p x)
    rw [← bs]
    exact read_layers sized round g shift t tape.ids tail
  · have rate : bound t + 1 = 2*2^l := by
      rw [auth.rate,(dimensions h tape.ids g shift t).2.1,bs,tape.depth,Nat.pow_succ']
    intro i _
    rw [Coset.indexed_iff (by rw [rate]; exact cert)]
    apply passes
    rw [rate]
    exact Coset.nonzero cert (checked_odd sel.passed) nz _
      (List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_trans
        (Nat.mod_lt _ (by have := Nat.two_pow_pos l; omega)) (by have := Nat.two_pow_pos l; omega)),rfl⟩)

-- The XOF address is reconstructed without any scalar batch bytes.
def query {p : Modulus} (hash : NativeFri.Suite) (pin : Bytes)
    (t : NativeFri.Transcript p) :=
  BatchBytes.exactRead (BatchBytes.many NativeFri.words 512)
    (hash.b3 (GoldRotatedLate.drawMessage pin t) (512*4))

def transcript (hash : NativeFri.Suite) (sel : Selection) (pin table : Bytes) (l : Nat)
    (g shift : Residue sel.field) (claim : Air.Row (Residue sel.field))
    (V : Residue sel.field → Residue sel.field) (tape : Tape sel.field (l+1))
    (u : Residue sel.field) (weights : List (Residue sel.field)) : NativeFri.Transcript sel.field :=
  let t := folded sel l g shift V tape
  let h := scheme hash sel.field pin table l
  let head := {header table l with initial := commitment h g shift t}
  let pre : NativeFri.Transcript sel.field :=
    ⟨head,claim,g,shift,u,weights,roots h g shift t,tape.betas,terminal t,[]⟩
  {pre with draws := (query hash pin pre).getD []}

variable {u : Residue sel.field} {weights : List (Residue sel.field)}

private theorem state {p : Modulus} {start final : Bytes} {rs : List Bytes} {bs : List (Residue p)}
    (ok : NativeFri.folds hash fuel p start rs = .ok (bs,final)) :
    (rs.zip bs).foldl (fun acc (d,b) => (acc ++ d) ++ CausalFri.emit p b) start = final := by
  induction rs generalizing start bs final with
  | nil =>
    rw [NativeFri.folds] at ok
    change Except.ok ([],start) = _ at ok
    cases ok
    rfl
  | cons d ds ih =>
    rw [NativeFri.folds] at ok
    cases hit : NativeFri.challenge hash fuel p (start ++ d) with
    | error _ => rw [hit] at ok; contradiction
    | ok b =>
      rw [hit] at ok
      change (do
        let (cs,last) ← NativeFri.folds hash fuel p (start ++ d ++ CausalFri.emit p b) ds
        return (b::cs,last)) = _ at ok
      cases tail : NativeFri.folds hash fuel p (start ++ d ++ CausalFri.emit p b) ds with
      | error _ => rw [tail] at ok; contradiction
      | ok pair =>
        obtain ⟨cs,last⟩ := pair
        rw [tail] at ok
        change Except.ok (b::cs,last) = _ at ok
        cases ok
        exact ih tail

theorem generated
    (cert : g^(2*2^l) = -1) (nz : shift ≠ 0)
    (hit : draw hash fuel sel pin table l g shift claim V = some tape) :
    let p := sel.field
    let t := transcript hash sel pin table l g shift claim V tape u weights
    t.ids = tape.ids ∧ t.draws.length = 512 ∧ query hash pin t = some t.draws ∧
    ∃ seed, NativeFri.folds hash fuel p (NativeFri.start p pin t.header shift claim)
      t.roots = .ok (tape.betas,seed) ∧
      GoldRotatedLate.drawMessage pin t = seed ++ CausalFri.emit p t.terminal := by
  intro p t
  obtain ⟨_,_,_,seed,words,calls,read,picked⟩ := replay cert nz hit
  have last : GoldRotatedLate.drawMessage pin t = seed ++ CausalFri.emit p t.terminal :=
    congrArg (· ++ CausalFri.emit p t.terminal) (state calls)
  have q : query hash pin t = some words := by rw [query,last]; exact read
  have drawn : t.draws = words := (congrArg (fun d => d.getD []) q)
  have depth : t.header.size.log2 - 1 = l+1 := by
    change (4*2^l).log2 - 1 = l+1
    rw [show 4*2^l = 2^(l+2) by rw [Nat.pow_succ,Nat.pow_succ]; omega,Nat.log2_two_pow]
    omega
  refine ⟨?_,?_,?_,seed,calls,last⟩
  · rw [NativeFri.Transcript.ids,depth,drawn,picked]
  · rw [drawn]
    exact NativeMerkle.many_length (BatchBytes.exact_iff.mp read)
  · rw [drawn,q]

private theorem block_list {ds : List Bytes} (sizes : ∀ x ∈ ds, x.length = 32) (b : Bytes) :
    BatchBytes.many BatchBytes.block ds.length (ds.flatten ++ b) = some (ds,b) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨size,rest⟩ := List.forall_mem_cons.mp sizes
    have read (tail : Bytes) : BatchBytes.block (d ++ tail) = some (d,tail) :=
      BatchBytes.block_iff.mpr ⟨size,rfl⟩
    simp [BatchBytes.many,read,ih rest]

open PaddingMask (Column)
open GoldRotatedLate (nativePrefix readThree threeBytes rowBytes)

private theorem read_prefix {p : Modulus} (t : NativeFri.Transcript p)
    (r : Column → Residue p) (tail : Bytes)
    (cell : ∀ x, BatchBytes.RoundTrip (BatchBytes.readCell p.q (encoding p).cast) (CausalFri.emit p) x)
    (all : t.header.initial :: t.roots.tail = t.roots)
    (sizes : ∀ x ∈ t.roots, x.length = 32)
    (depth : t.header.size.log2-1-1 = t.roots.tail.length) :
    let last := CausalFri.emit p t.terminal ++ tail
    let rest := t.roots.tail.flatten ++ last
    t.header.initial :: t.roots.tail = t.roots ∧ t.header.initial.length = 32 ∧
    readThree p (nativePrefix t r ++ tail) = some (r,rowBytes t.claim ++ rest) ∧
    BatchBytes.readRow p.q (encoding p).cast (rowBytes t.claim ++ rest) = some (t.claim,rest) ∧
    BatchBytes.many BatchBytes.block (t.header.size.log2-1-1) rest = some (t.roots.tail,last) ∧
    BatchBytes.readCell p.q (encoding p).cast last = some (t.terminal,tail) := by
  intro last rest
  refine ⟨all,sizes _ (all ▸ List.mem_cons_self),?_,?_,?_,cell t.terminal tail⟩
  · have read (b : Bytes) : readThree p (threeBytes r ++ b) = some (r,b) := by
      change readThree p ((CausalFri.emit p (r .x) ++
        (CausalFri.emit p (r .y) ++ (CausalFri.emit p (r .z) ++ []))) ++ b) = _
      simp only [readThree,List.append_nil,List.append_assoc,cell _ _,Option.bind_eq_bind,
        Option.bind_some]
      apply congrArg some
      apply Prod.ext
      · funext j; cases j <;> rfl
      · rfl
    unfold nativePrefix
    rw [List.append_assoc,List.append_assoc,List.append_assoc,read]
    rfl
  · exact BatchBytes.row_roundtrip cell t.claim rest
  · rw [depth]
    exact block_list (fun x hx => sizes x (List.mem_of_mem_tail hx)) last

/-- The first scalar root comes from the header. Only later roots are
    read after the three reserve openings and five native claims. -/
theorem prefix_read
    (width : NativeMerkle.Proper hash)
    (cert : g^(2*2^l) = -1) (nz : shift ≠ 0)
    (hit : draw hash fuel sel pin table l g shift claim V = some tape)
    (r : Column → Residue sel.field) (tail : Bytes) :
    let p := sel.field
    let t := transcript hash sel pin table l g shift claim V tape u weights
    let last := CausalFri.emit p t.terminal ++ tail
    let rest := t.roots.tail.flatten ++ last
    t.header.initial :: t.roots.tail = t.roots ∧ t.header.initial.length = 32 ∧
    readThree p (nativePrefix t r ++ tail) = some (r,rowBytes claim ++ rest) ∧
    BatchBytes.readRow p.q (encoding p).cast (rowBytes claim ++ rest) = some (claim,rest) ∧
    BatchBytes.many BatchBytes.block (t.header.size.log2-1-1) rest = some (t.roots.tail,last) ∧
    BatchBytes.readCell p.q (encoding p).cast last = some (t.terminal,tail) := by
  intro p t last rest
  let h := scheme hash sel.field pin table l
  let foldedT := folded sel l g shift V tape
  have bs : betas foldedT = tape.betas := (replay cert nz hit).1
  have sized (k) : Sized (h.scalar k) := NativeHeader.sized width p _ _ _
  have sizes : ∀ x ∈ t.roots, x.length = 32 := later_roots sized g shift foldedT
  have len : t.roots.length = l+1 :=
    (dimensions h tape.ids g shift foldedT).2.2.trans ((congrArg List.length bs).trans tape.depth)
  have all : t.header.initial :: t.roots.tail = t.roots := by
    change commitment h g shift foldedT :: (roots h g shift foldedT).tail =
      roots h g shift foldedT
    have positive : (betas foldedT).length = l+1 := by rw [bs,tape.depth]
    cases eq : foldedT with
    | constant => rw [eq] at positive; contradiction
    | step => rfl
  have cell (x : Residue p) :
      BatchBytes.RoundTrip (BatchBytes.readCell p.q (encoding p).cast) (CausalFri.emit p) x :=
    BatchBytes.cell_roundtrip (checked_fits sel.passed).width (val_lt p x) (cast_val p x)
  apply read_prefix t r tail cell all sizes
  rw [List.length_tail,len]
  change (4*2^l).log2-1-1 = l+1-1
  rw [show 4*2^l = 2^(l+2) by rw [Nat.pow_succ,Nat.pow_succ]; omega,Nat.log2_two_pow]
  omega


-- This includes the entire canonical transcript, so the emitted scalar
-- batches as well as the draws are independent of all off-coset values.
theorem fold_congr {F : Type} [Lean.Grind.Field F] {xs : List F}
    {V W : F → F} (odd : (2:F) ≠ 0) (bs : List F) (equal : ∀ x ∈ xs, V x = W x) :
    FoldedScaled.fold odd xs V bs = FoldedScaled.fold odd xs W bs := by
  let d := 2^bs.length-1
  have pred := pred_eq d equal
  have equiv : Composition.Fits xs d V ↔ Composition.Fits xs d W := by
    unfold Composition.Fits
    rw [pred]
  unfold FoldedScaled.fold
  by_cases fit : Composition.Fits xs d V
  · have other := equiv.mp fit
    rw [dif_pos fit,dif_pos other]
    have step (x y : F → F)
        (a : Polynomial.Degree d x) (b : Polynomial.Degree d y) (e : x = y) :
        (HonestFri.chain (Fri.complete odd bs a)).choose =
          (HonestFri.chain (Fri.complete odd bs b)).choose := by cases e; rfl
    exact step _ _ fit.choose_spec.1 other.choose_spec.1 (choose_eq pred fit other)
  · rw [dif_neg fit,dif_neg (mt equiv.mpr fit)]

theorem transcript_congr {W : Residue sel.field → Residue sel.field}
    (equal : ∀ x ∈ CausalFri.extension (2^l) g shift, V x = W x) :
    transcript hash sel pin table l g shift claim V tape u weights =
      transcript hash sel pin table l g shift claim W tape u weights := by
  unfold transcript folded
  rw [fold_congr (checked_odd sel.passed) tape.betas equal]

#print axioms transcript_congr
#print axioms fold_congr
#print axioms same
#print axioms replay
#print axioms draw_congr
#print axioms complete
#print axioms decode
#print axioms generated
#print axioms prefix_read
end
end No.GoldLateHonest

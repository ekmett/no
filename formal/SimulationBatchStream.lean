import SimulationSlotArray
import SimulationBackgroundStream
import SimulationBatchBytes

/- An exact-size array for each slot and a 32-byte block for each
   previously unseen background key. The old distribution stays the
   reference experiment. Only proofs assemble a contiguous byte list. -/
namespace No.SimulationBatchStream
set_option autoImplicit false
open Encoding (Bytes)
open NativeCalls (Entry Program)
open NativeFri (Suite)
open SaltedBatch (Word)
open BatchAdaptive (Strategy Output)
open SimulationBatch (Slot join translate)
open SimulationBackground (measure Result)
open SingleRelease (Source Space)
open NativeWorld (hashes)

abbrev Blocks := Nat → Option ByteArray

variable {P : Record.Plan} {A B : Type}

/-- Bound all observer requests, including local hits and public queries.
    A release is represented by the strategy and costs no request itself. -/
def cap : Nat → Program A → Program (Option A)
  | _, .done x => .done (some x)
  | 0, .ask .. => .done none
  | n+1, .ask q next => .ask q fun b => cap n (next b)

private def unwrap (out : Result (Option A)) : Option (Result A) :=
  out.value.map fun a => ⟨a,out.reads,out.draws⟩

def collect (size : Nat) (decode : ByteArray → Slot) (slots : Blocks) :
    Nat → Nat → List Slot → Option (List Slot)
  | _,0,acc => some acc.reverse
  | i,r+1,acc => do
    let a ← slots i
    guard (a.size = size)
    collect size decode slots (i+1) r (decode a::acc)

def replay (c : Source P) (h : Suite) (r n L : Nat) (pre : Program B) (k : Strategy B A)
    (slots bg : Blocks) : Option (Result (Output B A)) := do
  let vs ← collect (SimulationSlotBytes.size P L) (SimulationSlotArray.replay c h) slots 0 r []
  let q := translate P h vs (cap n (join pre k vs)) n
  unwrap (← SimulationBackground.stream q bg)

theorem cap_run (h : Suite) (n : Nat) (p : Program A) :
    (cap n p).run h =
      ((p.run h).1.take n,if (p.run h).1.length ≤ n then some (p.value h) else none) := by
  induction p generalizing n with
  | done => simp [cap,Program.run,Program.value]
  | ask q next ih =>
    cases n with
    | zero => simp [cap,Program.run]
    | succ n =>
      simp only [cap,Program.run,ih,List.take_succ_cons,List.length_cons,
        Nat.succ_le_succ_iff,Program.value]

theorem cap_budget (n : Nat) (p : Program A) : NativeIdeal.Budget (cap n p) n := by
  intro h _
  simp [cap_run,Nat.min_le_left]

def checked (P : Record.Plan) (h : Suite) (vs : List Slot)
    (n : Nat) (p : Program A) (draw : Nat → Word) :=
  measure (translate P h vs (cap n p) n) draw

theorem checked_value (P : Record.Plan) (h : Suite) (law : NativeJoint.Xof h)
    (vs : List Slot) (n : Nat) (p : Program A) (draw : Nat → Word) :
    ∃ bg, let full := BatchSuite.install P h (SimulationBatch.layers vs.length 0 bg vs)
          NativeJoint.Xof full ∧
      (checked P h vs n p draw).value =
        if (p.run full).1.length ≤ n then some (p.value full) else none := by
  obtain ⟨bg,seen⟩ := SimulationBackground.realized (translate P h vs (cap n p) n) draw
  have valid := BatchSuite.xof P h (SimulationBatch.layers vs.length 0 bg vs) law
  refine ⟨bg,valid,seen.trans ?_⟩
  rw [SimulationBatch.translates P h law vs bg _ _ (cap_budget n p _ valid),Program.value,cap_run]

/-- Which complete blocks of the reference tape must be supplied.
    No constraint is imposed on the callback outside this interval. -/
def Covers (f : Blocks) (width start count : Nat) (bs : Bytes) : Prop :=
  ∀ i < count, f (start+i) = some ⟨((bs.drop (i*width)).take width).toArray⟩

private theorem covers_cons {f : Blocks} {w i n : Nat} {bs : Bytes} :
    Covers f w i (n+1) bs ↔
    f i = some ⟨(bs.take w).toArray⟩ ∧ Covers f w (i+1) n (bs.drop w) := by
  constructor
  · intro ok
    exact ⟨by simpa using ok 0 (by omega),fun j hj => by
      simpa only [List.drop_drop,Nat.succ_mul,Nat.add_assoc,Nat.add_comm 1,Nat.add_comm w]
        using ok (j+1) (by omega)⟩
  · rintro ⟨head,tail⟩ (_|j) hj
    · simpa using head
    · simpa only [List.drop_drop,Nat.succ_mul,Nat.add_assoc,Nat.add_comm 1,Nat.add_comm w]
        using tail j (by omega)

private theorem collect_eq (c : Source P) (h : Suite) (L : Nat)
    (slots : Blocks) (r i : Nat) (acc : List Slot) (bs : Bytes)
    (len : r * SimulationSlotBytes.size P L ≤ bs.length)
    (haveBlocks : Covers slots (SimulationSlotBytes.size P L) i r bs) :
    collect (SimulationSlotBytes.size P L) (SimulationSlotArray.replay c h) slots i r acc =
      some (acc.reverse ++ (SimulationBatchBytes.split c h L r bs).1) := by
  induction r generalizing i acc bs with
  | zero => simp [collect,SimulationBatchBytes.split]
  | succ r ih =>
    obtain ⟨head,tail⟩ := covers_cons.mp haveBlocks
    rw [Nat.succ_mul] at len
    rw [collect,head]
    have size : (bs.take (SimulationSlotBytes.size P L)).length = SimulationSlotBytes.size P L :=
      List.length_take_of_le (by omega)
    simp [guard,ByteArray.size,size,SimulationSlotArray.replay_eq,
      SimulationBatchBytes.split,ih _ _ _ (by rw [List.length_drop]; omega) tail]

private theorem collect_ok {w r i : Nat} {decode : ByteArray → Slot} {slots : Blocks}
    {acc vs : List Slot} (ok : collect w decode slots i r acc = some vs) :
    ∀ j < r, ∃ a, slots (i+j) = some a ∧ a.size = w := by
  induction r generalizing i acc with
  | zero => intro j hj; omega
  | succ r ih =>
    simp only [collect,Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at ok
    obtain ⟨a,hit,_,allow,tail⟩ := ok
    rintro (_|j) hj
    · exact ⟨a,hit,by split at allow <;> first | assumption | contradiction⟩
    · simpa only [Nat.add_assoc,Nat.add_comm 1] using ih tail j (by omega)

private theorem assemble {f : Blocks} {w i n : Nat}
    (ok : ∀ j < n, ∃ a, f (i+j) = some a ∧ a.size = w) :
    ∃ bs, bs.length = n*w ∧ ∀ tail, Covers f w i n (bs ++ tail) := by
  induction n generalizing i with
  | zero => exact ⟨[],by simp,fun _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨a,hit,size⟩ := ok 0 (by omega)
    obtain ⟨bs,len,known⟩ := ih (i:=i+1) (fun j hj => by
      simpa only [Nat.add_assoc,Nat.add_comm 1] using ok (j+1) (by omega))
    have width : a.data.toList.length = w := by simpa [ByteArray.size] using size
    refine ⟨a.data.toList ++ bs,?_,fun tail => ?_⟩
    · rw [List.length_append,width,len,Nat.succ_mul,Nat.add_comm]
    · rw [covers_cons,List.append_assoc,List.take_left' width,List.drop_left' width]
      exact ⟨by simpa using hit,known tail⟩

theorem cuts (P : Record.Plan) (h : Suite) (vs : List Slot) (n m : Nat) (p : Program A)
    (room : m ≤ n) :
    SimulationBackground.Cuts (translate P h vs (cap m p) n) (translate P h vs p n) := by
  unfold translate
  induction p generalizing n m with
  | done => rw [cap,SimulationBatch.translateWith,SimulationBatch.translateWith]; exact .done
  | ask q next ih =>
    cases m with
    | zero => exact .abort
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        rw [cap,SimulationBatch.translateWith,SimulationBatch.translateWith]
        cases SimulationBatch.answer P h vs.length 0 q vs with
        | inl b => exact ih b _ _ (by omega)
        | inr pair =>
          obtain ⟨key,f⟩ := pair
          exact .ask (fun w => ih (f w) _ _ (by omega))

private theorem checked_eq (P : Record.Plan) (h : Suite) (law : NativeJoint.Xof h)
    (vs : List Slot) (n : Nat) (p : Program A) (draw : Nat → Word)
    (bound : NativeIdeal.Budget p n) :
    unwrap (checked P h vs n p draw) = some (measure (translate P h vs p n) draw) := by
  obtain ⟨bg,valid,eq⟩ := checked_value P h law vs n p draw
  rw [if_pos (bound _ valid)] at eq
  rw [unwrap,eq,(cuts P h vs n n p (Nat.le_refl _)).measure_eq draw eq]
  rfl

private theorem block_eq (bs : Bytes) (j : Nat) (h : 32*j+32 ≤ bs.length) :
    let a : ByteArray := ⟨((bs.drop (j*32)).take 32).toArray⟩
    a.size = 32 ∧ SimulationWords.stream a 0 = SimulationWords.stream ⟨bs.toArray⟩ j := by
  have len : ((bs.drop (j*32)).take 32).length = 32 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have slice (xs : Bytes) (i : Nat) :
      ((ByteArray.mk xs.toArray).extract i (i+32)).data.toList = (xs.drop i).take 32 := by
    simp [ByteArray.extract,ByteArray.copySlice,ByteArray.empty,ByteArray.emptyWithCapacity,
      List.extract]
  simp only [SimulationWords.stream,ByteArray.size,List.size_toArray,len,h,if_true,slice]
  simp [Nat.mul_comm j,List.take_take]

private theorem supplied {bg : Blocks} {n : Nat} {bs : Bytes} (fit : n * 32 ≤ bs.length)
    (cover : Covers bg 32 0 n bs) (j : Nat) (hj : j < n) :
    ∃ a, bg j = some a ∧ a.size = 32 ∧
      SimulationWords.stream a 0 = SimulationWords.stream ⟨bs.toArray⟩ j := by
  have hit := cover j hj
  rw [Nat.zero_add] at hit
  exact ⟨_,hit,block_eq bs j (by omega)⟩

variable (c : Source P) (h : Suite) (r n L : Nat) (pre : Program B) (k : Strategy B A)

def reference (bs : Bytes) : Result (Output B A) :=
  let (vs,bg) := SimulationBatchBytes.split c h L r bs
  measure (translate P h vs (join pre k vs) n) (SimulationWords.stream ⟨bg.toArray⟩)

theorem value_eq (bs : Bytes) :
    (reference c h r n L pre k bs).value = SimulationBatchBytes.replay c h r n L pre k bs := rfl

theorem bounds (bs : Bytes) :
    let out := reference c h r n L pre k bs
    out.draws ≤ out.reads ∧ out.reads ≤ n :=
  SimulationBackground.work _ _

def Compatible (P : Record.Plan) (r n L : Nat) (slots bg : Blocks) (bs : Bytes) (draws : Nat) : Prop :=
  bs.length = SimulationBatchBytes.size P r n L ∧
  Covers slots (SimulationSlotBytes.size P L) 0 r bs ∧
  Covers bg 32 0 draws (bs.drop (r * SimulationSlotBytes.size P L))

/-- All slot bytes and exactly the touched prefix of background words
    suffice. An untouched callback can always return none. -/
theorem exact (law : NativeJoint.Xof h) (bs : Bytes)
    (bound : NativeIdeal.Budget (join pre k (SimulationBatchBytes.split c h L r bs).1) n)
    {slots bg : Blocks}
    (ok : Compatible P r n L slots bg bs (reference c h r n L pre k bs).draws) :
    replay c h r n L pre k slots bg = some (reference c h r n L pre k bs) := by
  obtain ⟨len,front,back⟩ := ok
  let vs := (SimulationBatchBytes.split c h L r bs).1
  let draw := SimulationWords.stream ⟨(bs.drop (r*SimulationSlotBytes.size P L)).toArray⟩
  let q := translate P h vs (cap n (join pre k vs)) n
  have same : unwrap (measure q draw) = some (reference c h r n L pre k bs) := by
    unfold reference
    simp only [SimulationBatchBytes.background]
    exact checked_eq P h law vs n _ draw bound
  have draws : (measure q draw).draws = (reference c h r n L pre k bs).draws := by
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp same
    exact congrArg Result.draws eq
  have room := (bounds c h r n L pre k bs).2
  have more := (bounds c h r n L pre k bs).1
  unfold SimulationBatchBytes.size at len
  have side := SimulationBackground.stream_of q bg draw
    (by rw [draws]; exact supplied (by rw [List.length_drop]; omega) back)
  rw [replay,collect_eq c h L slots r 0 [] bs (by omega) front]
  simp only [List.reverse_nil,List.nil_append,Option.bind_eq_bind,Option.bind_some]
  change (SimulationBackground.stream q bg >>= unwrap) = _
  rw [side]
  exact same

/-- Successful runs have a full-size completion. Padding unseen
    coordinates here is a proof device and never occurs in replay. -/
theorem completion {slots bg : Blocks} {out : Result (Output B A)}
    (ok : replay c h r n L pre k slots bg = some out) :
    ∃ bs, Compatible P r n L slots bg bs out.draws ∧ reference c h r n L pre k bs = out := by
  simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨vs,seen,z,stream,yes⟩ := ok
  obtain ⟨draw,rfl,given⟩ := SimulationBackground.stream_iff.mp stream
  obtain ⟨a,ok,rfl⟩ := Option.map_eq_some_iff.mp yes
  let q := translate P h vs (join pre k vs) n
  let ans := measure q draw
  have agree := (cuts P h vs n n (join pre k vs) (Nat.le_refl _)).measure_eq draw ok
  obtain ⟨xs,length,head⟩ := assemble (collect_ok seen)
  have live : ∀ j < ans.draws, ∃ b, bg (0+j) = some b ∧ b.size = 32 := by
    intro j hj
    rw [Nat.zero_add]
    rw [show ans.draws = _ from congrArg Result.draws agree] at hj
    obtain ⟨b,hb,sz,_⟩ := given j hj
    exact ⟨b,hb,sz⟩
  obtain ⟨ys,lim,tail⟩ := assemble live
  let rest := List.replicate (32*(n-ans.draws)) (0:UInt8)
  have paid := SimulationBackground.work q draw
  have bound : ans.draws ≤ n := Nat.le_trans paid.1 paid.2
  have size : (ys ++ rest).length = 32*n := by
    rw [List.length_append,lim,List.length_replicate]
    omega
  let bs := xs ++ (ys ++ rest)
  have full : bs.length = SimulationBatchBytes.size P r n L := by
    rw [List.length_append,length,size,SimulationBatchBytes.size]
  rw [← agree]
  refine ⟨bs,⟨full,head _,?_⟩,?_⟩
  · unfold bs
    rw [List.drop_left' length]
    exact tail rest
  · have assignment := collect_eq c h L slots r 0 [] bs
      (by rw [full,SimulationBatchBytes.size]; omega) (head _)
    rw [seen,List.reverse_nil,List.nil_append,Option.some.injEq] at assignment
    simp only [reference,← assignment,SimulationBatchBytes.background]
    unfold bs
    rw [List.drop_left' length]
    apply Eq.symm
    apply SimulationBackground.prefix_eq
    intro j hj
    change j < ans.draws at hj
    obtain ⟨b,hb,_,correct⟩ :=
      supplied (by rw [size]; omega) (tail rest) j hj
    rw [show ans.draws = _ from congrArg Result.draws agree] at hj
    obtain ⟨b',hb',_,correct'⟩ := given j hj
    cases Option.some.inj (hb'.symm.trans hb)
    exact correct'.symm.trans correct

theorem budget (law : NativeJoint.Xof h) {slots bg : Blocks}
    {out : Result (Output B A)} (ok : replay c h r n L pre k slots bg = some out) :
    ∃ vs oracle,
      let full := BatchSuite.install P h (SimulationBatch.layers vs.length 0 oracle vs)
      collect (SimulationSlotBytes.size P L) (SimulationSlotArray.replay c h) slots 0 r [] = some vs ∧
      vs.length = r ∧ NativeJoint.Xof full ∧
      ((join pre k vs).run full).1.length ≤ n ∧ out.value = (join pre k vs).value full := by
  simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨vs,seen,_,stream,yes⟩ := ok
  obtain ⟨draw,rfl,_⟩ := SimulationBackground.stream_iff.mp stream
  obtain ⟨a,ok,rfl⟩ := Option.map_eq_some_iff.mp yes
  obtain ⟨full,valid,cost⟩ := checked_value P h law vs n (join pre k vs) draw
  change (checked P h vs n (join pre k vs) draw).value = some a at ok
  rw [cost] at ok
  split at ok
  · rename_i fit
    refine ⟨vs,full,seen,?_,valid,fit,(Option.some.inj ok).symm⟩
    obtain ⟨xs,len,head⟩ := assemble (collect_ok seen)
    have assigned := collect_eq c h L slots r 0 [] (xs ++ [])
      (by rw [List.append_nil,len]; omega) (head _)
    rw [seen,List.reverse_nil,List.nil_append,Option.some.injEq] at assigned
    rw [assigned,SimulationBatchBytes.split_length]
  · contradiction

variable (f : BatchManifest.Profile r pre (BatchAdaptive.post k))

/-- The public budget already used for adaptive simulation pays for
    the capped observer, including all reached verification requests. -/
theorem sufficient (law : NativeJoint.Xof h) (bs : Bytes) {slots bg : Blocks}
    (ok : Compatible P r (f.Q+f.N) L slots bg bs
      (reference c h r (f.Q+f.N) L pre k bs).draws) :
    replay c h r (f.Q+f.N) L pre k slots bg =
      some (reference c h r (f.Q+f.N) L pre k bs) :=
  SimulationBatchStream.exact c h r _ L pre k law bs
    (SimulationBatch.join_budget f (SimulationBatchBytes.split_length ..)
      (SimulationBatchBytes.frames c h L r bs)) ok

-- Projection of a full uniform tape is used only to compare laws.
def project (m : Nat) (bs : Bytes) : Blocks :=
  fun i => some ⟨((bs.drop (i*m)).take m).toArray⟩

theorem uniform (s : Space P) :
    let n := f.Q + f.N
    let m := SimulationSlotBytes.size P L
    (s.suites.flatMap fun x =>
      (ProverBytes.tape (SimulationBatchBytes.size P r n L)).map fun bs =>
        (replay c (hashes x) r n L pre k (project m bs)
          (project 32 (bs.drop (r*m)))).map Result.value) =
    (SimulationBatchBytes.distribution c s r n L pre k).map some := by
  intro budget m
  rw [SimulationBatchBytes.distribution,List.map_flatMap]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x _
  rw [List.map_map]
  apply List.map_congr_left
  intro bs mem
  have covered (w n : Nat) (bytes : Bytes) : Covers (project w bytes) w 0 n bytes :=
    fun i _ => by rw [Nat.zero_add]; rfl
  rw [sufficient c _ r L pre k f (NativeWorld.xof x) bs
    ⟨LateMask.draw_length mem,covered _ _ bs,covered _ _ (bs.drop (r*m))⟩]
  rfl

/-- Under the existing profile, success is exactly agreement with a
    full run on all slots and the background bytes actually read. -/
theorem replay_iff (law : NativeJoint.Xof h)
    {slots bg : Blocks} {out : Result (Output B A)} :
    replay c h r (f.Q+f.N) L pre k slots bg = some out ↔
    ∃ bs, Compatible P r (f.Q+f.N) L slots bg bs out.draws ∧
      reference c h r (f.Q+f.N) L pre k bs = out := by
  constructor
  · exact completion c h r _ L pre k
  · rintro ⟨bs,ok,rfl⟩
    exact sufficient c h r L pre k f law bs ok

theorem reads {slots bg : Blocks} {out : Result (Output B A)}
    (ok : replay c h r n L pre k slots bg = some out) :
    out.draws ≤ out.reads ∧ out.reads ≤ n ∧
    (∀ i < r, ∃ a, slots i = some a ∧ a.size = SimulationSlotBytes.size P L) ∧
    (∀ i < out.draws, ∃ a, bg i = some a ∧ a.size = 32) := by
  simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨vs,seen,_,stream,yes⟩ := ok
  obtain ⟨draw,rfl,given⟩ := SimulationBackground.stream_iff.mp stream
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp yes
  obtain ⟨a,b⟩ := SimulationBackground.work
    (translate P h vs (cap n (join pre k vs)) n) draw
  refine ⟨a,b,fun i hi => by simpa using collect_ok seen i hi,fun i hi => ?_⟩
  obtain ⟨w,hit,size,_⟩ := given i hi
  exact ⟨w,hit,size⟩

#print axioms cap_run
#print axioms cap_budget
#print axioms checked_value
#print axioms cuts
#print axioms value_eq
#print axioms bounds
#print axioms exact
#print axioms completion
#print axioms budget
#print axioms sufficient
#print axioms uniform
#print axioms replay_iff
#print axioms reads
end No.SimulationBatchStream

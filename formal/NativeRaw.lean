import NativeNormalize

/- Conditional laws on ordinary byte streams in a fixed finite world.
   The input manifest is fixed before the experiment. A filter may use
   any other stream and the part of this one that precedes the draw. -/
namespace No.NativeRaw
open Classical Encoding NativeJoint NativeAddress NativeOwnership
open NativeFri (Suite)
open SingleRun (Reveal)
open FreshDraw (Fresh)
open ResidualSweep (Mode)
open PrimeField (Modulus)
variable {Ω A : Type} {hashes : Ω → Suite} {pool s t : List Ω} {alg : Engine}
  {msg : Bytes} {fuel j : Nat} {a : Address}

abbrev Support := List (Engine × Bytes)

def Agree (x y : Suite) (alg : Engine) (msg : Bytes) (j : Nat) :=
  ∀ g m n, (g,m) ≠ (alg,msg) ∨ n ≤ j*32 → stream x g m n = stream y g m n

-- Keep multiplicities on branches. Equality of the determining bytes
-- suffices to reproduce membership, even for rejected or unused draws.
def Blind (hashes : Ω → Suite) (pool s : List Ω) (alg : Engine) (msg : Bytes) (j : Nat) :=
  ∃ test : Ω → Bool, s = pool.filter test ∧
    ∀ x y, Agree (hashes x) (hashes y) alg msg j → test x = test y

theorem start (hashes : Ω → Suite) (pool : List Ω) (alg : Engine) (msg : Bytes) :
    Blind hashes pool pool alg msg 0 :=
  ⟨fun _ => true,(List.filter_eq_self.mpr (fun _ _ => rfl)).symm,fun _ _ _ => rfl⟩

theorem Blind.filter (base : Blind hashes pool s alg msg j) {k} (le : j ≤ k)
    (f : Ω → Bool) (same : ∀ x y, Agree (hashes x) (hashes y) alg msg k → f x = f y) :
    Blind hashes pool (s.filter f) alg msg k := by
  obtain ⟨test,rfl,constant⟩ := base
  refine ⟨fun x => f x && test x,List.filter_filter,?_⟩
  intro x y eq
  have small : Agree (hashes x) (hashes y) alg msg j := by
    intro g m n known
    exact eq _ _ _ (known.imp_right fun h => Nat.le_trans h (Nat.mul_le_mul_right _ le))
  dsimp only
  rw [same x y eq,constant x y small]

def chunk (h : Suite) (alg : Engine) (m : Bytes) (j : Nat) :=
  (stream h alg m (j*32+32)).drop (j*32)

-- Every supported input needs its initial block. Later blocks are
-- needed only for the rejection samplers and a path draw needs a
-- uniform 2048-byte prefix. No entropy is required in arbitrary tails.
structure Laws (hashes : Ω → Suite) (pool : List Ω) (fuel : Nat) (support : Support) : Prop where
  xof : ∀ ω, Xof (hashes ω)
  block : ∀ {s alg m j}, (alg,m) ∈ support →
    (j = 0 ∨ alg = .blake ∧ j < fuel ∧ (owner .blake m).isSome) →
    Blind hashes pool s alg m j →
    Fresh s (fun ω => chunk (hashes ω) alg m j) (2^256)
  paths : ∀ {s sc c ps last}, Admitted (.fri sc c ps (.terminal last)) →
    let m := (Address.fri sc c ps (.terminal last)).bytes
    (.blake,m) ∈ support → Blind hashes pool s .blake m 0 →
    Fresh s (fun ω => (hashes ω).b3 m (512*4)) (256^(512*4))

variable {support : Support}

theorem Laws.first (law : Laws hashes pool fuel support) (allowed : (alg,msg) ∈ support)
    (base : Blind hashes pool s alg msg 0) :
    Fresh s (fun ω => stream (hashes ω) alg msg 32) (2^256) :=
  law.block allowed (.inl rfl) base

theorem Laws.digest (law : Laws hashes pool fuel support) (allowed : (.blake,msg) ∈ support)
    (base : Blind hashes pool s .blake msg 0) :
    Fresh s (NativeJoint.digest law.xof msg) (2^256) := by
  intro d
  apply Nat.le_trans _ (law.first allowed base d.val)
  exact Nat.mul_le_mul_left _ (Distance.mono fun x _ eq => congrArg Subtype.val eq)

private theorem decoded (bs : Bytes) (size : bs.length = 32) :
    little 32 (Fin.ofNat (2^256) (decode bs)).val = bs := by
  have small := Encoding.decode_lt bs
  rw [size] at small
  rw [Fin.val_ofNat,Nat.mod_eq_of_lt small,← size,Encoding.little_decode]

private theorem Laws.word (law : Laws hashes pool fuel support)
    (allowed : (.blake,msg) ∈ support) (grouped : (owner .blake msg).isSome)
    (lt : j < fuel) (base : Blind hashes pool s .blake msg j) :
    Fresh s (fun ω => NativeRefusal.word (hashes ω) msg j) (2^256) := by
  intro x
  apply Nat.le_trans _ (law.block allowed (.inr ⟨rfl,lt,grouped⟩) base (little 32 x.val))
  apply Nat.mul_le_mul_left
  apply Distance.mono
  intro ω _ eq
  rw [← eq]
  apply Eq.symm
  apply decoded
  rw [List.length_drop]
  have h : ((hashes ω).b3 msg (j*32+32)).length = j*32+32 := (law.xof ω).size .blake _ _
  omega

theorem Laws.words (law : Laws hashes pool fuel support)
    (allowed : (.blake,msg) ∈ support) (grouped : (owner .blake msg).isSome)
    (p : Modulus) {k : Nat} (room : j+k ≤ fuel) (base : Blind hashes pool s .blake msg j) :
    NativeRefusal.Words hashes p msg j k s := by
  induction k generalizing s j with
  | zero => exact .endOfStream
  | succ k ih =>
    refine .read (fun ω _ => (law.xof ω).size .blake _ _)
      (law.word allowed grouped (by omega) base) (ih (by omega) ?_)
    apply base.filter (Nat.le_succ _)
    intro x y same
    have eq : (hashes x).b3 msg (j*32+32) = (hashes y).b3 msg (j*32+32) :=
      same .blake msg _ (.inr (by omega))
    have equal : NativeRefusal.word (hashes x) msg j = NativeRefusal.word (hashes y) msg j := by
      rw [NativeRefusal.word,NativeRefusal.word,eq]
    apply Bool.eq_iff_iff.mpr
    simp [equal]

noncomputable def part (s : List Ω) (read : Ω → A) (a : A) :=
  s.filter fun ω => decide (read ω = a)

theorem member {ω : Ω} {read : Ω → A} {v : A} :
    ω ∈ part s read v ↔ ω ∈ s ∧ read ω = v := by simp [part]

theorem Blind.part_eq (base : Blind hashes pool s alg msg j) (read : Ω → A)
    (same : ∀ x y, Agree (hashes x) (hashes y) alg msg j → read x = read y) (v : A) :
    Blind hashes pool (part s read v) alg msg j :=
  base.filter (Nat.le_refl _) _ (by intro x y eq; simp only [same x y eq])

-- Construct the exact fibers of the observed response. In particular
-- there is no split on any other component of the tape.
theorem reveal {s : List Ω} (read : Ω → A) (fallback : A) {next : List Ω → A → Prop}
    (stop : next [] fallback)
    (each : ∀ v, part s read v ≠ [] → next (part s read v) v) : Reveal read next s := by
  by_cases empty : s = []
  · subst s
    exact .answer (by simp) stop
  obtain ⟨ω,mem⟩ := List.exists_mem_of_ne_nil s empty
  let a := read ω
  let test := fun v => decide (read v = a)
  have smaller : (s.filter fun v => !test v).length < s.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨ω,mem,by simp [test,a]⟩
  apply Reveal.split (List.filter_append_perm test s).symm
  · exact .answer (fun _ h => (member.mp h).2)
      (each a (List.ne_nil_of_mem (member.mpr ⟨mem,rfl⟩)))
  apply reveal read fallback stop
  intro b live
  have ne : b ≠ a := by
    intro eq
    apply live
    subst b
    simp [part,List.filter_eq_nil_iff,test]
  have keep : part (s.filter fun v => !test v) read b = part s read b := by
    rw [part,part,List.filter_filter]
    congr 1
    funext v
    by_cases hit : read v = b <;> simp [test,hit,ne]
  rw [keep] at live ⊢
  exact each b live
termination_by s.length
decreasing_by exact smaller

-- A refusal may consult the entire first stream without revealing
-- any part of the next distinct one.
private def Free (hashes : Ω → Suite) (pool s : List Ω) (support : Support) (m : Bytes) :=
  (Engine.blake,m) ∈ support ∧ (owner .blake m).isSome ∧ Blind hashes pool s .blake m 0

private theorem Laws.counters (law : Laws hashes pool fuel support) (p : Modulus)
    (msg : Bytes) (n : Nat) (shift : PrimeField.Residue p) (is : List Nat)
    (distinct : (is.map fun i => msg ++ little 4 i).Nodup)
    (free : ∀ m ∈ is.map (fun i => msg ++ little 4 i), Free hashes pool s support m) :
    NativeRefusal.Counters hashes fuel p msg n shift is s := by
  induction is generalizing s with
  | nil => exact .stop
  | cons i is ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    rw [List.map_cons,List.forall_mem_cons] at free
    refine .step (law.words free.1.1 free.1.2.1 p (by simp) free.1.2.2) (ih distinct.2 ?_)
    intro b hb
    obtain ⟨permit,grouped,base⟩ := free.2 b hb
    refine ⟨permit,grouped,base.filter (Nat.le_refl _) _ ?_⟩
    intro x y same
    have ne : msg ++ little 4 i ≠ b := by intro eq; exact distinct.1 (eq.symm ▸ hb)
    have eq := NativeFri.challenge_eq (msg:=msg ++ little 4 i) (hash:=hashes x) (alt:=hashes y)
      (fun j => same .blake _ j (.inl (by simp [ne]))) fuel p
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    apply iff_of_eq
    congr 1

private theorem Laws.vector (law : Laws hashes pool fuel support) (p : Modulus)
    (sc : Scope) (c : Bytes) (is : List Nat)
    (distinct : (is.map fun i => (Address.weight sc c i).bytes).Nodup)
    (free : ∀ m ∈ is.map (fun i => (Address.weight sc c i).bytes), Free hashes pool s support m) :
    NativeCharge.VectorWords hashes p fuel sc c is s := by
  induction is generalizing s with
  | nil => trivial
  | cons i is ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    rw [List.map_cons,List.forall_mem_cons] at free
    refine ⟨law.words free.1.1 free.1.2.1 p (by simp) free.1.2.2,?_⟩
    apply reveal _ (.error .exhausted) (by simp)
    intro answer _
    refine ⟨fun _ hx => member.mp hx,?_⟩
    cases answer with
    | error => trivial
    | ok v =>
      apply ih distinct.2
      intro b hb
      obtain ⟨permit,grouped,base⟩ := free.2 b hb
      refine ⟨permit,grouped,base.part_eq _ ?_ _⟩
      intro x y same
      have ne : (Address.weight sc c i).bytes ≠ b := by intro eq; exact distinct.1 (eq.symm ▸ hb)
      exact NativeFri.challenge_eq (msg:=(Address.weight sc c i).bytes)
        (fun j => same .blake _ j (.inl (by simp [ne]))) fuel p

theorem Laws.field (law : Laws hashes pool fuel support) (m : Mode) (p : Record.Plan)
    (admit : Admitted a) (field : a.stage ≠ .candidate)
    (covered : ∀ b ∈ blocks a, (Engine.blake,b) ∈ support)
    (new : ∀ b ∈ blocks a, Blind hashes pool s .blake b 0) :
    NativeHistory.Raw m p hashes fuel s a := by
  have distinct := nodup admit.1
  have free (b) (hb : b ∈ blocks a) : Free hashes pool s support b :=
    ⟨covered b hb,by rw [(blake_iff admit).mpr hb]; rfl,new b hb⟩
  cases a with
  | candidate => contradiction
  | outside sc i =>
    intro sel _ align
    let z := NativeExposure.startShift sel sc
    let msg := NativeRefusal.pointMessage sel.field sc.pin (NativeExposure.header m p sc) z
    have eq : (List.range' 0 128).map (fun i => msg ++ little 4 i) =
        blocks (.outside sc i) := by
      rw [← List.range_eq_range',blocks]
      refine List.map_congr_left fun k _ => ?_
      change (Address.outside
        (scope sc.pin ⟨none,sc.size,sc.table,[]⟩ z) k).bytes = _
      rw [show scope sc.pin ⟨none,sc.size,sc.table,[]⟩ z = sc from align]
    exact law.counters sel.field msg _ _ _ (by rw [eq]; exact distinct)
      (by rw [eq]; exact free)
  | weight sc c i =>
    intro sel _ _
    exact law.vector sel.field sc c _ distinct free
  | fri sc c ps last =>
    obtain ⟨cover,own,base⟩ := free _ List.mem_cons_self
    cases last with
    | root => intro sel _ _; exact law.words cover own _ (by simp) base
    | terminal =>
      intro sel _ _
      have small := depth admit.2
      exact ⟨Nat.le_trans small (by decide),fun ω _ => (law.xof ω).size .blake _ _,
        law.paths admit cover base⟩

theorem Laws.candidate (law : Laws hashes pool fuel support) (m : Mode) (p : Record.Plan)
    {pin i} (allowed : (Engine.shake,PriorFixation.projection pin i) ∈ support)
    (base : Blind hashes pool s .shake (PriorFixation.projection pin i) 0) :
    NativeHistory.Raw m p hashes fuel s (.candidate pin i) :=
  law.first allowed base

-- Whole-stream revelation of a BLAKE3 group touches only those inputs.
theorem reply_eq {x y : Suite} (field : a.stage ≠ .candidate)
    (same : ∀ m ∈ blocks a, ∀ n, x.b3 m n = y.b3 m n) :
    NativeSearch.reply x a = NativeSearch.reply y a := by
  funext i n
  cases a with
  | candidate => contradiction
  | outside sc _ =>
    exact same _ (List.mem_map.mpr ⟨i%128,List.mem_range.mpr (Nat.mod_lt _ (by decide)),rfl⟩) _
  | weight sc c _ =>
    exact same _ (List.mem_map.mpr ⟨i%15,List.mem_range.mpr (Nat.mod_lt _ (by decide)),rfl⟩) _
  | fri => exact same _ List.mem_cons_self _

namespace Example

-- A single supported SHAKE input with a uniform initial block and
-- deterministic continuation. All other streams carry no information
-- about the block. This specifies the tapes symbolically.
def one (m : Bytes) (x : Nat) : Suite :=
  ⟨fun _ n => little n 0,fun b n => little n (if b = m then x else 0)⟩

private theorem take (n k x : Nat) (le : k ≤ n) : (little n x).take k = little k x := by
  induction k generalizing n x with
  | zero => simp [little]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => rw [little,little,List.take_succ_cons,ih n _ (by omega)]

theorem finite (m : Bytes) (fuel : Nat) :
    0 ∈ List.range (256^32) ∧ Laws (one m) (List.range (256^32)) fuel [(.shake,m)] := by
  refine ⟨List.mem_range.mpr (by decide),?_,?_,?_⟩
  · intro x
    constructor
    · intro g b n
      cases g <;> exact little_length ..
    · intro g b i n le
      cases g <;> exact take n i _ le
  · intro s alg b j allowed needed base
    obtain ⟨e,g⟩ := Prod.mk.inj (List.mem_singleton.mp allowed)
    subst alg b
    obtain rfl : j = 0 := needed.resolve_right (by simp)
    have agree (x y : Nat) : Agree (one m x) (one m y) .shake m 0 := by
      intro g b n known
      cases g with
      | blake => rfl
      | shake =>
        by_cases eq : b = m
        · subst b
          have small : n = 0 := by simpa using known
          subst n
          rfl
        · simp [stream,one,eq]
    obtain ⟨test,filtered,fixed⟩ := base
    intro d
    by_cases hit : test 0 = true
    · rw [filtered,List.filter_eq_self.mpr (fun x _ => (fixed x 0 (agree x 0)).trans hit)]
      have unique : Distance.count (List.range (256^32))
          (fun x => chunk (one m x) .shake m 0 = d) ≤ 1 := by
        apply Distance.unique List.nodup_range
        intro x hx y hy a b
        have eq := a.trans b.symm
        simp [chunk,stream,one] at eq
        exact (roundtrip (List.mem_range.mp hx)).symm.trans
          ((congrArg decode eq).trans (roundtrip (List.mem_range.mp hy)))
      apply Nat.le_trans (Nat.mul_le_mul_left _ unique)
      rw [Nat.mul_one,List.length_range]
      exact Nat.le_refl _
    · rw [filtered,List.filter_eq_nil_iff.mpr (fun x _ h => hit ((fixed 0 x (agree 0 x)).trans h))]
      exact Nat.le_refl _
  · intro s sc c ps last _ m impossible
    simp at impossible

end Example

#print axioms reveal
#print axioms Laws.words
#print axioms Laws.candidate
#print axioms Laws.field
#print axioms Laws.digest
#print axioms Example.finite
end No.NativeRaw

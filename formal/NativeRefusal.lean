import FieldDraw
import NativeFri

/- Finite-sampling completeness costs for a selected, certified field.
   The experiment starts at a fixed conditional history, including the
   message prefix. Each reached 32-byte block must be fresh there.
   Neither this premise nor XOF length is derived from BLAKE3. -/
namespace No.NativeRefusal
open Classical NativeFri Encoding PrimeField FieldDraw Distance FreshDraw
variable {Ω : Type} {s : List Ω} {hash : Ω → Suite} {p : Modulus}
  {msg : Bytes} {j fuel n : Nat}

def word (hash : Suite) (msg : Bytes) (j : Nat) : Raw :=
  Fin.ofNat _ (decode ((hash.b3 msg (j*32+32)).drop (j*32)))

theorem mask_eq (hash : Suite) (msg : Bytes) (j : Nat) :
    mask (word hash msg j) = maskedBlock hash msg j := by
  rw [mask,Nat.and_two_pow_sub_one_eq_mod,word,Fin.val_ofNat]
  exact Nat.mod_mod_of_dvd _ (by exact ⟨4,rfl⟩ : 2^254 ∣ 2^256)

-- Freshness is required only on tapes which reach the indicated
-- block of this message. The budget counts words.
inductive Words (hash : Ω → Suite) (p : Modulus) (msg : Bytes) :
    Nat → Nat → List Ω → Prop where
  | endOfStream {j s} : Words hash p msg j 0 s
  | read {j fuel s}
      (size : ∀ ω ∈ s, ((hash ω).b3 msg (j*32+32)).length = j*32+32)
      (fresh : Fresh s (fun ω => word (hash ω) msg j) (2^256))
      (next : Words hash p msg (j+1) fuel
        (drop s (fun ω => mask (word (hash ω) msg j) < p.q))) :
      Words hash p msg j (fuel+1) s

private theorem step (h : Suite) (ok : (h.b3 msg (j*32+32)).length = j*32+32) :
    draw h p msg (j*32) (fuel+1) =
      if mask (word h msg j) < p.q then .ok ((encoding p).cast (mask (word h msg j)))
      else draw h p msg ((j+1)*32) fuel := by
  rw [draw,mask_eq,Nat.succ_mul]
  have eq : (if (h.b3 msg (j*32+32)).length = j*32+32 then
      Except.ok (ε:=Error) (h.b3 msg (j*32+32)) else .error .badLength) = .ok (h.b3 msg (j*32+32)) :=
    if_pos ok
  change ((if (h.b3 msg (j*32+32)).length = j*32+32 then
      Except.ok (ε:=Error) (h.b3 msg (j*32+32)) else .error .badLength) >>= _) = _
  rw [eq]
  rfl

private theorem half {w : Ω → Raw} (large : 2^253 < p.q) (law : Fresh s w (2^256)) :
    2 * (drop s (fun ω => mask (w ω) < p.q)).length ≤ s.length := by
  have le := Nat.le_trans (noncanonical (q:=p.q) law)
    (Nat.mul_le_mul_right _ (show 2^254 - p.q ≤ 2^253 by omega))
  have eq : (drop s (fun ω => mask (w ω) < p.q)).length =
      count s (fun ω => ¬mask (w ω) < p.q) := by
    rw [← filter_count]
    unfold drop
    congr 2
    funext ω
    by_cases h : mask (w ω) < p.q <;> simp [h]
  rw [eq]
  omega

private theorem count_perm {a b : List Ω} (perm : a.Perm b) (P : Ω → Prop) :
    count a P = count b P := by
  rw [← filter_count,← filter_count]
  exact (perm.filter _).length_eq

private theorem count_all {P : Ω → Prop} (all : ∀ ω ∈ s, P ω) :
    count s P = s.length := by
  rw [← filter_count,List.filter_eq_self.mpr (by simpa)]

-- Interpret completed draws and exhaustion on the original tapes.
theorem partition (large : 2^253 < p.q) (cap : p.q ≤ 2^254) (words : Words hash p msg j fuel s)
    (read : Ω → Residue p)
    (same : ∀ ω ∈ s, ∀ u, draw (hash ω) p msg (j*32) fuel = .ok u → read ω = u) :
    ∃ yes no, Challenge (encoding p) read s yes no ∧
      (∀ ω ∈ yes, draw (hash ω) p msg (j*32) fuel = .ok (read ω)) ∧
      (∀ ω ∈ no, draw (hash ω) p msg (j*32) fuel = .error .exhausted) ∧
      2^fuel * no.length ≤ s.length := by
  induction words with
  | endOfStream => exact ⟨[],_,.pending,by simp,fun _ _ => rfl,by simp⟩
  | @read j fuel s size law next ih =>
    let ok := fun ω => mask (word (hash ω) msg j) < p.q
    have take (ω) (h : ω ∈ keep s ok) :
        draw (hash ω) p msg (j*32) (fuel+1) =
          .ok ((encoding p).cast (mask (word (hash ω) msg j))) := by
      rw [step _ (size ω (List.mem_filter.mp h).1),if_pos]
      simpa [keep,ok] using (List.mem_filter.mp h).2
    have skip (ω) (h : ω ∈ drop s ok) :
        draw (hash ω) p msg (j*32) (fuel+1) =
          draw (hash ω) p msg ((j+1)*32) fuel := by
      rw [step _ (size ω (List.mem_filter.mp h).1),if_neg]
      simpa [drop,ok] using (List.mem_filter.mp h).2
    obtain ⟨yes,no,tree,hit,fail,bound⟩ := ih
      (fun ω h u got => same ω (List.mem_filter.mp h).1 u ((skip ω h).trans got))
    have whole : (drop s ok).Perm (yes ++ no) := (tree.bound cap).1
    refine ⟨_,_,.draw _ law (fun ω h => same ω (List.mem_filter.mp h).1 _ (take ω h)) tree,?_,?_,?_⟩
    · intro ω h
      rcases List.mem_append.mp h with first | later
      · rw [same ω (List.mem_filter.mp first).1 _ (take ω first)]
        exact take ω first
      exact (skip ω (whole.mem_iff.mpr (List.mem_append_left _ later))).trans (hit ω later)
    · intro ω h
      exact (skip ω (whole.mem_iff.mpr (List.mem_append_right _ h))).trans (fail ω h)
    · rw [Nat.pow_succ',Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ bound) (half large law)

private def retry (shift : Residue p) (n : Nat) : Except Error (Residue p) → Prop
  | .error _ => False
  | .ok u => ¬eligible n shift u

private theorem sizes {k a w} (passed : PrimeCheck.test k a = some w) :
    2^253 < (checked passed).q ∧ (checked passed).q ≤ 2^254 :=
  let h := PrimeCheck.range (PrimeCheck.test_iff.mp passed).1
  ⟨h.1,Nat.le_of_lt h.2.1⟩

private theorem field (large : 2^253 < p.q) (cap : p.q ≤ 2^254)
    (words : Words hash p msg 0 fuel s) :
    (∀ ω ∈ s, ∀ e, NativeFri.challenge (hash ω) fuel p msg = .error e → e = .exhausted) ∧
    2^fuel * count s (fun ω => NativeFri.challenge (hash ω) fuel p msg = .error .exhausted) ≤ s.length ∧
    ∀ (shift : Residue p) (n : Nat), 0 < n → n ≤ 2^15 →
      4 * count s (fun ω => retry shift n (NativeFri.challenge (hash ω) fuel p msg)) ≤ s.length := by
  let read := fun ω => (NativeFri.challenge (hash ω) fuel p msg).toOption.getD 0
  obtain ⟨yes,no,tree,hit,fail,small⟩ :=
    partition large cap words read (by
      intro ω _ u h
      change NativeFri.challenge (hash ω) fuel p msg = .ok u at h
      simp [read,h,Except.toOption])
  change ∀ ω ∈ yes, NativeFri.challenge (hash ω) fuel p msg = .ok (read ω) at hit
  change ∀ ω ∈ no, NativeFri.challenge (hash ω) fuel p msg = .error .exhausted at fail
  obtain ⟨perm,law⟩ := tree.bound cap
  refine ⟨?_,?_,?_⟩
  · intro ω h e err
    rcases List.mem_append.mp (perm.mem_iff.mp h) with done | endDraw
    · rw [hit ω done] at err; contradiction
    · rw [fail ω endDraw] at err; exact (Except.error.inj err).symm
  · rw [count_perm perm,Proximity.count_append,
      count_zero (fun ω h => by rw [hit ω h]; simp),count_all fail,Nat.zero_add]
    exact small
  intro shift n pos width
  rw [count_perm perm,Proximity.count_append,
    count_zero (xs:=no) (by intro ω h; rw [fail ω h]; exact id),Nat.add_zero]
  have mass := excluded shift law pos
  have factor : 4 * (1+5*n) ≤ p.q := by omega
  have fit : yes.length ≤ s.length := by rw [perm.length_eq,List.length_append]; omega
  apply Nat.le_trans _ fit
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p.q by omega)
  rw [Nat.mul_left_comm]
  apply Nat.le_trans _ (Nat.mul_le_mul_right yes.length factor)
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ mass
  exact Nat.mul_le_mul_left _ (mono fun ω h => by rw [hit ω h]; exact id)

theorem challenge {k a w} (passed : PrimeCheck.test k a = some w)
    (words : Words hash (checked passed) msg 0 fuel s) :
    2^fuel * count s (fun ω =>
      NativeFri.challenge (hash ω) fuel (checked passed) msg = .error .exhausted) ≤ s.length :=
  (field (sizes passed).1 (sizes passed).2 words).2.1

theorem any_error {k a w} (passed : PrimeCheck.test k a = some w)
    (words : Words hash (checked passed) msg 0 fuel s) :
    2^fuel * count s (fun ω =>
      ∃ e, NativeFri.challenge (hash ω) fuel (checked passed) msg = .error e) ≤ s.length := by
  apply Nat.le_trans _ (challenge passed words)
  apply Nat.mul_le_mul_left
  apply mono
  rintro ω h ⟨e,err⟩
  rw [(field (sizes passed).1 (sizes passed).2 words).1 ω h e err] at err
  exact err

def pointMessage (p : Modulus) (integer : Bytes) (header : Public) (shift : Residue p) :=
  "No/trace/open/v1".toUTF8.data.toList ++ integer ++ little 32 p.q ++ little 32 (val p shift) ++
    little 8 header.size ++ header.table

private def trial (h : Suite) (fuel : Nat) (p : Modulus) (msg : Bytes) (i : Nat) :=
  NativeFri.challenge h fuel p (msg ++ little 4 i)

-- Only a completed field draw that fails the outside tests advances
-- the counter. An exhausted field draw stops immediately.
inductive Counters (hash : Ω → Suite) (fuel : Nat) (p : Modulus)
    (msg : Bytes) (n : Nat) (shift : Residue p) : List Nat → List Ω → Prop where
  | stop {s} : Counters hash fuel p msg n shift [] s
  | step {s i is}
      (draw : Words hash p (msg ++ little 4 i) 0 fuel s)
      (next : Counters hash fuel p msg n shift is
        (keep s (fun ω => retry shift n (trial (hash ω) fuel p msg i)))) :
      Counters hash fuel p msg n shift (i::is) s

private def loop (h : Suite) (fuel : Nat) (p : Modulus) (msg : Bytes)
    (size : Nat) (shift : Residue p) (is : List Nat) : Except Error (Residue p) := do
  for i in is do
    let u ← trial h fuel p msg i
    if u ≠ 0 ∧ u^(size/4) ≠ 1 ∧ u^size ≠ shift^size then return u
  throw .outsideExhausted

private theorem run (h : Suite) (integer : Bytes) (head : Public) (shift : Residue p) :
    outsidePoint h fuel p integer head shift =
      loop h fuel p (pointMessage p integer head shift) head.size shift (List.range' 0 128) := by
  unfold outsidePoint
  dsimp only
  rw [Std.Range.forIn_eq_forIn_range']
  rfl

private theorem loop_step (h : Suite) (shift : Residue p) (i : Nat) (is : List Nat) :
    loop h fuel p msg (4*n) shift (i::is) =
      match trial h fuel p msg i with
      | .error e => .error e
      | .ok u => if eligible n shift u then .ok u else loop h fuel p msg (4*n) shift is := by
  unfold loop
  rw [List.forIn_cons]
  dsimp only
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  cases trial h fuel p msg i with
  | error e => rfl
  | ok u =>
    dsimp only [eligible]
    split
    · next ok => simp [ok,bind,Except.bind,pure,Except.pure]
    · next no => simp [no,bind,Except.bind,pure,Except.pure]

private theorem split_count (s : List Ω) (now more later : Ω → Prop) {event : Ω → Prop}
    (cover : ∀ ω ∈ s, event ω → now ω ∨ (more ω ∧ later ω)) :
    count s event ≤ count s now + count (keep s more) later := by
  apply Nat.le_trans (mono cover)
  apply Nat.le_trans (union s)
  apply Nat.add_le_add_left
  rw [← filter_count,← filter_count,keep,List.filter_filter]
  simp [Bool.and_comm]

private theorem loop_bound (large : 2^253 < p.q) (cap : p.q ≤ 2^254)
    (pos : 0 < n) (width : n ≤ 2^15) {shift : Residue p} {is : List Nat}
    (laws : Counters hash fuel p msg n shift is s) :
    let result := fun ω => loop (hash ω) fuel p msg (4*n) shift is
    (∀ ω ∈ s, ∀ e, result ω = .error e → e = .exhausted ∨ e = .outsideExhausted) ∧
    2^fuel * count s (fun ω => result ω = .error .exhausted) ≤ 2 * s.length ∧
    4^is.length * count s (fun ω => result ω = .error .outsideExhausted) ≤ s.length := by
  induction laws with
  | stop =>
    have eq (ω) : loop (hash ω) fuel p msg (4*n) shift [] = .error .outsideExhausted := rfl
    dsimp only
    simp only [eq,Except.error.injEq]
    refine ⟨fun _ _ _ h => Or.inr h.symm,?_,?_⟩
    · rw [count_zero (by simp),Nat.mul_zero]; exact Nat.zero_le _
    · rw [count_all (by simp),List.length_nil,Nat.pow_zero,Nat.one_mul]; exact Nat.le_refl _
  | @step s i is draw next ih =>
    let first := fun ω => trial (hash ω) fuel p msg i
    let more := fun ω => retry shift n (first ω)
    let tail := fun ω => loop (hash ω) fuel p msg (4*n) shift is
    let result := fun ω => loop (hash ω) fuel p msg (4*n) shift (i::is)
    obtain ⟨errors,inner,outer⟩ := field large cap draw
    have few : 4 * (keep s more).length ≤ s.length := by
      rw [keep,filter_count]
      exact outer shift n pos width
    have hit (ω : Ω) (h : ω ∈ s) (e) (bad : result ω = .error e) :
        (first ω = .error .exhausted ∧ e = .exhausted) ∨
          (more ω ∧ tail ω = .error e) := by
      rw [show result ω = _ from loop_step (hash ω) shift i is] at bad
      cases d : trial (hash ω) fuel p msg i with
      | error t =>
        have f := errors ω h t d
        rw [d,f] at bad
        cases bad
        exact Or.inl ⟨f ▸ d,rfl⟩
      | ok u =>
        rw [d] at bad
        dsimp only at bad
        split at bad
        · contradiction
        · next no => exact Or.inr ⟨by unfold more first; rw [d]; exact no,bad⟩
    refine ⟨?_,?_,?_⟩
    · intro ω h e bad
      rcases hit ω h e bad with now | ⟨go,late⟩
      · exact Or.inl now.2
      exact ih.1 ω (List.mem_filter.mpr ⟨h,decide_eq_true go⟩) e late
    · have split := split_count s (fun ω => first ω = .error .exhausted) more
        (fun ω => tail ω = .error .exhausted) (event:=fun ω => result ω = .error .exhausted)
        (fun ω h bad => (hit ω h _ bad).imp_left And.left)
      apply Nat.le_trans (Nat.mul_le_mul_left _ split)
      rw [Nat.mul_add]
      have small : s.length + 2 * (keep s more).length ≤ 2*s.length := by omega
      exact Nat.le_trans (Nat.add_le_add inner ih.2.1) small
    · have split := split_count s (fun _ => False) more (fun ω => tail ω = .error .outsideExhausted)
        (event:=fun ω => result ω = .error .outsideExhausted)
        (fun ω h bad => (hit ω h _ bad).imp_left (fun now => by cases now.2))
      rw [count_zero (P:=fun _ => False) (by simp),Nat.zero_add] at split
      rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc]
      apply Nat.le_trans _ few
      exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ split) ih.2.2)

variable {k a w : Nat} {text : String} {head : Public} {integer : Bytes}

-- All 128 requests have the public opening tag and a four-byte counter.
theorem request_length (parsed : parse text = some head) (pin : integer.length = 32)
    (shift : Residue p) (i : Nat) :
    (pointMessage p integer head shift ++ little 4 i).length = 156 := by
  simp only [pointMessage,List.length_append,pin,little_length,(parse_widths parsed).1]
  rfl


-- Bound the mass of every successful point. Keep all failures in the
-- other part of the permutation, including inner and outer exhaustion.
def Completed {F : Type} [OfNat F 0] (s : List Ω) (read : Ω → Except Error F) (q : Nat) :=
  let val := fun ω => (read ω).toOption.getD 0
  ∃ yes no, s.Perm (yes ++ no) ∧ Fresh yes val q ∧
    (∀ ω ∈ yes, read ω = .ok (val ω)) ∧ (∀ ω ∈ no, ∀ u, read ω ≠ .ok u)

private theorem complete_loop (large : 2^253 < p.q) (cap : p.q ≤ 2^254)
    (pos : 0 < n) {shift : Residue p} {is : List Nat}
    (laws : Counters hash fuel p msg n shift is s) :
    Completed s (fun ω => loop (hash ω) fuel p msg (4*n) shift is) (p.q-1-5*n) := by
  induction laws with
  | stop => exact ⟨[],_,List.Perm.refl _,fun _ => Nat.le_refl _,by simp,fun _ _ _ h => by contradiction⟩
  | @step s i is words _ ih =>
    let first := fun ω => trial (hash ω) fuel p msg i
    let z := fun ω => (first ω).toOption.getD 0
    let more := fun ω => retry shift n (first ω)
    let tail := fun ω => loop (hash ω) fuel p msg (4*n) shift is
    let out := fun ω => loop (hash ω) fuel p msg (4*n) shift (i::is)
    let good := fun ω => eligible n shift (z ω)
    obtain ⟨done,pending,tree,hit,fail,_⟩ := partition large cap words z (by
      intro ω _ u got
      change first ω = .ok u at got
      simp [z,got,Except.toOption])
    change ∀ ω ∈ done, first ω = .ok (z ω) at hit
    change ∀ ω ∈ pending, first ω = .error .exhausted at fail
    obtain ⟨perm,law⟩ := tree.bound cap
    have rest : (keep s more).Perm (drop done good) := by
      have eq := perm.filter (fun ω => decide (more ω))
      have empty : keep pending more = [] :=
        List.filter_eq_nil_iff.mpr (by intro ω h; simp [more,fail ω h,retry])
      unfold keep at empty
      rw [List.filter_append,empty,List.append_nil] at eq
      apply List.Perm.trans eq
      apply List.Perm.of_eq
      apply List.filter_congr
      intro ω h
      simp [more,hit ω h,retry,good]
    have now (ω) (h : ω ∈ keep done good) : out ω = .ok (z ω) := by
      obtain ⟨mem,ok⟩ := List.mem_filter.mp h
      rw [show out ω = _ from loop_step (hash ω) shift i is]
      change (match first ω with
        | .error e => Except.error e
        | .ok u => if eligible n shift u then Except.ok u else tail ω) = _
      rw [hit ω mem]
      exact if_pos (of_decide_eq_true ok)
    have later (ω) (h : ω ∈ keep s more) : out ω = tail ω := by
      have skip := of_decide_eq_true (List.mem_filter.mp h).2
      rw [show out ω = _ from loop_step (hash ω) shift i is]
      change (match first ω with
        | .error e => Except.error e
        | .ok u => if eligible n shift u then Except.ok u else tail ω) = _
      unfold more at skip
      cases f : first ω <;> rw [f] at skip
      · contradiction
      · exact if_neg skip
    obtain ⟨yes,no,split,valid,ok,err⟩ := ih
    have part : s.Perm ((keep done good ++ yes) ++ (no ++ pending)) := by
      rw [List.append_assoc,← List.append_assoc yes]
      apply perm.trans
      rw [← List.append_assoc]
      apply List.Perm.append_right
      exact (List.filter_append_perm _ _).symm.trans
        (List.Perm.append_left _ (rest.symm.trans split))
    refine ⟨_,_,part,?_,?_,?_⟩
    · intro x
      rw [Proximity.count_append,Nat.mul_add,List.length_append]
      apply Nat.add_le_add
      · exact Nat.le_trans (Nat.mul_le_mul_left _ (mono fun ω h eq => by
          change (out ω).toOption.getD 0 = x at eq
          simpa [now ω h,Except.toOption] using eq))
          (point shift law pos (by omega) x)
      · apply Nat.le_trans _ (valid x)
        apply Nat.mul_le_mul_left
        apply mono
        intro ω h eq
        change (out ω).toOption.getD 0 = x at eq
        rw [later ω (split.mem_iff.mpr (List.mem_append_left _ h))] at eq
        exact eq
    · intro ω h
      change out ω = .ok ((out ω).toOption.getD 0)
      rcases List.mem_append.mp h with h|h
      · simp [now ω h,Except.toOption]
      · rw [later ω (split.mem_iff.mpr (List.mem_append_left _ h))]
        exact ok ω h
    · intro ω h u
      change out ω ≠ .ok u
      rcases List.mem_append.mp h with h|h
      · rw [later ω (split.mem_iff.mpr (List.mem_append_right _ h))]
        exact err ω h u
      · rw [show out ω = _ from loop_step (hash ω) shift i is,show trial _ _ _ _ i = _ from fail ω h]
        simp

theorem outside_law (passed : PrimeCheck.test k a = some w)
    (width : head.size = 4*n) (pos : 0 < n) (shift : Residue (checked passed))
    (laws : Counters hash fuel (checked passed) (pointMessage (checked passed) integer head shift)
      n shift (List.range' 0 128) s) :
    Completed s (fun ω => outsidePoint (hash ω) fuel (checked passed) integer head shift)
      ((checked passed).q-1-5*n) := by
  have h := complete_loop (sizes passed).1 (sizes passed).2 pos laws
  rw [← width] at h
  simpa only [run] using h

theorem outside_errors (passed : PrimeCheck.test k a = some w)
    (parsed : parse text = some head) (shift : Residue (checked passed))
    (laws : Counters hash fuel (checked passed) (pointMessage (checked passed) integer head shift)
      (head.size/4) shift (List.range' 0 128) s) :
    let result := fun ω => outsidePoint (hash ω) fuel (checked passed) integer head shift
    (∀ ω ∈ s, ∀ e, result ω = .error e → e = .exhausted ∨ e = .outsideExhausted) ∧
    2^fuel * count s (fun ω => result ω = .error .exhausted) ≤ 2 * s.length ∧
    4^128 * count s (fun ω => result ω = .error .outsideExhausted) ≤ s.length := by
  obtain ⟨lo,hi,power⟩ := parse_size parsed
  have min : 3 ≤ head.size.log2 := (Nat.le_log2 (by omega)).mpr lo
  have quarter : 4*(head.size/4) = head.size := by
    have eq : 2^(head.size.log2-2)*4 = head.size := by
      rw [show 4 = 2^2 from rfl,← Nat.pow_add,Nat.sub_add_cancel (by omega),power]
    omega
  have cost := loop_bound (sizes passed).1 (sizes passed).2 (by omega) (by omega) laws
  rw [quarter,List.length_range'] at cost
  simpa only [run] using cost

-- CheckProjection allows 256 words per field challenge. At most a
-- quarter of the tapes reach each subsequent counter, so the inner
-- costs sum to at most twice the first cost. A third unit of 2^(-256)
-- covers exhaustion of all 128 counters.
theorem runtime (passed : PrimeCheck.test k a = some w)
    (parsed : parse text = some head) (shift : Residue (checked passed))
    (laws : Counters hash 256 (checked passed) (pointMessage (checked passed) integer head shift)
      (head.size/4) shift (List.range' 0 128) s) :
    2^256 * count s (fun ω =>
      ∃ e, outsidePoint (hash ω) 256 (checked passed) integer head shift = .error e) ≤
      3 * s.length := by
  obtain ⟨errors,inner,outer⟩ := outside_errors passed parsed shift laws
  let result := fun ω => outsidePoint (hash ω) 256 (checked passed) integer head shift
  have cover : count s (fun ω => ∃ e, result ω = .error e) ≤
      count s (fun ω => result ω = .error .exhausted) +
      count s (fun ω => result ω = .error .outsideExhausted) := by
    apply Nat.le_trans _ (union s)
    apply mono
    rintro ω h ⟨e,err⟩
    rcases errors ω h e err with rfl | rfl
    · exact Or.inl err
    · exact Or.inr err
  apply Nat.le_trans (Nat.mul_le_mul_left _ cover)
  rw [Nat.mul_add,show 3*s.length = 2*s.length + s.length by omega]
  exact Nat.add_le_add inner outer

-- With deterministic zero blocks the first word is canonical but
-- never outside. A zero budget instead stops at the first inner draw.
-- These controls exercise the errors without a randomness premise.
private def tiny : Modulus := ⟨2,by
  refine ⟨by decide,fun d h => ?_⟩
  have := Nat.le_of_dvd (by decide : 0 < 2) h
  have := Nat.pos_of_dvd_of_pos h (by decide : 0 < 2)
  omega⟩

private def refusal (fuel : Nat) :=
  let zeros := fun (_ : Bytes) (k : Nat) => List.replicate k (0 : UInt8)
  match outsidePoint ⟨zeros,zeros⟩ fuel tiny [] ⟨none,8,[],[]⟩ 1 with
  | .error e => some e
  | .ok _ => none

#guard refusal 0 == some .exhausted
#guard refusal 1 == some .outsideExhausted

#print axioms challenge
#print axioms any_error
#print axioms request_length
#print axioms outside_law
#print axioms outside_errors
#print axioms runtime
end No.NativeRefusal

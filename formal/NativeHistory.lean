import NativeSearch

/- All earlier scoped inputs are derived from the first-exposure order
   and equality of replies on a branch. No success condition is imposed
   on selection, rejection sampling or the final verification. -/
namespace No.NativeHistory
open NativeAddress NativeProjection NativeFri NativeRetry NativeExposure NativeSearch
open Encoding PrimeField FreshDraw
open ResidualSweep (Mode)
variable {Ω : Type} {s : List Ω} {hashes : Ω → Suite} {fuel : Nat}
    {p : Record.Plan} {m : Mode} {sc : Scope} {h : List Event} {a : Address}
    {hash alt : Suite} {sel : Selection}

private theorem forIn_eq {A : Type} {xs : List Nat} {init : A}
    {f g : Nat → A → Except Error (ForInStep A)}
    (same : ∀ i ∈ xs, ∀ y, f i y = g i y) : forIn xs init f = forIn xs init g := by
  induction xs generalizing init with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp same
    rw [List.forIn_cons,List.forIn_cons,head]
    cases g i init with
    | error => rfl
    | ok step =>
      cases step with
      | done => rfl
      | yield => exact ih tail

private theorem mapM_eq {A : Type} {xs : List Nat} {f g : Nat → Except Error A}
    (same : ∀ i ∈ xs, f i = g i) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp same
    rw [List.mapM_cons,List.mapM_cons,head,ih tail]

-- Even if the first exposure was at an arbitrary later index, the
-- group reply determines every tested counter and XOF prefix.
theorem outside_eq (same : reply hash (.outside sc 0) = reply alt (.outside sc 0))
    (scopeOk : Aligned sc sel) :
    outsideReply hash fuel sc (startShift sel sc) =
      outsideReply alt fuel sc (startShift sel sc) := by
  let z := startShift sel sc
  let head : Public := ⟨none,sc.size,sc.table,[]⟩
  have step (i : Nat) (hi : i < 128) :
      challenge hash fuel sel.field (Address.outside (scope sc.pin head z) i).bytes =
      challenge alt fuel sel.field (Address.outside (scope sc.pin head z) i).bytes := by
    have eq (n : Nat) := congrFun (congrFun same i) n
    simp only [reply,Nat.mod_eq_of_lt hi] at eq
    rw [show scope sc.pin head z = sc from scopeOk]
    exact challenge_eq eq _ _
  unfold outsideReply outsidePoint
  dsimp only
  rw [Std.Range.forIn_eq_forIn_range',Std.Range.forIn_eq_forIn_range']
  congr 2
  apply forIn_eq
  intro i hi y
  change i ∈ List.range' 0 128 at hi
  rw [← List.range_eq_range'] at hi
  have hit := step i (List.mem_range.mp hi)
  congr 1

theorem mix_eq {c : Bytes} {claim : Air.Row (Residue sel.field)}
    (same : reply hash (.weight sc c 0) = reply alt (.weight sc c 0))
    (scopeOk : Aligned sc sel) (parsed : unrow sel.field c = some claim) :
    let head : Public := ⟨none,sc.size,sc.table,[]⟩
    mix hash fuel sel.field sc.pin head (startShift sel sc) claim =
      mix alt fuel sel.field sc.pin head (startShift sel sc) claim := by
  intro head
  apply mapM_eq
  intro i hi
  have eq (n : Nat) := congrFun (congrFun same i) n
  simp only [reply,Nat.mod_eq_of_lt (List.mem_range.mp hi)] at eq
  rw [← NativeEntryCharge.canonical parsed,← scopeOk] at eq
  exact challenge_eq eq _ _

-- At a branch every earlier group has one reply, regardless of which
-- coordinate prompted its first exposure.
def Known (s : List Ω) (hashes : Ω → Suite) (h : List Event) :=
  ∀ e ∈ h, e.addr.Valid ∧
    ∀ ω ∈ s, ∀ v ∈ s, reply (hashes ω) e.addr = reply (hashes v) e.addr

private theorem Known.same (prior : Known s hashes h) (valid : a.Valid)
    (hit : Present h a) {ω v : Ω} (left : ω ∈ s) (right : v ∈ s) :
    reply (hashes ω) a = reply (hashes v) a := by
  obtain ⟨e,mem,key⟩ := hit
  obtain ⟨ok,agree⟩ := prior e mem
  rw [replay valid ok key,replay valid ok key]
  exact agree ω left v right

private theorem fixed {A : Type} [Inhabited A] {read : Ω → A}
    (agree : ∀ ω ∈ s, ∀ v ∈ s, read ω = read v) : Fixed s read := by
  cases s with
  | nil => exact ⟨default,by simp⟩
  | cons ω s => exact ⟨read ω,fun w h => agree w h ω (by simp)⟩

def Scanned (s : List Ω) (hashes : Ω → Suite) (h : List Event) (sc : Scope) :=
  ∀ ω ∈ s, ∀ (pin : PriorFixation.Pin) sel,
    pin.val = sc.pin → select (hashes ω) pin.val = some sel →
    ∀ i : PriorFixation.Counter, i.val ≤ sel.counter → Present h (.candidate pin i)

-- A single successful tape forces the same first success on every
-- tape in the branch. Otherwise the branch is uniformly unsuccessful.
theorem selection (prior : Known s hashes h) (valid : sc.Valid)
    (used : Scanned s hashes h sc) : Fixed s (fun ω => select (hashes ω) sc.pin) := by
  by_cases hit : ∃ ω ∈ s, ∃ win, select (hashes ω) sc.pin = some win
  · obtain ⟨ω,mem,win,ok⟩ := hit
    let pin : PriorFixation.Pin := ⟨sc.pin,valid.1⟩
    refine ⟨some win,fun v hv => select_eq ok ?_⟩
    intro i le
    have lt := (NativeProjection.first ok).1
    let j : PriorFixation.Counter := ⟨i,Nat.lt_trans (Nat.lt_of_le_of_lt le lt) (by decide)⟩
    have shown := used ω mem pin win rfl ok j le
    have eq := congrFun (congrFun (prior.same (a:=.candidate pin j) trivial shown mem hv) 0) 0
    change (hashes ω).shake (PriorFixation.projection pin j) 32 =
      (hashes v).shake (PriorFixation.projection pin j) 32 at eq
    unfold PriorFixation.projection at eq
    unfold NativeProjection.candidate
    rw [show (hashes ω).shake ("No/projection/254/v1".toUTF8.data.toList ++
      (sc.pin ++ little 4 i)) 32 = _ from eq]
  · refine ⟨none,fun ω mem => ?_⟩
    cases eq : select (hashes ω) sc.pin with
    | none => exact eq
    | some win => exact False.elim (hit ⟨ω,mem,win,eq⟩)

def Ordered (s : List Ω) (hashes : Ω → Suite) (h : List Event) :=
  ∀ ω ∈ s, ∀ newer e older, h = newer ++ e::older → Needs (hashes ω) older e.addr.group

-- The terminal group needs not only its own mixing prefix, but the
-- outside group which had to precede that first mixing request.
private theorem inherited {c : Bytes} (order : Ordered s hashes h)
    (prior : Known s hashes h) (valid : (Address.weight sc c 0).Valid)
    (hit : Present h (.weight sc c 0)) {ω : Ω} (mem : ω ∈ s) :
    Present h (.outside sc 0) := by
  obtain ⟨e,he,key⟩ := hit
  obtain ⟨newer,older,part⟩ := List.append_of_mem he
  have dep := order ω mem newer e older part
  rw [← (key_eq valid (prior e he).1).mp key] at dep
  obtain ⟨ev,hv,eq⟩ := dep.2
  rw [part]
  exact ⟨ev,List.mem_append_right _ (List.mem_cons_of_mem _ hv),eq⟩

-- Require the raw laws only when an address actually resolves to the
-- serialized field and shift. A mismatch cannot yield a typed entry.
def Raw (m : Mode) (p : Record.Plan) (hashes : Ω → Suite) (fuel : Nat) (s : List Ω) :
    Address → Prop
  | .candidate pin i =>
    Fresh s (fun ω => (hashes ω).shake (PriorFixation.projection pin i) 32) (256^32)
  | .outside sc _ => ∀ sel, (∀ ω ∈ s, select (hashes ω) sc.pin = some sel) →
    Aligned sc sel →
    let z := startShift sel sc
    NativeRefusal.Counters hashes fuel sel.field
      (NativeRefusal.pointMessage sel.field sc.pin (header m p sc) z)
      (rows m p) z (List.range' 0 128) s
  | .weight sc c _ => ∀ sel, (∀ ω ∈ s, select (hashes ω) sc.pin = some sel) →
    Aligned sc sel → NativeCharge.VectorWords hashes sel.field fuel sc c (List.range 15) s
  | .fri sc c prior (.root d) => ∀ sel, (∀ ω ∈ s, select (hashes ω) sc.pin = some sel) →
    Aligned sc sel → NativeRefusal.Words hashes sel.field
      (Address.fri sc c prior (.root d)).bytes 0 fuel s
  | .fri sc c prior (.terminal last) => ∀ sel, (∀ ω ∈ s, select (hashes ω) sc.pin = some sel) →
    Aligned sc sel → sc.depth ≤ 32 ∧ NativeDraw.Raw s hashes (.fri sc c prior (.terminal last))

theorem unresolved {pre : PriorFixation.History} {tree : MerklePrefix.History}
    (bad : ∀ sel, select hash sc.pin = some sel → ¬Aligned sc sel) :
    (∀ i, entry m p hash fuel pre tree (.outside sc i) = none) ∧
    (∀ c i, entry m p hash fuel pre tree (.weight sc c i) = none) ∧
    (∀ c history last, entry m p hash fuel pre tree (.fri sc c history last) = none) := by
  have missing : ¬Nonempty (State m p hash pre sc) := by
    rintro ⟨x⟩
    exact bad x.chosen x.selected x.scopeOk
  refine ⟨fun _ => ?_,fun _ _ => ?_,fun _ _ last => ?_⟩
  · rw [entry,useState,dif_neg missing]
  · rw [entry,useState,dif_neg missing]
  · cases last <;> rw [entry,useState,dif_neg missing]

private theorem outside (prior : Known s hashes h) (scopeOk : Aligned sc sel)
    (valid : sc.Valid) (hit : ∀ ω ∈ s, Present h (.outside sc 0)) :
    outsideFixed s hashes fuel sc sel := by
  apply fixed
  intro ω left v right
  exact outside_eq (prior.same (a:=.outside sc 0) ⟨valid,by decide⟩ (hit ω left) left right) scopeOk

theorem derive (prior : Known s hashes h) (order : Ordered s hashes h)
    (valid : a.Valid) (now : ∀ ω ∈ s, Needs (hashes ω) h a.group)
    (raw : Raw m p hashes fuel s a) : Law m p hashes fuel s a := by
  cases a with
  | candidate => exact raw
  | outside sc i => exact ⟨selection prior valid.1 (fun ω mem => (now ω mem).1),raw⟩
  | weight sc c i =>
    refine ⟨selection prior valid.1 (fun ω mem => (now ω mem).1),?_⟩
    intro sel same align
    exact ⟨outside prior align valid.1 (fun ω mem => (now ω mem).2),
      raw sel same align⟩
  | fri sc c prev last =>
    cases last with
    | root => exact ⟨selection prior valid.1 (fun ω mem => (now ω mem).1),raw⟩
    | terminal last =>
      refine ⟨selection prior valid.1 (fun ω mem => (now ω mem).1),?_⟩
      intro sel same align
      obtain ⟨depth,words⟩ := raw sel same align
      have wv : (Address.weight sc c 0).Valid := ⟨valid.1,valid.2.1,by decide⟩
      have wh : ∀ ω ∈ s, Present h (.weight sc c 0) := fun ω mem => (now ω mem).2
      refine ⟨depth,outside prior align valid.1
        (fun ω mem => inherited order prior wv (wh ω mem) mem),?_,words⟩
      intro claim parsed
      apply fixed
      intro ω left v right
      exact congrArg Except.toOption (mix_eq (prior.same wv (wh ω left) left right) align parsed)

variable {result : Ω → List Event} {z : Retry.Limits}

private theorem Known.sub {t : List Ω} (known : Known s hashes h) (sub : t ⊆ s) :
    Known t hashes h :=
  fun e mem => ⟨(known e mem).1,fun _ l _ r => (known e mem).2 _ (sub l) _ (sub r)⟩

private theorem refine_branches {A : Type} {read : Ω → A} {P Q : List Ω → A → Prop}
    (tree : SingleRun.Reveal read P s)
    (each : ∀ t, t ⊆ s → ∀ x, (∀ ω ∈ t, read ω = x) → P t x → Q t x) :
    SingleRun.Reveal read Q s := by
  induction tree with
  | split parts _ _ l r =>
    apply SingleRun.Reveal.split parts
    · exact l fun t sub => each t fun _ mem =>
        parts.mem_iff.mpr (List.mem_append_left _ (sub mem))
    · exact r fun t sub => each t fun _ mem =>
        parts.mem_iff.mpr (List.mem_append_right _ (sub mem))
  | answer same next =>
    exact .answer same (each _ (fun _ h => h) _ same next)

-- Every partial list is a chronological prefix of the resulting log.
theorem extends_log {k : Nat} {law : List Ω → Address → Prop}
    (run : PlayWith law hashes result k h z s) {ω : Ω} (mem : ω ∈ s) :
    ∃ later, result ω = later ++ h := by
  induction k generalizing s h z with
  | zero => exact ⟨[],run ω mem⟩
  | succ k ih =>
    rcases run with done|⟨_,_,parts,left,right⟩|⟨_,_,_,again⟩|⟨e,_,_,_,_,_,tree⟩
    · exact ⟨[],done ω mem⟩
    · rcases List.mem_append.mp (parts.mem_iff.mp mem) with l|r
      · exact ih left l
      · exact ih right r
    · exact ih again mem
    · obtain ⟨t,here,next⟩ := reached tree mem
      obtain ⟨later,eq⟩ := ih next here
      exact ⟨later ++ [e],by rw [eq,List.append_assoc]; rfl⟩

theorem play {k : Nat} (ordered : ∀ ω ∈ s, ∀ newer e older,
      result ω = newer ++ e :: older → Needs (hashes ω) older e.addr.group)
    (known : Known s hashes h)
    (run : PlayWith (Raw m p hashes fuel) hashes result k h z s) :
    Play m p hashes fuel result k h z s := by
  induction k generalizing s h z with
  | zero => exact run
  | succ k ih =>
    have order : Ordered s hashes h := by
      intro ω mem newer e older eq
      obtain ⟨later,part⟩ := extends_log run mem
      exact ordered ω mem (later ++ newer) e older (by rw [part,eq,List.append_assoc])
    rcases run with done|⟨l,r,parts,left,right⟩|⟨a,valid,hit,again⟩|
      ⟨e,valid,new,left,spent,raw,tree⟩
    · exact .inl done
    · have hl : l ⊆ s := fun _ mem => parts.mem_iff.mpr (List.mem_append_left _ mem)
      have hr : r ⊆ s := fun _ mem => parts.mem_iff.mpr (List.mem_append_right _ mem)
      exact .inr (.inl ⟨l,r,parts,ih (fun _ mem => ordered _ (hl mem)) (known.sub hl) left,
        ih (fun _ mem => ordered _ (hr mem)) (known.sub hr) right⟩)
    · exact .inr (.inr (.inl ⟨a,valid,hit,ih ordered known again⟩))
    · have needs : ∀ ω ∈ s, Needs (hashes ω) h e.addr.group := by
        intro ω mem
        obtain ⟨_,here,next⟩ := reached tree mem
        obtain ⟨later,eq⟩ := extends_log next here
        exact ordered ω mem later e h eq
      refine .inr (.inr (.inr ⟨e,valid,new,left,spent,derive known order valid needs raw,?_⟩))
      apply refine_branches tree
      intro t sub x same next
      apply ih (fun _ mem => ordered _ (sub mem)) _ next
      intro event mem
      rcases List.mem_cons.mp mem with eq|old
      · subst event
        exact ⟨valid,fun _ l _ r => (same _ l).trans (same _ r).symm⟩
      · exact known.sub sub event old

def Search (m : Mode) (p : Record.Plan) (hashes : Ω → Suite) (fuel : Nat)
    (result : Ω → List Event) (z : Retry.Limits) (s : List Ω) :=
  ∃ k, PlayWith (Raw m p hashes fuel) hashes result k [] z s

variable {source : String} {logs : Ω → PriorFixation.History} {I C : Nat}
    {files : Ω → List Attempt} {trees : Ω → MerklePrefix.History}
    {valid : ∀ ω, NativeMerkle.Proper (hashes ω)}
    {shake : ∀ ω msg, ((hashes ω).shake msg 32).length = 32}

theorem search (order : ∀ ω ∈ s, Schedule (hashes ω) (logs ω) (trees ω) (result ω))
    (run : Search m p hashes fuel result z s) :
    NativeSearch.Search m p hashes fuel result z s := by
  obtain ⟨k,trace⟩ := run
  exact ⟨k,play (fun ω mem => (order ω mem).order) (by simp [Known]) trace⟩

/-- The raw grouped branch laws omit all earlier-result constancy
    requirements. The order and replies establish those automatically. -/
theorem sound {D R : Nat} (room : 0 < Retry.points (rows m p))
    (parsed : TextRecord.decodePlan source = some p)
    (game : PriorFixation.Run (NativePrior.calls valid shake) logs s [] I C)
    (merkle : MerklePrefix.Run (fun msg ω => NativeMerkle.digest (valid ω) msg)
      trees s [] D R)
    (run : Search m p hashes fuel result z s)
    (order : ∀ ω ∈ s, Schedule (hashes ω) (logs ω) (trees ω) (result ω))
    (covered : ∀ ω ∈ s, Counters (logs ω) (result ω))
    (reads : ∀ ω ∈ s, ∀ file ∈ files ω, NativePrior.Reads source p file (hashes ω) (logs ω))
    (later : ∀ ω ∈ s, MerklePrefix.Safe (trees ω) → ∀ file ∈ files ω,
      NativeExposure.Reads (valid ω) fuel (trees ω) (result ω) file) :
    let n := rows m p
    let b := SingleRun.standard (plan m p) n room
    (2^256 * b.N) * Distance.count s (fun ω =>
      NativePrior.FalseFile p source m (hashes ω) (files ω)) ≤
      (2^256 * z.total b n +
        b.N * (D*R + 3*(D*(D-1)/2) + (I*C + I*(I-1)/2))) * s.length :=
  NativeSearch.sound room parsed game merkle (search order run) order covered reads later

#print axioms outside_eq
#print axioms mix_eq
#print axioms selection
#print axioms unresolved
#print axioms derive
#print axioms play
#print axioms search
#print axioms sound
end No.NativeHistory

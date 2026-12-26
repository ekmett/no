import NativeRaw

/- Lift the executable normalizer on all finite tapes together. The
   prechosen manifest and the observer bound apply to refusals too. -/
namespace No.NativeLift
open Classical Encoding NativeAddress NativeOwnership NativeJoint NativeExposure
open NativeNormalize NativeRaw
open NativeCalls (Request Program)
open PriorFixation (Pin Counter)
open NativeFri (Suite)
open SingleRun (Reveal)
open ResidualSweep (Mode)

variable {Ω A : Type} {h u : Journal} {a : Address} {s t : List Ω}
  {msg : Bytes} {pin : Pin} {i : Counter}

-- The finite support is checked on all response strings of the
-- requested width, independently of any particular tape.
def Listed (support : Support) (q : Request) : Prop :=
  match owner q.engine q.input with
  | none => q.engine = .blake → (.blake,q.input) ∈ support
  | some (.candidate p i) => (.shake,PriorFixation.projection p i) ∈ support
  | some a =>
      (∀ j : Counter, j.val < NativeProjection.limit →
        (.shake,PriorFixation.projection (NativeMerkle.pin (root a)) j) ∈ support) ∧
      ∀ b ∈ forced a, ∀ m ∈ blocks b, (.blake,m) ∈ support

def Covers (support : Support) : Program A → Prop
  | .done _ => True
  | .ask q next => Listed support q ∧ ∀ bs, bs.length = q.width → Covers support (next bs)

structure World (Ω : Type) where
  hashes : Ω → Suite
  pool : List Ω
  fuel : Nat
  support : Support
  law : Laws hashes pool fuel support
  mode : Mode
  plan : Record.Plan
  Q : Nat
  result : Ω → Journal

namespace World
variable (w : World Ω)

def Budget (h : Journal) :=
  ∀ m : Metric, m.used h ≤ w.Q*m.cap

noncomputable def left (h : Journal) (m : Metric) := w.Q*m.cap - m.used h

noncomputable def limits (h : Journal) : Retry.Limits :=
  ⟨w.left h (.stage .candidate),w.left h (.stage .outside),w.left h (.stage .weights),
    w.left h (.stage .fold),w.left h (.stage .paths)⟩

abbrev Play := Run w.mode w.plan w.fuel w.law.xof w.result

-- Backwards accounting. A nonempty continuation also witnesses that
-- this branch fits its prior budget. Empty fibers always stop.
structure Goal (s : List Ω) (h : Journal) : Prop where
  fits : s ≠ [] → w.Budget h
  play : ∀ k, w.left h .actions ≤ k →
    w.Play k s h (w.left h .digest) (w.left h .declare) (w.limits h)

structure State (s : List Ω) (h : Journal) : Prop where
  complete : Complete h
  sync : ∀ ω ∈ s, Consistent (w.hashes ω) h
  unseen : ∀ alg msg, ¬Readable h alg msg → Blind w.hashes w.pool s alg msg 0

-- The continuation receives the exact journal on its fiber. It cannot
-- inspect which unobserved tapes were responsible for that fiber.
def Step (s : List Ω) (h : Journal) (f : Ω → Journal) :=
  (∀ t j, t ⊆ s → t ≠ [] → w.State t j → (∀ ω ∈ t, f ω = j) → w.Goal t j) → w.Goal s h

variable {w : World Ω}

private theorem stop {k s h d r z} (done : Done w.result s h) :
    w.Play k s h d r z := by
  cases k with
  | zero => exact done
  | succ => exact .inl done

private theorem empty (w : World Ω) (h : Journal) : w.Goal [] h :=
  ⟨by simp,fun _ _ => stop (by simp [Done])⟩

private theorem skip (st : w.State s h) : w.Step s h (fun _ => h) := by
  intro cont
  by_cases e : s = []
  · subst s; exact empty w h
  exact cont s h (fun _ m => m) e st (fun _ _ => rfl)

private theorem replace {f g : Ω → Journal} (step : w.Step s h f)
    (eq : ∀ ω ∈ s, g ω = f ω) : w.Step s h g := by
  intro cont
  exact step fun t j sub live st same => cont t j sub live st
    (fun ω hw => (eq ω (sub hw)).trans (same ω hw))

-- All three sorts of exposure debit the same explicit remaining
-- budgets. The stage delta is zero for declarations and observations.
private def cost (d r : Nat) (stage : Option Retry.Stage) : Metric → Nat
  | .actions => 1
  | .digest => d
  | .declare => r
  | .stage j => if some j = stage then 1 else 0

private theorem consume {d r : Nat} {z : Option Retry.Stage}
    (fits : w.Budget u) (pay : ∀ m : Metric, m.used h + cost d r z m ≤ m.used u)
    (exact : ∀ m : Metric, m ≠ .actions → m.used h + cost d r z m = m.used u) :
    w.Budget h ∧ w.left u .actions + 1 ≤ w.left h .actions ∧
    w.left h .digest = d + w.left u .digest ∧
    w.left h .declare = w.left u .declare + r ∧
    w.limits h = (match z with | none => w.limits u | some j => (w.limits u).add j) := by
  have rem (m : Metric) (ne : m ≠ .actions) :
      w.left h m = w.left u m + cost d r z m := by
    have := exact m ne
    have := fits m
    unfold left
    omega
  have a := pay .actions
  change Metric.used .actions h + 1 ≤ Metric.used .actions u at a
  refine ⟨fun m => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (pay m) (fits m)),
    ?_,?_,rem .declare (by simp),?_⟩
  · have := fits .actions; unfold left; omega
  · rw [Nat.add_comm]; exact rem .digest (by simp)
  · unfold limits
    cases z with
    | none => simp [rem,cost]
    | some j => cases j <;> simp [rem,cost,Retry.Limits.add]

private def Pays (h u : Journal) (d r : Nat) (z : Option Retry.Stage) :=
  ∀ m : Metric, m.used h + cost d r z m ≤ m.used u ∧
    (m ≠ .actions → m.used h + cost d r z m = m.used u)

-- Useful for singleton transitions.
private theorem exactly {d r z} (eq : ∀ m : Metric, m.used h + cost d r z m = m.used u) :
    Pays h u d r z := fun m => ⟨Nat.le_of_eq (eq m),fun _ => eq m⟩

private def debit (b : Retry.Limits) : Option Retry.Stage → Retry.Limits
  | none => b
  | some .candidate => {b with candidates := b.candidates-1}
  | some .outside => {b with outside := b.outside-1}
  | some .weights => {b with vectors := b.vectors-1}
  | some .fold => {b with folds := b.folds-1}
  | some .paths => {b with paths := b.paths-1}

private def inc (l : Retry.Limits) : Option Retry.Stage → Retry.Limits
  | none => l
  | some j => l.add j

private theorem cancel (l : Retry.Limits) (z : Option Retry.Stage) :
    debit (inc l z) z = l := by
  cases z with
  | none => rfl
  | some j => cases j <;> simp [inc,debit,Retry.Limits.add]

private theorem allow {d r z} (pay : Pays h u d r z) (goal : w.Goal t u) (live : t ≠ []) :
    w.Budget h ∧ 0 < w.left h .actions ∧
    w.left h .digest = d + (w.left h .digest - d) ∧
    w.left h .declare = (w.left h .declare - r) + r ∧
    w.limits h = (match z with | none => w.limits h | some j => (debit (w.limits h) z).add j) := by
  obtain ⟨room,act,b,c,l⟩ := consume (h:=h) (d:=d) (r:=r) (z:=z)
    (goal.fits live) (fun m => (pay m).1) (fun m => (pay m).2)
  refine ⟨room,Nat.lt_of_lt_of_le (Nat.succ_pos _) act,by rw [b,Nat.add_sub_cancel_left],
    by rw [c,Nat.add_sub_cancel],?_⟩
  cases z with
  | none => rfl
  | some j =>
    change w.limits h = (debit (w.limits h) (some j)).add j
    change w.limits h = inc (w.limits u) (some j) at l
    rw [l,cancel]; rfl

private theorem child {d r z k} (pay : Pays h u d r z) (goal : w.Goal t u)
    (room : w.left h .actions ≤ k+1) :
    w.Play k t u (w.left h .digest - d) (w.left h .declare - r) (debit (w.limits h) z) := by
  by_cases live : t = []
  · subst t; exact stop (by simp [Done])
  obtain ⟨_,act,b,c,l⟩ := consume (h:=h) (d:=d) (r:=r) (z:=z)
    (goal.fits live) (fun m => (pay m).1) (fun m => (pay m).2)
  have left : debit (w.limits h) z = w.limits u := by
    cases z with
    | none => exact l
    | some j =>
      change w.limits h = inc (w.limits u) (some j) at l
      rw [l,cancel]
  rw [left,b,c,Nat.add_sub_cancel,Nat.add_sub_cancel_left]
  exact goal.play k (Nat.le_of_succ_le_succ (Nat.le_trans act room))

private theorem close (room : w.Budget h) (positive : 0 < w.left h .actions)
    (step : ∀ k, w.left h .actions ≤ k+1 →
      w.Play (k+1) s h (w.left h .digest) (w.left h .declare) (w.limits h)) :
    w.Goal s h := by
  refine ⟨fun _ => room,?_⟩
  intro k le
  cases k with
  | zero => exact False.elim (Nat.not_le_of_gt positive le)
  | succ k => exact step k le

private def Hidden (w : World Ω) (s : List Ω) (h : Journal) :=
  ∀ alg msg, ¬Readable h alg msg → Blind w.hashes w.pool s alg msg 0

private def Visible (u : Journal) (x y : Suite) :=
  ∀ alg msg, Readable u alg msg → ∀ n, stream x alg msg n = stream y alg msg n

private theorem restrict (old : Hidden w s h) (ext : Extends h u)
    (test : Ω → Bool)
    (same : ∀ x y, Visible u (w.hashes x) (w.hashes y) → test x = test y) :
    Hidden w (s.filter test) u := by
  intro alg msg new
  apply (old alg msg (fun seen => new (ext.readable seen))).filter (Nat.le_refl _)
  intro x y agree
  apply same
  intro g m read n
  apply agree
  left
  intro eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  contradiction

private theorem splitAt {V : Type} (old : Hidden w s h) (ext : Extends h u)
    (read : Ω → V)
    (same : ∀ x y, Visible u (w.hashes x) (w.hashes y) → read x = read y) (v : V) :
    Hidden w (part s read v) u :=
  restrict old ext _ (by intro x y eq; simp only [same x y eq])

private theorem declare (st : w.State s h) (d : Pin) :
    w.Step s h (fun _ => .declare d::h) := by
  intro next
  by_cases live : s = []
  · subst s; exact empty _ _
  have childState : w.State s (.declare d::h) :=
    ⟨st.complete.declare _, fun ω mem => (st.sync ω mem).declare _,by
      intro alg msg new
      exact st.unseen alg msg (by cases alg <;> exact new)⟩
  have cont := next s _ (fun _ m => m) live childState (fun _ _ => rfl)
  have pay : Pays h (.declare d::h) 0 1 none := exactly (by
    intro m
    cases m <;> rfl)
  obtain ⟨room,pos,_,eq,_⟩ := allow pay cont live
  apply close room pos
  intro k le
  rw [Play,Run]
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d,_,eq,child pay cont le⟩)))

private theorem observe (st : w.State s h) (q : Request)
    (ready : Readable h q.engine q.input)
    (next : ∀ t b, t ⊆ s → t ≠ [] → w.State t (.observe q.engine q.input q.width b::h) →
      (∀ ω ∈ t, q.answer (w.hashes ω) = b) →
      w.Goal t (.observe q.engine q.input q.width b::h)) :
    w.Goal s h := by
  by_cases live : s = []
  · subst s; exact empty _ _
  let read := fun ω => q.answer (w.hashes ω)
  let out := fun b => Action.observe q.engine q.input q.width b::h
  have pay (b) : Pays h (out b) 0 0 none := exactly (by intro m; cases m <;> rfl)
  have cont (b) (hit : part s read b ≠ []) : w.Goal (part s read b) (out b) := by
    apply next _ _ (fun _ h => (member.mp h).1) hit _ (fun _ h => (member.mp h).2)
    refine ⟨st.complete.observe _ _ _ _,fun ω mem =>
      (st.sync ω (member.mp mem).1).observe (member.mp mem).2,?_⟩
    exact splitAt st.unseen (show Extends h (out b) from ⟨[_],rfl⟩) read
      (fun _ _ same => same _ _ ((show Extends h (out b) from ⟨[_],rfl⟩).readable ready) _) b
  obtain ⟨ω,mem⟩ := List.exists_mem_of_ne_nil s live
  have hit : part s read (read ω) ≠ [] := List.ne_nil_of_mem (member.mpr ⟨mem,rfl⟩)
  obtain ⟨room,pos,_⟩ := allow (pay _) (cont _ hit) hit
  apply close room pos
  intro k le
  rw [Play,Run]
  refine Or.inr (Or.inr (Or.inl ⟨q.engine,q.input,q.width,ready,?_⟩))
  apply reveal read [] (stop (by simp [Done]))
  intro b hb
  exact child (pay b) (cont b hb) le

private theorem prefix_eq (w : World Ω) (ω : Ω) (g b) :
    (prefix32 (w.hashes ω) g b).val = stream (w.hashes ω) g b 32 := by
  simp [prefix32,NativeMerkle.pin,(w.law.xof ω).size]

private theorem candidate (st : w.State s h)
    (listed : (Engine.shake,PriorFixation.projection pin i) ∈ w.support) :
    w.Step s h (fun ω => NativeNormalize.candidate (w.hashes ω) h pin i) := by
  by_cases hit : seen h (.candidate pin i)
  · exact replace (skip st) (by simp [NativeNormalize.candidate,hit])
  intro next
  by_cases live : s = []
  · subst s; exact empty _ _
  let msg := PriorFixation.projection pin i
  let read := query w.law.xof (.candidate pin i)
  let out := fun d => Action.candidate pin i d::h
  let branch := fun d => s.filter (fun ω => decide (read ω = d))
  have fresh : ¬Readable h .shake msg := fun yes => hit (seen_iff.mpr (yes pin i rfl))
  have new : ¬Present (groups h) (.candidate pin i) :=
    fun yes => fresh ((st.complete (.candidate pin i) ⟨trivial,trivial⟩).mpr yes)
  have pay (d) : Pays h (out d) 0 0 (some .candidate) := by
    apply exactly
    intro m
    cases m with
    | stage j =>
      cases j <;> simp [Metric.used,out,groups,NativeSearch.issues,event,Address.stage,cost]
    | _ => rfl
  have cont (d) : w.Goal (branch d) (out d) := by
    by_cases e : branch d = []
    · rw [e]; exact empty _ _
    have val (ω) (mem : ω ∈ branch d) : (w.hashes ω).shake msg 32 = d.val :=
      congrArg Subtype.val (show read ω = d from of_decide_eq_true (List.mem_filter.mp mem).2)
    have haveKey : Readable (out d) .shake msg := by
      intro p j eq
      obtain ⟨rfl,rfl⟩ := PriorFixation.distinct eq
      exact ⟨_,List.mem_cons_self⟩
    apply next _ _ (fun _ m => (List.mem_filter.mp m).1) e
    · refine ⟨st.complete.candidate _,fun ω mem =>
        (st.sync ω (List.mem_filter.mp mem).1).candidate new (val ω mem),?_⟩
      apply restrict st.unseen ⟨[_],rfl⟩
      intro x y same
      have eq : read x = read y := Subtype.ext (same _ _ haveKey 32)
      simp only [eq]
    · intro ω mem
      dsimp only
      rw [NativeNormalize.candidate,if_neg hit]
      exact congrArg (fun d => out d) (Subtype.ext ((prefix_eq w ω .shake msg).trans (val ω mem)))
  obtain ⟨ω,mem⟩ := List.exists_mem_of_ne_nil s live
  have here : branch (read ω) ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.mpr ⟨mem,decide_eq_true rfl⟩)
  obtain ⟨room,pos,_,_,eq⟩ := allow (pay _) (cont _) here
  apply close room pos
  intro k le
  rw [Play,Run]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨pin,i,_,eq,new,w.law.candidate _ _ listed (st.unseen _ _ fresh),
      fun d => child (pay d) (cont d) le⟩)))))

private theorem reserve_works (st : Hidden w s h)
    (ms : List Bytes) (listed : ∀ b ∈ ms, (Engine.blake,b) ∈ w.support) (nd : ms.Nodup)
    (free : ∀ b ∈ ms, ¬Readable h .blake b)
    {next : List Ω → Journal → Prop}
    (done : ∀ t j, t ⊆ s → Hidden w t j → Reserved h ms j →
      (∀ ω ∈ t, reserve (w.hashes ω) h ms = j) → next t j) :
    Prefixes w.law.xof next ms s h := by
  induction ms generalizing h s with
  | nil => exact done _ _ (fun _ x => x) st .done (fun _ _ => rfl)
  | cons b bs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨notSeen,free⟩ := List.forall_mem_cons.mp free
    obtain ⟨allowed,listed⟩ := List.forall_mem_cons.mp listed
    refine ⟨fun d hit => notSeen ⟨d,hit⟩,w.law.digest allowed (st _ _ notSeen),?_⟩
    intro d
    apply ih _ listed nd
    · intro x hx read
      obtain ⟨v,hit⟩ := read
      have different : x ≠ b := by rintro rfl; contradiction
      exact free x hx ⟨v,by simpa [raw,different] using hit⟩
    · intro t j sub hidden reserved exacts
      apply done _ _ (fun ω m => (List.mem_filter.mp (sub m)).1) hidden (.next reserved)
      intro ω mem
      have known : digest w.law.xof b ω = d := of_decide_eq_true (List.mem_filter.mp (sub mem)).2
      have eq : prefix32 (w.hashes ω) .blake b = d :=
        (Subtype.ext (prefix_eq w ω .blake b) : _ = digest w.law.xof b ω).trans known
      rw [reserve,List.foldl_cons,eq]
      exact exacts ω mem
    · apply restrict st ⟨[_],rfl⟩
      intro x y same
      have eq : digest w.law.xof b x = digest w.law.xof b y :=
        Subtype.ext (same .blake b ⟨d,List.mem_cons_self⟩ 32)
      simp only [eq]

-- Transfer continuations through the exact prefix and reveal trees.
private theorem map_prefix {ms : List Bytes} {x y : List Ω → Journal → Prop}
    (p : Prefixes w.law.xof x ms s h) (use : ∀ t j, x t j → y t j) :
    Prefixes w.law.xof y ms s h := by
  induction ms generalizing s h with
  | nil => exact use _ _ p
  | cons _ _ ih => exact ⟨p.1,p.2.1,fun a => ih (p.2.2 a)⟩

private theorem prefix_live {ms : List Bytes} {x : List Ω → Journal → Prop}
    (p : Prefixes w.law.xof x ms s h) {ω} (mem : ω ∈ s) :
    ∃ t j, ω ∈ t ∧ x t j := by
  induction ms generalizing s h with
  | nil => exact ⟨_,_,mem,p⟩
  | cons b _ ih =>
    exact ih (p.2.2 (digest w.law.xof b ω)) (List.mem_filter.mpr ⟨mem,decide_eq_true rfl⟩)

private theorem map_reveal {read : Ω → A} {x y : List Ω → A → Prop}
    (p : Reveal read x s) (use : ∀ t j, x t j → y t j) : Reveal read y s := by
  induction p with
  | split part _ _ l r => exact .split part l r
  | answer eq one => exact .answer eq (use _ _ one)

private theorem ordinary (st : w.State s h) (listed : (Engine.blake,msg) ∈ w.support)
    (unowned : owner .blake msg = none) (fresh : ¬Readable h .blake msg) :
    w.Step s h (fun ω => Action.digest msg (prefix32 (w.hashes ω) .blake msg)::h) := by
  intro next
  by_cases live : s = []
  · subst s; exact empty _ _
  have all : Prefixes w.law.xof
      (fun t j => Pays h j 1 0 none ∧ w.Goal t j) [msg] s h := by
    apply reserve_works st.unseen _ (by simpa) (by simp) (by simpa)
    intro t j sub hidden stored agree
    cases stored with
    | @next _ _ _ _ d tail =>
      cases tail
      refine ⟨exactly (by intro m; cases m <;> rfl),?_⟩
      by_cases e : t = []
      · rw [e]; exact empty _ _
      apply next t _ sub e _ agree
      refine ⟨st.complete.digest unowned d,?_,hidden⟩
      intro ω mem
      have eq : prefix32 (w.hashes ω) .blake msg = d :=
        (Action.digest.inj (List.cons.inj (agree ω mem)).1).2
      exact (st.sync ω (sub mem)).digest
        ((prefix_eq w ω .blake msg).symm.trans (congrArg Subtype.val eq))
        (fun x hit => fresh ⟨x,hit⟩)
  obtain ⟨ω,mem⟩ := List.exists_mem_of_ne_nil s live
  obtain ⟨_,_,here,pay,goal⟩ := prefix_live all mem
  obtain ⟨room,pos,eq,_⟩ := allow pay goal (List.ne_nil_of_mem here)
  apply close room pos
  intro k le
  rw [Play,Run]
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨msg,w.left h .digest - 1,?_,?_⟩))))
  · exact eq.trans (Nat.add_comm ..)
  · exact map_prefix all fun _ _ hyp => child hyp.1 hyp.2 le

private theorem group_cost (held : Reserved (.group a::h) (blocks a) u) :
    Pays h u (blocks a).length 0 (some a.stage) := by
  obtain ⟨⟨later,rfl⟩,_,dig,decl⟩ := reserved_effect held
  intro m
  cases m with
  | digest => exact ⟨Nat.le_of_eq dig.symm,fun _ => dig.symm⟩
  | «declare» => exact ⟨Nat.le_of_eq decl.symm,fun _ => decl.symm⟩
  | actions => simp [Metric.used,cost]
  | stage j =>
    simp only [Metric.used,held.groups_eq,groups,NativeSearch.issues,List.map_cons,event,cost]
    generalize a.stage = k
    cases k <;> cases j <;> simp

private theorem group (st : w.State s h) (ok : Admitted a) (alg : engine a = .blake)
    (listed : ∀ b ∈ blocks a, (Engine.blake,b) ∈ w.support)
    (now : ∀ ω ∈ s, Issue (w.hashes ω) h a) :
    w.Step s h (fun ω => reserve (w.hashes ω) (.group a::h) (blocks a)) := by
  intro next
  by_cases live : s = []
  · subst s; exact empty _ _
  obtain ⟨ω,mem⟩ := List.exists_mem_of_ne_nil s live
  have active := now ω mem
  have new (b) (hb : b ∈ blocks a) : ¬Readable h .blake b := by
    rintro ⟨v,hit⟩
    exact st.complete.fresh ok active.fresh hb v hit
  have raw := w.law.field w.mode w.plan ok active.field listed
    (fun b hb => st.unseen _ _ (new b hb))
  let read := fun v => NativeSearch.reply (w.hashes v) a
  have all : Prefixes w.law.xof
      (fun t j => Pays h j (blocks a).length 0 (some a.stage) ∧
        Reveal read (fun r _ => w.Goal r j) t) (blocks a) s (.group a::h) := by
    apply reserve_works _ _ listed (nodup ok.1)
    · exact new
    · intro t j sub hidden held agree
      refine ⟨group_cost held,?_⟩
      apply reveal read (read ω) (empty w j)
      intro v nonempty
      have inc : part t read v ⊆ s := fun _ m => sub (member.mp m).1
      apply next _ _ inc nonempty _ (fun x mx => agree x (member.mp mx).1)
      refine ⟨st.complete.group ok alg held,?_,?_⟩
      · intro x mx
        rw [← agree x (member.mp mx).1]
        exact (Internal.group st.complete ok alg (now x (inc mx))).consistent
          (w.law.xof x) (st.sync x (inc mx))
      · apply splitAt hidden ⟨[],rfl⟩ read _ v
        intro x y visible
        apply reply_eq active.field
        intro b hb n
        exact visible _ _ ((held.readable .blake b).mpr (.inl ⟨rfl,hb⟩)) n
    · intro g b fresh
      exact st.unseen g b (by cases g <;> exact fresh)
  obtain ⟨_,_,here,pay,tree⟩ := prefix_live all mem
  obtain ⟨_,present,goal⟩ := NativeSearch.reached tree here
  obtain ⟨room,pos,d,_,z⟩ := allow pay goal (List.ne_nil_of_mem present)
  apply close room pos
  intro k le
  rw [Play,Run]
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨a,_,_,d,z,ok.1,active.field,active.fresh,now,raw,?_⟩)))))
  exact map_prefix all fun t j x => map_reveal x.2 fun _ _ cont => child x.1 cont le

-- Sequence preparations along the branches of the first operation.
private theorem chain {f g : Ω → Journal} (first : w.Step s h f)
    (thenStep : ∀ t j, t ⊆ s → t ≠ [] → w.State t j → (∀ ω ∈ t, f ω = j) → w.Step t j g) :
    w.Step s h g := by
  intro next
  apply first
  intro t j sub live st done
  exact thenStep t j sub live st done fun r k sub' =>
    next r k (fun _ m => sub (sub' m))

private theorem candidate_hit (hash : Suite) (pin : Pin) (i : Counter) (h : Journal) :
    ∃ d, Action.candidate pin i d ∈ NativeNormalize.candidate hash h pin i := by
  rw [NativeNormalize.candidate]
  split
  · rename_i prior
    obtain ⟨d,mem⟩ := seen_iff.mp prior
    refine ⟨d,?_⟩
    clear prior
    induction h with
    | nil => contradiction
    | cons act h ih =>
      cases act <;> simp only [raw,List.mem_cons,Prod.mk.injEq,PriorFixation.Query.candidate.injEq,
        reduceCtorEq,false_and,false_or] at mem ⊢ <;> grind
  · exact ⟨_,List.mem_cons_self⟩

private def advance : Option (Nat × Nat) → Bool
  | none => false
  | some (k,a) => !(PrimeCheck.test k a).isSome

private theorem scan (st : w.State s h)
    (allowed : ∀ i : Counter, i.val < NativeProjection.limit →
      (Engine.shake,PriorFixation.projection pin i) ∈ w.support)
    {start fuel} (room : start+fuel ≤ NativeProjection.limit) :
    w.Step s h (fun ω => NativeNormalize.scan (w.hashes ω) pin fuel start h) := by
  induction fuel generalizing s h start with
  | zero => exact skip st
  | succ fuel ih =>
    let i : Counter := Fin.ofNat _ start
    have eq : i.val = start := Nat.mod_eq_of_lt (by unfold NativeProjection.limit at room; omega)
    apply chain (candidate st (allowed i (by omega)))
    intro t j sub live here done
    obtain ⟨ω,mem⟩ := List.exists_mem_of_ne_nil t live
    obtain ⟨d,hit⟩ := candidate_hit (w.hashes ω) pin i h
    rw [done ω mem] at hit
    have fixed (v) (hv : v ∈ t) :
        (w.hashes v).shake ("No/projection/254/v1".toUTF8.data.toList ++
          (pin.val ++ little 4 start)) 32 = d.val := by
      rw [← eq]
      exact (here.sync v hv).replies _ hit
    let cont := advance (NativeProjection.candidate (w.hashes ω) pin.val start)
    have same (v) (hv : v ∈ t) :
        NativeNormalize.scan (w.hashes v) pin (fuel+1) start h =
          if cont then NativeNormalize.scan (w.hashes v) pin fuel (start+1) j else j := by
      have draw : NativeProjection.candidate (w.hashes v) pin.val start =
          NativeProjection.candidate (w.hashes ω) pin.val start := by
        rw [NativeProjection.candidate,NativeProjection.candidate,fixed v hv,fixed ω mem]
      rw [NativeNormalize.scan,draw]
      have step : NativeNormalize.candidate (w.hashes v) h pin (Fin.ofNat _ start) = j := done v hv
      simp only [step,cont]
      split
      · rename_i picked; simp [advance,picked]
      · rename_i k a picked
        cases chk : PrimeCheck.test k a <;> simp [picked,advance,chk]
    apply replace _ same
    cases he : cont with
    | true => simpa only [if_true] using ih here (start:=start+1) (by omega)
    | false => exact skip here

private theorem register (st : w.State s h) (ds : List Pin) :
    w.Step s h (fun _ => NativeNormalize.register h ds) := by
  induction ds generalizing h s with
  | nil => exact skip st
  | cons d ds ih =>
    apply chain (declare st d)
    intro t j sub live here read
    obtain ⟨ω,mem⟩ := List.exists_mem_of_ne_nil t live
    obtain rfl := read ω mem
    exact ih here

-- These projections are monotone while registering roots and visiting
-- groups. In particular the completed candidate scan remains available.
private theorem history {j : Journal} (ext : Extends h j) :
    raw h ⊆ raw j ∧ tree h ⊆ tree j ∧ groups h ⊆ groups j := by
  obtain ⟨later,rfl⟩ := ext
  induction later with
  | nil => exact ⟨fun _ x => x,fun _ x => x,fun _ x => x⟩
  | cons e es ih =>
    obtain ⟨r,t,g⟩ := ih
    cases e <;> constructor <;> first
      | exact r
      | exact fun _ hx => List.mem_cons_of_mem _ (r hx)
      | constructor <;> first
        | exact t
        | exact g
        | exact fun _ hx => List.mem_cons_of_mem _ (t hx)
        | exact fun _ hx => List.mem_cons_of_mem _ (g hx)

private theorem declarations (h : Journal) (ds : List Pin) :
    Extends h (NativeNormalize.register h ds) ∧
    ∀ d ∈ ds, MerklePrefix.Event.declare d ∈ tree (NativeNormalize.register h ds) := by
  induction ds generalizing h with
  | nil => exact ⟨⟨[],rfl⟩,by simp⟩
  | cons d ds ih =>
    obtain ⟨ext,all⟩ := ih (.declare d::h)
    exact ⟨(show Extends h (.declare d::h) from ⟨[_],rfl⟩).trans ext,
      List.forall_mem_cons.mpr ⟨(history ext).2.1 List.mem_cons_self,all⟩⟩

private def Setup (w : World Ω) (s : List Ω) (h : Journal) (a : Address) :=
  (∀ d ∈ roots a, MerklePrefix.Event.declare d ∈ tree h) ∧
  ∀ ω ∈ s, Scanned (w.hashes ω) h (NativeMerkle.pin (root a))

private theorem advance_setup {j : Journal} (ok : Setup w s h a) (sub : t ⊆ s)
    (ext : Extends h j) : Setup w t j a := by
  have more := history ext
  refine ⟨fun d mem => more.2.1 (ok.1 _ mem),?_⟩
  intro ω mem
  obtain ⟨⟨i,d,hit⟩,scan⟩ := ok.2 ω (sub mem)
  refine ⟨⟨i,d,more.1 hit⟩,?_⟩
  intro sel win k le
  obtain ⟨r,seen⟩ := scan _ win k le
  exact ⟨r,more.1 seen⟩

private theorem issue (st : w.State s h) (ok : Admitted a) (setup : Setup w s h a)
    (listed : ∀ b ∈ forced a, ∀ msg ∈ blocks b, (Engine.blake,msg) ∈ w.support)
    {b earlier later} (order : forced a = earlier ++ b::later)
    (prior : ∀ x ∈ earlier, Present (groups h) x) :
    w.Step s h (fun ω => NativeNormalize.issue (w.hashes ω) h b) ∧
    ∀ ω, Extends h (NativeNormalize.issue (w.hashes ω) h b) ∧
      Present (groups (NativeNormalize.issue (w.hashes ω) h b)) b := by
  have mem : b ∈ forced a := by rw [order]; simp
  have valid := forced_admitted ok mem
  have dep : root b = root a ∧ engine b = .blake ∧ ∀ d ∈ roots b, d ∈ roots a := by
    cases a
    case' fri sc c ps z => cases z
    all_goals simp [forced,Address.group] at mem <;> grind [root,engine,roots]
  obtain ⟨pinEq,alg,sub⟩ := dep
  have eq : seen h (.digest b.bytes) ↔ Present (groups h) b := by
    rw [seen_iff,← st.complete b valid,alg]
    rfl
  by_cases seenB : seen h (.digest b.bytes)
  · simp only [NativeNormalize.issue,if_pos seenB]
    exact ⟨skip st,fun _ => ⟨⟨[],rfl⟩,eq.mp seenB⟩⟩
  simp only [NativeNormalize.issue,if_neg seenB]
  constructor
  · apply group st valid alg (listed b mem)
    intro ω hw
    have same (p : Pin) (hp : p.val = root b) : NativeMerkle.pin (root a) = p := by
      rw [← pinEq,← hp]; simp [NativeMerkle.pin,p.property]
    have marked (d) (hd : d ∈ roots b) := setup.1 _ (sub d hd)
    refine ⟨?_,valid.1,fun hit => seenB (eq.mpr hit),?_,?_,?_,prerequisite order prior⟩
    · cases b with
      | candidate => contradiction
      | fri _ _ _ z => cases z <;> simp [Address.stage]
      | _ => simp [Address.stage]
    · cases b with
      | candidate => trivial
      | outside | weight => exact marked _ List.mem_cons_self
      | fri sc c ps z =>
        cases z with
        | root => exact ⟨marked _ List.mem_cons_self,marked _ (by simp [roots])⟩
        | terminal => exact ⟨marked _ List.mem_cons_self,fun e hit =>
            marked _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,hit,rfl⟩))⟩
    · intro p hp
      rw [← same p hp]
      exact (setup.2 ω hw).1
    · intro p sel hp
      rw [← same p hp]
      exact (setup.2 ω hw).2 sel
  · intro ω
    have held := reserved (w.hashes ω) (.group b::h) (blocks b)
    refine ⟨Extends.trans ⟨[_],rfl⟩ (reserved_effect held).1,?_⟩
    rw [held.groups_eq]
    exact ⟨_,List.mem_cons_self,rfl⟩

private theorem visit (st : w.State s h) (ok : Admitted a) (setup : Setup w s h a)
    (listed : ∀ b ∈ forced a, ∀ msg ∈ blocks b, (Engine.blake,msg) ∈ w.support)
    {earlier todo : List Address} (order : forced a = earlier ++ todo)
    (prior : ∀ x ∈ earlier, Present (groups h) x) :
    w.Step s h (fun ω => todo.foldl (NativeNormalize.issue (w.hashes ω)) h) := by
  induction todo generalizing h s earlier with
  | nil => exact skip st
  | cons b todo ih =>
    obtain ⟨step,post⟩ := issue st ok setup listed order prior
    apply chain step
    intro t j sub live here done
    obtain ⟨ω,mem⟩ := List.exists_mem_of_ne_nil t live
    have result := post ω
    rw [done ω mem] at result
    have extend := advance_setup setup sub result.1
    have seen (x) (hx : x ∈ earlier ++ [b]) : Present (groups j) x := by
      rcases List.mem_append.mp hx with old | add
      · obtain ⟨e,he,eq⟩ := prior x old
        exact ⟨_,(history result.1).2.2 he,eq⟩
      · obtain rfl := List.mem_singleton.mp add
        exact result.2
    apply replace (ih here extend (by rw [order,List.append_assoc,List.singleton_append]) seen)
    intro v hv
    dsimp only
    rw [List.foldl_cons,done v hv]

private theorem field (st : w.State s h) (ok : Admitted a)
    (keys : ∀ j : Counter, j.val < NativeProjection.limit →
      (Engine.shake,PriorFixation.projection (NativeMerkle.pin (root a)) j) ∈ w.support)
    (listed : ∀ b ∈ forced a, ∀ msg ∈ blocks b, (Engine.blake,msg) ∈ w.support) :
    w.Step s h (fun ω => NativeNormalize.field (w.hashes ω) h a) := by
  by_cases hit : seen h (.digest a.bytes)
  · exact replace (skip st) (by simp [NativeNormalize.field,hit])
  apply chain (scan st keys (start:=0) (fuel:=NativeProjection.limit)
    (Nat.le_of_eq (Nat.zero_add _)))
  intro t j sub live current done
  apply chain (register current (roots a))
  intro r k incl live' here reg
  obtain ⟨ω,mem⟩ := List.exists_mem_of_ne_nil r live'
  obtain rfl := reg ω mem
  have setup : Setup w r (NativeNormalize.register j (roots a)) a := by
    obtain ⟨ext,marked⟩ := declarations j (roots a)
    refine ⟨marked,fun v hv => ?_⟩
    have hs := scanned (w.hashes v) (NativeMerkle.pin (root a)) st.complete
    rw [done v (incl hv)] at hs
    obtain ⟨⟨i,d,hi⟩,hs⟩ := hs
    refine ⟨⟨i,d,(history ext).1 hi⟩,?_⟩
    intro sel win i le
    obtain ⟨v,hv⟩ := hs _ win i le
    exact ⟨v,(history ext).1 hv⟩
  apply replace (visit here ok setup listed (earlier:=[]) (todo:=forced a) rfl (by simp))
  intro v hv
  dsimp only
  rw [NativeNormalize.field,if_neg hit,done v (incl hv)]

theorem prepare (st : w.State s h) (q : Request) (listed : Listed w.support q) :
    w.Step s h (fun ω => NativeNormalize.prepare (w.hashes ω) h q) := by
  obtain ⟨alg,msg,n⟩ := q
  simp only [NativeNormalize.prepare,Listed] at listed ⊢
  cases own : owner alg msg with
  | none =>
    rw [own] at listed
    cases alg with
    | shake => exact skip st
    | blake =>
      by_cases hit : seen h (.digest msg)
      · exact replace (skip st) (by simp [hit])
      · exact replace (ordinary st (listed rfl) own (fun yes => hit (seen_iff.mpr yes)))
          (by simp [hit])
  | some a =>
    rw [own] at listed
    have ok := (canonical own).1
    cases a with
    | candidate => exact candidate st listed
    | outside | weight | fri => exact field st ok listed.1 listed.2

private theorem drive (program : Program A) (support : Covers w.support program)
    (st : w.State s h) (sub : s ⊆ w.pool) (fits : ∀ ω ∈ w.pool, w.Budget (w.result ω))
    (same : ∀ ω ∈ s, w.result ω = (execute (w.hashes ω) h program).1) :
    w.Goal s h := by
  induction program generalizing h s with
  | done x =>
    have done : Done w.result s h := same
    refine ⟨?_,fun _ _ => stop done⟩
    intro live
    obtain ⟨ω,mem⟩ := List.exists_mem_of_ne_nil s live
    rw [← done ω mem]
    exact fits ω (sub mem)
  | ask q next ih =>
    rw [Covers] at support
    apply prepare st q support.1
    intro t j incl live here cut
    dsimp only at cut
    obtain ⟨ω,mem⟩ := List.exists_mem_of_ne_nil t live
    have ready := (prepare_ok (w.hashes ω) st.complete q).2
    rw [cut ω mem] at ready
    apply observe here q ready
    intro r b small used current value
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil r used
    have len : b.length = q.width :=
      (congrArg List.length (value x hx).symm).trans ((w.law.xof x).size _ _ _)
    apply ih b (support.2 b len) current (fun _ m => sub (incl (small m)))
    intro v hv
    rw [same v (incl (small hv)),execute,observation,cut v (small hv),value v hv]

end World

/-- The actual deterministic expansion, including all abandoned work,
    satisfies the joint experiment on the original list of tapes. -/
theorem execution {hashes : Ω → Suite} {pool : List Ω} {fuel Q : Nat} {support : Support}
    (m : Mode) (p : Record.Plan) (program : Program A)
    (law : Laws hashes pool fuel support) (covers : Covers support program)
    (bounded : ∀ ω ∈ pool, (Program.run (hashes ω) program).1.length ≤ Q) :
    Execution m p fuel law.xof (fun ω => (normalize (hashes ω) program).1) pool
      (144*Q) (17*Q) ⟨100000*Q,Q,Q,Q,Q⟩ := by
  let w : World Ω := ⟨hashes,pool,fuel,support,law,m,p,Q,
    fun ω => (normalize (hashes ω) program).1⟩
  have fits : ∀ ω ∈ pool, w.Budget (w.result ω) := by
    intro ω mem metric
    exact Nat.le_trans (metric.budget (hashes ω) program) (Nat.mul_le_mul_right _ (bounded ω mem))
  have init : w.State pool [] :=
    ⟨NativeOwnership.empty,fun _ _ => NativeJoint.empty _,fun _ _ _ => start ..⟩
  have goal := World.drive program covers init (fun _ mem => mem) fits (fun _ _ => rfl)
  have zero (m : Metric) : m.used [] = 0 := by cases m <;> rfl
  have left (m : Metric) : w.left [] m = m.cap*Q := by
    rw [World.left,zero,Nat.sub_zero,Nat.mul_comm]
  have limits : w.limits [] = ⟨100000*Q,Q,Q,Q,Q⟩ := by
    simp only [World.limits,left]
    rw [show Metric.cap (.stage .outside) = 1 from rfl,
      show Metric.cap (.stage .weights) = 1 from rfl,show Metric.cap (.stage .fold) = 1 from rfl,
      show Metric.cap (.stage .paths) = 1 from rfl,Nat.one_mul]
    rfl
  have ok := goal.play _ (Nat.le_refl _)
  rw [left .digest,left .declare,limits] at ok
  exact ⟨_,ok⟩

#print axioms World.prepare
#print axioms execution
end No.NativeLift

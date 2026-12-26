import NativeJournal

/- One adaptive experiment on a normalized journal. All fresh BLAKE3
   messages have one 32-byte commitment prefix. Opening a field group
   reserves its prefixes in address order before exposing the streams.
   The raw stage laws hold before any of those bytes are revealed. -/
namespace No.NativeJoint
open Classical Encoding NativeFri NativeProjection NativeRetry NativeExposure NativeAddress
open SingleRun (Reveal)
open ResidualSweep (Mode)
open PriorFixation (Pin Counter)
variable {Ω : Type} {hashes : Ω → Suite} {s l r : List Ω} {m : Mode} {p : Record.Plan}
    {fuel k D R C : Nat} {z : Retry.Limits} {h : Journal} {result : Ω → Journal}

def proper (law : ∀ ω, Xof (hashes ω)) (ω : Ω) : NativeMerkle.Proper (hashes ω) :=
  fun msg => (law ω).size .blake msg 32

def shake (law : ∀ ω, Xof (hashes ω)) (ω : Ω) (msg : Bytes) :
    ((hashes ω).shake msg 32).length = 32 := (law ω).size .shake msg 32

def digest (law : ∀ ω, Xof (hashes ω)) (msg : Bytes) (ω : Ω) :=
  NativeMerkle.digest (proper law ω) msg

def query (law : ∀ ω, Xof (hashes ω)) := NativePrior.calls (proper law) (shake law)

-- Each distinct digest is paid for once across both commitment logs.
-- A prefix already read by an observer is ineligible for a fresh step.
def Prefixes (law : ∀ ω, Xof (hashes ω)) (next : List Ω → Journal → Prop) :
    List Bytes → List Ω → Journal → Prop
  | [], s, h => next s h
  | msg :: msgs, s, h =>
    (∀ a, (PriorFixation.Query.digest msg,a) ∉ raw h) ∧
    FreshDraw.Fresh s (digest law msg) (2^256) ∧
    ∀ a, Prefixes law next msgs (s.filter fun ω => decide (digest law msg ω = a))
      (.digest msg a :: h)

def Done (result : Ω → Journal) (s : List Ω) (h : Journal) :=
  ∀ ω ∈ s, result ω = h

-- The first use of a repeated byte input is normalized to its group.
-- Subsequent observer reads use the same stream at arbitrary lengths.
-- Noncandidate SHAKE messages are available as side information.
def Run (m : Mode) (p : Record.Plan) (fuel : Nat) (law : ∀ ω, Xof (hashes ω))
    (result : Ω → Journal) :
    Nat → List Ω → Journal → Nat → Nat → Retry.Limits → Prop
  | 0, s, h, _, _, _ => Done result s h
  | k+1, s, h, D, R, z =>
    let more := Run m p fuel law result k
    Done result s h ∨
    (∃ l r, s.Perm (l ++ r) ∧ more l h D R z ∧ more r h D R z) ∨
    (∃ alg msg n, Readable h alg msg ∧
      Reveal (fun ω => stream (hashes ω) alg msg n)
        (fun t bs => more t (.observe alg msg n bs :: h) D R z) s) ∨
    (∃ d left, R = left+1 ∧ more s (.declare d :: h) D left z) ∨
    (∃ msg left, D = left+1 ∧ Prefixes law (fun t u => more t u left R z) [msg] s h) ∨
    (∃ pin i left, z = left.add .candidate ∧
      ¬Present (groups h) (.candidate pin i) ∧
      NativeHistory.Raw m p hashes fuel s (.candidate pin i) ∧
      ∀ a, more (s.filter fun ω => decide (query law (.candidate pin i) ω = a))
        (.candidate pin i a :: h) D R left) ∨
    (∃ a left remaining, D = (blocks a).length + left ∧ z = remaining.add a.stage ∧
      a.Valid ∧ a.stage ≠ .candidate ∧ ¬Present (groups h) a ∧
      (∀ ω ∈ s, Issue (hashes ω) h a) ∧ NativeHistory.Raw m p hashes fuel s a ∧
      Prefixes law (fun t u => Reveal (fun ω => NativeSearch.reply (hashes ω) a)
        (fun branch _ => more branch u left R remaining) t) (blocks a) s (.group a :: h))

variable {law : ∀ ω, Xof (hashes ω)}

def Execution (m : Mode) (p : Record.Plan) (fuel : Nat) (law : ∀ ω, Xof (hashes ω))
    (result : Ω → Journal) (s : List Ω) (D R : Nat) (z : Retry.Limits) :=
  ∃ k, Run m p fuel law result k s [] D R z

private def Closed (P : List Ω → Prop) :=
  ∀ {s l r}, List.Perm s (l ++ r) → P l → P r → P s

private theorem partition {s : List Ω} {P : List Ω → Prop} (emptyPart : P []) (closed : Closed P)
    (f : Ω → Pin) (each : ∀ a, P (s.filter fun ω => decide (f ω = a))) : P s := by
  by_cases empty : s = []
  · subst s; exact each ⟨List.replicate 32 0,by simp⟩
  obtain ⟨ω,mem⟩ := List.exists_mem_of_ne_nil s empty
  let a := f ω
  let test := fun v => decide (f v = a)
  have small : (s.filter fun v => !test v).length < s.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨ω,mem,by simp [test,a]⟩
  apply closed (List.filter_append_perm test s).symm (each a)
  apply partition emptyPart closed f
  intro b
  by_cases eq : b = a
  · have same : (s.filter fun v => !test v).filter (fun ω => decide (f ω = b)) = [] := by
      simp [List.filter_eq_nil_iff,test,eq]
    rw [same]
    exact emptyPart
  · have same : (s.filter fun v => !test v).filter (fun ω => decide (f ω = b)) =
        s.filter (fun ω => decide (f ω = b)) := by
      rw [List.filter_filter]
      congr 1
      funext v
      by_cases hit : f v = b <;> simp [test,hit,eq]
    rw [same]; exact each b
termination_by s.length
decreasing_by exact small

private theorem gather {A : Type} {f : Ω → A} {next : List Ω → A → Prop}
    {P : List Ω → Prop} (tree : Reveal f next s) (closed : Closed P)
    (each : ∀ t, t ⊆ s → ∀ a, (∀ ω ∈ t, f ω = a) → next t a → P t) : P s := by
  induction tree with
  | split parts _ _ l r =>
    apply closed parts
    · exact l fun _ sub => each _ fun _ hit => parts.mem_iff.mpr (List.mem_append_left _ (sub hit))
    · exact r fun _ sub => each _ fun _ hit => parts.mem_iff.mpr (List.mem_append_right _ (sub hit))
  | answer same move => exact each _ (fun _ h => h) _ same move

private theorem mapReveal {A : Type} {f : Ω → A} {P Q : List Ω → A → Prop}
    (tree : Reveal f P s) (each : ∀ t a, P t a → Q t a) : Reveal f Q s := by
  induction tree with
  | split parts _ _ l r => exact .split parts l r
  | answer same move => exact .answer same (each _ _ move)

private abbrev Play (m : Mode) (p : Record.Plan) (hashes : Ω → Suite) (fuel : Nat)
    (result : Ω → Journal) :=
  NativeSearch.PlayWith (NativeHistory.Raw m p hashes fuel) hashes (groups ∘ result)

private theorem pad {es : List Event} {n : Nat}
    (game : Play m p hashes fuel result k es z s) (le : k ≤ n) :
    Play m p hashes fuel result n es z s := by
  induction k generalizing es z s n with
  | zero => cases n with
    | zero => exact game
    | succ => exact .inl game
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have bound := Nat.le_of_succ_le_succ le
      rcases game with done|⟨l,r,part,left,right⟩|⟨a,ok,seen,next⟩|⟨e,ok,new,left,cost,raw,tree⟩
      · exact .inl done
      · exact .inr (.inl ⟨l,r,part,ih left bound,ih right bound⟩)
      · exact .inr (.inr (.inl ⟨a,ok,seen,ih next bound⟩))
      · exact .inr (.inr (.inr ⟨e,ok,new,left,cost,raw,
          mapReveal tree fun _ _ next => ih next bound⟩))

private def Games (m : Mode) (p : Record.Plan) (hashes : Ω → Suite) (fuel : Nat)
    (result : Ω → Journal) (es : List Event) (z : Retry.Limits) (s : List Ω) :=
  ∃ k, Play m p hashes fuel result k es z s

private theorem combine {es : List Event} : Closed (Games m p hashes fuel result es z) := by
  rintro s l r parts ⟨i,left⟩ ⟨j,right⟩
  exact ⟨max i j+1,.inr (.inl ⟨l,r,parts,pad left (Nat.le_max_left ..),
    pad right (Nat.le_max_right ..)⟩)⟩

private theorem expose {A : Type} {f : Ω → A} {es : List Event}
    (tree : Reveal f (fun t _ => Games m p hashes fuel result es z t) s) :
    ∃ k, Reveal f (fun t _ => Play m p hashes fuel result k es z t) s := by
  induction tree with
  | answer same next =>
    obtain ⟨k,run⟩ := next
    exact ⟨k,.answer same run⟩
  | split parts _ _ l r =>
    obtain ⟨i,left⟩ := l
    obtain ⟨j,right⟩ := r
    exact ⟨max i j,.split parts
      (mapReveal left fun _ _ play => pad play (Nat.le_max_left ..))
      (mapReveal right fun _ _ play => pad play (Nat.le_max_right ..))⟩

-- P is the remaining obligation for the grouped view. While charging
-- the digest prefixes of one group, its stage budget stays unchanged.
private structure Project (law : ∀ ω, Xof (hashes ω)) (result : Ω → Journal)
    (h : Journal) (D R C : Nat) (P : List Ω → Prop) (s : List Ω) : Prop where
  integer : PriorFixation.Run (query law) (raw ∘ result) s (raw h) D C
  merkle : MerklePrefix.Run (digest law) (tree ∘ result) s (tree h) D R
  sync : ∀ ω ∈ s, Consistent (hashes ω) (result ω)
  pending : P s

private theorem join {P : List Ω → Prop} (closed : Closed P) :
    Closed (Project law result h D R C P) := by
  intro s l r perm left right
  refine ⟨.split perm left.integer right.integer,.split perm left.merkle right.merkle,
    ?_,closed perm left.pending right.pending⟩
  intro ω mem
  exact (List.mem_append.mp (perm.mem_iff.mp mem)).elim (left.sync ω) (right.sync ω)

private def Good (hashes : Ω → Suite) (s : List Ω) (h : Journal) :=
  ∀ ω ∈ s, Consistent (hashes ω) h

private theorem prefixes {s : List Ω} {P : List Ω → Prop}
    {next : List Ω → Journal → Prop} {msgs : List Bytes}
    (emptyPart : P []) (closed : Closed P)
    (run : Prefixes law next msgs s h) (current : Good hashes s h)
    (each : ∀ t, t ⊆ s → ∀ u, groups u = groups h → Good hashes t u → next t u →
      Project law result u D R C P t) :
    Project law result h (msgs.length+D) R C P s := by
  induction msgs generalizing s h with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    exact each s (fun _ mem => mem) h rfl current run
  | cons msg msgs ih =>
    obtain ⟨new,fresh,rest⟩ := run
    let f := digest law msg
    let tapes := fun a => s.filter fun ω => decide (f ω = a)
    have sub (a) : tapes a ⊆ s := fun _ mem => (List.mem_filter.mp mem).1
    have step (a) : Project law result (.digest msg a::h) (msgs.length+D) R C P (tapes a) := by
      apply ih (rest a)
      · intro ω mem
        obtain ⟨prior,same⟩ := List.mem_filter.mp mem
        exact (current ω prior).digest (congrArg Subtype.val (of_decide_eq_true same)) new
      · exact fun t le => each t fun _ m => sub a (le m)
    rw [List.length_cons,Nat.succ_add]
    refine ⟨.digest new fresh (fun a => (step a).integer),
      .digest (fun a seen => new a ((shared h msg a).mpr seen)) fresh (fun a => (step a).merkle),
      ?_,partition emptyPart closed f (fun a => (step a).pending)⟩
    intro ω mem
    exact (step (f ω)).sync ω (List.mem_filter.mpr ⟨mem,decide_eq_true rfl⟩)

private abbrev Projections (m : Mode) (p : Record.Plan) (fuel : Nat)
    (law : ∀ ω, Xof (hashes ω)) (result : Ω → Journal)
    (h : Journal) (D R : Nat) (z : Retry.Limits) :=
  Project law result h D R z.candidates (Games m p hashes fuel result (groups h) z)

private theorem finish (done : Done result s h) (current : Good hashes s h) :
    Projections m p fuel law result h D R z s :=
  ⟨.done (fun _ mem => congrArg raw (done _ mem)),
    .done (fun _ mem => congrArg tree (done _ mem)),
    fun _ mem => (done _ mem).symm ▸ current _ mem,
    0,fun _ mem => congrArg groups (done _ mem)⟩

private def Pending (m : Mode) (p : Record.Plan) (fuel : Nat) (hashes : Ω → Suite)
    (result : Ω → Journal) (h : Journal) (z : Retry.Limits) (a : Address) (s : List Ω) :=
  Reveal (fun ω => NativeSearch.reply (hashes ω) a)
    (fun t _ => Games m p hashes fuel result (event h a :: groups h) z t) s

private theorem pending_zero {a : Address} :
    Pending m p fuel hashes result h z a [] :=
  .answer (a:=fun _ _ => []) (by simp) ⟨0,by intro ω mem; contradiction⟩

private theorem pending_join {a : Address} :
    Closed (Pending m p fuel hashes result h z a) :=
  fun perm left right => .split perm left right

private theorem release {a : Address}
    (valid : a.Valid) (new : ¬Present (groups h) a)
    (words : NativeHistory.Raw m p hashes fuel s a)
    (seen : Pending m p fuel hashes result h z a s) :
    Games m p hashes fuel result (groups h) (z.add a.stage) s := by
  obtain ⟨k,tree⟩ := expose seen
  exact ⟨k+1,.inr (.inr (.inr ⟨event h a,valid,new,z,rfl,words,tree⟩))⟩

-- One SHAKE read fixes its first 32 bytes and its one typed reply.
private theorem candidate_step {pin : Pin} {i : Counter}
    (new : ¬Present (groups h) (.candidate pin i))
    (words : NativeHistory.Raw m p hashes fuel s (.candidate pin i))
    (current : Good hashes s h)
    (next : ∀ a, Projections m p fuel law result (.candidate pin i a :: h) D R z
      (s.filter fun ω => decide (query law (.candidate pin i) ω = a))) :
    Projections m p fuel law result h D R (z.add .candidate) s := by
  let f := query law (.candidate pin i)
  by_cases nil : s = []
  · exact finish (by simp [Done,nil]) current
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil s nil
  have fresh : ∀ a, (PriorFixation.Query.candidate pin i,a) ∉ raw h := by
    intro a mem
    exact new (present (current v hv).order (a:=.candidate pin i)
      trivial ((current v hv).covered pin i a mem))
  have merkle : MerklePrefix.Run (digest law) (tree ∘ result) s (tree h) D R := by
    apply partition (P:=fun t => MerklePrefix.Run (digest law) (tree ∘ result) t (tree h) D R)
      (.done (by simp)) (fun split l r => .split split l r) f
    exact fun a => (next a).merkle
  refine ⟨.candidate fresh (fun a => (next a).integer),merkle,?_,
    release (a:=.candidate pin i) trivial new words ?_⟩
  · intro ω mem
    exact (next (f ω)).sync ω (List.mem_filter.mpr ⟨mem,decide_eq_true rfl⟩)
  · apply partition pending_zero pending_join f
    intro a
    apply Reveal.answer (a:=fun _ _ => a.val)
    · intro ω mem
      have eq := of_decide_eq_true (List.mem_filter.mp mem).2
      funext j n
      exact congrArg Subtype.val eq
    · exact (next a).pending

private theorem project (current : Good hashes s h)
    (run : Run m p fuel law result k s h D R z) :
    Projections m p fuel law result h D R z s := by
  induction k generalizing s h D R z with
  | zero => exact finish run current
  | succ k ih =>
    rcases run with done | ⟨l,r,perm,left,right⟩ | ⟨alg,msg,n,_,obs⟩ |
      ⟨d,left,rfl,next⟩ | ⟨msg,left,rfl,reads⟩ |
      ⟨pin,i,left,rfl,new,words,next⟩ |
      ⟨a,left,remaining,rfl,rfl,valid,notCandidate,new,issue,words,reads⟩
    · exact finish done current
    · exact join combine perm
        (ih (fun ω mem => current ω (perm.mem_iff.mpr (List.mem_append_left _ mem))) left)
        (ih (fun ω mem => current ω (perm.mem_iff.mpr (List.mem_append_right _ mem))) right)
    · apply gather obs (join combine)
      intro t sub bs same more
      have obsRun := ih (h:=.observe alg msg n bs :: h) (fun ω mem => (current ω (sub mem)).observe (same ω mem)) more
      exact ⟨obsRun.integer,obsRun.merkle,obsRun.sync,obsRun.pending⟩
    · have done := ih (fun ω mem => (current ω mem).declare d) next
      exact ⟨done.integer,.declare done.merkle,done.sync,done.pending⟩
    · rw [Nat.add_comm left 1]
      apply prefixes (msgs:=[msg]) (P:=Games m p hashes fuel result (groups h) z)
        ⟨0,by intro ω mem; contradiction⟩ combine reads current
      intro t _ u same prior more
      have got := ih prior more
      rw [← same]
      exact got
    · apply candidate_step new words current
      intro a
      apply ih _ (next a)
      intro ω mem
      obtain ⟨here,answer⟩ := List.mem_filter.mp mem
      exact (current ω here).candidate new (congrArg Subtype.val (of_decide_eq_true answer))
    · have before : Good hashes s (.group a :: h) := fun ω mem =>
        (current ω mem).group (issue ω mem)
      have paid : Project law result (.group a :: h) ((blocks a).length + left)
          R remaining.candidates (Pending m p fuel hashes result h remaining a) s := by
        apply prefixes pending_zero pending_join reads before
        intro t _ u saved prior reveal
        apply gather reveal (join pending_join)
        intro branch sub bs same more
        have done := ih (fun ω mem => prior ω (sub mem)) more
        refine ⟨done.integer,done.merkle,done.sync,Reveal.answer same ?_⟩
        rw [← show groups u = event h a :: groups h from saved]
        exact done.pending
      have count : (remaining.add a.stage).candidates = remaining.candidates := by
        generalize a.stage = j at *
        cases j <;> first | rfl | contradiction
      refine ⟨?_,paid.merkle,paid.sync,release valid new words paid.pending⟩
      rw [count]
      exact paid.integer

-- Project without assuming three separate runs or agreement of their
-- prefixes. The initial budgets for both digest views are identical.
theorem projections (run : Execution m p fuel law result s D R z) :
    PriorFixation.Run (query law) (raw ∘ result) s [] D z.candidates ∧
    MerklePrefix.Run (digest law) (tree ∘ result) s [] D R ∧
    NativeHistory.Search m p hashes fuel (groups ∘ result) z s ∧
    ∀ ω ∈ s, Consistent (hashes ω) (result ω) := by
  obtain ⟨_,played⟩ := run
  have all := project (fun _ _ => empty _) played
  exact ⟨all.integer,all.merkle,all.pending,all.sync⟩

-- Count actual prefix reservations and root declarations, including
-- all internal requests of an abandoned group.
def digests : Journal → Nat
  | [] => 0
  | .digest _ _ :: h => digests h + 1
  | _ :: h => digests h

def declarations : Journal → Nat
  | [] => 0
  | .declare _ :: h => declarations h + 1
  | _ :: h => declarations h

private theorem charged {ω : Ω} {msgs : List Bytes} {next : List Ω → Journal → Prop}
    (paid : Prefixes law next msgs s h) (mem : ω ∈ s) :
    ∃ t u, ω ∈ t ∧ next t u ∧ digests u = digests h + msgs.length ∧
      declarations u = declarations h := by
  induction msgs generalizing s h with
  | nil => exact ⟨s,h,mem,paid,rfl,rfl⟩
  | cons msg msgs ih =>
    obtain ⟨_,_,more⟩ := paid
    obtain ⟨t,u,here,done,cost,decl⟩ :=
      ih (more (digest law msg ω)) (List.mem_filter.mpr ⟨mem,decide_eq_true rfl⟩)
    exact ⟨t,u,here,done,by rw [cost,digests,List.length_cons]; omega,decl⟩

theorem budget (run : Execution m p fuel law result s D R z) {ω} (mem : ω ∈ s) :
    digests (result ω) ≤ D ∧ declarations (result ω) ≤ R := by
  obtain ⟨k,game⟩ := run
  suffices ∀ h, Run m p fuel law result k s h D R z →
      digests (result ω) ≤ digests h + D ∧ declarations (result ω) ≤ declarations h + R from
    by simpa only [digests,declarations,Nat.zero_add] using this [] game
  clear game
  have done {t h} (here : ω ∈ t) (finish : Done result t h) := finish ω here
  induction k generalizing s D R z with
  | zero => intro h stop; rw [done mem stop]; omega
  | succ k ih =>
    intro h next
    rcases next with stop|⟨l,r,perm,left,right⟩|⟨_,_,_,_,obs⟩|
      ⟨d,left,rfl,more⟩|⟨msg,left,rfl,reads⟩|⟨pin,i,left,rfl,_,_,more⟩|
      ⟨a,left,remaining,rfl,rfl,_,_,_,_,_,reads⟩
    · rw [stop ω mem]; omega
    · exact (List.mem_append.mp (perm.mem_iff.mp mem)).elim
        (fun hit => ih hit h left) (fun hit => ih hit h right)
    · obtain ⟨_,here,more⟩ := NativeSearch.reached obs mem
      have := ih here _ more
      exact this
    · have := ih mem _ more
      simp [digests,declarations] at this
      omega
    · obtain ⟨_,_,here,more,cost,decl⟩ := charged reads mem
      have := ih here _ more
      rw [cost,decl,List.length_singleton] at this
      omega
    · have := ih (List.mem_filter.mpr ⟨mem,decide_eq_true rfl⟩) _ (more (query law (.candidate pin i) ω))
      exact this
    · obtain ⟨_,_,here,reveal,cost,decl⟩ := charged reads mem
      obtain ⟨_,hit,more⟩ := NativeSearch.reached reveal here
      have := ih hit _ more
      simp [cost,decl,digests,declarations] at this
      omega

-- Even a refused group uses one distinct address. A projected
-- candidate or digest can never be charged as a fresh input again.
theorem counts (run : Execution m p fuel law result s D R z) {ω} (mem : ω ∈ s) :
    ((raw (result ω)).map Prod.fst).Nodup ∧
    ((groups (result ω)).map fun e => e.addr.key).Nodup ∧
    ∀ j, NativeSearch.issues (groups (result ω)) j ≤ z.limit j := by
  obtain ⟨_,_,game,final⟩ := projections run
  have search := NativeHistory.search (fun u h => (final u h).order) game
  exact ⟨(final ω mem).unique,(final ω mem).order.once,NativeSearch.counts search mem⟩

theorem repeat_read (run : Execution m p fuel law result s D R z)
    {ω} (mem : ω ∈ s) {alg msg i j x y}
    (left : Answer (result ω) alg msg i x) (right : Answer (result ω) alg msg j y)
    (le : i ≤ j) : y.take i = x :=
  ((projections run).2.2.2 ω mem).repeat_read (law ω) left right le

/-- Both native opening formats and layouts, one list of attempts per
    tape. Caller obligations are the normalized execution and coverage
    of the verifier's actual byte reads. No projection is an input. -/
theorem sound {source : String} {files : Ω → List Attempt}
    (room : 0 < Retry.points (rows m p))
    (parsed : TextRecord.decodePlan source = some p)
    (run : Execution m p fuel law result s D R z)
    (reads : ∀ ω ∈ s, ∀ file ∈ files ω,
      NativePrior.Reads source p file (hashes ω) (raw (result ω)))
    (later : ∀ ω ∈ s, MerklePrefix.Safe (tree (result ω)) → ∀ file ∈ files ω,
      NativeExposure.Reads (proper law ω) fuel (tree (result ω)) (groups (result ω)) file) :
    let n := rows m p
    let b := SingleRun.standard (plan m p) n room
    (2^256 * b.N) * Distance.count s (fun ω =>
      NativePrior.FalseFile p source m (hashes ω) (files ω)) ≤
      (2^256 * z.total b n +
        b.N * (D*R + 3*(D*(D-1)/2) + (D*z.candidates + D*(D-1)/2))) * s.length := by
  obtain ⟨integer,merkle,game,agree⟩ := projections run
  exact NativeHistory.sound (valid:=proper law) (shake:=shake law) room parsed integer merkle game
    (fun ω mem => (agree ω mem).order) (fun ω mem => (agree ω mem).covered) reads later

namespace Example

-- A symbolic nonempty execution. A single uniform 32-byte digest is
-- extended to 48 bytes and then read at length 7. No challenge or file
-- is assumed to succeed. Only this one input needs a freshness law.
private def suite (x : Nat) : Suite := ⟨fun _ n => little n x,fun _ n => little n x⟩

private theorem take (n k x : Nat) (le : k ≤ n) : (little n x).take k = little k x := by
  induction k generalizing n x with
  | zero => simp [little]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => rw [little,little,List.take_succ_cons,ih n _ (by omega)]

private theorem sampleLaw (x : Nat) : Xof (suite x) := by
  constructor
  · intro alg msg n
    cases alg <;> exact little_length n x
  · intro alg msg k n le
    cases alg <;> exact take n k x le

-- Symbolic example only. Never enumerate the digest space at startup.
private noncomputable def tapes := List.range (256^32)

private theorem fresh (msg : Bytes) : FreshDraw.Fresh tapes (digest sampleLaw msg) (2^256) := by
  intro d
  have unique : Distance.count tapes (fun ω => digest sampleLaw msg ω = d) ≤ 1 := by
    apply Distance.unique List.nodup_range
    intro x hx y hy u v
    have eq : little 32 x = little 32 y := congrArg Subtype.val (u.trans v.symm)
    exact (roundtrip (List.mem_range.mp hx)).symm.trans
      ((congrArg decode eq).trans (roundtrip (List.mem_range.mp hy)))
  apply Nat.le_trans (Nat.mul_le_mul_left _ unique)
  rw [Nat.mul_one]
  unfold tapes
  rw [List.length_range]
  exact Nat.le_refl _

private def journal (msg : Bytes) (ω : Nat) : Journal :=
  [.observe .blake msg 7 (little 7 ω),.observe .blake msg 48 (little 48 ω),
    .declare (digest sampleLaw msg ω),.digest msg (digest sampleLaw msg ω)]

theorem example_run (msg : Bytes) (m : Mode) (p : Record.Plan) (fuel : Nat) :
    0 ∈ tapes ∧ Execution m p fuel sampleLaw (journal msg) tapes 1 1 ⟨0,0,0,0,0⟩ := by
  refine ⟨List.mem_range.mpr (by decide),4,?_⟩
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨msg,0,rfl,?_⟩))))
  refine ⟨fun _ => by simp [raw],fresh msg,?_⟩
  intro a
  let part := tapes.filter fun ω => decide (digest sampleLaw msg ω = a)
  have fixed (ω) (h : ω ∈ part) : ω = decode a.val := by
    obtain ⟨mem,same⟩ := List.mem_filter.mp h
    have eq : little 32 ω = a.val := congrArg Subtype.val (of_decide_eq_true same)
    exact (roundtrip (List.mem_range.mp mem)).symm.trans (congrArg decode eq)
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a,0,rfl,?_⟩)))
  refine Or.inr (Or.inr (Or.inl ⟨.blake,msg,48,⟨a,by simp [raw]⟩,?_⟩))
  apply Reveal.answer (a:=little 48 (decode a.val))
  · intro ω mem
    rw [fixed ω mem]; rfl
  refine Or.inr (Or.inr (Or.inl ⟨.blake,msg,7,⟨a,by simp [raw]⟩,?_⟩))
  apply Reveal.answer (a:=little 7 (decode a.val))
  · intro ω mem
    rw [fixed ω mem]; rfl
  intro ω mem
  have same := of_decide_eq_true (List.mem_filter.mp mem).2
  unfold journal
  rw [same, fixed ω mem]

end Example

#print axioms Example.example_run
#print axioms projections
#print axioms budget
#print axioms counts
#print axioms repeat_read
#print axioms sound
end No.NativeJoint

import GoldAgenda
import GoldBlind

/- One chronological experiment, with one reveal per group of streams.
   The digest and challenge projections each start from the tapes
   before that reveal. A challenge can depend on its own commitment
   prefix. No law conditioned on exposing that prefix is required. -/
namespace No.GoldJournal
open Classical GoldAgenda LinkedRetry GoldBlind
open NativeJoint (Engine Xof digest stream)
open NativeRaw (part member Support)
open Encoding (Bytes)
open SingleRun (Reveal)

variable {Ω A : Type} {p : Parameters} {s t : List Ω}

abbrev Cache (p : Parameters) := List (Draw p)

def entries : Cache p → History p
  | [] => []
  | .issued _ q x :: tail => .issued tail.length q x :: entries tail

theorem recorded (xs : Cache p) : Recorded (entries xs) xs := by
  induction xs with
  | nil => simp [Recorded]
  | cons d ds ih =>
    obtain ⟨k,q,x⟩ := d
    intro a mem
    rw [entries]
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨_,List.mem_cons_self⟩
    · cases a
      obtain ⟨i,hit⟩ := ih _ old
      exact ⟨i,List.mem_cons_of_mem _ hit⟩

private theorem freshIndex (xs : Cache p) : ∀ e ∈ entries xs, e.address < xs.length := by
  induction xs with
  | nil => simp [entries]
  | cons d ds ih =>
    cases d
    rw [entries,List.length_cons]
    intro e hit
    rcases List.mem_cons.mp hit with rfl|old
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih _ old)

-- All lanes at an input share its stream. In particular a group can
-- consist of one 177-coordinate stream or a whole rejection sampler.
abbrev Reply := Engine → Bytes → Nat → Bytes

noncomputable def observe (hashes : Ω → NativeFri.Suite) (keys : Support) (ω : Ω) : Reply :=
  fun g m n => if (g,m) ∈ keys then stream (hashes ω) g m n else []

theorem observed {hashes : Ω → NativeFri.Suite} {keys : Support} {x y : Ω}
    (same : Known (hashes x) (hashes y) keys) : observe hashes keys x = observe hashes keys y := by
  funext g m n
  unfold observe
  split
  · exact same g m (by assumption) n
  · rfl

-- A decoder may refuse a whole branch or supply a sequence of
-- successful scalar or vector reads. Every test and answer is a
-- function of the newly revealed group. The old prefix is fixed.
inductive Decode (read : Ω → Reply) (keys : Support)
    (output : Reply → Cache p) (left : Reply → List Stage) :
    List Ω → Cache p → List Stage → Prop where
  | done {s h z} (finish : ∀ ω ∈ s, output (read ω) = h ∧ left (read ω) = z) :
      Decode read keys output left s h z
  | split {s h z} (test : Reply → Bool)
      (yes : Decode read keys output left (s.filter fun ω => test (read ω)) h z)
      (no : Decode read keys output left (s.filter fun ω => !test (read ω)) h z) :
      Decode read keys output left s h z
  | issue {s h z j A rest} (key : Key) (q : Query p A j) (answer : Reply → A)
      (owned : (key.engine,key.message) ∈ keys) (new : ∀ d ∈ h, Draw.key d ≠ key)
      (spent : z.Perm (j::rest)) (law : q.law s (answer ∘ read))
      (next : ∀ a, Decode read keys output left (part s (answer ∘ read) a)
        (.issued key q a :: h) rest) : Decode read keys output left s h z

private def Closed (P : List Ω → Prop) :=
  ∀ {s l r}, s.Perm (l ++ r) → P l → P r → P s

private theorem gather {P : List Ω → Prop} (empty : P []) (join : Closed P)
    (read : Ω → Reply) (each : ∀ a, part s read a ≠ [] → P (part s read a)) : P s := by
  have tree := NativeRaw.reveal (next:=fun t _ => P t) read (fun _ _ _ => []) empty each
  clear each
  induction tree with
  | split perm _ _ l r => exact join perm l r
  | answer _ done => exact done

private theorem cut {read : Ω → Reply} (test : Reply → Bool) (a : Reply)
    (live : part (s.filter fun ω => test (read ω)) read a ≠ []) :
    part (s.filter fun ω => test (read ω)) read a = part s read a := by
  obtain ⟨ω,mem⟩ := List.exists_mem_of_ne_nil _ live
  obtain ⟨hit,eq⟩ := member.mp mem
  have same := (List.mem_filter.mp hit).2
  rw [eq] at same
  rw [part,part,List.filter_filter]
  apply List.filter_congr
  intro v _
  by_cases h : read v = a <;> simp [h,same]

variable {z : List Stage} {xs : Cache p} {result : Ω → History p}

private def Plays (result : Ω → History p) (xs : Cache p) (z : List Stage) (s : List Ω) :=
  ∃ k, Play result k (entries xs) z s

private theorem mapReveal {read : Ω → A} {P Q : List Ω → A → Prop}
    (tree : Reveal read P s) (each : ∀ t a, P t a → Q t a) : Reveal read Q s := by
  induction tree with
  | split perm _ _ l r => exact .split perm l r
  | answer same move => exact .answer same (each _ _ move)

private theorem pad {h : History p} {k n : Nat} (game : Play result k h z s) (le : k ≤ n) :
    Play result n h z s := by
  induction k generalizing s z h n with
  | zero => cases n with
    | zero => exact game
    | succ => exact .inl game
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have bound := Nat.le_of_succ_le_succ le
      rcases game with done | ⟨l,r,all,left,right⟩ | ⟨i,A,j,q,read,rest,new,spent,law,tree⟩
      · exact .inl done
      · exact .inr (.inl ⟨l,r,all,ih left bound,ih right bound⟩)
      · exact .inr (.inr ⟨i,A,j,q,read,rest,new,spent,law,mapReveal tree fun _ _ play =>
          ih play bound⟩)

private theorem combine : Closed (Plays result xs z) := by
  rintro s l r perm ⟨i,left⟩ ⟨j,right⟩
  exact ⟨max i j+1,.inr (.inl ⟨l,r,perm,pad left (Nat.le_max_left ..),
    pad right (Nat.le_max_right ..)⟩)⟩

private theorem expose {read : Ω → A} {after : A → Cache p}
    (tree : Reveal read (fun t a => Plays result (after a) z t) s) :
    ∃ k, Reveal read (fun t a => Play result k (entries (after a)) z t) s := by
  induction tree with
  | answer same next =>
    obtain ⟨k,run⟩ := next
    exact ⟨k,.answer same run⟩
  | split perm _ _ l r =>
    obtain ⟨i,left⟩ := l
    obtain ⟨j,right⟩ := r
    exact ⟨max i j,.split perm
      (mapReveal left fun _ _ game => pad game (Nat.le_max_left ..))
      (mapReveal right fun _ _ game => pad game (Nat.le_max_right ..))⟩

private theorem project {read : Ω → Reply} {keys : Support}
    {output : Reply → Cache p} {left : Reply → List Stage}
    (trace : Decode read keys output left s xs z)
    (more : ∀ a, part s read a ≠ [] → Plays result (output a) (left a) (part s read a)) :
    Plays result xs z s := by
  induction trace with
  | done finish =>
    apply gather ⟨0,by simp [Play]⟩ combine read
    intro a live
    obtain ⟨ω,mem⟩ := List.exists_mem_of_ne_nil _ live
    obtain ⟨here,eq⟩ := member.mp mem
    have endState := finish ω here
    rw [eq] at endState
    rw [← endState.1,← endState.2]
    exact more _ live
  | split test _ _ yes no =>
    apply combine (List.filter_append_perm (fun ω => test (read ω)) _).symm
    · apply yes
      intro a live
      have same := cut test a live
      rw [same] at live ⊢
      exact more _ live
    · apply no
      intro a live
      have same := cut (fun v => !test v) a live
      rw [same] at live ⊢
      exact more _ live
  | @issue s h z j α rest key q answer _ _ spent law _ ih =>
    by_cases empty : s = []
    · exact ⟨0,by simp [Play,empty]⟩
    obtain ⟨ω,_⟩ := List.exists_mem_of_ne_nil s empty
    let after (a : α) := Draw.issued key q a :: h
    have tree : Reveal (answer ∘ read) (fun t a => Plays result (after a) rest t) s := by
      apply NativeRaw.reveal _ (answer (read ω)) ⟨0,by simp [Play]⟩
      intro a _
      apply ih
      intro v live
      have same := cut (read:=read) (s:=s) (fun w => decide (answer w = a)) v live
      rw [show part (part s (answer ∘ read) a) read v = _ from same] at live ⊢
      exact more _ live
    obtain ⟨k,reveal⟩ := expose tree
    exact ⟨k+1,.inr (.inr ⟨h.length,α,j,q,_,rest,
      fun e mem => Nat.ne_of_lt (freshIndex _ e mem),spent,law,reveal⟩)⟩

-- A single group can be charged on its own conditional population.
theorem Decode.search {read : Ω → Reply} {keys : Support}
    {output : Reply → Cache p} {left : Reply → List Stage}
    (trace : Decode read keys output left s [] z) :
    Search z s (fun ω => entries (output (read ω))) := by
  apply project trace
  intro a _
  exact ⟨0,fun ω mem => congrArg (fun v => entries (output v)) (member.mp mem).2⟩

#print axioms Decode.search

-- A BLAKE3 stream has a single commitment prefix, even if it is
-- first requested as a longer XOF block. SHAKE remains separate.
def prefixes : Support → Nat
  | [] => 0
  | (.blake,_)::ks => prefixes ks + 1
  | (.shake,_)::ks => prefixes ks

abbrev Tree := MerklePrefix.History

def extend (a : Reply) : Support → Tree → Tree
  | [],h => h
  | (.blake,m)::ks,h => extend a ks (.digest m (NativeMerkle.pin (a .blake m 32)) :: h)
  | (.shake,_)::ks,h => extend a ks h

def Paid (h : Tree) (used : Support) :=
  ∀ m d, MerklePrefix.Event.digest m d ∈ h → (Engine.blake,m) ∈ used

private theorem Paid.push {h : Tree} {used : Support} (paid : Paid h used)
    (msg : Bytes) (a : MerklePrefix.Pin) :
    Paid (.digest msg a :: h) ((.blake,msg)::used) := by
  intro m d hit
  rcases List.mem_cons.mp hit with eq|old
  · cases eq; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (paid _ _ old)

private theorem Paid.extend {h : Tree} {used : Support} (paid : Paid h used)
    (a : Reply) (keys : Support) : Paid (extend a keys h) (keys ++ used) := by
  induction keys generalizing h used with
  | nil => exact paid
  | cons k ks ih =>
    intro m d mem
    obtain ⟨g,msg⟩ := k
    cases g with
    | blake =>
      obtain left|right := List.mem_append.mp (ih (paid.push msg _) _ _ mem)
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ left)
      · simp only [List.mem_cons] at right
        simp only [List.cons_append,List.mem_cons,List.mem_append]
        exact right.imp_right Or.inr
    | shake => exact List.mem_cons_of_mem _ (ih paid _ _ mem)

def PrefixLaw {hashes : Ω → NativeFri.Suite} (law : ∀ ω, Xof (hashes ω))
    (pool : List Ω) (support : Support) :=
  ∀ {s used m}, Scoped hashes pool s used → (Engine.blake,m) ∈ support →
    (Engine.blake,m) ∉ used → FreshDraw.Fresh s (digest law m) (2^256)

theorem native (support : Support) (horizon : Nat) :
    PrefixLaw NativeWorld.xof (NativeWorld.pool support horizon) support :=
  by intro t used m branch ok new; exact branch.digest ok new

variable {hashes : Ω → NativeFri.Suite} {law : ∀ ω, Xof (hashes ω)}
  {pool : List Ω} {used keys support : Support} {h : Tree}
  {trees : Ω → Tree} {D R : Nat}

private theorem pay (uniform : PrefixLaw law pool support) (branch : Scoped hashes pool s used)
    (paid : Paid h used) (ok : keys ⊆ support)
    (new : ∀ k ∈ keys, k ∉ used) (distinct : keys.Nodup)
    (read : Ω → Reply)
    (same : ∀ ω, ∀ m, (Engine.blake,m) ∈ keys →
      NativeMerkle.pin (read ω .blake m 32) = digest law m ω)
    (next : ∀ a, part s read a ≠ [] → MerklePrefix.Run (digest law) trees (part s read a)
      (extend a keys h) D R) :
    MerklePrefix.Run (digest law) trees s h (D+prefixes keys) R := by
  induction keys generalizing s h used with
  | nil =>
    apply gather (P:=fun t => MerklePrefix.Run (digest law) trees t h D R) (.done (by simp)) (fun perm l r => .split perm l r) read
    exact next
  | cons k ks ih =>
    obtain ⟨g,msg⟩ := k
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    have touch : (g,msg) ∉ used := new _ List.mem_cons_self
    have rest := fun k (mem : k ∈ ks) => List.mem_cons_of_mem (g,msg) mem
    have allow : ks ⊆ support := fun _ mem => ok (rest _ mem)
    have prior : ∀ k ∈ ks, k ∉ used := fun k mem => new k (rest _ mem)
    have sub := fun ω m (mem : (Engine.blake,m) ∈ ks) => same ω m (rest _ mem)
    cases g with
    | shake => exact ih branch paid allow prior tail sub next
    | blake =>
      rw [prefixes,Nat.add_succ]
      apply MerklePrefix.Run.digest (m:=msg) (fun a hit => touch (paid _ _ hit))
        (uniform branch (ok List.mem_cons_self) touch)
      intro d
      have unseen : ∀ k ∈ ks, k ∉ (Engine.blake,msg)::used := by
        intro k mem hit
        rcases List.mem_cons.mp hit with rfl|old
        · exact fresh mem
        · exact prior _ mem old
      apply ih _ (paid.push msg d) allow unseen tail sub
      · intro a live
        let test := fun x : Reply => decide (NativeMerkle.pin (x .blake msg 32) = d)
        have eq : s.filter (fun ω => decide (digest law msg ω = d)) =
            s.filter (fun ω => test (read ω)) := by
          apply List.filter_congr
          intro ω _
          simp only [test,same ω msg List.mem_cons_self]
        obtain ⟨ω,mem⟩ := List.exists_mem_of_ne_nil _ live
        obtain ⟨hit,rfl⟩ := member.mp mem
        have target : digest law msg ω = d := of_decide_eq_true (List.mem_filter.mp hit).2
        rw [eq] at live ⊢
        have full := cut test _ live
        rw [full] at live ⊢
        have done := next _ live
        rw [extend,same ω msg List.mem_cons_self,target] at done
        exact done
      · apply branch.filter (by simp)
        intro x y agree
        have eq : digest law msg x = digest law msg y :=
          Subtype.ext (agree .blake msg List.mem_cons_self 32)
        rw [eq]

structure State (p : Parameters) where
  used : Support
  tree : Tree
  cache : Cache p

def start (p : Parameters) : State p := ⟨[],[],[]⟩

-- An ordinary digest-only or observer group emits no challenge
-- entries. A query seen again reads its original answer from the
-- cache. The reply contains all lengths of every stream in a group.
inductive Run (hashes : Ω → NativeFri.Suite) (support : Support) (final : Ω → State p)
    (release : Ω → State p → Prop) :
    List Ω → State p → Nat → Nat → List Stage → Prop where
  | done {s h D R z} (finish : ∀ ω ∈ s, final ω = h) (submitted : ∀ ω ∈ s, release ω h) :
      Run hashes support final release s h D R z
  | declare {s h D R z} (root : MerklePrefix.Pin)
      (next : Run hashes support final release s {h with tree := .declare root :: h.tree} D R z) :
      Run hashes support final release s h D (R+1) z
  | group {s h D R z} (keys : Support) (output : Reply → Cache p) (left : Reply → List Stage)
      (allowed : keys ⊆ support) (new : ∀ k ∈ keys, k ∉ h.used) (distinct : keys.Nodup)
      (decode : Decode (observe hashes keys) keys output left s h.cache z)
      (next : ∀ a, part s (observe hashes keys) a ≠ [] →
        Run hashes support final release (part s (observe hashes keys) a)
          ⟨keys ++ h.used,extend a keys h.tree,output a⟩ D R (left a)) :
      Run hashes support final release s h (D+prefixes keys) R z

def log (x : State p) := entries x.cache

variable {final : Ω → State p} {release : Ω → State p → Prop}

private theorem projections {x : State p} (uniform : PrefixLaw law pool support)
    (trace : Run hashes support final release s x D R z) (paid : Paid x.tree x.used)
    (branch : Scoped hashes pool s x.used) :
    MerklePrefix.Run (digest law) (State.tree ∘ final) s x.tree D R ∧
    Plays (log ∘ final) x.cache z s := by
  induction trace with
  | done finish _ =>
    exact ⟨.done fun ω h => congrArg State.tree (finish ω h),
      0,fun ω h => congrArg log (finish ω h)⟩
  | declare root _ ih =>
    have more := ih (by
      intro m d mem
      rcases List.mem_cons.mp mem with eq|old
      · contradiction
      · exact paid _ _ old) branch
    exact ⟨.declare more.1,more.2⟩
  | @group s h D R z keys output left allowed new distinct decode _ ih =>
    have later (a) (live : part s (observe hashes keys) a ≠ []) :=
      ih a live (paid.extend a keys) (branch.branch (by simp) (observe hashes keys)
        (fun _ _ eq => observed (fun g m mem =>
          eq g m (List.mem_append_left _ mem))) a)
    refine ⟨pay uniform branch paid allowed new distinct (observe hashes keys) ?_
      (fun a live => (later a live).1),project decode fun a live => (later a live).2⟩
    intro ω m mem
    have size : ((hashes ω).b3 m 32).length = 32 := (law ω).size .blake _ _
    simp [observe,mem,stream,NativeMerkle.pin,size,digest,NativeMerkle.digest]

theorem histories (uniform : PrefixLaw law pool support)
    (trace : Run hashes support final release pool (start p) D R z) :
    MerklePrefix.Run (digest law) (State.tree ∘ final) pool [] D R ∧
    Search z pool (log ∘ final) :=
  projections uniform trace (by simp [Paid,start]) (Scoped.start hashes pool)

theorem Decode.unique {read : Ω → Reply} {output : Reply → Cache p} {left : Reply → List Stage}
    (game : Decode read keys output left s xs z) (prior : (xs.map Draw.key).Nodup)
    {ω : Ω} (mem : ω ∈ s) : ((output (read ω)).map Draw.key).Nodup := by
  induction game with
  | done finish => rw [(finish ω mem).1]; exact prior
  | split test _ _ yes no =>
    cases eq : test (read ω) with
    | true => exact yes prior (by simp [mem,eq])
    | false => exact no prior (by simp [mem,eq])
  | issue key q answer _ new _ _ _ ih =>
    apply ih (answer (read ω)) _ (member.mpr ⟨mem,rfl⟩)
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,prior⟩
    intro present
    obtain ⟨d,hit,same⟩ := List.mem_map.mp present
    exact new d hit same

theorem released {x : State p} (trace : Run hashes support final release s x D R z)
    (prior : (x.cache.map Draw.key).Nodup)
    {ω : Ω} (mem : ω ∈ s) :
    release ω (final ω) ∧ ((final ω).cache.map Draw.key).Nodup := by
  induction trace with
  | done finish submit =>
    rw [finish ω mem]
    exact ⟨submit ω mem,prior⟩
  | declare _ _ ih => exact ih prior mem
  | group keys _ _ _ _ _ decode _ ih =>
    have hit := (NativeRaw.member (read:=observe hashes keys)).mpr ⟨mem,rfl⟩
    exact ih _ (List.ne_nil_of_mem hit) (decode.unique prior mem) hit

#print axioms released
#print axioms recorded
#print axioms native
#print axioms histories
end No.GoldJournal

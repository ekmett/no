import OrdinaryPrivacy
import NativeManifest

/- An observer receives the released bytes (or refusal) and may keep
   asking for arbitrary stream prefixes. Only protected BLAKE3 reads
   require access to the typed leaf oracle. All public answers and
   unmodified suffixes use the one fixed background suite. -/
namespace No.RawPrivacy
open Encoding NativeCalls
open ProtectedPrefix (Prefix height gold)
open ProtectedOracle (Instance)
open ProtectedCausal (Tape base)
open SaltedBatch (Word Schedule Key)
open SaltedOracle (Oracle)
open OrdinaryPrivacy (Setup RecordInput Uniform prior)
set_option exponentiation.threshold 520

abbrev Observer (A : Type) := Option Bytes → Program A
abbrev Result (A : Type) := Option Bytes × List Entry × A

variable {A B : Type} (p : Prefix) (P : Record.Plan)

private def identify (l g : Nat) (q : Request) : Option Key :=
  match q.engine with
  | .shake => none
  | .blake => if q.width = 0 then none else
      ProtectedOverlay.lookup p.nonce l g q.input

def key (q : Request) : Option Key := identify p (height P) (gold P) q

def answer (q : Request) (w : Word) :=
  (ProtectedWire.Shape.word w ++ (p.hash.b3 q.input q.width).drop 32).take q.width

theorem lookup (law : NativeJoint.Xof p.hash) (o : Oracle) (q : Request) :
    q.answer (Instance.install p P o).hash =
      match key p P q with
      | none => q.answer p.hash
      | some k => answer p q (o k) := by
  cases q with
  | mk engine input width =>
    cases engine
    · simp only [Request.answer,NativeJoint.stream,Instance.install,ProtectedOverlay.install,key,identify,answer]
      by_cases zero : width = 0
      · subst width
        have nil : p.hash.b3 input 0 = [] := List.eq_nil_of_length_eq_zero (law.size .blake input 0)
        cases ProtectedOverlay.lookup p.nonce (height P) (gold P) input <;> simp [nil]
      · rw [if_neg zero]
        cases ProtectedOverlay.lookup p.nonce (height P) (gold P) input <;> rfl
    · rfl

private def post (f : A → B) : {n : Nat} → Schedule.Reads A n → Schedule.Reads B n
  | _, .done x => .done (f x)
  | _, .ask k next => .ask k fun w => post f (next w)

private theorem post_run {n : Nat} (o : Oracle) (f : A → B) (u : Schedule.Reads A n) :
    (post f u).run o = f (u.run o) := by
  induction u with
  | done => rfl
  | ask k next ih => exact ih _

def spent : List Entry → Nat
  | [] => 0
  | e :: es => match key p P e.query with
    | none => spent es
    | some _ => spent es + 1

theorem spent_le (es : List Entry) : spent p P es ≤ es.length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    rw [spent,List.length_cons]
    split <;> omega

private def record (q : Request) (b : Bytes) (rest : List Entry × A) : List Entry × A :=
  (⟨q,b⟩ :: rest.1, rest.2)

-- The fallback at an exhausted budget is unreachable on every
-- bounded run. Public requests never consume the protected budget.
def translate : Program A → (n : Nat) → Schedule.Reads (List Entry × A) n
  | .done x, _ => .done ([],x)
  | .ask q next, n =>
    match key p P q with
    | none =>
      let b := q.answer p.hash
      post (record q b) (translate (next b) n)
    | some k =>
      match n with
      | 0 => .done ((Program.ask q next).run p.hash)
      | n+1 => .ask k fun w =>
        let b := answer p q w
        post (record q b) (translate (next b) n)

-- Accumulate entries before the next protected read. Each response
-- extends the reversed log once. The budget and all decision branches
-- are the same as in translate, including the public fallback at zero.
private def prepend (rev : List Entry) (tail : List Entry × A) :=
  (rev.reverse ++ tail.1,tail.2)

private theorem prepend_record {n : Nat} (rev : List Entry) (q : Request) (b : Bytes)
    (t : Schedule.Reads (List Entry × A) n) :
    post (prepend rev) (post (record q b) t) = post (prepend (⟨q,b⟩ :: rev)) t := by
  induction t with
  | done => simp [post,prepend,record]
  | ask k next ih => exact congrArg (Schedule.Reads.ask k) (funext ih)

private def collect (which : Request → Option Key) :
    Program A → (n : Nat) → List Entry → Schedule.Reads (List Entry × A) n
  | .done x, _, rev => .done (rev.reverse,x)
  | .ask q next, n, rev =>
    match which q with
    | none =>
      let b := q.answer p.hash
      collect which (next b) n (⟨q,b⟩ :: rev)
    | some k =>
      match n with
      | 0 => .done (prepend rev ((Program.ask q next).run p.hash))
      | n+1 => .ask k fun w =>
        let b := answer p q w
        collect which (next b) n (⟨q,b⟩ :: rev)

private theorem collect_eq (t : Program A) (n : Nat) (rev : List Entry) :
    collect p (key p P) t n rev = post (prepend rev) (translate p P t n) := by
  induction t generalizing n rev with
  | done => simp [translate,post,collect,prepend]
  | ask q next ih =>
    rw [translate,collect]
    cases key p P q with
    | none => exact (ih _ _ _).trans (prepend_record ..).symm
    | some k =>
      cases n with
      | zero => rfl
      | succ n =>
        apply congrArg (Schedule.Reads.ask k)
        funext w
        exact (ih _ _ _).trans (prepend_record ..).symm

private theorem prepend_empty {n : Nat} (t : Schedule.Reads (List Entry × A) n) :
    post (prepend []) t = t := by
  induction t with
  | done => rfl
  | ask k next ih => exact congrArg (Schedule.Reads.ask k) (funext ih)

private def chronological (t : Program A) (n : Nat) :=
  collect p (identify p (height P) (gold P)) t n []

@[csimp] theorem translate_eq : @translate = @chronological := by
  funext A p P t n
  change translate p P t n = collect p (key p P) t n []
  rw [collect_eq,prepend_empty]

theorem translated (law : NativeJoint.Xof p.hash) (o : Oracle) (q : Program A) {n : Nat}
    (short : spent p P (q.run (Instance.install p P o).hash).1 ≤ n) :
    (translate p P q n).run o = q.run (Instance.install p P o).hash := by
  induction q generalizing n with
  | done => rfl
  | ask q next ih =>
    rw [Program.run,lookup p P law] at short ⊢
    rw [translate]
    simp only [spent] at short
    cases addr : key p P q with
    | none =>
      rw [addr] at short
      simp only [post_run,record,ih _ short]
    | some k =>
      rw [addr] at short
      cases n with
      | zero => contradiction
      | succ n =>
        have len := Nat.le_of_succ_le_succ short
        simp only [Schedule.Reads.run,post_run,record,ih _ len]

variable (obs : Observer A) (n : Nat)

def Bounded :=
  ∀ v, (∀ b, v = some b → b.length ≤ 8*2^20) → ∀ o,
    spent p P ((obs v).run (Instance.install p P o).hash).1 ≤ n

def compile : ProtectedPrivacy.Observer (Result A) n :=
  fun v => post (fun answer => (v,answer)) (translate p P (obs v) n)

theorem compiled (law : NativeJoint.Xof p.hash) (bounded : Bounded p P obs n)
    {v : Option Bytes} (short : ∀ b, v = some b → b.length ≤ 8*2^20) (o : Oracle) :
    (compile p P obs n v).run o = (v,(obs v).run (Instance.install p P o).hash) := by
  rw [compile,post_run,translated p P law _ _ (bounded v short o)]

noncomputable section

-- The number of possible public files is finite. This bound also
-- counts all public calls and is unnecessary if a tighter bound on
-- just the protected requests is known. No list here is executed.
noncomputable def visible : List (Option Bytes) :=
  none :: (List.range (8*2^20+1)).flatMap fun len => (ProverBytes.tape len).map some

theorem visible_mem {v : Option Bytes} (short : ∀ b, v = some b → b.length ≤ 8*2^20) :
    v ∈ visible := by
  cases v with
  | none => exact List.mem_cons_self
  | some bytes =>
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨bytes.length,List.mem_range.mpr (Nat.succ_le_succ (short bytes rfl)),
      List.mem_map.mpr ⟨bytes,ProverBytes.all bytes,rfl⟩⟩

noncomputable def budget :=
  visible.foldr (fun v m => max (NativeManifest.plan (obs v)).queries m) 0

private theorem max_bound (us : List (Option Bytes)) {v} (mem : v ∈ us) :
    (NativeManifest.plan (obs v)).queries ≤
      us.foldr (fun v m => max (NativeManifest.plan (obs v)).queries m) 0 := by
  induction us with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih tail) (Nat.le_max_right ..)

theorem bounded (law : NativeJoint.Xof p.hash) : Bounded p P obs (budget obs) := by
  intro v short o
  have xof : NativeJoint.Xof (Instance.install p P o).hash :=
    ProtectedOverlay.xof _ _ _ _ _ law
  exact Nat.le_trans (spent_le ..) (Nat.le_trans
    (((NativeManifest.plan (obs v)).covered.2 _ xof).1)
    (max_bound obs _ (visible_mem short)))

-- The entire chronological transcript (including repeated requests and
-- their exact bytes), not only A, is fixed by the finite observer support.
theorem agree (law : NativeJoint.Xof p.hash) (bound : Bounded p P obs n)
    {ks : List Key} (known : OrdinaryPrivacy.Supported (compile p P obs n) ks)
    {v : Option Bytes} (short : ∀ b, v = some b → b.length ≤ 8*2^20)
    {a b : Oracle} (same : ∀ k ∈ ks, a k = b k) :
    (obs v).run (Instance.install p P a).hash = (obs v).run (Instance.install p P b).hash := by
  have equal := OrdinaryPrivacy.extensional (q:=compile p P obs n v) (a:=a) (b:=b)
    (fun k h => same k (known v short h))
  rw [compiled p P obs n law bound short,compiled p P obs n law bound short] at equal
  exact (Prod.mk.inj equal).2

variable {p P}
def released (d : Setup p P) (w : RecordInput P) (observe : Observer A)
    (ts : List (Tape P)) (ks : List Key) :=
  ts.flatMap fun t => (base P).independent.flatMap fun salts =>
    (SaltedOracle.population (base P) ks).map fun world =>
      let v := (prior d w t salts).ordinary world.2
      (v,(observe v).run (Instance.install p P world.2).hash)

theorem release_eq (d : Setup p P) (w : RecordInput P) (bound : Bounded p P obs n)
    (ts : List (Tape P)) (ks : List Key) :
    released d w obs ts ks = OrdinaryPrivacy.ordinary d w (compile p P obs n) ts ks := by
  have caseEq (i : Instance p P) (world : SaltedOracle.Tape) :
      (i.ordinary world.2, (obs (i.ordinary world.2)).run (Instance.install p P world.2).hash) =
        OrdinaryPrivacy.event (compile p P obs n) (i.direct world) := by
    symm
    apply compiled p P obs n d.xof bound
    intro b issued
    obtain ⟨_,_,_,_,read,_⟩ := GoldVerifier.verify_iff.mp (i.verifies world.2 issued)
    obtain ⟨_,_,_,_,_,_,_,parsed,_⟩ := GoldProtocol.linked read
    exact (GoldProtocol.canonical parsed).2.1
  simp only [released,OrdinaryPrivacy.ordinary,caseEq]

def model (d : Setup p P) (observe : Observer A) (n : Nat) (keys : List Key) :=
  OrdinaryPrivacy.model d (compile p P observe n) keys

-- A caller can substitute any proven bound on positive-width protected
-- reads. Tapes and keys are fixed before the witness is supplied.
theorem experiment (d : Setup p P) (bound : Bounded p P obs n)
    (history : List Bytes) (fresh : p.nonce ∉ history) :
    ∃ ts ks, Uniform d ts ∧ ks.Nodup ∧
      OrdinaryPrivacy.Supported (compile p P obs n) ks ∧
      ∀ w : RecordInput P,
        0 < (released d w obs ts ks).length ∧
        0 < (model d obs n ks).length ∧
        LateMask.Close 1 (3*2^254 + 2^256*n) (released d w obs ts ks) (model d obs n ks) ∧
        ∀ t ∈ ts, ∀ salt ∈ (base P).independent,
          ∀ world ∈ SaltedOracle.population (base P) ks,
            let q := Instance.install p P world.2
            NativeJoint.Xof q.hash ∧ ProtectedSuite.Agrees p.hash q.hash ∧
            (∀ old ∈ history, ∀ l g m k, ProtectedOverlay.Names old l g m k →
              ∀ j, q.hash.b3 m j = p.hash.b3 m j) ∧
            ∀ b, (prior d w t salt).ordinary world.2 = some b →
              GoldVerifier.verify q.hash q.fuel .padded q.source b = true := by
  let ask := compile p P obs n
  obtain ⟨ts,ks,ok,nd,inc,batch⟩ :=
    OrdinaryPrivacy.experiment d history fresh (OrdinaryPrivacy.support ask)
  refine ⟨ts,ks,ok,nd,OrdinaryPrivacy.supported ask ks inc,fun w => ?_⟩
  obtain ⟨live,sim,law⟩ := (batch w).1 _ n ask
  rw [release_eq obs n d w bound]
  exact ⟨live,sim,law,(batch w).2⟩

/-- Every raw post-release program admits a finite common experiment,
    including programs that continue on refusal or vary output length
    with their previous replies. -/
theorem observed (d : Setup p P) (history : List Bytes) (fresh : p.nonce ∉ history) :
    ∃ ts ks, Uniform d ts ∧ ks.Nodup ∧
      OrdinaryPrivacy.Supported (compile p P obs (budget obs)) ks ∧
      ∀ w : RecordInput P, 0 < (released d w obs ts ks).length ∧
        0 < (model d obs (budget obs) ks).length ∧
        LateMask.Close 1 (3*2^254 + 2^256*budget obs)
          (released d w obs ts ks) (model d obs (budget obs) ks) := by
  obtain ⟨ts,ks,ok,nd,cover,all⟩ :=
    experiment obs _ d (bounded p P obs d.xof) history fresh
  exact ⟨ts,ks,ok,nd,cover,fun w => ⟨(all w).1,(all w).2.1,(all w).2.2.1⟩⟩

private theorem post_queries (f : A → B) {j : Nat} (u : Schedule.Reads A j) :
    OrdinaryPrivacy.queries (post f u) = OrdinaryPrivacy.queries u := by
  induction u with
  | done => rfl
  | ask k next ih => simp only [post,OrdinaryPrivacy.queries,ih]

private theorem visits (law : NativeJoint.Xof p.hash) (o : Oracle) (q : Program A)
    {j : Nat} (short : spent p P (q.run (Instance.install p P o).hash).1 ≤ j)
    (e : Entry) (mem : e ∈ (q.run (Instance.install p P o).hash).1)
    {k : Key} (selected : key p P e.query = some k) :
    k ∈ OrdinaryPrivacy.queries (translate p P q j) := by
  induction q generalizing j with
  | done => contradiction
  | ask req next ih =>
    rw [Program.run,lookup p P law] at short mem
    rw [translate]
    simp only [spent] at short
    cases h : key p P req with
    | none =>
      rw [h] at short mem
      simp only [post_queries]
      rcases List.mem_cons.mp mem with rfl | tail
      · exact False.elim (Option.noConfusion (h.symm.trans selected))
      · exact ih _ short tail
    | some addr =>
      rw [h] at short mem
      cases j with
      | zero => contradiction
      | succ j =>
        rw [OrdinaryPrivacy.queries]
        rcases List.mem_cons.mp mem with rfl | tail
        · exact List.mem_cons.mpr (.inl (Option.some.inj (selected.symm.trans h)))
        · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr
            ⟨o addr,List.mem_ofFn.mpr ⟨o addr,rfl⟩,?_⟩)
          rw [post_queries]
          exact ih _ (Nat.le_of_succ_le_succ short) tail

theorem supported (d : Setup p P) (bound : Bounded p P obs n)
    {ks : List Key} (known : OrdinaryPrivacy.Supported (compile p P obs n) ks)
    {v : Option Bytes} (short : ∀ b, v = some b → b.length ≤ 8*2^20)
    (o : Oracle) (e : Entry) (asked : e ∈ ((obs v).run (Instance.install p P o).hash).1)
    {k : Key} (selected : key p P e.query = some k) : k ∈ ks := by
  apply known v short
  rw [compile,post_queries]
  exact visits d.xof o (obs v) (bound v short o) e asked selected

#print axioms translate_eq
#print axioms translated
#print axioms compiled
#print axioms bounded
#print axioms agree
#print axioms supported
#print axioms release_eq
#print axioms experiment
#print axioms observed
end
end No.RawPrivacy

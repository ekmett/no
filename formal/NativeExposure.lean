import NativePrior
import NativeDraw

/- Interpret grouped native challenge addresses, independent of any
   submitted file. A first exposure includes the earlier integer and
   Merkle prefixes. Subsequent disclosures do not change its meaning. -/
namespace No.NativeExposure
open Classical NativeAddress NativeFri NativeProjection NativeRetry PrimeField Encoding
open ResidualSweep (Mode)
open NativeMerkle (kind scalar trace points)
variable {p : Record.Plan} {m : Mode} {hash : Suite} {fuel : Nat}
    {s : Selection} {M : Modulus} {t : Transcript s.field}
    {pre : PriorFixation.History} {sc : Scope} {tree : MerklePrefix.History}

-- This context is fixed by the pin, its earlier digest prefix and the
-- serialized scope. It carries no proofs of acceptance or path checks.
def startShift (s : Selection) (sc : Scope) := (cosetShift s.field sc.size).getD 0
def gen (s : Selection) (sc : Scope) := radix s.passed sc.depth

structure State (m : Mode) (p : Record.Plan) (hash : Suite)
    (pre : PriorFixation.History) (sc : Scope) where
  record : WireOpening.Bounded p
  recovered : NativePrior.recovered p (NativeMerkle.pin sc.pin) pre = some record
  chosen : Selection
  selected : select hash sc.pin = some chosen
  order : ∃ w, ordered m record chosen w
  rootsOk : Extraction.Roots (rows m p) (roots chosen (ForwardSweep.active m p).length)
  domain : Extraction.Domain (rows m p)
    (Combined.domain (Coset.points (2*rows m p) (gen chosen sc) (startShift chosen sc)))
  size : 2*rows m p = 2^sc.depth
  width : sc.size = 4*rows m p
  scopeOk : scope sc.pin ⟨none,sc.size,sc.table,[]⟩ (startShift chosen sc) = sc

instance : Subsingleton (State m p hash pre sc) where
  allEq a b := by
    cases a with
    | mk r hr s hs =>
      cases b with
      | mk r' hr' s' hs' =>
        obtain rfl := Option.some.inj (hr.symm.trans hr')
        obtain rfl := Option.some.inj (hs.symm.trans hs')
        rfl

def header (m : Mode) (p : Record.Plan) (sc : Scope) : Public :=
  ⟨tag m (ForwardSweep.active m p).length,sc.size,sc.table,[]⟩

noncomputable def State.table (x : State m p hash pre sc) (tree : MerklePrefix.History) :
    Oracle m x.record x.chosen where
  e := encoding x.chosen.field
  odd := checked_odd x.chosen.passed
  f i := Record.values x.record.words i % x.chosen.field.q
  linked := fun _ _ _ _ => rfl
  padding := List.replicate (rows m p - (ForwardSweep.active m p).length) (Air.idle 0 0 0)
  rs := roots x.chosen (ForwardSweep.active m p).length
  pairs := Coset.points (2*rows m p) (gen x.chosen sc) (startShift x.chosen sc)
  w := x.order.choose
  t := points tree (trace x.chosen.passed sc.size.log2)
    (kind sc.pin (header m p sc)) sc.table (gen x.chosen sc) (startShift x.chosen sc)
  order := by
    have eq := x.order.choose_spec
    unfold ordered at eq
    dsimp only at eq
    let e := encoding x.chosen.field
    have same : e.cast ∘ (fun i => Record.values x.record.words i % x.chosen.field.q) =
        e.cast ∘ Record.values x.record.words :=
      funext fun _ => (e.eq _ _).mpr (Nat.mod_mod _ _)
    rw [eq,same,ForwardSweep.active,Wiring.layout_agrees]; rfl
  idle := by
    intro row h
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact ⟨rfl,rfl⟩
  roots := x.rootsOk
  arity := Coset.length ..
  domain := x.domain
  depth := sc.depth
  radix := by rw [Coset.length,x.size]

variable {pin : PriorFixation.Pin} {r : WireOpening.Bounded p} {statement : String} {proof : Bytes}

theorem geometry (read : readChecked hash fuel s.passed pin.val statement proof = some t) :
    gen s (scope pin.val t.header t.shift) = t.g ∧
    startShift s (scope pin.val t.header t.shift) = t.shift := by
  obtain ⟨_,_,g,z,_⟩ := sources (checked_iff.mp read).1
  exact ⟨g.symm,by change (cosetShift _ t.header.size).getD 0 = _; rw [z]; rfl⟩

def current (found : NativePrior.recovered p pin pre = some r)
    (sel : select hash pin.val = some s)
    (read : readChecked hash fuel s.passed pin.val statement proof = some t)
    (link : Linked m r s t) : State m p hash pre (scope pin.val t.header t.shift) where
  record := r
  recovered := by
    rw [show NativeMerkle.pin (scope pin.val t.header t.shift).pin = pin by
      simp [scope,NativeMerkle.pin,pin.property]]
    exact found
  chosen := s
  selected := sel
  order := by obtain ⟨w,h,_⟩ := link.table.2; exact ⟨w,h⟩
  rootsOk := link.table.1
  domain := by
    rw [(geometry read).1,(geometry read).2]
    exact (oracle read link (fun _ => Air.idle 0 0 0)).domain
  size := by
    have := (oracle read link (fun _ => Air.idle 0 0 0)).radix
    rw [show (oracle read link (fun _ => Air.idle 0 0 0)).pairs =
      Coset.points (2*rows m p) t.g t.shift from rfl,Coset.length] at this
    exact this
  width := link.layout.2.1
  scopeOk := by rw [(geometry read).2]; rfl

variable (found : NativePrior.recovered p pin pre = some r)
    (sel : select hash pin.val = some s)
    (read : readChecked hash fuel s.passed pin.val statement proof = some t)
    (link : Linked m r s t)

theorem current_table :
    (current found sel read link).table tree =
      oracle read link (NativeMerkle.rows s.passed tree t pin.val) := by
  have same : kind pin.val (header m p (scope pin.val t.header t.shift)) = kind pin.val t.header := by
    unfold kind
    rw [link.layout.1]; rfl
  unfold State.table
  simp only [current]
  unfold oracle NativeMerkle.rows
  congr 1
  · rw [(geometry read).1,(geometry read).2]
  · rw [(geometry read).1,(geometry read).2]
    simp only [scope] at same ⊢
    rw [same]

abbrev Entry (m : Mode) (p : Record.Plan) := Retry.Entry (plan m p) (rows m p)

def uncell (M : Modulus) (bs : Bytes) := (encoding M).cast (decode bs)

private theorem uncell_cell (x : Residue s.field) : uncell s.field (cell x) = x := by
  have lt : val s.field x < 256^32 :=
    Nat.lt_trans (val_lt _ x) (Nat.lt_trans
      (PrimeCheck.range (PrimeCheck.test_iff.mp s.passed).1).2.1 (by decide))
  rw [uncell,cell,roundtrip lt,cast_val]

def unrow (M : Modulus) (bs : Bytes) :=
  BatchBytes.exactRead (BatchBytes.readRow M.q (encoding M).cast) bs

private theorem unrow_row (c : Air.Row (Residue s.field)) : unrow s.field (row c) = some c := by
  have fits : s.field.q ≤ 256^32 := Nat.le_of_lt (Nat.lt_trans
    (PrimeCheck.range (PrimeCheck.test_iff.mp s.passed).1).2.1 (by decide))
  apply BatchBytes.exact_iff.mpr
  simpa using BatchBytes.row_roundtrip (emit:=cell)
    (fun x => BatchBytes.cell_roundtrip fits (val_lt _ x) (cast_val _ x)) c []

def squared {F : Type} [Lean.Grind.Field F] (x : F) : Nat → F
  | 0 => x
  | k+1 => let y := squared x k; y*y

def priorValues (M : Modulus) (xs : Pairs) :=
  xs.map (fun e => (e.1,uncell M e.2))

private theorem values_eq (ds : List Bytes) (bs : List (Residue s.field)) :
    priorValues s.field (ds.zip (bs.map cell)) = ds.zip bs := by
  induction ds generalizing bs with
  | nil => simp [priorValues]
  | cons d ds ih =>
    cases bs with
    | nil => simp [priorValues]
    | cons b bs =>
      rw [List.map_cons,List.zip_cons_cons,priorValues,List.map_cons,uncell_cell]
      exact congrArg ((d,b) :: ·) (ih bs)

-- Only the raw claim bytes, the already fixed scope and the two grouped
-- XOF results are needed for the mixed vector. Exhaustion has no reply.
def outsideReply (hash : Suite) (fuel : Nat) (sc : Scope) (z : Residue M) :=
  (outsidePoint hash fuel M sc.pin ⟨none,sc.size,sc.table,[]⟩ z).toOption

noncomputable def blend (hash : Suite) (fuel : Nat) (sc : Scope) (z : Residue M)
    (c : Bytes) (table : Residue M → Air.Row (Residue M)) (n : Nat) := do
  let u ← outsideReply hash fuel sc z
  let row ← unrow M c
  let ws ← (mix hash fuel M sc.pin ⟨none,sc.size,sc.table,[]⟩ z row).toOption
  return (Extraction.components n u table
    (fun j => Extraction.column (fun _ => row) j u)).zip ws

include read in
theorem outside_ok :
    outsideReply hash fuel (scope pin.val t.header t.shift) t.shift = some t.outside := by
  have ok := (sources (checked_iff.mp read).1).2.2.2.2.2.1
  change (outsidePoint hash fuel _ pin.val t.header t.shift).toOption = _
  rw [ok]; rfl

include read in
theorem blend_ok (table : Residue s.field → Air.Row (Residue s.field)) (n : Nat) :
    blend hash fuel (scope pin.val t.header t.shift) t.shift (row t.claim) table n =
      some (coefficients t table n) := by
  have ok := (sources (checked_iff.mp read).1).2.2.2.2.2.2.1
  have wt : (mix hash fuel _ (scope pin.val t.header t.shift).pin
      ⟨none,t.header.size,t.header.table,[]⟩ t.shift t.claim).toOption = some t.weights := by
    change (mix hash fuel _ pin.val t.header t.shift t.claim).toOption = _
    rw [ok]; rfl
  unfold blend
  rw [outside_ok read,unrow_row]
  simp only [Option.bind_eq_bind,Option.bind_some]
  simp only [scope] at wt ⊢
  rw [wt]; rfl

noncomputable def outsideEntry (hash : Suite) (fuel : Nat) (sc : Scope) (z : Residue s.field)
    (a : Oracle m r s) : Option (Entry m p) :=
  match outsideReply hash fuel sc z with
  | some u => some (.issued (Address.outside sc 0).key (.outside a) u)
  | _ => none

noncomputable def weightEntry (hash : Suite) (fuel : Nat) (sc : Scope) (z : Residue s.field)
    (a : Oracle m r s) (c : Bytes) : Option (Entry m p) :=
  match outsideReply hash fuel sc z, blend hash fuel sc z c a.t (rows m p) with
  | some u, some ws => some (.issued (Address.weight sc c 0).key (.weights a u) ws)
  | _,_ => none

noncomputable def foldEntry (hash : Suite) (fuel : Nat) (sc : Scope) (tree : MerklePrefix.History)
    (g z : Residue s.field) (a : Oracle m r s) (c : Bytes) (prior : Pairs) (d : Bytes) :
    Option (Entry m p) :=
  let addr := Address.fri sc c prior (.root d)
  let k := sc.depth-prior.length-1
  let g := squared g prior.length
  let z := squared z prior.length
  let v := points tree (scalar s.passed (k+2)) .raw d g z
  match challenge hash fuel s.field addr.bytes with
  | .ok beta => some (.issued addr.key (.fold a (Coset.points (2*2^k) g z) v (2^k-1)) beta)
  | _ => none

noncomputable def pathEntry (hash : Suite) (fuel : Nat) (sc : Scope) (tree : MerklePrefix.History)
    (g z : Residue s.field) (a : Oracle m r s) (c : Bytes) (prior : Pairs) (last : Bytes) :
    Option (Entry m p) :=
  let addr := Address.fri sc c prior (.terminal last)
  let f := NativeMerkle.build s.passed tree g z (uncell s.field last) (priorValues s.field prior)
  match outsideReply hash fuel sc z, blend hash fuel sc z c a.t (rows m p) with
  | some u, some ws => some (.issued addr.key (.paths a u ws f) (NativeDraw.reply hash addr sc.depth g z))
  | _,_ => none

noncomputable def useState (m : Mode) (p : Record.Plan) (hash : Suite)
    (pre : PriorFixation.History) (sc : Scope)
    (f : State m p hash pre sc → Option (Entry m p)) :=
  if ok : Nonempty (State m p hash pre sc) then f (Classical.choice ok) else none

theorem use_eq (x : State m p hash pre sc) (f : State m p hash pre sc → Option (Entry m p)) :
    useState m p hash pre sc f = f x := by
  rw [useState,dif_pos ⟨x⟩,Subsingleton.elim (Classical.choice ⟨x⟩) x]

noncomputable def entry (m : Mode) (p : Record.Plan) (hash : Suite) (fuel : Nat)
    (pre : PriorFixation.History) (tree : MerklePrefix.History) : Address → Option (Entry m p)
  | .candidate pin i =>
      some (.issued (NativePrior.address pin i) (NativePrior.request m p pin pre)
        (pair (hash.shake (PriorFixation.projection pin i) 32)))
  | .outside sc _ => useState m p hash pre sc fun x =>
      outsideEntry hash fuel sc (startShift x.chosen sc) (x.table tree)
  | .weight sc c _ => useState m p hash pre sc fun x =>
      weightEntry hash fuel sc (startShift x.chosen sc) (x.table tree) c
  | .fri sc c prior (.root d) => useState m p hash pre sc fun x =>
      foldEntry hash fuel sc tree (gen x.chosen sc) (startShift x.chosen sc) (x.table tree) c prior d
  | .fri sc c prior (.terminal last) => useState m p hash pre sc fun x =>
      pathEntry hash fuel sc tree (gen x.chosen sc) (startShift x.chosen sc)
        (x.table tree) c prior last

def Declared (tree : MerklePrefix.History) (d : Bytes) :=
  MerklePrefix.Event.declare (NativeMerkle.pin d) ∈ tree

def Ready (tree : MerklePrefix.History) : Address → Prop
  | .candidate .. => True
  | .outside sc _ | .weight sc _ _ => Declared tree sc.table
  | .fri sc _ _ (.root d) => Declared tree sc.table ∧ Declared tree d
  | .fri sc _ prior (.terminal _) =>
    Declared tree sc.table ∧ ∀ e ∈ prior, Declared tree e.1

theorem State.stable (x : State m p hash pre sc) (decl : Declared tree sc.table)
    (later : MerklePrefix.History) : x.table (later ++ tree) = x.table tree := by
  unfold State.table
  rw [NativeMerkle.stable decl later]

theorem stable_build (later : MerklePrefix.History) (g z last : Residue s.field)
    (prior : Pairs) (decl : ∀ e ∈ prior, Declared tree e.1) :
    NativeMerkle.build s.passed (later ++ tree) g z last (priorValues s.field prior) =
    NativeMerkle.build s.passed tree g z last (priorValues s.field prior) := by
  induction prior generalizing g z with
  | nil => rfl
  | cons a prior ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp decl
    simp only [priorValues,List.map_cons,NativeMerkle.build]
    rw [NativeMerkle.stable head later]
    exact congrArg (Sampling.Transcript.step _ _) (ih _ _ tail)

theorem stable (m : Mode) (p : Record.Plan) (hash : Suite) (fuel : Nat)
    (pre : PriorFixation.History) {a : Address} (ready : Ready tree a)
    (later : MerklePrefix.History) :
    entry m p hash fuel pre (later ++ tree) a = entry m p hash fuel pre tree a := by
  cases a with
  | candidate => rfl
  | outside sc i =>
    rw [entry,entry]
    congr 1
    funext x
    rw [State.stable x ready later]
  | weight sc c i =>
    rw [entry,entry]
    congr 1
    funext x
    rw [State.stable x ready later]
  | fri sc c prior last =>
    cases last with
    | root d =>
      rw [entry,entry]
      congr 1
      funext x
      rw [State.stable x ready.1 later]
      unfold foldEntry
      simp only [NativeMerkle.stable ready.2 later]
    | terminal y =>
      rw [entry,entry]
      congr 1
      funext x
      rw [State.stable x ready.1 later]
      unfold pathEntry
      simp only [stable_build later _ _ _ prior ready.2]

-- A schedule is newest first. The address can be any member of a
-- group. Store only the prefixes needed at that group's first exposure.
structure Event where
  addr : Address
  before : PriorFixation.History
  tree : MerklePrefix.History

def root : Address → Bytes
  | .candidate pin _ => pin.val
  | .outside sc _ | .weight sc _ _ | .fri sc .. => sc.pin

def Present (es : List Event) (a : Address) := ∃ e ∈ es, a.key = e.addr.key

-- If a terminal request arrives first, expose the mixing group first,
-- which in turn forces the outside group. Fold addresses can occur in
-- any order. Every candidate used to choose the field is charged.
def Needs (hash : Suite) (older : List Event) (a : Address) :=
  match a with
  | .candidate .. => True
  | _ =>
    (∀ (pin : PriorFixation.Pin) s, pin.val = root a → select hash pin.val = some s →
      ∀ i : PriorFixation.Counter, i.val ≤ s.counter → Present older (.candidate pin i)) ∧
    match a with
    | .weight sc _ _ => Present older (.outside sc 0)
    | .fri sc c _ (.terminal _) => Present older (.weight sc c 0)
    | _ => True

structure Schedule (hash : Suite) (raw : PriorFixation.History)
    (tree : MerklePrefix.History) (es : List Event) : Prop where
  valid : ∀ e ∈ es, e.addr.Valid
  earlier : ∀ e ∈ es, ∀ pin : PriorFixation.Pin, pin.val = root e.addr →
    PriorFixation.First raw pin e.before
  roots : ∀ e ∈ es, Ready e.tree e.addr ∧ ∃ later, tree = later ++ e.tree
  order : ∀ newer e older, es = newer ++ e::older → Needs hash older e.addr.group
  once : (es.map fun e => e.addr.key).Nodup

noncomputable def cache (m : Mode) (p : Record.Plan) (hash : Suite) (fuel : Nat)
    (es : List Event) := es.filterMap fun e => entry m p hash fuel e.before e.tree e.addr

variable {es : List Event} {raw : PriorFixation.History}

private theorem unique_pre {other} (x : PriorFixation.First raw pin pre)
    (y : PriorFixation.First raw pin other) : pre = other := by
  have step {e tail h} (z : PriorFixation.First (e :: tail) pin h) :
      (tail = h ∧ ¬PriorFixation.Requested tail pin) ∨ PriorFixation.First tail pin h := by
    obtain ⟨⟨later,i,b,eq⟩,none⟩ := z
    cases later with
    | nil => obtain ⟨_,rfl⟩ := List.cons.inj eq; exact .inl ⟨rfl,none⟩
    | cons a as => exact .inr ⟨⟨as,i,b,(List.cons.inj eq).2⟩,none⟩
  have asked {h v} (z : PriorFixation.First h pin v) : PriorFixation.Requested h pin := by
    obtain ⟨⟨later,i,b,rfl⟩,_⟩ := z
    exact ⟨i,b,by simp⟩
  induction raw with
  | nil => exact False.elim (by simpa [PriorFixation.Requested] using asked x)
  | cons e tail ih =>
    rcases step x with ⟨rfl,no⟩|a <;> rcases step y with ⟨eq,none⟩|b
    · exact eq
    · exact False.elim (no (asked b))
    · exact False.elim (none (asked a))
    · exact ih a b

theorem same_group {a b : Address} (va : a.Valid) (vb : b.Valid) (eq : a.key = b.key) :
    entry m p hash fuel pre tree a = entry m p hash fuel pre tree b ∧ root a = root b := by
  have group (a : Address) :
      entry m p hash fuel pre tree a = entry m p hash fuel pre tree a.group ∧
      root a = root a.group := by cases a <;> exact ⟨rfl,rfl⟩
  rw [(group a).1,(group b).1,(group a).2,(group b).2,(key_eq va vb).mp eq]
  exact ⟨rfl,rfl⟩

theorem recorded {a : Address} {x : Entry m p}
    (sched : Schedule hash raw tree es) (early : PriorFixation.First raw pin pre)
    (scopePin : pin.val = root a) (va : a.Valid) (hit : Present es a)
    (decoded : entry m p hash fuel pre tree a = some x) :
    x ∈ cache m p hash fuel es := by
  obtain ⟨e,mem,key⟩ := hit
  obtain ⟨ready,later,eq⟩ := sched.roots e mem
  obtain ⟨same,rts⟩ := same_group (m:=m) (p:=p) (hash:=hash) (fuel:=fuel) (pre:=pre)
    (tree:=tree) va (sched.valid e mem) key
  have prior := unique_pre early (sched.earlier e mem pin (scopePin.trans rts))
  rw [same,eq,stable _ _ _ _ _ ready later,prior] at decoded
  exact List.mem_filterMap.mpr ⟨e,mem,decoded⟩

-- Raw input coverage for scalar and terminal queries uses bytes, not
-- dependent semantic entries. Indexed outside and mixing calls share
-- their first exposure, as forced by the order condition.
def Issued (es : List Event) (bs : Bytes) := ∃ e ∈ es, e.addr.bytes = bs

theorem present {a : Address} (sched : Schedule hash raw tree es)
    (valid : a.Valid) (issued : Issued es a.bytes) : Present es a := by
  obtain ⟨e,mem,eq⟩ := issued
  exact ⟨e,mem,congrArg Address.key (injective valid (sched.valid e mem) eq.symm)⟩

private theorem earlier {a : Address} (sched : Schedule hash raw tree es)
    (valid : a.Valid) (hit : Present es a) : Needs hash es a.group := by
  obtain ⟨e,mem,key⟩ := hit
  obtain ⟨newer,older,eq⟩ := List.append_of_mem mem
  have deps := sched.order newer e older eq
  rw [← (key_eq valid (sched.valid e mem)).mp key] at deps
  have lift {x : Address} : Present older x → Present es x := by
    rintro ⟨event,sub,same⟩
    rw [eq]
    exact ⟨event,List.mem_append_right _ (List.mem_cons_of_mem _ sub),same⟩
  cases a with
  | candidate => trivial
  | outside => exact ⟨fun _ _ h s i l => lift (deps.1 _ _ h s i l),trivial⟩
  | weight => exact ⟨fun _ _ h s i l => lift (deps.1 _ _ h s i l),lift deps.2⟩
  | fri _ _ _ last =>
    cases last with
    | root => exact ⟨fun _ _ h s i l => lift (deps.1 _ _ h s i l),trivial⟩
    | terminal => exact ⟨fun _ _ h s i l => lift (deps.1 _ _ h s i l),lift deps.2⟩

def FoldReads (es : List Event) (sc : Scope) (c : Bytes) :
    Pairs → List Bytes → List (Residue M) → Prop
  | _, [], [] => True
  | prior, d::ds, b::bs => Issued es (Address.fri sc c prior (.root d)).bytes ∧
      FoldReads es sc c (prior ++ [(d,cell b)]) ds bs
  | _, _, _ => False

private theorem depth (g z y : Residue s.field) (xs : List (Bytes × Residue s.field)) :
    Sampling.bound (NativeMerkle.build s.passed tree g z y xs)+1 = 2^xs.length := by
  induction xs generalizing g z with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨_,_⟩ := t
    rw [NativeMerkle.build,Sampling.bound,List.length_cons,Nat.pow_succ,← ih (g*g) (z*z)]
    omega

private theorem foldReads {c : Bytes} {prior : Pairs} {ds : List Bytes}
    {bs : List (Residue s.field)} {g z terminal : Residue s.field}
    {a : Oracle m r s} (sched : Schedule hash raw tree es)
    (early : PriorFixation.First raw pin pre) (startPin : sc.pin = pin.val)
    (resolve : ∀ prev d, entry m p hash fuel pre tree (.fri sc c prev (.root d)) =
      foldEntry hash fuel sc tree g z a c prev d)
    (calls : Calls hash fuel s.field sc c prior ds bs)
    (length : prior.length + ds.length = sc.depth) (equal : ds.length = bs.length)
    (issued : FoldReads es sc c prior ds bs) :
    let x := squared g prior.length
    let y := squared z prior.length
    LoggedFolds (cache m p hash fuel es) a x y
      (NativeMerkle.build s.passed tree x y terminal (ds.zip bs)) := by
  induction calls with
  | done => exact True.intro
  | @step prior d roots beta betas valid answer _ ih =>
    dsimp only
    rw [List.zip_cons_cons,NativeMerkle.build,LoggedFolds]
    obtain ⟨here,tail⟩ := issued
    have len : roots.length = betas.length := Nat.succ.inj equal
    have k : sc.depth-prior.length-1 = roots.length := by rw [List.length_cons] at length; omega
    constructor
    · refine ⟨(Address.fri sc c prior (.root d)).key,?_⟩
      apply recorded (a:=.fri sc c prior (.root d)) sched early startPin.symm valid (present sched valid here)
      rw [resolve,foldEntry]
      rw [answer,k]
      have limit := depth (tree:=tree) (s:=s) (squared g prior.length * squared g prior.length)
        (squared z prior.length * squared z prior.length) terminal (roots.zip betas)
      rw [List.length_zip,len,Nat.min_self,← len] at limit
      have dEq := Nat.eq_sub_of_add_eq limit
      simp only [List.length_zip,len,Nat.min_self] at *
      rw [limit,dEq]
    · have step := ih (by simp; rw [List.length_cons] at length; omega) len tail
      simpa only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,squared] using step

-- On a real checked file it suffices to cover the serialized fold
-- prefixes and terminal input. The grouped schedule forces the other
-- requests, including when the first index was chosen out of order.
include found sel read link in
theorem later (sched : Schedule hash raw tree es) (early : PriorFixation.First raw pin pre)
    (folds : FoldReads es (scope pin.val t.header t.shift) (row t.claim) [] t.roots t.betas)
    (last : Issued es (paths pin.val t).bytes) :
    NativePrior.Later (cache m p hash fuel es) t
      (oracle read link (NativeMerkle.rows s.passed tree t pin.val))
      (NativeMerkle.transcript s.passed tree t) := by
  let sc := scope pin.val t.header t.shift
  let a := oracle read link (NativeMerkle.rows s.passed tree t pin.val)
  let x := current found sel read link
  have frame := framed (checked_iff.mp read).1
  have terminal := present sched frame.final last
  have wm : Present es (.weight sc (row t.claim) 0) := (earlier sched frame.final terminal).2
  have wv : (Address.weight sc (row t.claim) 0).Valid := ⟨frame.valid,row_length _,by decide⟩
  have om : Present es (.outside sc 0) := (earlier sched wv wm).2
  have ov : (Address.outside sc 0).Valid := ⟨frame.valid,by decide⟩
  have ge : gen x.chosen sc = t.g := (geometry read).1
  have sh : startShift x.chosen sc = t.shift := (geometry read).2
  have tb : x.table tree = a := current_table found sel read link
  have out : outsideReply hash fuel sc t.shift = some t.outside := outside_ok read
  have mixeq : blend hash fuel sc t.shift (row t.claim) a.t (rows m p) =
      some (coefficients t a.t (rows m p)) := blend_ok read _ _
  constructor
  · refine ⟨(Address.outside sc 0).key,recorded sched early rfl ov om ?_⟩
    rw [entry,use_eq x,tb,sh,outsideEntry,out]
  · refine ⟨(Address.weight sc (row t.claim) 0).key,recorded sched early rfl wv wm ?_⟩
    rw [entry,use_eq x,tb,sh,weightEntry,out,mixeq]
  · obtain ⟨equal,len⟩ := NativeMerkle.lengths read
    have resolve : ∀ prev d, entry m p hash fuel pre tree
        (.fri sc (row t.claim) prev (.root d)) =
        foldEntry hash fuel sc tree t.g t.shift a (row t.claim) prev d := by
      intro prev d
      rw [entry,use_eq x,tb,sh,ge]
    exact foldReads (terminal:=t.terminal) sched early rfl resolve frame.folds
      (by rw [List.length_nil,Nat.zero_add]; exact len) equal.symm folds
  · refine ⟨(paths pin.val t).key,recorded sched early rfl frame.final terminal ?_⟩
    unfold paths
    rw [entry,use_eq x,tb,sh,ge,pathEntry]
    rw [out,mixeq,uncell_cell,values_eq,NativeDraw.starts_eq read]
    rfl

def Counters (raw : PriorFixation.History) (es : List Event) :=
  ∀ pin i a, (PriorFixation.Query.candidate pin i,a) ∈ raw →
    Issued es (PriorFixation.projection pin i)

variable {Ω : Type} {tapes : List Ω} {hashes : Ω → Suite}
  {logs : Ω → PriorFixation.History} {I C : Nat} {ω : Ω}
  {valid : ∀ ω, NativeMerkle.Proper (hashes ω)}
  {shake : ∀ ω msg, ((hashes ω).shake msg 32).length = 32}

theorem candidates (game : PriorFixation.Run (NativePrior.calls valid shake) logs tapes [] I C)
    (mem : ω ∈ tapes) (sched : Schedule (hashes ω) (logs ω) tree es)
    (all : Counters (logs ω) es) :
    NativePrior.Candidates (logs ω) (cache m p (hashes ω) fuel es) := by
  intro root before early i reply asked
  have hit := present (a:=.candidate root i) sched trivial (all root i reply asked)
  apply recorded (a:=.candidate root i) sched early rfl trivial hit
  rw [← game.answers mem asked]
  rfl

-- The file interface now asks for byte inputs of XOF calls and Merkle
-- lookups only. There is no condition on typed answers for any file.
def Reads (valid : NativeMerkle.Proper hash) (fuel : Nat)
    (tree : MerklePrefix.History) (es : List Event) (file : Attempt) :=
  file.fuel = fuel ∧
  ∀ (s : Selection) (t : Transcript s.field),
    select hash file.pin = some s →
    readChecked hash file.fuel s.passed file.pin file.statement file.proof = some t →
    NativeMerkle.Logged (passed:=s.passed) valid tree t file.pin file.proof ∧
    FoldReads es (scope file.pin t.header t.shift) (row t.claim) [] t.roots t.betas ∧
    Issued es (paths file.pin t).bytes

theorem continuation {valid : NativeMerkle.Proper hash} {file : Attempt}
    (sched : Schedule hash raw tree es) (seen : Reads valid fuel tree es file) :
    NativePrior.Continuation file valid raw tree (cache m p hash fuel es) := by
  intro len before r early found s t read link sel
  obtain ⟨auth,folds,last⟩ := seen.2 s t sel read
  rw [← seen.1]
  exact ⟨auth,later found sel read link sched early folds last⟩

-- The conditional challenge laws are still required on the induced
-- history. There is no supplied assignment of semantic cache entries.
theorem sound {D R : Nat} {source : String}
    {files : Ω → List Attempt} {merkle : Ω → MerklePrefix.History}
    {limits : Retry.Limits} {events : Ω → List Event}
    (room : 0 < Retry.points (rows m p))
    (parsed : TextRecord.decodePlan source = some p)
    (game : PriorFixation.Run (NativePrior.calls valid shake) logs tapes [] I C)
    (trees : MerklePrefix.Run (fun msg ω => NativeMerkle.digest (valid ω) msg)
      merkle tapes [] D R)
    (search : Retry.Search limits tapes (fun ω => cache m p (hashes ω) fuel (events ω)))
    (order : ∀ ω ∈ tapes, Schedule (hashes ω) (logs ω) (merkle ω) (events ω))
    (covered : ∀ ω ∈ tapes, Counters (logs ω) (events ω))
    (reads : ∀ ω ∈ tapes, ∀ file ∈ files ω,
      NativePrior.Reads source p file (hashes ω) (logs ω))
    (laterReads : ∀ ω ∈ tapes, MerklePrefix.Safe (merkle ω) → ∀ file ∈ files ω,
      Reads (valid ω) fuel (merkle ω) (events ω) file) :
    let n := rows m p
    let b := SingleRun.standard (plan m p) n room
    (2^256 * b.N) * Distance.count tapes (fun ω =>
      NativePrior.FalseFile p source m (hashes ω) (files ω)) ≤
      (2^256 * limits.total b n +
        b.N * (D*R + 3*(D*(D-1)/2) + (I*C + I*(I-1)/2))) * tapes.length :=
  NativePrior.sound room parsed game trees search
    (fun ω mem => candidates game mem (order ω mem) (covered ω mem))
    reads (fun ω mem safe file h => continuation (order ω mem) (laterReads ω mem safe file h))

#print axioms current_table
#print axioms stable
#print axioms same_group
#print axioms recorded
#print axioms later
#print axioms candidates
#print axioms continuation
#print axioms sound
end No.NativeExposure

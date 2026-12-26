import NativeEntryCharge

/- Adaptive search with atomic native address groups. A first exposure
   consumes its budget before reading any bytes. Exhaustion is a possible
   result, even though the partial cache then has no usable reply. -/
namespace No.NativeSearch
open Classical FreshDraw PrimeField Encoding NativeFri NativeProjection NativeRetry
open NativeAddress NativeExposure NativeEntryCharge
open ResidualSweep (Mode)
variable {Ω : Type} {s : List Ω} {hashes : Ω → Suite} {fuel : Nat}
    {p : Record.Plan} {m : Mode} {b : SingleRun.Prices} {sc : Scope}
    {pre : PriorFixation.History} {tree : MerklePrefix.History}

def Fixed {A : Type} (s : List Ω) (read : Ω → A) := ∃ a, ∀ ω ∈ s, read ω = a

-- Selection, including a possible refusal, is prior information on a
-- field branch. State is unique at a fixed scope and selected field.
def Aligned (sc : Scope) (sel : Selection) :=
  scope sc.pin ⟨none,sc.size,sc.table,[]⟩ (startShift sel sc) = sc

def AtScope (s : List Ω) (hashes : Ω → Suite) (sc : Scope) (law : Selection → Prop) :=
  Fixed s (fun ω => select (hashes ω) sc.pin) ∧
    ∀ sel, (∀ ω ∈ s, select (hashes ω) sc.pin = some sel) → Aligned sc sel → law sel

def outsideFixed (s : List Ω) (hashes : Ω → Suite) (fuel : Nat) (sc : Scope) (sel : Selection) :=
  Fixed s (fun ω => outsideReply (hashes ω) fuel sc (startShift sel sc))

-- Raw laws at the current history only. Later groups may rely on
-- previously revealed results, including failed outside or mix draws.
def Law (m : Mode) (p : Record.Plan) (hashes : Ω → Suite) (fuel : Nat) (s : List Ω) :
    Address → Prop
  | .candidate pin i =>
    Fresh s (fun ω => (hashes ω).shake (PriorFixation.projection pin i) 32) (256^32)
  | .outside sc _ => AtScope s hashes sc fun sel =>
    let z := startShift sel sc
    NativeRefusal.Counters hashes fuel sel.field
      (NativeRefusal.pointMessage sel.field sc.pin (header m p sc) z)
      (rows m p) z (List.range' 0 128) s
  | .weight sc c _ => AtScope s hashes sc fun sel =>
    outsideFixed s hashes fuel sc sel ∧
    NativeCharge.VectorWords hashes sel.field fuel sc c (List.range 15) s
  | .fri sc c prior (.root d) => AtScope s hashes sc fun sel =>
    NativeRefusal.Words hashes sel.field (Address.fri sc c prior (.root d)).bytes 0 fuel s
  | .fri sc c prior (.terminal last) => AtScope s hashes sc fun sel =>
    sc.depth ≤ 32 ∧ outsideFixed s hashes fuel sc sel ∧
    (∀ claim, unrow sel.field c = some claim →
      Fixed s (fun ω => (mix (hashes ω) fuel sel.field sc.pin
        ⟨none,sc.size,sc.table,[]⟩ (startShift sel sc) claim).toOption)) ∧
    NativeDraw.Raw s hashes (.fri sc c prior (.terminal last))

private theorem never {bad : Ω → Prop} {N cost : Nat} (h : ∀ ω ∈ s, ¬bad ω) :
    Charge N s bad cost :=
  ⟨0,1,by decide,by simp,by rw [Distance.count_zero h]; simp⟩

private theorem restrict {x y : Ω → Prop} {N cost : Nat} (rate : Charge N s y cost)
    (le : ∀ ω ∈ s, x ω → y ω) : Charge N s x cost := by
  obtain ⟨a,d,pos,scale,pay⟩ := rate
  exact ⟨a,d,pos,scale,Nat.le_trans (Nat.mul_le_mul_left d (Distance.mono le)) pay⟩

-- Transfer to one fixed state without discarding any tapes. If even
-- one has a usable state, the same state is available throughout s.
private theorem at_scope {law : Selection → Prop} {cost : Nat}
    (prior : AtScope s hashes sc law)
    (f : (h : Suite) → (sel : Selection) → (r : WireOpening.Bounded p) →
      Oracle m r sel → Option (Entry m p))
    (localRate : ∀ (h : Suite) (x : State m p h pre sc), law x.chosen →
      Charge b.N s (fun ω => Exceptional (f (hashes ω) x.chosen x.record (x.table tree))) cost) :
    Charge b.N s (fun ω => Exceptional (useState m p (hashes ω) pre sc fun x =>
      f (hashes ω) x.chosen x.record (x.table tree))) cost := by
  obtain ⟨⟨a,same⟩,raw⟩ := prior
  by_cases hit : ∃ ω ∈ s, Nonempty (State m p (hashes ω) pre sc)
  · obtain ⟨w,mem,⟨x⟩⟩ := hit
    have selected (ω) (h : ω ∈ s) := (same ω h).trans ((same w mem).symm.trans x.selected)
    apply restrict (localRate _ x (raw _ selected x.scopeOk))
    intro ω h
    let y : State m p (hashes ω) pre sc := {x with selected := selected ω h}
    rw [use_eq y]
    exact id
  · apply never
    intro ω h
    rw [useState,dif_neg (fun e => hit ⟨ω,h,e⟩)]
    rintro ⟨_,eq,_⟩
    contradiction

private theorem terminal {c last : Bytes} {prior : Pairs}
    {sel : Selection} {r : WireOpening.Bounded p} (a : Oracle m r sel)
    (size : 2*rows m p = 2^sc.depth)
    (points : a.pairs = Coset.points (2*rows m p) (gen sel sc) (startShift sel sc))
    (width : sc.depth ≤ 32) (fixed : outsideFixed s hashes fuel sc sel)
    (prev : ∀ claim, unrow sel.field c = some claim →
      Fixed s (fun ω => (mix (hashes ω) fuel sel.field sc.pin
        ⟨none,sc.size,sc.table,[]⟩ (startShift sel sc) claim).toOption))
    (raw : NativeDraw.Raw s hashes (.fri sc c prior (.terminal last)))
    (price : b.N * SingleRun.divisorCap (plan m p) ≤ b.prime * 2^124)
    (valid : b.valid (rows m p) Retry.L) :
    Charge b.N s (fun ω => Exceptional (pathEntry (hashes ω) fuel sc tree
      (gen sel sc) (startShift sel sc) a c prior last)) (Retry.price b (rows m p) .paths) := by
  obtain ⟨u,all⟩ := fixed
  dsimp only at all
  have mixed : Fixed s (fun ω => blend (hashes ω) fuel sc (startShift sel sc) c a.t (rows m p)) := by
    cases parsed : unrow sel.field c with
    | none =>
      refine ⟨none,fun ω h => ?_⟩
      dsimp only
      rw [blend,all ω h,parsed]
      cases u <;> rfl
    | some claim =>
      obtain ⟨ws,prior⟩ := prev claim parsed
      dsimp only at prior
      refine ⟨(do let point ← u; let coeff ← ws; return (Extraction.components (rows m p) point a.t
        (fun j => Extraction.column (fun _ => claim) j point)).zip coeff),fun ω h => ?_⟩
      dsimp only
      simp only [blend,all ω h,parsed,Option.bind_eq_bind,Option.bind_some,prior ω h]
  obtain ⟨ws,batch⟩ := mixed
  dsimp only at batch
  cases u with
  | none =>
    apply never
    rintro ω h ⟨_,eq,_⟩
    rw [pathEntry,all ω h] at eq
    contradiction
  | some u =>
    cases ws with
    | none =>
      apply never
      rintro ω h ⟨_,eq,_⟩
      rw [pathEntry,all ω h,batch ω h] at eq
      contradiction
    | some ws =>
      let f := NativeMerkle.build sel.passed tree (gen sel sc) (startShift sel sc)
        (uncell sel.field last) (priorValues sel.field prior)
      rw [size] at points
      apply restrict (Retry.charge price valid (NativeDraw.path_law raw width points u ws f))
      rintro ω h ⟨_,eq,hit⟩
      rw [pathEntry,all ω h,batch ω h] at eq
      cases eq
      exact hit

variable {shake : ∀ ω msg, ((hashes ω).shake msg 32).length = 32}

theorem charge {a : Address} (width : ∀ ω msg, ((hashes ω).shake msg 32).length = 32)
    (ok : a.Valid) (raw : Law m p hashes fuel s a)
    (price : b.N * SingleRun.divisorCap (plan m p) ≤ b.prime * 2^124)
    (valid : b.valid (rows m p) Retry.L) :
    Charge b.N s (fun ω => Exceptional (entry m p (hashes ω) fuel pre tree a))
      (Retry.price b (rows m p) a.stage) := by
  cases a with
  | candidate pin i =>
    have law := NativeDraw.prior_law (hashes:=hashes) (pin:=pin) (i:=i) (s:=s)
      (fun ω _ => width ω _) raw m p pre
    apply restrict (Retry.charge price valid law)
    rintro ω _ ⟨_,eq,hit⟩
    cases eq
    exact hit
  | outside sc i =>
    apply at_scope (pre:=pre) (tree:=tree) raw (fun h sel _ t =>
      outsideEntry h fuel sc (startShift sel sc) t)
    intro h x blocks
    exact NativeEntryCharge.outside _ _ x.width blocks price valid
  | weight sc c i =>
    apply at_scope (pre:=pre) (tree:=tree) raw (fun h sel _ t =>
      weightEntry h fuel sc (startShift sel sc) t c)
    rintro h x ⟨⟨u,prior⟩,blocks⟩
    exact NativeEntryCharge.weights _ _ c u x.scopeOk prior blocks valid
  | fri sc c prior last =>
    cases last with
    | root d =>
      apply at_scope (pre:=pre) (tree:=tree) raw (fun h sel _ t =>
        foldEntry h fuel sc tree (gen sel sc) (startShift sel sc) t c prior d)
      intro h x blocks
      exact NativeEntryCharge.fold _ _ tree c prior d ok x.size x.domain blocks price valid
    | terminal y =>
      apply at_scope (pre:=pre) (tree:=tree) raw (fun h sel _ t =>
        pathEntry h fuel sc tree (gen sel sc) (startShift sel sc) t c prior y)
      rintro h x ⟨small,fixed,priorMix,blocks⟩
      exact terminal _ x.size rfl small fixed priorMix blocks price valid

-- The whole grouped reply can be revealed at first use, even if the
-- search started with a later coordinate. No other group is included.
def reply (hash : Suite) (a : Address) (i n : Nat) : Bytes :=
  match a with
  | .candidate .. => hash.shake a.bytes 32
  | .outside sc _ => hash.b3 (Address.outside sc (i%128)).bytes n
  | .weight sc c _ => hash.b3 (Address.weight sc c (i%15)).bytes n
  | .fri .. => hash.b3 a.bytes n

theorem replay {a c : Address} (va : a.Valid) (vc : c.Valid) (key : a.key = c.key)
    (hash : Suite) : reply hash a = reply hash c := by
  have same (x : Address) : reply hash x = reply hash x.group := by cases x <;> rfl
  rw [same a,same c,(key_eq va vc).mp key]

-- The log contains first exposures, newest first, even on refusal.
-- Extra splits admit side information; each next draw must still satisfy
-- the raw law at the resulting history. A repeat uses a previous key.
def PlayWith (law : List Ω → Address → Prop) (hashes : Ω → Suite)
    (result : Ω → List Event) : Nat → List Event → Retry.Limits → List Ω → Prop
  | 0, h, _, s => ∀ ω ∈ s, result ω = h
  | k+1, h, z, s =>
    (∀ ω ∈ s, result ω = h) ∨
    (∃ l r, s.Perm (l ++ r) ∧ PlayWith law hashes result k h z l ∧
      PlayWith law hashes result k h z r) ∨
    (∃ a : Address, a.Valid ∧ Present h a ∧ PlayWith law hashes result k h z s) ∨
    ∃ e : Event, e.addr.Valid ∧ ¬Present h e.addr ∧
      ∃ left : Retry.Limits, z = left.add e.addr.stage ∧ law s e.addr ∧
        SingleRun.Reveal (fun ω => reply (hashes ω) e.addr)
          (fun t _ => PlayWith law hashes result k (e::h) left t) s

abbrev Play (m : Mode) (p : Record.Plan) (hashes : Ω → Suite) (fuel : Nat) :=
  PlayWith (Law m p hashes fuel) hashes

def Search (m : Mode) (p : Record.Plan) (hashes : Ω → Suite) (fuel : Nat)
    (result : Ω → List Event) (z : Retry.Limits) (s : List Ω) :=
  ∃ k, Play m p hashes fuel result k [] z s

-- Count work after a given prefix. No event is conditioned on completing
-- the search or producing a usable answer.
def Hit (m : Mode) (p : Record.Plan) (hash : Suite) (fuel : Nat) (e : Event) :=
  Exceptional (entry m p hash fuel e.before e.tree e.addr)

def NewHit (m : Mode) (p : Record.Plan) (hashes : Ω → Suite) (fuel : Nat)
    (result : Ω → List Event) (h : List Event) (ω : Ω) :=
  ∃ e ∈ result ω, e ∉ h ∧ Hit m p (hashes ω) fuel e

private theorem split_count {l r : List Ω} (parts : s.Perm (l ++ r))
    {event : Ω → Prop} {d cost : Nat}
    (left : d * Distance.count l event ≤ cost*l.length)
    (right : d * Distance.count r event ≤ cost*r.length) :
    d * Distance.count s event ≤ cost*s.length := by
  have eq : Distance.count s event = Distance.count (l ++ r) event := by
    rw [← Distance.filter_count,← Distance.filter_count]
    exact (parts.filter _).length_eq
  rw [eq,Proximity.count_append,parts.length_eq,List.length_append,Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add left right

private theorem branches {α : Type} {read : Ω → α} {next : List Ω → α → Prop}
    {event : Ω → Prop} {d cost : Nat}
    (tree : SingleRun.Reveal read next s)
    (each : ∀ t a, next t a → d * Distance.count t event ≤ cost*t.length) :
    d * Distance.count s event ≤ cost*s.length := by
  induction tree with
  | split parts _ _ l r => exact split_count parts l r
  | answer _ move => exact each _ _ move

private theorem cost {event : Ω → Prop} {d price : Nat}
    (h : Charge d s event price) : d * Distance.count s event ≤ price * s.length := by
  obtain ⟨n,c,pos,scale,pay⟩ := h
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left d pay)
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm c price]
  exact Nat.mul_le_mul_right _ scale

variable {result : Ω → List Event} {z : Retry.Limits} {h : List Event}

def issues (h : List Event) (j : Retry.Stage) :=
  (h.map fun e => e.addr.stage).count j

private theorem debit (e : Event) (h : List Event) (j : Retry.Stage) (left : Retry.Limits) :
    issues (e::h) j + left.limit j =
      issues h j + (left.add e.addr.stage).limit j := by
  unfold issues
  rw [List.map_cons]
  generalize e.addr.stage = k
  cases k <;> cases j <;> simp [Retry.Limits.limit,Retry.Limits.add] <;> omega

theorem reached {α : Type} {read : Ω → α} {next : List Ω → α → Prop}
    (tree : SingleRun.Reveal read next s) {ω : Ω} (mem : ω ∈ s) :
    ∃ t, ω ∈ t ∧ next t (read ω) := by
  induction tree with
  | split all _ _ l r =>
    exact (List.mem_append.mp (all.mem_iff.mp mem)).elim l r
  | answer same move => exact ⟨_,mem,by rw [same ω mem]; exact move⟩

-- The caps apply to the original log, before removing failed entries.
theorem counts (search : Search m p hashes fuel result z s) {ω : Ω}
    (mem : ω ∈ s) (j : Retry.Stage) : issues (result ω) j ≤ z.limit j := by
  obtain ⟨k,play⟩ := search
  suffices ∀ h, Play m p hashes fuel result k h z s →
      issues (result ω) j ≤ issues h j + z.limit j from by simpa [issues] using this [] play
  clear play
  induction k generalizing s z with
  | zero =>
    intro h done
    rw [done ω mem]
    exact Nat.le_add_right _ _
  | succ k ih =>
    intro h play
    rcases play with done | ⟨l,r,parts,left,right⟩ | ⟨_,_,_,again⟩ |
      ⟨e,_,_,left,rfl,_,tree⟩
    · rw [done ω mem]; exact Nat.le_add_right _ _
    · rcases List.mem_append.mp (parts.mem_iff.mp mem) with hit | hit
      · exact ih hit h left
      · exact ih hit h right
    · exact ih mem h again
    · obtain ⟨t,here,next⟩ := reached tree mem
      rw [← debit e]
      exact ih here _ next

theorem bound {k : Nat} (width : ∀ ω msg, ((hashes ω).shake msg 32).length = 32)
    (price : b.N * SingleRun.divisorCap (plan m p) ≤ b.prime * 2^124)
    (valid : b.valid (rows m p) Retry.L)
    (play : Play m p hashes fuel result k h z s) :
    b.N * Distance.count s (NewHit m p hashes fuel result h) ≤ z.total b (rows m p)*s.length := by
  have stop {s h} (done : ∀ ω ∈ s, result ω = h) :
      Distance.count s (NewHit m p hashes fuel result h) = 0 := by
    apply Distance.count_zero
    rintro ω mem ⟨e,hit,new,_⟩
    exact new (done ω mem ▸ hit)
  induction k generalizing s h z with
  | zero => rw [stop play,Nat.mul_zero]; exact Nat.zero_le _
  | succ k ih =>
    rcases play with done | ⟨l,r,parts,left,right⟩ | ⟨_,_,_,again⟩ |
      ⟨e,ok,_,left,rfl,raw,tree⟩
    · rw [stop done,Nat.mul_zero]; exact Nat.zero_le _
    · exact split_count parts (ih left) (ih right)
    · exact ih again
    · have one := cost (charge (pre:=e.before) (tree:=e.tree) width ok raw price valid)
      have later := branches tree (event:=NewHit m p hashes fuel result (e::h))
        (cost:=left.total b (rows m p)) (fun _ _ next => ih next)
      have paid : (left.add e.addr.stage).total b (rows m p) =
          Retry.price b (rows m p) e.addr.stage + left.total b (rows m p) := by
        generalize e.addr.stage = j
        cases j <;> simp only [Retry.Limits.add,Retry.Limits.total,Nat.succ_mul] <;> omega
      rw [paid,Nat.add_mul]
      apply Nat.le_trans _ (Nat.add_le_add one later)
      rw [← Nat.mul_add]
      apply Nat.mul_le_mul_left
      apply Nat.le_trans _ (Distance.union s)
      apply Distance.mono
      rintro ω _ ⟨a,hit,fresh,bad⟩
      by_cases eq : a = e
      · subst a; exact .inl bad
      · exact .inr ⟨a,hit,by simp [eq,fresh],bad⟩

variable {source : String} {logs : Ω → PriorFixation.History} {I C : Nat}
    {files : Ω → List Attempt} {trees : Ω → MerklePrefix.History}
    {valid : ∀ ω, NativeMerkle.Proper (hashes ω)}

-- A false file on good commitment histories implies an exceptional
-- successful reply at some issued address, regardless of later choices.
theorem witness {ω : Ω} (mem : ω ∈ s)
    (parsed : TextRecord.decodePlan source = some p)
    (game : PriorFixation.Run (NativePrior.calls valid shake) logs s [] I C)
    (fixed : PriorFixation.Fixed (logs ω)) (safe : MerklePrefix.Safe (trees ω))
    (order : Schedule (hashes ω) (logs ω) (trees ω) (result ω))
    (covered : Counters (logs ω) (result ω))
    (reads : ∀ file ∈ files ω, NativePrior.Reads source p file (hashes ω) (logs ω))
    (later : ∀ file ∈ files ω, NativeExposure.Reads (valid ω) fuel (trees ω) (result ω) file)
    (wrong : NativePrior.FalseFile p source m (hashes ω) (files ω)) :
    NewHit m p hashes fuel result [] ω := by
  let hist := cache m p (hashes ω) fuel (result ω)
  have typed : NativePrior.Candidates (logs ω) hist := candidates game mem order covered
  have recorded : ∀ file ∈ files ω, Recorded source file (valid ω) (trees ω) hist := by
    intro file selected
    exact NativePrior.recorded game mem fixed typed (reads _ selected)
      (continuation order (later _ selected))
  obtain ⟨r,bad,input,accepted⟩ :=
    extracted parsed (valid ω) safe recorded ((NativePrior.full_iff parsed).mp wrong)
  have win : Retry.Wins hist := by
    refine ⟨r.inputs,r.words,?_,?_,accepted⟩
    · cases m with
      | expanded => exact r.ready
      | residual => exact (ResidualRun.restrict r.ready (input.2.2 rfl)).1
    · cases m with
      | expanded => exact bad
      | residual => exact (ResidualRun.restrict r.ready (input.2.2 rfl)).2.trans bad
  obtain ⟨reply,seen,exceptional⟩ := Retry.coverage win
  obtain ⟨e,here,eq⟩ := List.mem_filterMap.mp seen
  exact ⟨e,here,by simp,reply,eq,exceptional⟩

/-- Count all attempted files on the original finite tapes. The same
    integer, Merkle and grouped request histories cover every attempt.
    The grouped search pays for refusals and requires only raw laws. -/
theorem sound {D R : Nat} (room : 0 < Retry.points (rows m p))
    (parsed : TextRecord.decodePlan source = some p)
    (game : PriorFixation.Run (NativePrior.calls valid shake) logs s [] I C)
    (merkle : MerklePrefix.Run (fun msg ω => NativeMerkle.digest (valid ω) msg)
      trees s [] D R)
    (search : Search m p hashes fuel result z s)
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
        b.N * (D*R + 3*(D*(D-1)/2) + (I*C + I*(I-1)/2))) * s.length := by
  intro n b
  obtain ⟨price,good⟩ := SingleRun.standard_valid (plan m p) n room
  obtain ⟨_,play⟩ := search
  have charged := bound shake price (good Retry.L (Nat.le_refl _)) play
  have logBound := Nat.add_le_add (MerklePrefix.bound merkle) (PriorFixation.bound game)
  rw [← Nat.mul_add,← Nat.add_mul] at logBound
  let event := fun ω => NativePrior.FalseFile p source m (hashes ω) (files ω)
  have cover : Distance.count s event ≤
      Distance.count s (NewHit m p hashes fuel result []) +
      (Distance.count s (fun ω => ¬MerklePrefix.Safe (trees ω)) +
       Distance.count s (fun ω => ¬PriorFixation.Fixed (logs ω))) := by
    apply Nat.le_trans _ (Nat.add_le_add_left (Distance.union s) _)
    apply Nat.le_trans _ (Distance.union s)
    apply Distance.mono
    intro ω mem wrong
    by_cases fixed : PriorFixation.Fixed (logs ω)
    · by_cases safe : MerklePrefix.Safe (trees ω)
      · exact .inl (witness mem parsed game fixed safe (order ω mem) (covered ω mem)
          (reads ω mem) (later ω mem safe) wrong)
      · exact .inr (.inl safe)
    · exact .inr (.inr fixed)
  apply Nat.le_trans (Nat.mul_le_mul_left _ cover)
  rw [Nat.mul_add,Nat.add_mul]
  apply Nat.add_le_add
  · rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ charged
  · rw [Nat.mul_comm (2^256) b.N,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ logBound

#print axioms charge
#print axioms replay
#print axioms counts
#print axioms bound
#print axioms witness
#print axioms sound
end No.NativeSearch

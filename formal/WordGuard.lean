import WordClip

/- Discharge a comparison on the component that owns the peer. The
   only fixed reads are permanent literals and the entry's own cut key.
   An exhausted or inconclusive visit cannot authorize table reuse. -/
namespace No.WordPool.Review
open Centered SharedCalc.Pooled Separator Incidence ComparisonWindow Record

structure Table where
  graph : Graph
  back : Incidence.Links
  source : Nat → Option Nat
  constant : Nat → Option Word
  cut : Nat
  key : Word

def Table.fixed (g : Table) (i : Nat) := if i = g.cut then some g.key else g.constant i

def Table.edges (g : Table) (i : Nat) := g.back[i]?.getD []

def Table.batch (g : Table) (i : Nat) := (g.edges i).mapM (fun k => g.graph[k]?)

structure Placed (s : Store) (g : Table) (p : Plan) (key : Nat) : Prop where
  value : Live s g.key key
  constants : ∀ i, match p.slots[i]?.join,g.constant i with
    | none,none => True
    | some n,some w => Live s w (n : Nat)
    | _,_ => False

variable {h : Hash} {s t : Store} {g : Table} {p : Plan} {key i j : Nat} {v : Values}

theorem Placed.kept (ok : Placed s g p key) (old : Preserves s.values t.values) :
    Placed t g p key := by
  refine ⟨ok.value.kept old,?_⟩
  intro i
  have cell := ok.constants i
  cases slot : p.slots[i]?.join <;> cases value : g.constant i <;> rw [slot,value] at cell <;>
    first | contradiction | exact cell | exact Holds.kept cell old

private theorem Placed.known (ok : Placed s g p key) (fit : Fits p v) (pinned : v g.cut = key)
    (i w) (found : g.fixed i = some w) : Live s w (v i) := by
  rw [Table.fixed] at found
  split at found
  · next same => subst i;cases found;rw [pinned];exact ok.value
  have cell := ok.constants i
  rw [found] at cell
  cases slot : p.slots[i]? with
  | none => simp [slot] at cell
  | some n =>
    cases n with
    | none => simp [slot] at cell
    | some value =>
      rw [(fit i).2 (by simp [slot]),slot]
      simpa [slot] using cell

private theorem Placed.localId (ok : Placed s g p key) (inside : i < p.slots.length)
    (unset : g.fixed i = none) : Local p g.cut i := by
  rw [Table.fixed] at unset
  split at unset <;> try contradiction
  next ne =>
    refine ⟨?_,ne⟩
    have cell := ok.constants i
    cases slot : p.slots[i] with
    | none => simp [inside,slot]
    | some x => simp [inside,slot,unset] at cell

abbrev Checked (g : Table) (p : Plan) := valid p g.cut g.graph g.back = true
abbrev At (g : Table) (p : Plan) (i : Nat) := owner p g.cut g.graph i
abbrev Gates {g : Table} {p : Plan} (ok : Checked g p) (i : Nat) :=
  (cut ok).part (At g p i)

private theorem actual (ok : Checked g p) (here : Local p g.cut i)
    (pass : Accept (Gates ok i) v) {f : Factor} (member : f ∈ g.graph) (used : i ∈ f.ports) :
    f.holds v := by
  have hold : f ∈ bucket p g.cut g.graph (At g p i) := by
    have matchOwner : At g p i = tag p g.cut g.graph f :=
      own_factor member (mem_active.mpr ⟨used,here⟩)
    exact List.mem_filter.mpr ⟨member,beq_iff_eq.mpr matchOwner.symm⟩
  exact (f.emit_iff v).mp (fun gate hit => pass gate (List.mem_flatMap.mpr ⟨_,hold,hit⟩))

private theorem follow (ok : Checked g p) (placed : Placed s g p key) (here : Local p g.cut i)
    {f : Factor} (member : f ∈ g.graph) (used : i ∈ f.ports)
    (adjacent : j ∈ f.ports) (unset : g.fixed j = none) :
    Local p g.cut j ∧ At g p i = At g p j := by
  have target := placed.localId ((valid_iff.mp ok).2.2.2.1 _ member _ adjacent) unset
  exact ⟨target,(own_factor member (mem_active.mpr ⟨used,here⟩)).trans
    (own_factor member (mem_active.mpr ⟨adjacent,target⟩)).symm⟩

private theorem loaded {xs : List Nat} {fs g' : Graph}
    (read : xs.mapM (fun k => fs[k]?) = some g') :
    g'.length = xs.length ∧ ∀ f ∈ g', ∃ k ∈ xs, fs[k]? = some f := by
  induction xs generalizing g' with
  | nil => cases read;simp
  | cons k xs ih =>
    rw [List.mapM_cons] at read
    obtain ⟨f,entry,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨ys,done,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨size,members⟩ := ih done
    refine ⟨by simp [size],?_⟩
    intro q hit
    rcases List.mem_cons.mp hit with same|prior
    · exact ⟨k,List.mem_cons_self,by rwa [same]⟩
    obtain ⟨i,mem,eq⟩ := members q prior
    exact ⟨i,List.mem_cons_of_mem _ mem,eq⟩

private theorem batch_ok (ok : Checked g p) (here : Local p g.cut i) {fs : Graph}
    (read : g.batch i = some fs) :
    fs.length = (g.edges i).length ∧ ∀ f ∈ fs, f ∈ g.graph ∧ i ∈ f.ports := by
  have inside : i < p.slots.length := (List.getElem?_eq_some_iff.mp here.1).choose
  obtain ⟨size,members⟩ := loaded read
  refine ⟨size,?_⟩
  intro f hit
  obtain ⟨k,mem,entry⟩ := members f hit
  obtain ⟨other,found,used⟩ := ((reverse_links ok inside).2 k).mp mem
  obtain rfl := Option.some.inj (entry.symm.trans found)
  exact ⟨List.mem_of_getElem? entry,used⟩

-- A valid local wire has at least one incident occurrence. The Rust
-- adjacency list counts repeated operands of one factor only once.
theorem visits (ok : Checked g p) (here : Local p g.cut i) :
    0 < (g.edges i).length ∧ (g.edges i).Nodup ∧
      (g.edges i).length = (incident g.graph i).length := by
  have inside : i < p.slots.length := (List.getElem?_eq_some_iff.mp here.1).choose
  obtain ⟨perm,known⟩ := (valid_iff.mp ok).2.2.2.2.1 i inside
  exact ⟨by rw [Table.edges,perm.length_eq];exact List.length_pos_iff.mpr (known here),
    (reverse_links ok inside).1,perm.length_eq⟩

-- Prefer the arithmetic producer where it reaches a different wire
-- from the one just visited. Otherwise take the first usable equality.
private def choose (previous : Option Nat) (moved other : Option Move) : Option Move :=
  match moved with
  | some m => if some m.1 = previous then other else moved
  | none => other

private theorem choose_mem {previous moved other m} (hit : m ∈ choose previous moved other) :
    m ∈ moved ∨ m ∈ other := by
  unfold choose at hit
  split at hit
  · split at hit <;> first | exact .inl hit | exact .inr hit
  · exact .inr hit

private def jump (h : Hash) (s : Store) (g : Table) (i : Nat) (previous : Option Nat)
    (q : Question) (next : Option Nat) : Option (Option Move × Store) := do
  let other := next.map fun j => (j,q)
  let some k := g.source i | return (other,s)
  let some (.define e _) := g.graph[k]? | return (none,s)
  let (moved,t) ← transport h s g.fixed e i q
  return (choose previous moved other,t)

private def Reaches (g : Table) (p : Plan) (i : Nat) (s : Store) (v : Values) (m : Move) :=
  Local p g.cut m.1 ∧ At g p i = At g p m.1 ∧ Hits s m.2 (v m.1)

private theorem jump_ok {q : Question} {next : Option Nat} (previous : Option Nat)
    (live : History h s) (room : s.values.size + 3 ≤ radix) (cache : Numeral.Cached s)
    (placed : Placed s g p key) (ok : Checked g p) (here : Local p g.cut i)
    (known : ∀ j w, g.fixed j = some w → Live s w (v j))
    (valid : Accept (Gates ok i) v) (hit : Hits s q (v i))
    (alt : ∀ j ∈ next, Local p g.cut j ∧ At g p i = At g p j ∧ v i = v j) :
    ∃ out t, jump h s g i previous q next = some (out,t) ∧ Growth h s t 3 ∧
      ∀ m ∈ out, Reaches g p i t v m := by
  let other := next.map fun j => (j,q)
  have equality {m t} (held : Preserves s.values t.values) (picked : m ∈ other) :
      Reaches g p i t v m := by
    obtain ⟨j,member,rfl⟩ := Option.map_eq_some_iff.mp picked
    obtain ⟨same,tag,eq⟩ := alt _ member
    exact ⟨same,tag,by dsimp only;rw [← eq];exact hit.kept held⟩
  cases owner : g.source i with
  | none => exact ⟨other,s,by simp [jump,owner,other],Growth.refl live _,
      fun _ mem => equality (fun _ _ h => h) mem⟩
  | some k =>
    cases read : g.graph[k]? with
    | none => exact ⟨none,s,by simp [jump,owner,read],Growth.refl live _,by simp⟩
    | some f =>
      cases f with
      | define e produces =>
        have original := List.mem_of_getElem? read
        have definition : i ∈ ports e → Edges.holds e (fun j => v j) :=
          fun used => (Edges.natural v e produces).mpr (actual ok here valid original used)
        obtain ⟨out,t,call,grow,matchPeer⟩ := transport_ok live room cache known definition hit
        refine ⟨choose previous out other,t,by simp [jump,owner,read,call,other],grow,?_⟩
        intro m step
        rcases choose_mem step with selected|backup
        · obtain ⟨used,peer,unset,carried⟩ := matchPeer _ selected
          obtain ⟨same,tag⟩ := follow ok placed here original used peer unset
          exact ⟨same,tag,carried⟩
        · exact equality grow.same backup
      | _ => exact ⟨none,s,by simp [jump,owner,read],Growth.refl live _,by simp⟩

inductive Action where
  | clear
  | halt
  | follow (m : Move)

def inspect (h : Hash) (s : Store) (g : Table) (i : Nat) (prev : Option Nat)
    (q : Question) : Option (Action × Store) := do
  let fs ← g.batch i
  let (clipped,next,t) ← clip h s g.fixed i prev q fs
  let some question := clipped | return (.clear,t)
  let (candidate,u) ← jump h t g i prev question next
  match candidate with
  | none => return (.halt,u)
  | some m => return (.follow m,u)

def Preserved (g : Table) (p : Plan) (i : Nat) (v : Values) (s : Store) : Action → Prop
  | .clear => False
  | .halt => True
  | .follow m => Reaches g p i s v m

theorem inspect_ok {prev q action} (live : History h s) (cache : Numeral.Cached s)
    (room : s.values.size + (g.edges i).length + 3 ≤ radix)
    (placed : Placed s g p key) (ok : Checked g p) (here : Local p g.cut i)
    (fit : Fits p v) (valid : Accept (Gates ok i) v) (pinned : v g.cut = key)
    (hit : Hits s q (v i)) (call : inspect h s g i prev q = some (action,t)) :
    Growth h s t ((g.edges i).length + 3) ∧ Preserved g p i v t action := by
  rw [inspect] at call
  obtain ⟨fs,read,rest⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨size,members⟩ := batch_ok ok here read
  have known := placed.known fit pinned
  obtain ⟨clipped,next,u,test,more,left,eq⟩ := clip_ok (previous:=prev)
    live (by omega) known (fun _ h => (members _ h).2)
    (fun _ h => actual ok here valid (members _ h).1 (members _ h).2) hit
  have limit := more.limit
  have now := placed.kept more.same
  have alternative (j) (selected : j ∈ next) :
      Local p g.cut j ∧ At g p i = At g p j ∧ v i = v j := by
    obtain ⟨unset,same,f,member,touched⟩ := eq j selected
    have position := follow ok placed here (members f member).1 (members f member).2 touched unset
    exact ⟨position.1,position.2,same⟩
  obtain ⟨out,last,jumped,grow,validPeer⟩ := jump_ok prev more.live (by omega)
    (cache.kept more.same) now ok here (now.known fit pinned) valid left alternative
  rw [size] at more
  cases out <;> simp [test,jumped] at rest <;> obtain ⟨rfl,rfl⟩ := rest
  · exact ⟨more.compose grow,trivial⟩
  · exact ⟨more.compose grow,validPeer _ rfl⟩

inductive Stop where
  | disjoint
  | unknown
  | budget

structure Report where
  status : Stop
  store : Store
  left : Nat
  charged : List Nat

-- Repeated visits around a cycle are separately charged. A failed
-- debit leaves the balance as it was before inspecting that wire.
def walk (h : Hash) (g : Table) (budget : Nat) (s : Store) (i : Nat) (prev : Option Nat)
    (q : Question) : Option Report :=
  let n := (g.edges i).length
  if _enough : 0 < n ∧ n ≤ budget then do
    let balance := budget - n
    let (decision,t) ← inspect h s g i prev q
    match decision with
    | .clear => return ⟨.disjoint,t,balance,[i]⟩
    | .halt => return ⟨.unknown,t,balance,[i]⟩
    | .follow m =>
      let result ← walk h g balance t m.1 (some i) m.2
      return {result with charged := i::result.charged}
  else some ⟨.budget,s,budget,[]⟩
termination_by budget
decreasing_by omega

def work (g : Table) (trace : List Nat) := (trace.map (fun i => (g.edges i).length)).sum

theorem charged {budget prev q result} (run : walk h g budget s i prev q = some result) :
    result.left + work g result.charged = budget ∧ result.charged.length ≤ work g result.charged := by
  induction budget using Nat.strongRecOn generalizing s i prev q result with
  | ind budget ih =>
    rw [walk] at run
    split at run
    · next enough =>
      obtain ⟨⟨action,t⟩,_,call⟩ := Option.bind_eq_some_iff.mp run
      cases action with
      | clear | halt => cases call;simp [work];omega
      | follow m =>
        obtain ⟨r,leg,done⟩ := Option.bind_eq_some_iff.mp call
        cases done
        have step := ih _ (by omega) leg
        simp only [List.length_cons,work,List.map_cons,List.sum_cons] at step ⊢
        omega
    · cases run;simp [work]

-- The exact debit of a completed walk is also its threshold. More
-- allowance changes only the balance. Less stops at a failed debit.
theorem retry {budget prev q result} (run : walk h g budget s i prev q = some result)
    (done : result.status ≠ .budget) (supply : Nat) :
    ∃ out, walk h g supply s i prev q = some out ∧
      (work g result.charged ≤ supply →
        out = {result with left := supply - work g result.charged}) ∧
      (supply < work g result.charged → out.status = .budget) := by
  induction budget using Nat.strongRecOn generalizing s i prev q result supply with
  | ind budget ih =>
    rw [walk] at run
    split at run
    · next enough =>
      obtain ⟨⟨action,t⟩,test,call⟩ := Option.bind_eq_some_iff.mp run
      rw [walk]
      cases action with
      | clear | halt =>
        cases call
        split
        · refine ⟨_,by rw [test];rfl,?_,?_⟩
          · intro _;simp [work]
          · simp [work];omega
        · exact ⟨_,rfl,by simp [work];omega,fun _ => rfl⟩
      | follow m =>
        obtain ⟨r,leg,equal⟩ := Option.bind_eq_some_iff.mp call
        cases equal
        change r.status ≠ .budget at done
        have cost : work g (i::r.charged) = (g.edges i).length + work g r.charged := by
          simp [work]
        split
        · next haveFuel =>
          obtain ⟨u,again,large,small⟩ :=
            ih (budget-(g.edges i).length) (by omega) leg done (supply-(g.edges i).length)
          refine ⟨{u with charged := i::u.charged},by simp [test,again],?_,?_⟩
          · intro fit
            change work g (i::r.charged) ≤ supply at fit
            rw [large (by omega)]
            simp [cost,Nat.sub_sub]
          · intro short
            change supply < work g (i::r.charged) at short
            exact small (by omega)
        · refine ⟨_,rfl,?_,fun _ => rfl⟩
          intro fit
          change work g (i::r.charged) ≤ supply at fit
          omega
    · cases run;exact absurd rfl done

-- If a row still hits the question, every charged continuation
-- carries that hit inside the very same component of this cut.
private theorem survives {budget prev q result} (live : History h s) (cache : Numeral.Cached s)
    (room : s.values.size + 4*budget ≤ radix)
    (placed : Placed s g p key) (ok : Checked g p) (here : Local p g.cut i)
    (fit : Fits p v) (valid : Accept (Gates ok i) v) (pinned : v g.cut = key)
    (hit : Hits s q (v i)) (run : walk h g budget s i prev q = some result) :
    result.status ≠ .disjoint := by
  induction budget using Nat.strongRecOn generalizing s i prev q result with
  | ind budget ih =>
    rw [walk] at run
    split at run
    · next enough =>
      obtain ⟨⟨action,t⟩,test,call⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨growth,proof⟩ := inspect_ok live cache (by omega) placed ok here fit valid pinned hit test
      cases action with
      | clear => contradiction
      | halt => cases call;simp
      | follow m =>
        obtain ⟨r,go,done⟩ := Option.bind_eq_some_iff.mp call
        obtain ⟨target,same,carried⟩ := proof
        have localValid : Accept (Gates ok m.1) v := by
          unfold Gates
          rw [← same]
          exact valid
        have limit := growth.limit
        cases done
        change r.status ≠ .disjoint
        exact ih (budget - (g.edges i).length) (by omega) growth.live (cache.kept growth.same) (by omega) (placed.kept growth.same)
          target localValid carried go
    · cases run;simp

theorem avoids {budget q result w} (live : History h s) (cache : Numeral.Cached s)
    (room : s.values.size + 4*budget ≤ radix)
    (placed : Placed s g p key) (ok : Checked g p) (here : Local p g.cut i)
    (covers : ∀ x, ComparisonWindow.Window.contains w x → Hits s q x)
    (run : walk h g budget s i none q = some result) (done : result.status = .disjoint) :
    Avoids p (Gates ok i) [(g.cut,key)] i w := by
  intro v fit valid pins hit
  exact survives live cache room placed ok here fit valid (pins _ List.mem_cons_self)
    (covers _ hit) run done

-- A tightening takes the ordinary filtering path. Only an actual
-- disjoint report licenses skipping that comparison on a stored row.
def review (h : Hash) (g : Table) (budget : Nat) (s : Store) (peer : Nat)
    (test : Test) (left : Bool) (old fresh : Word) : Option (Option Report) := do
  let (out,t) ← ask h s test left old fresh
  let some q := out | return none
  return some (← walk h g budget t peer none q)

theorem reviewed {budget result test left a b} (live : History h s) (cache : Numeral.Cached s)
    (room : s.values.size + 1 + 4*budget ≤ radix)
    (placed : Placed s g p key) (ok : Checked g p) (here : Local p g.cut i)
    {x y : Nat} (old : Live s a x) (fresh : Live s b y)
    (run : review h g budget s i test left a b = some (some result))
    (done : result.status = .disjoint) :
    result.left + work g result.charged = budget ∧
      Avoids p (Gates ok i) [(g.cut,key)] i (test.window left x y) := by
  obtain ⟨out,t,built,growth,covers⟩ := ask_ok live (by omega) test left old fresh
  have count := growth.limit
  cases out with
  | none => simp [review,built] at run
  | some q =>
    have call : walk h g budget t i none q = some result := by
      simpa [review,built,Option.bind_eq_some_iff] using run
    exact ⟨(charged call).1,avoids growth.live (cache.kept growth.same) (by omega)
      (placed.kept growth.same) ok here (covers q rfl) call done⟩

theorem single {budget result test left a b} (live : History h s) (cache : Numeral.Cached s)
    (room : s.values.size + 1 + 4*budget ≤ radix)
    (placed : Placed s g p key) (ok : Checked g p) (here : Local p g.cut i)
    {prior : Values} {y : Nat} (old : Live s a (prior j)) (fresh : Live s b y)
    {before after : Pins} (held : (g.cut,key) ∈ after) (changed : prior j ≠ y)
    (pin : j ∈ before.map Prod.fst) (free : i ∉ before.map Prod.fst) (updated : (j,y) ∈ after)
    (run : review h g budget s i test left a b = some (some result))
    (done : result.status = .disjoint) :
    GateReview p (Gates ok i) before after prior
      (if left then test.gate j i else test.gate i j) := by
  have stable := (reviewed live cache room placed ok here old fresh run done).2
  exact test.single left pin free (fun _ _ _ now => now _ updated) changed
    (fun v fit pass now => stable v fit pass (fun q hit => by
      obtain rfl := List.mem_singleton.mp hit
      exact now _ held))

-- The stored table supplies a full row at this key. The peer can be a
-- computed wire, an unprinted choice or a repeated factor argument.
theorem at_entry {budget result test left a b} (live : History h s) (cache : Numeral.Cached s)
    (room : s.values.size + 1 + 4*budget ≤ radix)
    (placed : Placed s g p key) (ok : Checked g p) (here : Local p g.cut i)
    {x y : Nat} (old : Live s a x) (fresh : Live s b y) (changed : x ≠ y)
    (run : review h g budget s i test left a b = some (some result))
    (done : result.status = .disjoint) {ι : Type} {rows : ι → Values} {pins}
    (table : Exact (Row (cut ok) (At g p i) (inputs (cut ok) (At g p i) key pins)) rows) :
    ∀ r, test.check left x (rows r i) ↔ test.check left y (rows r i) := by
  have stable := (reviewed live cache room placed ok here old fresh run done).2
  intro r
  obtain ⟨⟨fit,bound,pass,_⟩,_⟩ := (row_iff _ _ _ _ _).mp (table.sound r)
  apply test.agrees left changed (pins:=[(g.cut,key)]) (fun _ h => h) stable fit pass
  intro q hit
  obtain rfl := List.mem_singleton.mp hit
  exact bound

#print axioms visits
#print axioms inspect_ok
#print axioms charged
#print axioms retry
#print axioms avoids
#print axioms reviewed
#print axioms single
#print axioms at_entry
end No.WordPool.Review

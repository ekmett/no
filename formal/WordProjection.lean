import WordRoots

/- Collect live explicit restrictions at the final representative,
   then read them in an original position. The coordinate interface
   is the result of find, including its orientation and offset word. -/
namespace No.WordPool.Project
open AffineView AffineView.Projection SharedCalc.Pooled Centered Views

structure Coordinates where
  root : Nat → Nat
  reflected : Nat → Bool
  offset : Nat → Word

def locations (f : Forest) (addresses : Nat → Word) : Coordinates :=
  ⟨f.root,fun i => (f.view i).reflected,addresses⟩

abbrev Physical := Nat → Option Region

def blank : Region := ⟨none,none,[]⟩
def atRoot (t : Physical) (i : Nat) := (t i).getD blank

def write (t : Physical) (k : Nat) (v : Region) : Physical :=
  fun j => if j = k then some v else t j

structure Models (s : Store) (t : Physical) (d : Table) : Prop where
  keys : ∀ i, (t i).isSome = (d i).isSome
  cell : ∀ i, Views.Represents s (atRoot t i) (Projection.read d i)

variable {s t : Store} {h : Hash} {m : Physical} {a : Table} {d : Nat → Domain}
  {f : Forest} {wire : Nat → Word} {rx : Nat → Region} {ids : List Nat}

private theorem neutral : Views.Represents s blank .unrestricted :=
  ⟨trivial,trivial,fun _ => by simp [blank,Domain.unrestricted,Views.Reads]⟩

private theorem Models.kept (ok : Models s m a) (old : Preserves s.values t.values) :
    Models t m a := ⟨ok.keys,fun i => (ok.cell i).kept old⟩

private theorem Models.updated (ok : Models s m a) {r i b}
    (entry : Views.Represents s r ((Projection.read a i).intersect b)) :
    Models s (write m i r) (narrow a i b) := by
  constructor
  · intro j
    by_cases eq : j = i <;> simp [write,narrow,eq,ok.keys]
  · intro j
    by_cases eq : j = i
    · simpa [atRoot,write,narrow,Projection.read,eq] using entry
    · simpa [atRoot,write,narrow,Projection.read,eq] using ok.cell j

def hasFacts (r : Region) := r.low.isSome || r.high.isSome || !r.excluded.isEmpty

private theorem facts {r : Region} {b : Domain} (ok : Views.Represents s r b) :
    hasFacts r = b.constrains := by
  have present {w n} (seen : Views.Reads s w n) : w.isSome = n.isSome := by
    cases w <;> cases n <;> first | contradiction | rfl
  have holes : r.excluded.isEmpty = b.excluded.isEmpty :=
    Bool.eq_iff_iff.mpr (by simp only [List.isEmpty_iff_length_eq_zero,ok.excluded.length])
  simp only [hasFacts,Domain.constrains,present ok.low,present ok.high,holes]

def step (h : Hash) (c : Coordinates) (input : Nat → Region) (i : Nat)
    (s : Store) (m : Physical) : Option (Physical × Store) := do
  if hasFacts (input i) then
    let k := c.root i
    let (out,t) ← pull h s (c.reflected i) (c.offset i) (atRoot m k) (input i)
    return (write m k out,t)
  if c.root i = i then return (write m i (atRoot m i),s)
  return (m,s)

def cost (d : Domain) := if d.constrains then 3 + d.excluded.length else 0

private theorem step_ok (live : History h s) {i} (room : s.values.size + cost (d i) ≤ radix)
    (offset : Live s (wire i) (f.view i).offset) (entry : Views.Represents s (rx i) (d i))
    (ok : Models s m a) :
    ∃ out t, step h (locations f wire) rx i s m = some (out,t) ∧
      Models t out (visit false f d a i) ∧ Growth h s t (cost (d i)) := by
  by_cases active : (d i).constrains
  · simp [cost,active] at room ⊢
    obtain ⟨out,t,call,result,more⟩ := pull_ok live (by omega) offset
      (ok.cell (f.root i)) entry
    exact ⟨write m (f.root i) out,t,by simp [step,facts entry,locations,active,call],
      by simpa [visit,active] using (ok.kept more.same).updated result,more⟩
  · by_cases key : f.root i = i
    · refine ⟨write m i (atRoot m i),s,by simp [step,facts entry,active,locations,key],?_,
        Growth.refl live _⟩
      simp only [visit,active,key,Bool.false_or,if_true]
      exact ok.updated (by simpa using ok.cell i)
    · exact ⟨m,s,by simp [step,facts entry,active,locations,key],by simpa [visit,active,key] using ok,
        Growth.refl live _⟩

def gather (h : Hash) (c : Coordinates) (input : Nat → Region) :
    List Nat → Store → Physical → Option (Physical × Store)
  | [],s,m => some (m,s)
  | i::rest,s,m => do
    let (out,t) ← step h c input i s m
    gather h c input rest t out

def slots (d : Nat → Domain) (ids : List Nat) := (ids.map fun i => cost (d i)).sum

def Located (s : Store) (wire : Nat → Word) (f : Forest) (ids : List Nat) :=
  ∀ i ∈ ids, Live s (wire i) (f.view i).offset

def Sources (s : Store) (rx : Nat → Region) (d : Nat → Domain) (ids : List Nat) :=
  ∀ i ∈ ids, Views.Represents s (rx i) (d i)

private theorem gather_ok (live : History h s) (room : s.values.size + slots d ids ≤ radix)
    (known : Located s wire f ids) (inputs : Sources s rx d ids) (ok : Models s m a) :
    ∃ out t, gather h (locations f wire) rx ids s m = some (out,t) ∧
      Models t out (ids.foldl (visit false f d) a) ∧ Growth h s t (slots d ids) := by
  induction ids generalizing s m a with
  | nil => exact ⟨m,s,rfl,ok,Growth.refl live _⟩
  | cons i ids ih =>
    have next : slots d (i::ids) = cost (d i) + slots d ids := by simp [slots]
    rw [next] at room ⊢
    obtain ⟨q,v,first,fresh,grow⟩ := step_ok live (by omega) (known i List.mem_cons_self)
      (inputs i List.mem_cons_self) ok
    have size := grow.limit
    obtain ⟨out,u,call,last,more⟩ := ih grow.live (by omega)
      (fun j hit => (known j (List.mem_cons_of_mem _ hit)).kept grow.same)
      (fun j hit => (inputs j (List.mem_cons_of_mem _ hit)).kept grow.same) fresh
    exact ⟨out,u,by simp [gather,first,call],last,grow.compose more⟩

theorem collect_ok (live : History h s) (room : s.values.size + slots d ids ≤ radix)
    (known : Located s wire f ids) (inputs : Sources s rx d ids) :
    ∃ out t, gather h (locations f wire) rx ids s (fun _ => none) = some (out,t) ∧
      Models t out (collect false f d ids) ∧ Growth h s t (slots d ids) :=
  gather_ok live room known inputs ⟨fun _ => rfl,fun _ => neutral⟩

-- Projection.build prepends remembered values. Rust appends. Intersecting
-- point domains commutes on the mathematical table, so apply the raw words
-- in their original encounter order, including pins saved before a merge.
private theorem pin_swap (d : Domain) (x y : Int) :
    (d.intersect (point x)).intersect (point y) =
      (d.intersect (point y)).intersect (point x) := by
  obtain ⟨l,r,holes⟩ := d
  cases l <;> cases r <;> simp [Domain.intersect,point,Option.merge] <;> omega

private theorem pin_order (f : Forest) (a : Table) (pins : List (Nat × Int)) :
    pins.reverse.foldl (fixAt f) a = pins.foldl (fixAt f) a := by
  apply (List.reverse_perm _).foldl_eq'
  intro p _ q _ t
  funext i
  by_cases one : i = f.root p.1
  · by_cases two : i = f.root q.1
    · simp [fixAt,narrow,Projection.read,← one,← two,pin_swap]
    · simp [fixAt,narrow,Projection.read,← one,two]
  · by_cases two : i = f.root q.1
    · simp [fixAt,narrow,Projection.read,one,← two]
    · simp [fixAt,narrow,one,two]

abbrev Pin := Nat × Word

def fix (h : Hash) (c : Coordinates) (p : Pin) (s : Store) (m : Physical) := do
  let k := c.root p.1
  let (inv,t) ← inverse h s (c.reflected p.1) (c.offset p.1)
  let (x,u) ← Views.eval h t (c.reflected p.1) inv p.2
  let prior ← m k
  let low ← tighten u true prior.low (some x)
  let high ← tighten u false prior.high (some x)
  return (write m k {prior with low,high},u)

private theorem fixed (live : History h s) (room : s.values.size + 2 ≤ radix) {i w x}
    (offset : Live s (wire i) (f.view i).offset) (saved : Live s w x)
    (key : (a (f.root i)).isSome) (ok : Models s m a) :
    ∃ out t, fix h (locations f wire) (i,w) s m = some (out,t) ∧
      Models t out (fixAt f a (i,x)) ∧ Growth h s t 2 := by
  obtain ⟨inv,t,first,seen,grow⟩ := inverse_ok live (by omega) offset
  have bound := grow.limit
  obtain ⟨y,u,second,val,more⟩ := eval_ok grow.live (by omega) seen (saved.kept grow.same)
  have full := grow.compose more
  obtain ⟨prior,hit⟩ := Option.isSome_iff_exists.mp ((ok.keys _).trans key)
  have cell := (ok.cell (f.root i)).kept full.same
  simp only [atRoot,hit,Option.getD_some] at cell
  have v : Views.Reads u (some y) (some ((f.view i).inverse.eval x)) := val
  obtain ⟨low,left,lower⟩ := tighten_ok more.live cell.low v true
  obtain ⟨high,right,upper⟩ := tighten_ok more.live cell.high v false
  have viewed : (f.view i).inverse.reflected = (f.view i).reflected := rfl
  rw [viewed] at second
  refine ⟨write m (f.root i) {prior with low,high},u,
    by simp [fix,locations,first,second,hit,left,right],?_,full⟩
  apply (ok.kept full.same).updated
  exact ⟨lower,upper,by simpa [Domain.intersect,point] using cell.excluded⟩

def fixAll (h : Hash) (c : Coordinates) :
    List Pin → Store → Physical → Option (Physical × Store)
  | [],s,m => some (m,s)
  | p::ps,s,m => do
    let (out,t) ← fix h c p s m
    fixAll h c ps t out

def Saved (s : Store) : List Pin → List (Nat × Int) → Prop
  | [],[] => True
  | (i,w)::ws,(j,x)::xs => i = j ∧ Live s w x ∧ Saved s ws xs
  | _,_ => False

theorem Saved.kept {ws xs} (ok : Saved s ws xs) (old : Preserves s.values t.values) :
    Saved t ws xs := by
  induction ws generalizing xs with
  | nil => cases xs <;> exact ok
  | cons p ws ih =>
    cases xs <;> try contradiction
    exact ⟨ok.1,ok.2.1.kept old,ih ok.2.2⟩

private theorem fixAll_ok (live : History h s) {ws : List Pin} {xs : List (Nat × Int)}
    (room : s.values.size + 2*xs.length ≤ radix)
    (known : ∀ p ∈ xs, Live s (wire p.1) (f.view p.1).offset) (saved : Saved s ws xs)
    (keys : ∀ p ∈ xs, (a (f.root p.1)).isSome) (ok : Models s m a) :
    ∃ out t, fixAll h (locations f wire) ws s m = some (out,t) ∧
      Models t out (xs.foldl (fixAt f) a) ∧ Growth h s t (2*xs.length) := by
  induction xs generalizing s m a ws with
  | nil =>
    cases ws
    · exact ⟨m,s,rfl,ok,Growth.refl live _⟩
    · contradiction
  | cons p xs ih =>
    cases ws with
    | nil => contradiction
    | cons q ws =>
      obtain ⟨i,x⟩ := p
      obtain ⟨j,w⟩ := q
      obtain ⟨rfl,head,rest⟩ := saved
      rw [List.length_cons] at room ⊢
      obtain ⟨out,t,first,entry,grow⟩ := fixed live (by omega) (known _ List.mem_cons_self)
        head (keys _ List.mem_cons_self) ok
      have space := grow.limit
      obtain ⟨last,u,second,result,more⟩ := ih grow.live (by omega)
        (fun p hit => (known p (List.mem_cons_of_mem _ hit)).kept grow.same) (rest.kept grow.same)
        (by
          intro z hz
          simp only [fixAt,narrow]
          split
          · rfl
          · exact keys z (List.mem_cons_of_mem _ hz)) entry
      exact ⟨last,u,by simp [fixAll,first,second],result,by
        rw [show 2*(xs.length+1) = 2+2*xs.length by omega];exact grow.compose more⟩

-- An absent key contributes no endpoint pair. A crossed pair rejects
-- immediately, but an ordered interval can still be exhausted by holes.
private def inOrder (s : Store) (r : Region) :=
  match r.low,r.high with
  | some l,some u => (Arithmetic.lessSigned s u l).map (!·)
  | _,_ => some true

private theorem inOrder_ok (live : History h s) {r d} (ok : Views.Represents s r d) :
    inOrder s r = some (ordered d) := by
  obtain ⟨l,u,_⟩ := ok
  rw [inOrder,ordered]
  cases l1 : r.low <;> cases l2 : d.low <;> rw [l1,l2] at l <;> try contradiction
  cases u1 : r.high <;> cases u2 : d.high <;> rw [u1,u2] at u <;> try contradiction
  · simp [Centered.less live u l]
    apply Bool.eq_iff_iff.mpr
    simp

private def consistent (s : Store) (m : Physical) : List Nat → Option Bool
  | [] => some true
  | i::rest => do
    unless ← inOrder s (atRoot m i) do return false
    consistent s m rest

private theorem consistent_ok (live : History h s) (ok : Models s m a) (ids) :
    consistent s m ids = some (ids.all fun i => ordered (Projection.read a i)) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    rw [consistent,inOrder_ok live (ok.cell i),List.all_cons]
    cases ordered (Projection.read a i) <;> simp [ih]

def rootDomains (h : Hash) (s : Store) (c : Coordinates) (ids : List Nat)
    (input : Nat → Region) (pins : List Pin) : Option (Option Physical × Store) := do
  let (m,t) ← gather h c input ids s (fun _ => none)
  let (out,v) ← fixAll h c pins t m
  if ← consistent v out ids then return (some out,v)
  return (none,v)

inductive Matches (s : Store) : Option Physical → Option Table → Prop
  | crossed : Matches s none none
  | valid {m a} : Models s m a → Matches s (some m) (some a)

theorem root_domains (live : History h s) {state ps pins}
    (ready : Ready state ids) (built : state.pins = some ps)
    (known : Located s wire state.forest ids) (inputs : Sources s rx d ids)
    (saved : Saved s pins ps.reverse)
    (room : s.values.size + slots d ids + 2*ps.length ≤ radix) :
    ∃ out t, rootDomains h s (locations state.forest wire) ids rx pins = some (out,t) ∧
      Matches t out (Projection.project false state ids d) ∧ Growth h s t (slots d ids + 2*ps.length) := by
  obtain ⟨m,t,collect,fields,more⟩ := collect_ok live (by omega) known inputs
  have space := more.limit
  obtain ⟨q,v,finish,table,last⟩ := fixAll_ok more.live (by rw [List.length_reverse];omega)
    (fun p hit => (known p.1 (ready.known ps built p (List.mem_reverse.mp hit))).kept more.same)
    (saved.kept more.same) (fun p hit => ready.pin_key built p (List.mem_reverse.mp hit) d) fields
  rw [pin_order] at table
  rw [List.length_reverse] at last
  have checked := consistent_ok last.live table ids
  rw [rootDomains,collect,Projection.project,built]
  simp only [bind,Option.bind,finish,checked,pure]
  let whole := ps.foldl (fixAt state.forest) (Projection.collect false state.forest d ids)
  cases ids.all (fun i => ordered (Projection.read whole i)) with
  | true => exact ⟨some q,v,rfl,by simpa [guard] using Matches.valid table,more.compose last⟩
  | false => exact ⟨none,v,rfl,by simp [guard];exact Matches.crossed,more.compose last⟩

-- The two operands are positions, even when they use the same root.
-- Read both local domains in order. Once the output is fixed, only
-- the first is needed, with the other factor expressed as b ∘ a⁻¹.
def candidates (h : Hash) (s : Store) (c : Coordinates) (m : Physical) (i j : Nat) (target : Word) :
    Option (List Word × Store) := do
  let (r,t) ← image h s (c.reflected i) (c.offset i) blank (atRoot m (c.root i))
  let (_,p) ← image h t (c.reflected j) (c.offset j) blank (atRoot m (c.root j))
  guard (c.root i = c.root j)
  let (inv,u) ← inverse h p (c.reflected i) (c.offset i)
  let (flip,shift,v) ← compose h u (c.reflected j) (c.reflected i) (c.offset j) inv
  Product.run h v flip shift r target

def Local (a : Table) (f : Forest) (i j : Nat) (z x : Int) :=
  ∃ r, (Projection.read a (f.root i)).allows r ∧
    x = (f.view i).eval r ∧ x * (f.view j).eval r = z

theorem candidates_ok (live : History h s) {i j z w}
    (room : s.values.size + 2 * (Projection.read a (f.root i)).excluded.length + 21 ≤ radix)
    (left : Live s (wire i) (f.view i).offset) (right : Live s (wire j) (f.view j).offset)
    (same : f.root i = f.root j) (model : Models s m a) (target : Live s w z) :
    ∃ ws xs t, candidates h s (locations f wire) m i j w = some (ws,t) ∧
      Growth h s t (2 * (Projection.read a (f.root i)).excluded.length + 21) ∧
      Aligned t ws xs ∧ xs.length ≤ 2 ∧ xs.Pairwise (· < ·) ∧
      ∀ x, x ∈ xs ↔ Local a f i j z x := by
  obtain ⟨r,t,read,region,one⟩ := image_ok live (by omega) left neutral (model.cell (f.root i))
  have count := one.limit
  have common := congrArg (fun id => (Projection.read a id).excluded.length) same
  dsimp only at common
  obtain ⟨_,p,peer,_,other⟩ := image_ok one.live (by omega) (right.kept one.same)
    neutral ((model.cell (f.root j)).kept one.same)
  have both := one.compose other
  have capacity := both.limit
  obtain ⟨inv,u,back,held,two⟩ := inverse_ok other.live (by omega) (left.kept both.same)
  have initialRun := both.compose two
  have space := initialRun.limit
  obtain ⟨shift,v,join,offset,three⟩ := compose_ok two.live (by omega) (right.kept initialRun.same) held
  have total := initialRun.compose three
  have cap := total.limit
  obtain ⟨ws,xs,last,call,more,aligned,bound,order,valid⟩ :=
    Product.roots three.live (by omega) offset (target.kept total.same)
      (region.kept ((other.compose two).compose three).same)
  refine ⟨ws,xs,last,?_,?_,aligned,bound,order,?_⟩
  · have dir : (f.view i).inverse.reflected = (f.view i).reflected := rfl
    rw [dir] at join
    have shared : (f.root i = f.root j) = True := eq_true same
    simp only [candidates,locations,shared,guard,read,peer,back,join,call,bind,Option.bind,pure]
    rfl
  · have endGrowth := total.compose more
    exact ⟨endGrowth.live,endGrowth.same,endGrowth.monotone,
      Nat.le_trans endGrowth.limit (by omega),endGrowth.rewind⟩
  · intro x
    rw [valid,Domain.intersect_iff,Domain.image_iff,View.comp_eval]
    simp only [Domain.full,true_and]
    constructor
    · rintro ⟨within,eq⟩
      exact ⟨_,within,((f.view i).undo x).symm,eq⟩
    · rintro ⟨q,inside,rfl,eq⟩
      simpa using And.intro inside eq

-- The affine choices do not discharge independent factors. Given any
-- remaining obligations or observations, keep them on the same complete
-- assignment, including all coordinates hidden from the displayed key.
theorem original {steps : List Step} (cover : Covers ids steps) (input : Nat → Domain)
    (projected : Projection.project false (build steps) ids input = some a)
    {i j z xs} (same : (build steps).forest.root i = (build steps).forest.root j)
    (valid : ∀ x, x ∈ (xs : List Int) ↔ Local a (build steps).forest i j z x)
    (remaining : Assignment → Prop) (w : Assignment) :
    ((∀ p ∈ steps, p.1.holds w) ∧ (∀ k ∈ ids, (input k).allows (w k))) ∧
        w i * w j = z ∧ remaining w ↔
      ∃ r, Permits a r ∧ (build steps).forest.lift r = w ∧
        w i ∈ xs ∧ remaining ((build steps).forest.lift r) := by
  rw [Projection.reconstruct cover,projected]
  simp only [Option.some.injEq]
  constructor
  · rintro ⟨⟨_,r,rfl,allowed,rfl⟩,eq,rest⟩
    refine ⟨r,allowed,rfl,(valid _).mpr ⟨_,allowed _,rfl,?_⟩,rest⟩
    simpa only [Forest.lift,same] using eq
  · rintro ⟨r,allowed,rfl,hit,rest⟩
    obtain ⟨x,_,eq,product⟩ := (valid _).mp hit
    have unique := congrArg ((build steps).forest.view i).inverse.eval eq
    simp only [Forest.lift,View.cancel] at unique
    subst x
    exact ⟨⟨a,r,rfl,allowed,rfl⟩,by simpa only [Forest.lift,same] using product,rest⟩

#print axioms collect_ok
#print axioms Saved.kept
#print axioms root_domains
#print axioms candidates_ok
#print axioms original
end No.WordPool.Project

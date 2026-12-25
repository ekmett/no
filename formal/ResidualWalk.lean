import ResidualComparison
import UnitEdge

/- Original signed links for the residual walk. The bounds table contains
   immutable domain endpoints. A case pin or trial sample is never a bound. -/
namespace No.Separator.Forms.Quotient
open AffineView WordPool Record Incidence

abbrev InputBounds := Nat → Option (Word × Word)

def amount (g : Input) (w : Word) : Int :=
  ((WordPool.read g.pool.values w false).map (·.value)).getD 0

def Covers (g : Input) (b : InputBounds) :=
  ∀ {h v}, Valid h g v → ∀ {i lo hi}, b i = some (lo,hi) →
    Centered.Live g.pool lo (amount g lo) ∧ Centered.Live g.pool hi (amount g hi) ∧
    amount g lo ≤ signed v i ∧ signed v i ≤ amount g hi

private def operation : Operation → Op
  | .add => .add
  | .sub => .sub
  | .mul => .mul

-- The offset word is needed for the debit only. Unit multiplication
-- and equality have zero offset. No full-width arithmetic is needed to
-- recognize a singleton, a sign, zero or one in the word pool.
structure Link where
  eq : Equation
  cost : Nat

def atPort (g : Input) (b : InputBounds) (p : Producer) (i : Fin 3) : Option Link :=
  match b (UnitEdge.port p.x p.y p.z i) with
  | none => none
  | some (lo,hi) =>
    if lo = hi ∧ 0 ≤ amount g lo then
      (UnitEdge.pivot p.x p.y p.z (amount g lo).toNat (operation p.op) i).map
        fun e => ⟨e, if e.view.offset = 0 then 0 else integerCost g.pool lo⟩
    else none

def edge (g : Input) (b : InputBounds) : Factor → Option Link
  | .equal x y => some ⟨⟨x,y,View.identity⟩,0⟩
  | .define p _ => [0,1,2].findSome? (atPort g b p)
  | _ => none

variable {g : Input} {b : InputBounds} {v : Values} {h : Hash}

private theorem pivot_ok {p : Producer} {i : Fin 3} {l : Link} {flag : Bool}
    (cov : Covers g b) (ok : Valid h g v) (fact : (Factor.define p flag).holds v)
    (hit : atPort g b p i = some l) : l.eq.holds (signed v) := by
  unfold atPort at hit
  split at hit
  · contradiction
  next lo hi found =>
    split at hit
    · next test =>
      obtain ⟨rfl,_⟩ := test
      obtain ⟨e,link,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨_,_,lower,upper⟩ := cov ok found
      have known : v (UnitEdge.port p.x p.y p.z i) = (amount g lo).toNat := by
        unfold signed at lower upper
        omega
      apply (UnitEdge.pivot_iff link known).mp
      cases op : p.op <;> simp [Factor.holds,op,operation,Op.gate,Gate.holds] at fact ⊢ <;> first | exact fact | omega
    · contradiction

theorem edge_ok {f : Factor} {l : Link} (cov : Covers g b) (ok : Valid h g v)
    (fact : f.holds v) (hit : edge g b f = some l) : l.eq.holds (signed v) := by
  cases f with
  | equal x y =>
    cases hit
    simp [Equation.holds,signed,View.identity,View.eval,show v x = v y from fact]
  | define p flag =>
    obtain ⟨_,_,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
    exact pivot_ok cov ok fact found
  | _ => contradiction

def Contains (z : Int) (r : Option Pair) := ∀ a b, r = some (a,b) → a ≤ z ∧ z ≤ b

theorem unbounded (z : Int) : Contains z none := by simp [Contains]

def meet (r : Option Pair) (s : Pair) : Option Pair :=
  let t := r.getD s
  let lo := max t.1 s.1
  let hi := min t.2 s.2
  if lo ≤ hi then some (lo,hi) else none

private theorem meet_ok {r : Option Pair} {s t : Pair} {z : Int} (old : Contains z r)
    (incoming : s.1 ≤ z ∧ z ≤ s.2) (hit : meet r s = some t) : Contains z (some t) := by
  simp only [meet] at hit
  split at hit <;> try contradiction
  cases hit
  rintro _ _ eq
  cases eq
  cases r with
  | none => simpa using incoming
  | some u =>
    have both := old u.1 u.2 rfl
    simp only [Option.getD_some]
    omega

def pull (r : Option Pair) (f : View) (u : Pair) : Option Pair :=
  let a := f.inverse.eval u.1
  let b := f.inverse.eval u.2
  let span := if f.reflected then (b,a) else (a,b)
  if fitsPair span then meet r span else none

theorem pull_ok {r : Option Pair} {f : View} {u t : Pair} {z : Int} (old : Contains z r)
    (incoming : u.1 ≤ f.eval z ∧ f.eval z ≤ u.2) (hit : pull r f u = some t) :
    Contains z (some t) := by
  cases sign : f.reflected <;> simp only [pull,sign,Bool.false_eq_true,if_false,if_true] at hit <;>
    split at hit <;> try contradiction
  all_goals
    refine meet_ok old ?_ hit
    simp [View.eval,View.inverse,sign] at incoming ⊢
    omega

-- Opposite signs require an integral midpoint. An odd difference,
-- mismatching translations or unrepresentable arithmetic stops the walk.
def agree (r : Option Pair) (x y : View) : Option (Option Pair) :=
  if x.reflected = y.reflected then
    if x.offset = y.offset then some r else none
  else
    let twice := if x.reflected then x.offset-y.offset else y.offset-x.offset
    if fitsPair (twice,0) ∧ twice % 2 = 0 then
      (meet r (twice / 2,twice / 2)).map some
    else none

theorem agree_ok {r s : Option Pair} {x y : View} {z : Int} (old : Contains z r)
    (same : x.eval z = y.eval z) (hit : agree r x y = some s) : Contains z s := by
  simp only [agree] at hit
  split at hit
  · split at hit <;> first | contradiction | cases hit;exact old
  · next different =>
    cases fx : x.reflected <;> cases fy : y.reflected <;>
      simp [View.eval,fx,fy] at same different hit
    all_goals
      obtain ⟨_,_,_,found,rfl⟩ := hit
      refine meet_ok old ?_ found
      dsimp
      omega

end No.Separator.Forms.Quotient

/- The dense label table is also the FIFO. The sparse side begins
   with arbitrary DFS times. Only a matching dense wire can be read. -/
namespace No.Separator.Forms.Quotient
open WordPool Record AffineView

structure Node where
  wire : Nat
  label : Label
  range : Option Pair := none

structure Cache where
  index : Nat → Nat
  nodes : Array Node := #[]
  capacity : Nat := 0

def initial (dfs : Nat → Nat) : Cache := {index := dfs}

def Cache.get (c : Cache) (i : Nat) : Option Node :=
  c.nodes[c.index i]?.filter (fun x => x.wire == i)

def bounds (c : Cache) (i : Nat) := (c.get i).bind (·.range)

def Tracks (g : Input) (i root : Nat) (f : View) :=
  ∀ {h v}, Valid h g v → signed v i = f.eval (signed v root)

def Encloses (g : Input) (i : Nat) (r : Option Pair) :=
  ∀ {h v}, Valid h g v → Contains (signed v i) r

def Good (g : Input) (x : Node) :=
  Tracks g x.wire x.label.root x.label.view ∧ Encloses g x.wire x.range

-- The semantic name of a column is its original root wire. Its
-- stored address is the root's dense position, stable as visits append.
def Resident (nodes : Array Node) (i : Nat) :=
  ∃ j : Nat, ∃ x, nodes[j]? = some x ∧ x.wire = i

def Ready (g : Input) (c : Cache) :=
  ∀ {j : Nat} {x : Node}, c.nodes[j]? = some x →
    Good g x ∧ c.index x.wire = j ∧ Resident c.nodes x.label.root

variable {g : Input} {c : Cache} {x : Node} {i j n root start : Nat}

theorem initial_ready (g : Input) (dfs : Nat → Nat) : Ready g (initial dfs) := by
  intro j x hit
  simp [initial] at hit

theorem read_ok (good : Ready g c) (hit : c.get i = some x) : x.wire = i ∧ Good g x := by
  obtain ⟨slot,eq⟩ := Option.filter_eq_some_iff.mp hit
  exact ⟨beq_iff_eq.mp eq,(good slot).1⟩

theorem bounds_ok (good : Ready g c) : Encloses g i (bounds c i) := by
  unfold bounds
  cases hit : c.get i with
  | none => exact fun _ => unbounded _
  | some a =>
    obtain ⟨rfl,_,r⟩ := read_ok good hit
    exact r

theorem address (good : Ready g c) (resident : Resident c.nodes i) :
    ∃ x, c.get i = some x ∧ c.nodes[c.index i]? = some x ∧ x.wire = i := by
  obtain ⟨j,x,hit,rfl⟩ := resident
  have eq := (good hit).2.1
  exact ⟨x,by simp [Cache.get,eq,hit],by rw [eq,hit],rfl⟩

def Extends (old now : Array Node) :=
  ∀ {j : Nat} {x}, old[j]? = some x → now[j]? = some x

theorem stable {d : Cache} (before : Ready g c) (after : Ready g d)
    (kept : Extends c.nodes d.nodes) (resident : Resident c.nodes i) :
    d.index i = c.index i := by
  obtain ⟨_,_,slot,rfl⟩ := resident
  exact (after (kept slot)).2.1.trans (before slot).2.1.symm

structure Scan where
  cache : Cache
  span : Option Pair

-- Every newly appended node has the current root, even if the walk
-- hits a wire already seen through a different sequence of links.
structure Active (g : Input) (root start : Nat) (old : Array Node) (s : Scan) : Prop where
  ready : Ready g s.cache
  span : Encloses g root s.span
  first : ∃ x, s.cache.nodes[start]? = some x ∧ x.wire = root
  suffix : ∀ {j : Nat} {x : Node}, start ≤ j → s.cache.nodes[j]? = some x → x.label.root = root

  prior : ∀ {j : Nat} {x}, old[j]? = some x → j < start ∧ s.cache.nodes[j]? = some x

variable {old : Array Node}

def append (c : Cache) (x : Node) (cap : Nat) : Cache :=
  ⟨fun i => if x.wire = i then c.nodes.size else c.index i,c.nodes.push x,cap⟩

private theorem kept (c : Cache) (node : Node) (cap : Nat) :
    Extends c.nodes (append c node cap).nodes := by
  intro j x hit
  have lt := (Array.getElem?_eq_some_iff.mp hit).choose
  simp [append,Array.getElem?_push,Nat.ne_of_lt lt,hit]

private theorem append_ok (good : Ready g c) (node : Good g x) (cap : Nat)
    (miss : c.get x.wire = none)
    (rooted : x.label.root = x.wire ∨ Resident c.nodes x.label.root) :
    Ready g (append c x cap) := by
  have carry {i} (r : Resident c.nodes i) : Resident (append c x cap).nodes i := by
    obtain ⟨k,y,slot,id⟩ := r
    exact ⟨k,y,kept c x cap slot,id⟩
  intro j a hit
  simp only [append,Array.getElem?_push] at hit
  split at hit
  · next index =>
    cases hit
    refine ⟨node,by simp [append,index],?_⟩
    rcases rooted with eq | earlier
    · exact ⟨c.nodes.size,x,by simp [append],eq.symm⟩
    · exact carry earlier
  · obtain ⟨ok,eq,resident⟩ := good hit
    have diff : x.wire ≠ a.wire := by
      intro same
      simp [Cache.get,same,eq,hit] at miss
    exact ⟨ok,by simp [append,diff,eq],carry resident⟩

def insert (reserve : Reserve) (c : Cache) (x : Node) (n : Nat) : Attempt Cache :=
  debit n 1 fun left =>
    if c.nodes.size = c.capacity then
      debit left (c.nodes.size+1) fun rest =>
        match reserve c.nodes.size with
        | some cap => if c.nodes.size < cap then .ok (append c x cap,rest) else .error rest
        | none => .error rest
    else .ok (append c x c.capacity,left)

theorem insert_ok (g : Input) (c : Cache) (x : Node) (n : Nat) :
    Paid n (insert g.reserve c x n) (fun out => ∃ cap, out = append c x cap) := by
  apply debit_ok
  intro left _
  split
  · apply debit_ok
    intro rest _
    split
    · split
      · exact delivered _ ⟨_,rfl⟩
      · exact declined ..
    · exact declined ..
  · exact delivered _ ⟨_,rfl⟩

def seed (root : Nat) : Node := ⟨root,⟨root,View.identity⟩,none⟩

theorem identity (g : Input) (i : Nat) : Tracks g i i View.identity := by
  intro _ _ _
  simp [View.identity,View.eval]

theorem started (ready : Ready g c) (root cap : Nat) (miss : c.get root = none) :
    Active g root c.nodes.size c.nodes ⟨append c (seed root) cap,none⟩ := by
  refine ⟨append_ok (x := seed root) ready ⟨identity g root,fun _ => unbounded _⟩ _ miss (.inl rfl),fun _ => unbounded _,
    ⟨seed root,by simp [append],rfl⟩,?_,fun h => ⟨(Array.getElem?_eq_some_iff.mp h).choose,kept _ _ _ h⟩⟩
  intro j x hi hit
  simp only [append,Array.getElem?_push,Array.getElem?_eq_none hi] at hit
  split at hit
  · cases hit; rfl
  · contradiction

variable {s : Scan}

theorem Active.add (a : Active g root start old s) (node : Good g x)
    (same : x.label.root = root) (cap : Nat) (miss : s.cache.get x.wire = none) :
    Active g root start old ⟨append s.cache x cap,s.span⟩ := by
  have resident : Resident s.cache.nodes x.label.root := by
    rw [same]
    exact ⟨start,a.first⟩
  refine ⟨append_ok a.ready node _ miss (.inr resident),a.span,?_,?_,
    fun h => ⟨(a.prior h).1,kept _ _ _ (a.prior h).2⟩⟩
  · obtain ⟨first,slot,wire⟩ := a.first
    have lt := (Array.getElem?_eq_some_iff.mp slot).choose
    exact ⟨first,by simp [append,Array.getElem?_push,Nat.ne_of_lt lt,slot],wire⟩
  · intro j y hi hit
    simp only [append,Array.getElem?_push] at hit
    split at hit
    · cases hit; exact same
    · exact a.suffix hi hit

theorem Active.tighten (a : Active g root start old s) {span}
    (bound : Encloses g root span) : Active g root start old {s with span} :=
  ⟨a.ready,bound,a.first,a.suffix,a.prior⟩

def publish (s : Scan) (start : Nat) : Cache :=
  {s.cache with nodes := s.cache.nodes.modify start (fun x => {x with range := s.span})}

theorem Active.seal_ok (a : Active g root start old s) :
    Ready g (publish s start) ∧ Extends old (publish s start).nodes ∧
      Resident (publish s start).nodes root := by
  have carry {i} (r : Resident s.cache.nodes i) : Resident (publish s start).nodes i := by
    obtain ⟨j,y,slot,id⟩ := r
    by_cases eq : start = j
    · exact ⟨j,{y with range := s.span},by simp [publish,Array.getElem?_modify,eq,slot],id⟩
    · exact ⟨j,y,by simp [publish,Array.getElem?_modify,eq,slot],id⟩
  refine ⟨?_,?_,carry ⟨start,a.first⟩⟩
  · intro j x hit
    simp only [publish,Array.getElem?_modify] at hit
    split at hit
    · next eq =>
      subst j
      obtain ⟨first,slot,wire⟩ := a.first
      rw [slot,Option.map_some] at hit
      cases hit
      obtain ⟨good,idx,r⟩ := a.ready slot
      exact ⟨⟨good.1,wire.symm ▸ a.span⟩,idx,carry r⟩
    · obtain ⟨good,idx,r⟩ := a.ready hit
      exact ⟨good,idx,carry r⟩
  · intro j x slot
    have prior := a.prior slot
    simp [publish,Array.getElem?_modify,Nat.ne_of_gt prior.1,prior.2]

end No.Separator.Forms.Quotient

/- Each reached wire contributes its own direct bounds. Literal
   neighbours constrain the root without entering the dense queue. -/
namespace No.Separator.Forms.Quotient
open WordPool Record AffineView Incidence

variable {old : Array Node} {g : Input} {b : InputBounds} {root start i n : Nat} {f : View} {s : Scan}

def restrict (s : Scan) (f : View) (span : Pair) (n : Nat) : Attempt Scan :=
  match pull s.span f span with
  | some r => .ok ({s with span := some r},n)
  | none => .error n

private theorem restrict_ok {p : Pair} (a : Active g root start old s)
    (link : Tracks g i root f)
    (bound : ∀ {h v}, Valid h g v → p.1 ≤ signed v i ∧ signed v i ≤ p.2) :
    Paid n (restrict s f p n) (Active g root start old) := by
  unfold restrict
  split
  · next t hit =>
    refine delivered _ (a.tighten ?_)
    intro h v ok
    exact pull_ok (a.span ok) (by rw [← link ok]; exact bound ok) hit
  · exact declined ..

private theorem read_word (g : Input) (w : Word) (n : Nat) :
    Paid n (integer g.pool w n) (fun x => ∃ left, integer g.pool w n = .ok (x,left)) :=
  ⟨integer_le ..,fun got => ⟨_,got⟩⟩

def direct (g : Input) (b : InputBounds) (s : Scan) (i : Nat) (f : View) (n : Nat) :
    Attempt Scan :=
  match b i with
  | none => .ok (s,n)
  | some (lo,hi) =>
    debit n 2 fun left =>
    chain (integer g.pool lo left) fun l rest =>
    chain (integer g.pool hi rest) fun u last =>
    restrict s f (l,u) last

theorem direct_ok (cov : Covers g b) (a : Active g root start old s) (link : Tracks g i root f) :
    Paid n (direct g b s i f n) (Active g root start old) := by
  unfold direct
  split
  · exact delivered _ a
  next lo hi hit =>
    apply debit_ok
    intro left _
    refine (read_word g _ _).thenDo ?_
    rintro l ⟨_,lower⟩ rest _
    refine (read_word g _ _).thenDo ?_
    rintro u ⟨_,upper⟩ last _
    refine restrict_ok a link ?_
    intro h v ok
    obtain ⟨le,he,inside⟩ := cov ok hit
    rw [integer_ok ok.live le lower,integer_ok ok.live he upper]
    exact inside

def attach (g : Input) (s : Scan) (i root : Nat) (f : View) (n : Nat) : Attempt Scan :=
  match g.source i with
  | .literal w =>
    chain (integer g.pool w n) fun k left => restrict s f (k,k) left
  | _ =>
    match s.cache.get i with
    | some previous =>
      debit n 1 fun left =>
      if previous.label.root = root then
        match agree s.span previous.label.view f with
        | some t => .ok ({s with span := t},left)
        | none => .error left
      else .error left
    | none =>
      chain (insert g.reserve s.cache ⟨i,⟨root,f⟩,none⟩ n) fun cache left =>
        .ok ({s with cache},left)

private theorem attach_ok (a : Active g root start old s) (link : Tracks g i root f) :
    Paid n (attach g s i root f n) (Active g root start old) := by
  unfold attach
  split
  · next w src =>
    refine (read_word g _ _).thenDo ?_
    rintro k ⟨_,hit⟩ left _
    refine restrict_ok a link ?_
    intro h v ok
    rw [integer_ok ok.live (ok.literal _ _ src) hit]
    exact ⟨Int.le_refl _,Int.le_refl _⟩
  · split
    · next previous hit =>
      apply debit_ok
      intro left _
      split
      · next same =>
        split
        · next t equal =>
          refine delivered _ (a.tighten ?_)
          intro h v ok
          obtain ⟨which,prior,_⟩ := read_ok a.ready hit
          have old := prior ok
          rw [which,same] at old
          exact agree_ok (a.span ok) (old.symm.trans (link ok)) equal
        · exact declined ..
      · exact declined ..
    · next miss =>
      refine (insert_ok g _ _ _).thenDo ?_
      rintro cache ⟨cap,rfl⟩ left _
      exact delivered _ (a.add (x := ⟨i,⟨root,f⟩,none⟩) ⟨link,fun _ => unbounded _⟩ rfl cap miss)

-- Read x = h(y) in either direction, including a self edge.
def extend (g : Input) (s : Scan) (root : Nat) (f : View) (e : Equation)
    (cost n : Nat) : Attempt Scan :=
  debit n 2 fun left =>
  debit left cost fun rest =>
  let next := e.view.comp f
  if e.view.offset.natAbs < 2^127 ∧ fitsPair (next.offset,0) then
    attach g s e.x root next rest
  else .error rest

private theorem extend_ok {e : Equation} {cost : Nat} (a : Active g root start old s)
    (link : Tracks g e.y root f) (truth : ∀ {h v}, Valid h g v → e.holds (signed v)) :
    Paid n (extend g s root f e cost n) (Active g root start old) := by
  apply debit_ok
  intro left _
  apply debit_ok
  intro rest _
  simp only
  split
  · refine attach_ok a ?_
    intro h v ok
    rw [View.comp_eval,← link ok]
    exact truth ok
  · exact declined ..

def inspect (g : Input) (b : InputBounds) (s : Scan) (root i : Nat) (f : View)
    (k n : Nat) : Attempt Scan :=
  match g.graph[k]?.bind (edge g b) with
  | none => .ok (s,n)
  | some l =>
    if i = l.eq.x then extend g s root f (l.eq.orient true) l.cost n
    else if i = l.eq.y then extend g s root f l.eq l.cost n
    else .ok (s,n)

private theorem inspect_ok {k : Nat} (cov : Covers g b) (a : Active g root start old s)
    (link : Tracks g i root f) :
    Paid n (inspect g b s root i f k n) (Active g root start old) := by
  unfold inspect
  split
  · exact delivered _ a
  next l hit =>
    obtain ⟨factor,slot,edgeHit⟩ := Option.bind_eq_some_iff.mp hit
    have law : ∀ {h v}, Valid h g v → l.eq.holds (signed v) :=
      fun ok => edge_ok cov ok (ok.exact factor (List.mem_of_getElem? slot)) edgeHit
    split
    · next id =>
      subst i
      exact extend_ok a link (fun ok => (Equation.orient_iff ..).mpr (law ok))
    · split
      · next id =>
        subst i
        exact extend_ok a link law
      · exact delivered _ a

-- The adjacency lists are inputs built once for the original graph.
-- Missing edges cannot refute anything. Soundness uses only the
-- original factor at each supplied occurrence.
abbrev Incident := Nat → List Nat

def readers (g : Input) : Incident := subscribers Factor.ports g.graph

theorem reads_iff {g : Input} {i k : Nat} :
    k ∈ readers g i ↔ ∃ f, g.graph[k]? = some f ∧ i ∈ f.ports :=
  mem_subscribers

def scan (g : Input) (b : InputBounds) (root i : Nat) (f : View) :
    List Nat → Scan → Nat → Attempt Scan
  | [],s,n => .ok (s,n)
  | k::ks,s,n => chain (inspect g b s root i f k n) (scan g b root i f ks)

private theorem scan_ok {ids : List Nat} (cov : Covers g b) (a : Active g root start old s)
    (link : Tracks g i root f) : Paid n (scan g b root i f ids s n) (Active g root start old) := by
  induction ids generalizing s n with
  | nil => exact delivered _ a
  | cons k ks ih =>
    rw [scan]
    exact (inspect_ok cov a link).thenDo (fun _ good _ _ => ih good)

def visit (g : Input) (b : InputBounds) (adj : Incident) (root : Nat) (x : Node)
    (s : Scan) (n : Nat) : Attempt Scan :=
  chain (direct g b s x.wire x.label.view n) fun t left =>
    debit left (adj x.wire).length (scan g b root x.wire x.label.view (adj x.wire) t)

theorem visit_ok {x : Node} {adj : Incident} (cov : Covers g b) (a : Active g root start old s)
    (link : Tracks g x.wire root x.label.view) :
    Paid n (visit g b adj root x s n) (Active g root start old) := by
  refine (direct_ok cov a link).thenDo ?_
  intro t active left _
  apply debit_ok
  exact fun _ _ => scan_ok cov active link

end No.Separator.Forms.Quotient

namespace No.Separator.Forms.Quotient
open AffineView WordPool Record

-- The positive head charge bounds the number of advances, including
-- visits whose remaining work appends further nodes.
def drain (g : Input) (b : InputBounds) (adj : Incident) (root start : Nat) :
    Nat → Scan → Nat → Nat → Attempt Cache
  | 0,_,_,n => .error n
  | fuel+1,s,head,n =>
    match s.cache.nodes[head]? with
    | none => .ok (publish s start,n)
    | some x =>
      debit n 1 fun left =>
      chain (visit g b adj root x s left) fun t rest =>
        drain g b adj root start fuel t (head+1) rest

variable {g : Input} {b : InputBounds} {adj : Incident} {root start n : Nat}

private theorem drain_ok {old : Array Node} {s : Scan} {head fuel : Nat} (cov : Covers g b)
    (a : Active g root start old s) (fromStart : start ≤ head) (enough : n < fuel) :
    Paid n (drain g b adj root start fuel s head n) (fun out =>
      Ready g out ∧ Extends old out.nodes ∧ Resident out.nodes root) := by
  induction fuel generalizing s head n with
  | zero => omega
  | succ fuel ih =>
    rw [drain]
    split
    · exact delivered _ a.seal_ok
    · next x hit =>
      have link : Tracks g x.wire x.label.root x.label.view := (a.ready hit).1.1
      rw [a.suffix fromStart hit] at link
      apply debit_ok
      intro left paid
      refine (visit_ok cov a link).thenDo ?_
      intro t active rest le
      exact ih active (by omega) (by omega)

def coordinate (g : Input) (b : InputBounds) (adj : Incident) (c : Cache) (i n : Nat) :
    Attempt (Label × Cache) :=
  debit n 1 fun left =>
  match c.get i with
  | some x => .ok ((x.label,c),left)
  | none =>
    let start := c.nodes.size
    chain (insert g.reserve c (seed i) left) fun fresh rest =>
    chain (drain g b adj i start (rest+1) ⟨fresh,none⟩ start rest) fun out last =>
      .ok (((seed i).label,out),last)

def walk (g : Input) (b : InputBounds) (adj : Incident) : Walk Cache :=
  ⟨coordinate g b adj,Ready g⟩

theorem coordinate_ok {c : Cache} {i : Nat} (cov : Covers g b) (ready : Ready g c) :
    Paid n (coordinate g b adj c i n) (fun out =>
      Ready g out.2 ∧ Extends c.nodes out.2.nodes ∧ Resident out.2.nodes out.1.root ∧
      Tracks g i out.1.root out.1.view) := by
  apply debit_ok
  intro left _
  split
  · next x hit =>
    have slot := (Option.filter_eq_some_iff.mp hit).1
    obtain ⟨rfl,label,_⟩ := read_ok ready hit
    exact delivered _ ⟨ready,fun h => h,(ready slot).2.2,label⟩
  · next miss =>
    refine (insert_ok g _ _ _).thenDo ?_
    rintro fresh ⟨cap,rfl⟩ rest _
    refine (drain_ok cov (started ready i cap miss) (Nat.le_refl _) (Nat.lt_succ_self rest)).thenDo ?_
    rintro out ⟨done,prior,res⟩ last _
    exact delivered _ ⟨done,prior,res,identity g i⟩

theorem reliable (cov : Covers g b) : Reliable g (walk g b adj) := by
  intro c ready i n
  apply (coordinate_ok cov (c:=c) ready).relax (Nat.le_refl _)
  exact fun _ ok => ⟨ok.1,ok.2.2.2⟩

theorem ranges (g : Input) (b : InputBounds) (adj : Incident) :
    Projection.boundsLaw g (walk g b adj) bounds := by
  intro cache ready h v ok i lo hi hit
  exact bounds_ok ready ok lo hi hit

-- No assumptions on the contents of the recycled index or the
-- visitation order. The supplied occurrence numbers always refer
-- back to the immutable graph, independently of the current case.
theorem certified (ord : Ordered g) (cov : Covers g b) (adj : Incident)
    (dfs : Nat → Nat) (trial : Candidate) :
    Certified g (16*trial.chargedVertices)
      (probe g (walk g b adj) (initial dfs) (Projection.disjoint bounds) trial) :=
  probe_ok ord (reliable cov) (initial_ready g dfs)
    (Projection.disjoint_ok (ranges g b adj)) trial

theorem preserves {α : Type} (empty fallback : α) (ord : Ordered g)
    (cov : Covers g b) (adj : Incident) (dfs : Nat → Nat) {h v} (ok : Valid h g v)
    (trial : Option Candidate) :
    veto empty fallback g (walk g b adj) (initial dfs) (Projection.disjoint bounds) trial =
      fallback :=
  Projection.disjoint_preserves empty fallback ord (reliable cov) (initial_ready g dfs)
    (ranges g b adj) ok trial

#print axioms stable
#print axioms coordinate_ok
#print axioms reliable
#print axioms certified
#print axioms preserves
end No.Separator.Forms.Quotient

namespace No.Separator.Forms.Quotient
open WordPool

-- A stale DFS value of zero first points outside the queue and then
-- to a node for the wrong wire. The second route is a reflection.
private def midpoint (k : UInt64) (other : Nat) : Input :=
  ⟨.empty,[.define ⟨.add,0,other,2⟩ false,.equal 0 1],
    fun i => if i = 2 then .literal [k,0,0,0] else .choice,fun n => some (n+1)⟩

private def exampleVisit (k : UInt64) (other n : Nat) :=
  let g := midpoint k other
  let b : InputBounds := fun i => if i = 2 then some ([k,0,0,0],[k,0,0,0]) else none
  coordinate g b (readers g) (initial (fun _ => 0)) 0 n

#guard (exampleVisit 6 1 26).toOption.isNone
#guard Id.run do
  let .ok ((_,c),0) := exampleVisit 6 1 27 | return false
  let some x := c.get 1 | return false
  return c.nodes.size == 2 && bounds c 0 == some (3,3) && x.label.root == 0 &&
    x.label.view.reflected && x.label.view.offset == 6
#guard Id.run do
  let .ok ((_,c),_) := exampleVisit 6 0 100 | return false
  return bounds c 0 == some (3,3)
#guard (exampleVisit 5 1 100).toOption.isNone
#guard (exampleVisit 5 0 100).toOption.isNone

-- Cached success costs a single read. No new class is published
-- when the first run runs out of credit.
#guard Id.run do
  let .ok ((_,c),_) := exampleVisit 6 1 100 | return false
  let g := midpoint 6 1
  let b : InputBounds := fun i => if i = 2 then some ([6,0,0,0],[6,0,0,0]) else none
  let .ok ((label,out),0) := coordinate g b (readers g) c 1 1 | return false
  return label.root == 0 && label.view.eval 3 == 3 && bounds out 0 == some (3,3) &&
    (coordinate g b (readers g) c 1 0).toOption.isNone

-- X+A = 2-Y and X+U = K-Y with A,U in [0,2]. The same
-- direct bounds and source graph pass through the full veto.
private def exampleProbe (k : UInt64) : Report :=
  let zero : Word := [0,0,0,0]
  let two : Word := [2,0,0,0]
  let rhs : Word := [k,0,0,0]
  let g : Input := ⟨.empty,
    [.define ⟨.add,0,2,4⟩ true,.define ⟨.sub,8,1,5⟩ true,.equal 4 5,
     .define ⟨.add,0,3,6⟩ true,.define ⟨.sub,9,1,7⟩ true,.equal 6 7,
     .between 10 8 2,.between 10 8 3],
    fun i => match i with
      | 4 => .result 0
      | 5 => .result 1
      | 6 => .result 3
      | 7 => .result 4
      | 8 => .literal two
      | 9 => .literal rhs
      | 10 => .literal zero
      | _ => .choice,
    fun n => some (2*n+1)⟩
  let b : InputBounds := fun i => match i with
    | 2 | 3 => some (zero,two)
    | 8 => some (two,two)
    | 9 => some (rhs,rhs)
    | 10 => some (zero,zero)
    | _ => none
  probe g (walk g b (readers g)) (initial (fun _ => 1)) (Projection.disjoint bounds) ⟨2,5,32⟩

#guard (exampleProbe 5).verdict == some true
#guard (exampleProbe 4).verdict == some false
end No.Separator.Forms.Quotient

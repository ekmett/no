import ComputedSupport
import LateChoice
import LateInverse
import Rectangle

/- A schedule uses equalities over the supplied original coordinates
   to recover a full row. A successful attempt may refute that row.
   A compatible zero coefficient can leave work for another equation.
   Unsupported arithmetic declines the whole attempt. -/
namespace No.LateChoice.Writers
open SignedText AnswerSupport.Components
open AnswerSupport (checkedValue checkedValue_eq checkedOperand checkedOperand_eq)

private abbrev Heap := Nat → Int

private def known (q : Query) (ids : List Nat) (i : Nat) :=
  (origin q i).all ids.contains

private def fetch (q : Query) (h : Heap) (i : Nat) : Int :=
  match q.args[i]? with
  | some a => a.value.getD (h a.origin)
  | none => 0

-- Read a single remaining source as the indeterminate. Pins and all
-- previously solved fields are constants. Any other read is unavailable.
private def field (q : Query) (ids : List Nat) (h : Heap) (i j : Nat) : Option SpanRows.Poly :=
  if origin q j == some i then some ⟨1,0,0⟩
  else if known q ids j then some (SpanRows.constant (fetch q h j)) else none

private def lower (q : Query) (ids : List Nat) (h : Heap) (i : Nat) :=
  SpanRows.lowerBy PolynomialFields.within (field q ids h i)

private structure Side where
  expr : Expr
  origins : List Nat
  affine : Bool

private def side (q : Query) (x : Expr) :=
  let origins := (reads x).filterMap (origin q)
  let affine := origins.head?.any fun i =>
    (lower q [] (fun _ => 0) i x).any fun p => p.y == 0 && p.x != 0
  Side.mk x origins affine

private abbrev Equation := Side × Side

-- One entry per original occurrence. Neither orientation nor sharing a
-- source across both sides can make the same writer count twice.
private def links (q : Query) : List Equation :=
  ((List.range q.atoms.size).filterMap fun i => oriented q ⟨i,false⟩).map
    fun ⟨l,r⟩ => (side q l,side q r)

-- A guard too large for polynomial projection is still an original
-- source obligation. Check both operands of every guard before deciding
-- the row, including any row ruled out by an earlier comparison.
private def observe (read : Nat → Int) (ok : Bool) (t : Atom) : Option Bool := do
  let x ← checkedOperand read t.lhs
  let y ← checkedOperand read t.rhs
  return ok && decide ((if t.less then x < y else x ≠ y) ↔ t.negated = false)

private theorem observed {a : Array Int} {read tests init out}
    (seen : ∀ t ∈ tests, ∀ i ∈ reads t.left ++ reads t.right, read i = a[i]?.getD 0)
    (done : List.foldlM (observe read) init tests = some out) :
    out = true ↔ init = true ∧ ∀ t ∈ tests, t.holds a := by
  induction tests generalizing init with
  | nil => cases done; simp
  | cons t ts ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨b,eval,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨x,left,after⟩ := Option.bind_eq_some_iff.mp eval
    obtain ⟨y,right,eq⟩ := Option.bind_eq_some_iff.mp after
    cases eq
    obtain ⟨now,later⟩ := List.forall_mem_cons.mp seen
    obtain ⟨l,r⟩ := List.forall_mem_append.mp now
    rw [ih later rest,List.forall_mem_cons]
    simp only [Bool.and_eq_true,decide_eq_true_eq,Atom.holds,Atom.left,Atom.right,
      checkedOperand_eq left l,checkedOperand_eq right r,
      and_assoc]

private def readable (q : Query) (ids : List Nat) (t : Atom) :=
  (ports q t).all ids.contains

private theorem readable_ok {q ids t} (ok : readable q ids t = true)
    (i) (mem : i ∈ reads t.left ++ reads t.right) : known q ids i = true := by
  rw [readable,ports_eq] at ok
  rw [known]
  cases hit : origin q i with
  | none => rfl
  | some j => exact List.all_eq_true.mp ok j (List.mem_filterMap.mpr ⟨i,mem,hit⟩)

-- No assignment changes between writers for one job. The first
-- compatible zero forces these guards, subsequent zeros share the
-- same result. A nonzero residual refutes a row without forcing them.
private def supplied (q : Query) (ids : List Nat) (h : Heap) : Thunk (Option Bool) :=
  Thunk.mk fun _ => (q.atoms.toList.filter (readable q ids)).foldlM (observe (fetch q h)) true

-- Only a compatible constant permits another attempt. A failed
-- arithmetic check or unsupported inversion cannot be retried.
inductive Stop where
  | compatible (remaining : Nat)
  | declined

abbrev Attempt := Except Stop

def requireSome {α} : Option α → Attempt α
  | some x => .ok x
  | none => .error .declined

theorem required {α} {x : Option α} {a} :
    requireSome x = .ok a ↔ x = some a := by cases x <;> simp [requireSome]

theorem bind_ok {α β} {f : Attempt α} {g : α → Attempt β} {b} :
    (f >>= g) = .ok b ↔ ∃ a, f = .ok a ∧ g a = .ok b := by
  cases f <;> simp [Bind.bind,Except.bind]

theorem finished_ok {α} {f : Attempt α} {x} :
    f.toOption = some x ↔ f = .ok x := by cases f <;> simp [Except.toOption]

private inductive Priority where
  | fixed
  | dependent
  | shared
  deriving BEq

private structure Link where
  origin : Nat
  equation : Equation
  priority : Priority

private def prepare (ids : List Nat) (e : Equation) : Option Link := do
  let l := e.1.origins.filter fun j => !(ids.contains j)
  let r := e.2.origins.filter fun j => !(ids.contains j)
  let i::is := l ++ r | none
  guard (is.all (· == i))
  let priority :=
    if !l.isEmpty && !r.isEmpty then Priority.shared
    else if (if l.isEmpty then e.2 else e.1).affine then .fixed else .dependent
  return ⟨i,e,priority⟩

-- Keep the established unilateral writers first in their original order.
private def candidates (es : List Equation) (ids : List Nat) :=
  let options := es.filterMap (prepare ids)
  options.filter (·.priority == .fixed) ++ options.filter (·.priority == .dependent) ++
    options.filter (·.priority == .shared)

private structure Job where
  known : List Nat
  first : Link
  more : List Link

-- An alternative writer must use only the same known inputs and
-- supply exactly the same original coordinate.
private def job (es : List Equation) (ids : List Nat) : Option Job := do
  let first::others := candidates es ids | none
  return ⟨ids,first,others.filter (·.origin == first.origin)⟩

private def schedule (q : Query) (es : List Equation) :
    Nat → List Nat → Option (List Job)
  | fuel,ids =>
    if (List.range q.args.size).all (known q ids) then some [] else
    match fuel with
    | 0 => none
    | k+1 => do
      let j ← job es ids
      return j :: (← schedule q es k (j.first.origin::ids))

-- Both original operands must lower within bounds before cancellation.
-- The difference itself costs one subtraction per coefficient.
private def difference (q : Query) (ids : List Nat) (h : Heap) (e : Link) : Option SpanRows.Poly := do
  let read := lower q ids h e.origin
  let l ← read e.equation.1.expr
  let r ← read e.equation.2.expr
  guard (l.y = r.y)
  return SpanRows.minus l r

private def divide (f : {t : Target // t.slope ≠ 0}) := f.val.invert 0

private def evaluate (q : Query) (ids : List Nat) (h : Heap)
    (checked : Thunk (Option Bool)) (fuel : Nat) (e : Link) : Attempt (Option Int) := do
  let p ← requireSome (difference q ids h e)
  if nz : p.x ≠ 0 then
    return divide ⟨⟨e.origin,p.x,p.bias⟩,nz⟩
  else if p.bias ≠ 0 then return none
  else
    let valid ← requireSome checked.get
    if valid then throw (.compatible fuel) else return none

private def offer (q : Query) (ids : List Nat) (h : Heap) (checked : Thunk (Option Bool)) :
    Nat → Link → List Link → Attempt (Nat × Option Int)
  | fuel,e,es =>
    match evaluate q ids h checked fuel e with
    | .ok x => .ok (fuel,x)
    | .error .declined => .error .declined
    | .error (.compatible _) =>
      match es with
      | [] => .error (.compatible fuel)
      | next::rest =>
        if fuel = 0 then .error .declined else offer q ids h checked (fuel-1) next rest

private def attempt (q : Query) (h : Heap) (fuel : Nat) (j : Job) :=
  offer q j.known h (supplied q j.known h) fuel j.first j.more

private def replay (q : Query) : Nat → Heap → List Job → Attempt (Nat × Option (List Int))
  | fuel,h,[] => .ok (fuel,some (Rectangle.display q.args.toList h))
  | fuel,h,j::es => do
    let (left,choice) ← attempt q h fuel j
    let some z := choice | return (left,none)
    let v ← requireSome (checkedValue z)
    replay q left (fun i => if i = j.first.origin then v else h i) es

private def Agrees (v : Array Int) (h : Heap) (ids : List Nat) :=
  ∀ i ∈ ids, h i = v[i]?.getD 0

variable {q : Query} {v : Array Int} {h : Heap} {ids : List Nat}

private theorem fetch_ok (stmt : Statement q v) (old : Agrees v h ids)
    {i : Nat} (ok : known q ids i = true) : fetch q h i = v[i]?.getD 0 := by
  cases hit : q.args[i]? with
  | none =>
    have absent : v[i]? = none := Array.getElem?_eq_none (stmt.1 ▸ Array.getElem?_eq_none_iff.mp hit)
    simp [fetch,hit,absent]
  | some a =>
    cases val : a.value with
    | some z => simp [fetch,hit,val,fixed_read stmt hit val]
    | none =>
      have live : origin q i = some a.origin := by
        rw [origin,hit,Option.bind_some]
        change (if a.value.isSome then none else some a.origin) = _
        simp [val]
      obtain ⟨_,read,root⟩ := read_original live stmt
      have mem : a.origin ∈ ids := by simpa [known,live] using ok
      simp [fetch,hit,val,old _ mem,read,root]

private theorem lower_ok {i e p} (stmt : Statement q v) (old : Agrees v h ids)
    (ok : lower q ids h i e = some p) :
    SpanCheck.eval p (v[i]?.getD 0) = e.eval v := by
  apply SpanRows.lowerBy_ok _ ok
  intro j z hit
  unfold field at hit
  split at hit
  · next root =>
    cases hit
    obtain ⟨_,atSlot,atRoot⟩ := read_original (beq_iff_eq.mp root) stmt
    simp [SpanCheck.eval,QuadraticBounds.term,atSlot,atRoot]
  split at hit
  · next ready =>
    cases hit
    rw [SpanRows.eval_constant,fetch_ok stmt old ready]
  · contradiction

private theorem consistent (stmt : Statement q v) (old : Agrees v h ids) :
    (supplied q ids h).get ≠ some false := by
  intro checked
  have valid := observed (a:=v) (tests:=q.atoms.toList.filter (readable q ids))
    (read:=fetch q h) (init:=true) (out:=false)
    (fun t mem i used =>
      fetch_ok stmt old (readable_ok (List.mem_filter.mp mem).2 i used)) checked
  exact Bool.noConfusion (valid.mpr ⟨rfl,fun t mem =>
    stmt.2.2 _ (Array.mem_toList_iff.mp (List.mem_filter.mp mem).1)⟩)

private theorem candidate {e es} (hit : e ∈ candidates es ids) :
    e ∈ es.filterMap (prepare ids) := by
  simp only [candidates,List.mem_append,List.mem_filter] at hit
  exact hit.elim (fun h => h.elim And.left And.left) And.left

private theorem prepared {e fuel result} (stmt : Statement q v) (old : Agrees v h ids)
    (scope : q.Scoped) (hit : e ∈ candidates (links q) ids)
    (done : evaluate q ids h (supplied q ids h) fuel e = .ok result) : result = some (v[e.origin]?.getD 0) := by
  obtain ⟨pair,mem,ready⟩ := List.mem_filterMap.mp (candidate hit)
  obtain ⟨⟨l,r⟩,present,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,_,eq⟩ := List.mem_filterMap.mp present
  obtain ⟨_,_,same⟩ := oriented_ok scope stmt eq
  simp only [prepare] at ready
  split at ready <;> try contradiction
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp ready
  cases found
  obtain ⟨p,checked,rest⟩ := bind_ok.mp done
  obtain ⟨a,le,checks⟩ := Option.bind_eq_some_iff.mp (required.mp checked)
  obtain ⟨b,ri,checks⟩ := Option.bind_eq_some_iff.mp checks
  obtain ⟨_,agree,signed⟩ := Option.bind_eq_some_iff.mp checks
  have deg : a.y = b.y := by simpa [guard] using agree
  cases signed
  have linear := (lower_ok stmt old le).trans (same.trans (lower_ok stmt old ri).symm)
  simp only [SpanCheck.eval,QuadraticBounds.term,deg] at linear
  split at rest
  · next nz =>
    cases rest
    rw [divide,Target.invert,ScaledObservation.quotient_iff nz]
    simp only [SpanRows.minus,Int.sub_mul]
    omega
  · next zero =>
    have sameRoot : a.x = b.x := by simpa [SpanRows.minus,Int.sub_eq_zero] using zero
    rw [sameRoot] at linear
    have fixed : (SpanRows.minus a b).bias = 0 := by simp only [SpanRows.minus]; omega
    rw [if_neg (fun ne => ne fixed)] at rest
    obtain ⟨flag,paid,closed⟩ := bind_ok.mp rest
    cases flag
    · exact False.elim (consistent stmt old (required.mp paid))
    · contradiction

-- A successful visit pays exactly the position of the selected writer.
private theorem located {q ids h checked fuel e es left result}
    (done : offer q ids h checked fuel e es = .ok (left,result)) :
    ∃ n f, left + n = fuel ∧ (e::es)[n]? = some f ∧ evaluate q ids h checked left f = .ok result := by
  induction es generalizing fuel e with
  | nil | cons a es ih =>
    rw [offer] at done
    split at done
    · next z found =>
      cases done
      exact ⟨0,e,rfl,rfl,found⟩
    · contradiction
    · first
      | contradiction
      | split at done
        · contradiction
        · obtain ⟨n,f,cost,pos,hit⟩ := ih done
          exact ⟨n+1,f,by omega,pos,hit⟩

private theorem offered {j fuel left result} (stmt : Statement q v) (old : Agrees v h ids)
    (scope : q.Scoped) (hit : job (links q) ids = some j)
    (done : attempt q h fuel j = .ok (left,result)) :
    result = some (v[j.first.origin]?.getD 0) := by
  unfold attempt at done
  obtain ⟨_,f,_,pos,found⟩ := located done
  have mem := List.mem_of_getElem? pos
  have choice : f ∈ candidates (links q) ids ∧ f.origin = j.first.origin ∧ j.known = ids := by
    unfold job at hit
    split at hit <;> try contradiction
    next e es eq =>
      cases hit
      rw [eq]
      rcases List.mem_cons.mp mem with rfl|other
      · exact ⟨List.mem_cons_self,rfl,rfl⟩
      · obtain ⟨inside,slot⟩ := List.mem_filter.mp other
        exact ⟨List.mem_cons_of_mem _ inside,beq_iff_eq.mp slot,rfl⟩
  rw [←choice.2.1]
  rw [choice.2.2] at found
  exact prepared stmt old scope choice.1 found

private theorem finished (stmt : Statement q v) (old : Agrees v h ids)
    (ok : (List.range q.args.size).all (known q ids) = true) :
    Rectangle.display q.args.toList h = v.toList := by
  apply List.ext_getElem
  · simpa [Rectangle.display] using stmt.1
  intro i a b
  have lt : i < q.args.size := by simpa [Rectangle.display] using a
  have eq := fetch_ok stmt old (List.all_eq_true.mp ok i (List.mem_range.mpr lt))
  have inside : i < v.size := stmt.1 ▸ lt
  simpa [Rectangle.display,fetch,lt,inside] using eq

-- Completion is forced by the seed digits. No satisfying row is lost
-- even if several orientations could have supplied the next field.
private theorem restored {fuel quota es result} (scope : q.Scoped) (stmt : Statement q v)
    (old : Agrees v h ids) (built : schedule q (links q) fuel ids = some es)
    (done : replay q quota h es = .ok result) : result.2 = some v.toList := by
  induction fuel generalizing ids h es quota with
  | zero =>
    rw [schedule] at built
    split at built
    · next ok =>
      cases built
      rw [replay,finished stmt old ok] at done
      cases done; rfl
    · contradiction
  | succ k ih =>
    rw [schedule] at built
    split at built
    · next ok =>
      cases built
      rw [replay,finished stmt old ok] at done
      cases done; rfl
    · obtain ⟨e,hit,step⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨tail,next,eq⟩ := Option.bind_eq_some_iff.mp step
      cases eq
      rw [replay] at done
      obtain ⟨⟨left,choice⟩,found,rest⟩ := bind_ok.mp done
      have slot : choice = _ := offered stmt old scope hit found
      simp only [slot] at rest
      obtain ⟨z,safe,go⟩ := bind_ok.mp rest
      refine ih (h:=fun i => if i = e.first.origin then z else h i) ?_ next go
      intro i mem
      dsimp only
      split
      · next same => exact same.symm ▸ (checkedValue_eq (required.mp safe)).symm
      · next diff => exact old _ ((List.mem_cons.mp mem).resolve_left diff)

-- A chosen field is fresh even when aliases or both sides mention it.
private theorem unwritten {es j} (issued : job es ids = some j) :
    j.first.origin ∉ ids := by
  unfold job at issued
  split at issued <;> try contradiction
  next first rest same =>
    cases issued
    have mem : first ∈ candidates es ids := by simp [same]
    obtain ⟨e,_,ready⟩ := List.mem_filterMap.mp (candidate mem)
    simp only [prepare] at ready
    split at ready <;> try contradiction
    next i is hit =>
      obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp ready
      cases made
      have used : i ∈ (e.1.origins.filter fun j => !(ids.contains j)) ++
          (e.2.origins.filter fun j => !(ids.contains j)) := by rw [hit]; exact List.mem_cons_self
      rcases List.mem_append.mp used with left|right
      · simpa using (List.mem_filter.mp left).2
      · simpa using (List.mem_filter.mp right).2

private theorem seeded {fuel quota es left row i}
    (built : schedule q (links q) fuel ids = some es)
    (done : replay q quota h es = .ok (left,some row))
    (live : Live q i) (mem : i ∈ ids) : row[i]? = some (h i) := by
  induction es generalizing ids fuel quota h with
  | nil =>
    cases done
    obtain ⟨a,slot,val⟩ := Option.bind_eq_some_iff.mp live
    change (if a.value.isSome then none else some a.origin) = some i at val
    cases pin : a.value <;> simp [pin] at val
    simp [Rectangle.display,slot,pin,val]
  | cons e es ih =>
    cases fuel
    · simp [schedule] at built
    rw [schedule] at built
    split at built
    · cases built
    obtain ⟨chosen,first,more⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨tail,later,eq⟩ := Option.bind_eq_some_iff.mp more
    simp only [Option.pure_def,Option.some.injEq,List.cons.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rw [replay] at done
    obtain ⟨⟨_,choice⟩,_,rest⟩ := bind_ok.mp done
    cases choice
    · cases rest
    obtain ⟨z,_,go⟩ := bind_ok.mp rest
    have diff : i ≠ chosen.first.origin := fun eq => unwritten first (eq ▸ mem)
    simpa [diff] using ih later go (List.mem_cons_of_mem _ mem)

local instance (args : Array Arg) (a : Array Int) : Decidable (Bindings args a) := by
  unfold Bindings
  infer_instance

private def trial (q : Query) (quota : Nat) (h : Heap) (es : List Job) :
    Attempt (Nat × Option (List Int)) := do
  let (left,raw) ← replay q quota h es
  let some row := raw | return (left,none)
  let a := row.toArray
  let ok ← requireSome (q.atoms.toList.foldlM (observe (fun i => a[i]?.getD 0)) true)
  return (left,if decide (q.args.size = a.size ∧ Bindings q.args a) && ok then some row else none)

private theorem trial_ok {quota es left result} (done : trial q quota h es = .ok (left,result)) :
    ∃ raw, replay q quota h es = .ok (left,raw) ∧
      result = raw.filter (fun row => decide (Statement q row.toArray)) := by
  obtain ⟨⟨fuel,raw⟩,run,rest⟩ := bind_ok.mp done
  cases raw with
  | none => cases rest; exact ⟨_,run,rfl⟩
  | some row =>
    obtain ⟨valid,hit,eq⟩ := bind_ok.mp rest
    cases eq
    refine ⟨_,run,?_⟩
    simp [observed (a:=row.toArray) (fun _ _ _ _ => rfl) (required.mp hit),Option.filter,Statement,and_assoc]

-- The next job, the next row, and a possible retry may use only
-- the unspent balance. No balance is available on a hard failure.
def Paid {α} (fuel : Nat) : Attempt (Nat × α) → Prop
  | .ok (left,_) | .error (.compatible left) => left ≤ fuel
  | .error .declined => True

private theorem paid_less {α} {a b : Nat} {r : Attempt (Nat × α)}
    (paid : Paid a r) (le : a ≤ b) : Paid b r := by
  cases r with
  | ok x => exact Nat.le_trans paid le
  | error e =>
    cases e
    · exact Nat.le_trans paid le
    · trivial

private theorem offer_paid (q ids h checked fuel e es) :
    Paid fuel (offer q ids h checked fuel e es) := by
  induction es generalizing e fuel with
  | nil | cons a es ih =>
    rw [offer]
    split
    · exact Nat.le_refl _
    · trivial
    · first
      | exact Nat.le_refl _
      | split
        · trivial
        · exact paid_less (ih _ _) (Nat.sub_le ..)

private theorem replay_paid (q fuel h es) : Paid fuel (replay q fuel h es) := by
  induction es generalizing h fuel with
  | nil => exact Nat.le_refl _
  | cons j es ih =>
    rw [replay]
    have paid : Paid fuel (attempt q h fuel j) := offer_paid ..
    cases got : attempt q h fuel j with
    | error stop =>
      rw [got] at paid
      cases stop <;> exact paid
    | ok p =>
      obtain ⟨left,choice⟩ := p
      rw [got] at paid
      cases choice with
      | none => exact paid
      | some x =>
        simp only [Bind.bind,Except.bind]
        cases value : checkedValue x with
        | none => trivial
        | some y => exact paid_less (ih _ _) paid

private theorem trial_paid (q fuel h es) : Paid fuel (trial q fuel h es) := by
  have paid := replay_paid q fuel h es
  unfold trial
  cases got : replay q fuel h es with
  | error stop =>
    rw [got] at paid
    cases stop <;> exact paid
  | ok p =>
    obtain ⟨left,row⟩ := p
    rw [got] at paid
    cases row with
    | none => exact paid
    | some r =>
      simp only [Bind.bind,Except.bind]
      cases obs : q.atoms.toList.foldlM (observe (fun i => r.toArray[i]?.getD 0)) true
      · trivial
      · exact paid

-- A compiled schedule is tied to its exact query and seed addresses.
-- Reusing it for every candidate does not repeat dependency discovery.
structure Program (q : Query) (ids : List Nat) where
  private jobs : List Job
  private scheduled : schedule q (links q) q.args.size ids = some jobs

def compile (q : Query) (ids : List Nat) : Option (Program q ids) :=
  match issued : schedule q (links q) q.args.size ids with
  | none => none
  | some es => some ⟨es,issued⟩

def Program.run (p : Program q ids) (fuel : Nat) (heap : Nat → Int) :=
  trial q fuel heap p.jobs

theorem Program.run_paid (p : Program q ids) (fuel heap) :
    Paid fuel (p.run fuel heap) := trial_paid ..

theorem Program.run_ok (p : Program q ids) {fuel left result} {heap : Nat → Int}
    (scope : q.Scoped) (ok : p.run fuel heap = .ok (left,result)) :
    (∀ row, result = some row → Statement q row.toArray) ∧
    ∀ v, Statement q v → (∀ i ∈ ids, heap i = v[i]?.getD 0) → result = some v.toList := by
  obtain ⟨raw,run,filtered⟩ := trial_ok ok
  constructor
  · intro row hit
    cases raw <;> simp [filtered,Option.filter] at hit
    grind
  · intro v stmt assigned
    have same : raw = some v.toList := restored scope stmt assigned p.scheduled run
    simp [filtered,same,Option.filter,stmt]

theorem Program.seed (p : Program q ids) {fuel left row i} {heap : Nat → Int}
    (live : Live q i) (mem : i ∈ ids) (ok : p.run fuel heap = .ok (left,some row)) :
    row[i]? = some (heap i) := by
  obtain ⟨raw,run,filtered⟩ := trial_ok ok
  cases raw <;> simp [Option.filter] at filtered
  rw [filtered.2]
  exact seeded p.scheduled run live mem

#print axioms Program.seed
#print axioms Program.run_paid
#print axioms Program.run_ok
end No.LateChoice.Writers

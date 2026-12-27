import ChoiceExact

/- Optional source-side search. Each connected component fixes a seed
   ordinal and propagates the equalities it implies. No step changes a
   selector domain or commits a decision to the public relation. -/
namespace No.ChoiceRelation
set_option autoImplicit false
open Std (TreeMap)

inductive Outcome (ns : List Nat) (ts : List Observation) where
  | found (js : List Nat) (ok : Valid ns ts js)
  | impossible (no : ∀ js, ¬Valid ns ts js)
  | unsupported
  | exhausted
  | failed

namespace Propagation
variable {ns js : List Nat} {ts : List Observation} {a b : Endpoint}

private def EqualAt (ns : List Nat) (ts : List Observation) (a b : Endpoint) :=
  ∀ js, Valid ns ts js → ∃ k, a.lookup js = some k ∧ b.lookup js = some k

private theorem EqualAt.symm (eq : EqualAt ns ts a b) : EqualAt ns ts b a := by
  intro js ok
  obtain ⟨k,h,l⟩ := eq js ok
  exact ⟨k,l,h⟩

private theorem readLabel {k : Nat} (h : a.lookup js = some k) :
    ∃ j, js[a.row]? = some j ∧ a.labels[j]? = some k := by
  simpa [Endpoint.lookup,Option.bind_eq_some_iff] using h

-- Arcs carry their own justification. A dead end can refute a seed
-- even if the graph builder has missed other constraints.
private structure Arc (ns : List Nat) (ts : List Observation) where
  src : Nat
  dst : Nat
  next : Nat → Option Nat
  force : ∀ js, Valid ns ts js → ∀ j, js[src]? = some j →
    ∃ k, next j = some k ∧ js[dst]? = some k

private def pin (eq : EqualAt ns ts a b) (c : Nat) (same : ∀ x ∈ a.labels, x = c) :
    Arc ns ts :=
  let labels := b.labels.toArray
  ⟨b.row,b.row,fun j => if labels[j]? = some c then some j else none,by
    intro js ok j pick
    obtain ⟨k,h,l⟩ := eq js ok
    obtain ⟨_,_,u⟩ := readLabel h
    obtain ⟨i,v,w⟩ := readLabel l
    cases Option.some.inj (pick.symm.trans v)
    cases same k (List.mem_of_getElem? u)
    exact ⟨j,by simp [labels,w],pick⟩⟩

private inductive Kind (xs : List Nat) where
  | constant (c : Nat) (same : ∀ x ∈ xs, x = c)
  | unique (inv : TreeMap Nat Nat) (back : ∀ i k : Nat, xs[i]? = some k → inv[k]? = some i)

private def classify (xs : List Nat) : Option (Kind xs) := do
  let c ← xs.head?
  if h : xs.all (· == c) then
    return .constant c (by simpa [List.all_eq_true] using h)
  let pairs := xs.zipIdx
  let inv := pairs.foldl (fun (m : TreeMap Nat Nat) p => m.insert p.1 p.2) ∅
  if h : pairs.all (fun p => inv[p.1]? == some p.2) then
    return .unique inv (fun i k hk =>
      beq_iff_eq.mp (List.all_eq_true.mp h (k,i) (List.mem_zipIdx_iff_getElem?.mpr hk)))
  none

private def link (eq : EqualAt ns ts a b) (inv : TreeMap Nat Nat)
    (back : ∀ i k : Nat, b.labels[i]? = some k → inv[k]? = some i) : Arc ns ts :=
  let labels := a.labels.toArray
  ⟨a.row,b.row,fun j => labels[j]?.bind (fun k => inv[k]?),by
    intro js ok j pick
    obtain ⟨k,h,l⟩ := eq js ok
    obtain ⟨i,u,v⟩ := readLabel h
    obtain ⟨q,w,x⟩ := readLabel l
    cases Option.some.inj (pick.symm.trans u)
    exact ⟨q,by simp [labels,v,back q k x],w⟩⟩

private abbrev Graph (ns : List Nat) (ts : List Observation) :=
  TreeMap Nat (List (Arc ns ts))

private def post (g : Graph ns ts) (e : Arc ns ts) :=
  g.insert e.src (e :: g[e.src]?.getD [])

private def graph (ns : List Nat) (ts : List Observation) : Option (Graph ns ts) :=
  ts.attach.foldlM (init := ∅) fun g ⟨t,mem⟩ => do
    have eq : EqualAt ns ts t.left t.right := fun _ ok => ok.2 t mem
    -- A constant side pins the opposite label, regardless of how many
    -- positions there carry that label. No inverse is needed for a pin.
    match classify t.left.labels, classify t.right.labels with
    | some (.constant c same),_ => return post g (pin eq c same)
    | _,some (.constant c same) => return post g (pin eq.symm c same)
    | some (.unique u hu),some (.unique v hv) =>
      return post (post g (link eq v hv)) (link eq.symm u hu)
    | _,_ => failure

-- Each trial is independent. In particular, an earlier component's
-- chosen values are never hypotheses in a later refutation.
private structure Fact (P : List Nat → Prop) where
  row : Nat
  digit : Nat
  holds : ∀ js, P js → js[row]? = some digit

private inductive Stop (P : List Nat → Prop) where
  | conflict (left : Nat) (no : ∀ js, ¬P js)
  | exhausted
  | failed

variable {P : List Nat → Prop}

private def follow (valid : ∀ js, P js → Valid ns ts js)
    (x : Fact P) (e : Arc ns ts) (left : Nat) : Except (Stop P) (Fact P) :=
  if same : x.row = e.src then
    match h : e.next x.digit with
    | none => .error (.conflict left (by
        intro js ok
        obtain ⟨_,hit,_⟩ := e.force js (valid js ok) _ (same ▸ x.holds js ok)
        rw [h] at hit
        contradiction))
    | some k => .ok ⟨e.dst,k,by
        intro js ok
        obtain ⟨j,hit,found⟩ := e.force js (valid js ok) _ (same ▸ x.holds js ok)
        cases Option.some.inj (h.symm.trans hit)
        exact found⟩
  else .error .failed

private inductive Job (ns : List Nat) (ts : List Observation) (P : List Nat → Prop) where
  | assign (x : Fact P)
  | visit (x : Fact P) (edges : List (Arc ns ts))

-- One unit per job, including reassignments from cycles and parallel
-- edges. Only a first assignment schedules the outgoing edges.
private def walk (g : Graph ns ts) (valid : ∀ js, P js → Valid ns ts js)
    (seen : TreeMap Nat (Fact P)) (todo : List (Job ns ts P)) (fuel : Nat) :
    Except (Stop P) (TreeMap Nat (Fact P) × Nat) :=
  match todo,fuel with
  | [],n => .ok (seen,n)
  | _::_,0 => .error .exhausted
  | .assign x::jobs,n+1 =>
    match seen[x.row]? with
    | none =>
      walk g valid (seen.insert x.row x) (.visit x (g[x.row]?.getD []) :: jobs) n
    | some y =>
      if same : x.row = y.row then
        if h : x.digit = y.digit then walk g valid seen jobs n
        else .error (.conflict n (fun js ok => h (Option.some.inj
          ((x.holds js ok).symm.trans (same.symm ▸ y.holds js ok)))))
      else .error .failed
  | .visit _ []::jobs,n+1 => walk g valid seen jobs n
  | .visit x (e::es)::jobs,n+1 =>
    match follow valid x e n with
    | .error stop => .error stop
    | .ok y => walk g valid seen (.assign y :: .visit x es :: jobs) n

private theorem options (ok : ChoiceTape.Within ns js) {row width : Nat}
    (atRow : ns[row]? = some width) : ∃ j ∈ List.range width, js[row]? = some j := by
  induction ok generalizing row with
  | nil => contradiction
  | cons lt _ ih =>
    cases row
    · cases atRow
      exact ⟨_,List.mem_range.mpr lt,rfl⟩
    · exact ih atRow

private abbrev Picks := TreeMap Nat Nat

private def component (g : Graph ns ts) (done : Picks) (row : Nat) (fuel : Nat)
    (digits : List Nat)
    (cover : ∀ js, Valid ns ts js → ∃ j ∈ digits, js[row]? = some j) :
    Except (Stop (Valid ns ts)) (Picks × Nat) :=
  match digits with
  | [] => .error (.conflict fuel (by
      intro js ok
      obtain ⟨_,mem,_⟩ := cover js ok
      contradiction))
  | j::rest =>
    let start : Fact (fun js => Valid ns ts js ∧ js[row]? = some j) := ⟨row,j,fun _ h => h.2⟩
    match walk g (fun _ ok => ok.1) ∅ [.assign start] fuel with
    | .error .exhausted => .error .exhausted
    | .error .failed => .error .failed
    | .error (.conflict left no) =>
      component g done row left rest (by
        intro js ok
        obtain ⟨k,mem,hit⟩ := cover js ok
        rcases List.mem_cons.mp mem with rfl|mem
        · exact False.elim (no js ⟨ok,hit⟩)
        exact ⟨k,mem,hit⟩)
    | .ok (seen,left) =>
      .ok (seen.toList.foldl (fun acc p => acc.insert p.1 p.2.digit) done,left)

-- The narrowest row starts each component. With seed width d, each
-- row is expanded at most d times and each outgoing arc is visited
-- at most d times. Charge d to that row's width and d per arc to its
-- source label list, counted separately for every observation.
private def search (g : Graph ns ts) (fuel : Nat) :
    Except (Stop (Valid ns ts)) (Picks × Nat) :=
  let roots := ns.zipIdx.attach.mergeSort (fun x y => x.val.1 ≤ y.val.1)
  roots.foldlM (init := (∅,fuel)) fun state root =>
    let (done,left) := state
    let row := root.val.2
    if done.contains row then .ok state
    else component g done row left (List.range root.val.1)
      (fun _ ok => options ok.1 (List.mem_zipIdx_iff_getElem?.mp root.property))

def checked (ns : List Nat) (ts : List Observation) (js : List Nat) : Outcome ns ts :=
  let picks := js.toArray
  if ok : inRange ns js && ts.all (agrees picks) then
    .found js (by simpa [Valid,picks,List.all_eq_true,range_iff,agrees_iff] using ok)
  else .failed

private def finish (ns : List Nat) (ts : List Observation) (done : Picks) : Outcome ns ts :=
  match (List.range ns.length).mapM (fun i => done[i]?) with
  | none => .failed
  | some js => checked ns ts js

end Propagation
open Propagation

-- Preflight bounds source sizes before any graph allocation. Reserve row
-- visits for ordering, commits and reassembly, the seed ranges, and
-- observation visits for indexing and replay. Each label occurrence
-- pays for the constant scan, zip, inverse insert, inverse check, array
-- conversion and replay. Search debits the remaining fuel per job,
-- carrying the balance through every failed trial.
def solveWith (ns : List Nat) (ts : List Observation) (fuel : Nat)
    (fallback : Nat → Outcome ns ts) : Outcome ns ts :=
  if preflight ns ts then
    let work := 3 * ns.length + ns.sum + 2 * ts.length + 6 * budget ns ts
    if work ≤ fuel then
      match graph ns ts with
      | none => fallback (fuel - work)
      | some g =>
        match search g (fuel - work) with
        | .error (.conflict _ no) => .impossible no
        | .error .failed => .failed
        | .error .exhausted => .exhausted
        | .ok (done,_) => finish ns ts done
    else .exhausted
  else .unsupported

def solve (ns : List Nat) (ts : List Observation) (fuel : Nat := 1000000) : Outcome ns ts :=
  solveWith ns ts fuel fun _ => .unsupported

#print axioms solve
end No.ChoiceRelation

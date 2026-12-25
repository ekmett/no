import MixedReplay
import EventText

/- The input graph is the NO-LF-1 declaration prefix produced by visiting
   every opaque constant in the checked frozen group in declaration order.
   Compare de Bruijn slots against schedule levels, including premise gaps.
   The separate member lines come from the checked descent annotations. -/
namespace No.Coverage.Schedule.Source
open Data
open Kernel (Grade)

abbrev Rows := List String

structure Entry where
  label : String
  slot : Nat
  ty : Nat

private def constant (r : String × Nat) : Option Entry := do
  let ["const",label,ty] := r.1.splitOn " " | failure
  let t ← EventText.number ty
  guard (t < r.2 ∧ r.1 = s!"const {label} {t}")
  return ⟨label,r.2,t⟩

def entries (g : Rows) := g.zipIdx.filterMap constant

theorem declared {g e} (hit : e ∈ entries g) :
    e.ty < e.slot ∧ g[e.slot]? = some s!"const {e.label} {e.ty}" := by
  obtain ⟨⟨row,i⟩,found,eq⟩ := List.mem_filterMap.mp hit
  have addr := List.mk_mem_zipIdx_iff_getElem?.mp found
  unfold constant at eq
  split at eq <;> try contradiction
  simp [guard,Option.bind_eq_some_iff] at eq
  obtain ⟨_,_,⟨lt,rfl⟩,rfl⟩ := eq
  exact ⟨lt,addr⟩

def named (g : Rows) (label : String) := (entries g).find? (·.label == label)

private def address (g : Rows) (row : String) : Option Nat := do
  let i := g.idxOf row
  guard (g[i]? = some row)
  return i

-- All these are lookups in the same graph. No LF elaboration or
-- reduction is performed by the link checker.
private def application (g : Rows) (f x : Nat) : Option Nat := do
  let a ← address g s!"app {f} {x}"
  guard (f < a ∧ x < a)
  return a

def patternAt (g : Rows) (names : List String) (depth : Nat) : P → Option Nat
  | .var j => do
    guard (j < depth)
    address g s!"var {depth - 1 - j}"
  | .symbol k => do
    guard (k % 2 = 0)
    return (← named g (← names[k/2]?)).slot
  | .app f x => do application g (← patternAt g names depth f) (← patternAt g names depth x)

inductive Subject where
  | universe
  | pattern (p : P)
  | claim (family : String) (xs : Row) (answer : P)

def resolve (g : Rows) (names : List String) (depth : Nat) : Subject → Option Nat
  | .universe => address g "type"
  | .pattern p => patternAt g names depth p
  | .claim family xs y => do
    let head ← named g family
    (xs ++ [y]).foldlM (fun a x => do application g a (← patternAt g names depth x)) head.slot

-- Each label is resolved to its original constant row. Every reference
-- in an application points back to an earlier row of the same graph.
def Constant (g : Rows) (name : String) (i : Nat) :=
  ∃ t, t < i ∧ g[i]? = some s!"const {name} {t}"

theorem named_ok {g label e} (hit : named g label = some e) :
    e.ty < e.slot ∧ g[e.slot]? = some s!"const {label} {e.ty}" := by
  unfold named at hit
  have name : e.label = label := by simpa using List.find?_some hit
  rw [← name]
  exact declared (List.mem_of_find?_eq_some hit)

private theorem address_ok {g row i} (ok : address g row = some i) :
    g[i]? = some row := by
  simp [address,Option.bind_eq_some_iff,guard] at ok
  exact ok.2 ▸ ok.1

def Edge (g : Rows) (i f x : Nat) :=
  f < i ∧ x < i ∧ g[i]? = some s!"app {f} {x}"

theorem app_ok {g f x i} (ok : application g f x = some i) : Edge g i f x := by
  simp [application,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨h,l,r⟩ := ok
  exact ⟨l,r,address_ok h⟩

inductive Pattern (g : Rows) (ns : List String) (n : Nat) : P → Nat → Prop where
  | var : j < n → g[i]? = some s!"var {n-1-j}" → Pattern g ns n (.var j) i
  | atom : k % 2 = 0 → ns[k/2]? = some label → Constant g label i →
      Pattern g ns n (.symbol k) i
  | app : Pattern g ns n f j → Pattern g ns n x k → Edge g i j k →
      Pattern g ns n (.app f x) i

theorem pattern_ok {g ns depth p i} (ok : patternAt g ns depth p = some i) :
    Pattern g ns depth p i := by
  induction p generalizing i with
  | var j =>
    simp [patternAt,guard,Option.bind_eq_some_iff] at ok
    exact .var ok.1 (address_ok ok.2)
  | symbol k =>
    simp [patternAt,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨even,label,atName,e,hit,rfl⟩ := ok
    exact .atom even atName ⟨_,named_ok hit⟩
  | app f x ih jh =>
    simp [patternAt,Option.bind_eq_some_iff] at ok
    obtain ⟨_,left,_,right,endAt⟩ := ok
    exact .app (ih left) (jh right) (app_ok endAt)

inductive Spine (g : Rows) (ns : List String) (n : Nat) : Nat → Row → Nat → Prop where
  | nil : Spine g ns n i [] i
  | cons : Pattern g ns n x a → Edge g j i a → Spine g ns n j xs k →
      Spine g ns n i (x::xs) k

inductive Seen (g : Rows) (ns : List String) (n : Nat) : Subject → Nat → Prop where
  | kind : g[i]? = some "type" → Seen g ns n .universe i
  | term : Pattern g ns n p i → Seen g ns n (.pattern p) i
  | claim : Constant g label i → Spine g ns n i (xs ++ [y]) j →
      Seen g ns n (.claim label xs y) j

theorem resolved {g ns n s i} (ok : resolve g ns n s = some i) : Seen g ns n s i := by
  cases s with
  | «universe» => exact .kind (address_ok ok)
  | pattern p => exact .term (pattern_ok ok)
  | claim family xs y =>
    rw [resolve] at ok
    obtain ⟨entry,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
    refine .claim ⟨_,named_ok hit⟩ ?_
    generalize xs ++ [y] = args at rest ⊢
    generalize entry.slot = here at rest ⊢
    induction args generalizing here with
    | nil => cases rest; exact .nil
    | cons x xs ih =>
      simp [List.foldlM_cons,Option.bind_eq_some_iff] at rest
      obtain ⟨_,⟨_,term,edge⟩,tail⟩ := rest
      exact .cons (pattern_ok term) (app_ok edge) (ih _ tail)

-- The schedule retains named versus anonymous products on rules. On
-- object and family telescopes it retains the grade and visibility.
inductive Binder where
  | hidden | named | premise | visible

def Binder.accepts : Binder → String → Bool
  | .hidden, s => s == "implicit"
  | .named, s => s == "pi"
  | .premise, s => s == "arrow"
  | .visible, s => s == "pi" || s == "arrow"

structure Field where
  binder : Binder
  grade : Grade
  domain : Subject

def quantity : Grade → String
  | .zero => "0"
  | .one => "1"
  | .many => "w"

-- The body always follows the checked declaration's actual child edge.
-- Reconstruct the full product row, including the domain address.
def walk (g : Rows) (ns : List String) (target : Subject) :
    Nat → Nat → List Field → Bool
  | n,t,[] => resolve g ns n target == some t
  | n,t,b :: bs => (do
    let dom ← resolve g ns n b.domain
    let row ← g[t]?
    let [tag,_,_,body] := row.splitOn " " | failure
    let next ← EventText.number body
    guard (b.binder.accepts tag ∧ dom < t ∧ next < t ∧
      row = s!"{tag} {quantity b.grade} {dom} {next}")
    return next).any fun next => walk g ns target (n+1) next bs

inductive Reads (g : Rows) (ns : List String) (target : Subject) :
    Nat → Nat → List Field → Prop where
  | done : Seen g ns n target t → Reads g ns target n t []
  | step {b : Field} {n t tag dom next bs} :
      Seen g ns n b.domain dom → b.binder.accepts tag →
      dom < t → next < t →
      g[t]? = some s!"{tag} {quantity b.grade} {dom} {next}" →
      Reads g ns target (n+1) next bs → Reads g ns target n t (b::bs)

theorem walked {g ns target n t bs} (ok : walk g ns target n t bs) :
    Reads g ns target n t bs := by
  induction bs generalizing n t with
  | nil => exact .done (resolved (by simpa [walk] using ok))
  | cons b bs ih =>
    rw [walk,Option.any_eq_true] at ok
    obtain ⟨tail,edge,rest⟩ := ok
    obtain ⟨dom,hit,edge⟩ := Option.bind_eq_some_iff.mp edge
    obtain ⟨row,found,edge⟩ := Option.bind_eq_some_iff.mp edge
    split at edge <;> try contradiction
    simp [guard,Option.bind_eq_some_iff] at edge
    obtain ⟨_,tag,lt,prev,rfl⟩ := edge
    exact .step (resolved hit) tag lt prev found (ih rest)

-- Each scheduled level names an actual product row in the checked
-- declaration, with no collapse of gaps left by earlier premises.
def At (g : Rows) (ns : List String) (n : Nat) (b : Field) :=
  ∃ i tag dom next, Seen g ns n b.domain dom ∧ b.binder.accepts tag ∧
    dom < i ∧ next < i ∧ g[i]? = some s!"{tag} {quantity b.grade} {dom} {next}"

theorem Reads.slot {g ns target n t bs} (ok : Reads g ns target n t bs)
    {i : Nat} {b} (hit : bs[i]? = some b) : At g ns (n+i) b := by
  induction ok generalizing i with
  | done => contradiction
  | step dom tag l r row _ ih =>
    cases i with
    | zero =>
      cases hit
      exact ⟨_,_,_,_,dom,tag,l,r,row⟩
    | succ i =>
      rw [← Nat.add_assoc, Nat.add_right_comm]
      exact ih hit

def Found (g : Rows) (ns : List String) (label : String) (fields : List Field)
    (target : Subject) :=
  ∃ i t, named g label = some ⟨label,i,t⟩ ∧ t < i ∧
    g[i]? = some s!"const {label} {t}" ∧ Reads g ns target 0 t fields

private def agrees (g : Rows) (ns : List String) (label : String) (fields : List Field)
    (target : Subject) :=
  (named g label).any fun decl => walk g ns target 0 decl.ty fields

private theorem found {g ns label fields target} (ok : agrees g ns label fields target) :
    Found g ns label fields target := by
  rw [agrees,Option.any_eq_true] at ok
  obtain ⟨e,hit,body⟩ := ok
  obtain ⟨lt,atSlot⟩ := named_ok hit
  have name : e.label = label := by simpa using List.find?_some hit
  exact ⟨_,_,by simpa only [← name] using hit,lt,atSlot,walked body⟩

def parameter (p : Parameter) : Field :=
  ⟨if p.hidden then .hidden else .visible,p.grade,.pattern p.domain⟩

def relation (d : Checked) (q : OrderedPlan) : List Field :=
  let t := d.family q.family
  t.params.map parameter ++ [⟨.visible,.many,.pattern t.result⟩]

def field (d : Checked) (r : Clause) : Slot × Nat → Option Field
  | (.param hidden,i) => do
    return ⟨if hidden then .hidden else .named,.zero,.pattern (← d.bindings r i)⟩
  | (.premise family xs y,_) => some ⟨.premise,.many,.claim family xs y⟩

def clause (d : Checked) (r : Clause) := r.slots.zipIdx.mapM (field d r)

def Rule (g : Rows) (d : Checked) (q : OrderedPlan) (r : Clause) :=
  ∃ fs, clause d r = some fs ∧ Found g d.names r.name fs (.claim q.family r.inputs r.result)

private theorem mapped {α β} {xs : List α} {ys : List β} {f : α → Option β}
    (ok : xs.mapM f = some ys) {i : Nat} {a} (hit : xs[i]? = some a) :
    ∃ b, f a = some b ∧ ys[i]? = some b := by
  induction xs generalizing i ys with
  | nil => contradiction
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨b,h,bs,more,rfl⟩ := ok
    cases i with
    | zero => cases hit; exact ⟨_,h,rfl⟩
    | succ i => exact ih more hit

theorem Rule.slot {g d q r} (linked : Rule g d q r)
    {i : Nat} {s} (hit : r.slots[i]? = some s) :
    ∃ b, field d r (s,i) = some b ∧ At g d.names i b := by
  obtain ⟨fs,read,_,_,_,_,_,body⟩ := linked
  obtain ⟨b,expected,actual⟩ := mapped read
    (show r.slots.zipIdx[i]? = some (s,i) by simp [hit])
  exact ⟨b,expected,by simpa using body.slot actual⟩

def labels (g : Rows) := (entries g).map Entry.label
def order (g : Rows) (names : List String) := (labels g).filter names.contains
def ruleNames (q : OrderedPlan) := q.clauses.map Clause.name

def memberLine (q : OrderedPlan) :=
  String.intercalate " " ("member" :: q.family :: q.positions.map toString)

def annotations (d : Checked) := d.group.root :: d.group.members.map memberLine

def member (g : Rows) (d : Checked) (q : OrderedPlan) :=
  order g (ruleNames q) == ruleNames q &&
    agrees g d.names q.family (relation d q) .universe &&
    q.clauses.all fun r => (clause d r).any fun fs =>
      agrees g d.names r.name fs (.claim q.family r.inputs r.result)

structure Member (g : Rows) (d : Checked) (q : OrderedPlan) : Prop where
  ordered : order g (ruleNames q) = ruleNames q
  family : Found g d.names q.family (relation d q) .universe
  rules : ∀ r ∈ q.clauses, Rule g d q r

theorem Member.rule {g d q} (linked : Member g d q)
    {i : Nat} {r} (hit : q.clauses[i]? = some r) :
    (order g (ruleNames q))[i]? = some r.name ∧ Rule g d q r := by
  rw [linked.ordered,ruleNames,List.getElem?_map,hit]
  exact ⟨rfl,linked.rules r (List.mem_of_getElem? hit)⟩

private theorem member_ok {g d q} (ok : member g d q) : Member g d q := by
  simp only [member,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Option.any_eq_true] at ok
  refine ⟨ok.1.1,found ok.1.2,?_⟩
  intro r hr
  obtain ⟨fs,read,binds⟩ := ok.2 r hr
  exact ⟨fs,read,found binds⟩

-- The schedule dictionary is numbered independently of graph addresses.
-- Constructor order is local to the declared sort. A constructor for
-- another sort may be interleaved in the source.
def labelAt (d : Checked) (k : Nat) : Option String := do
  guard (k % 2 = 0)
  d.names[k/2]?

def constructors (d : Checked) (sort : Nat) :=
  d.sig.filter fun e => head e.2.result == some sort

def ordered (g : Rows) (d : Checked) (ks : List Nat) :=
  (ks.mapM (labelAt d)).any fun names => order g names == names

def objects (g : Rows) (d : Checked) :=
  ordered g d (d.sorts.map Prod.fst) &&
  (d.sorts.all fun (k,ps) =>
    ordered g d ((constructors d k).map Prod.fst) &&
    (labelAt d k).any fun label => agrees g d.names label (ps.map parameter) .universe) &&
  d.sig.all fun (k,t) =>
    (labelAt d k).any fun label =>
      agrees g d.names label (t.params.map parameter) (.pattern t.result)

def Ordered (g : Rows) (d : Checked) (ks : List Nat) :=
  ∃ names, ks.mapM (labelAt d) = some names ∧ order g names = names

structure Objects (g : Rows) (d : Checked) : Prop where
  order : Ordered g d (d.sorts.map Prod.fst)
  sorts : ∀ k ps, (k,ps) ∈ d.sorts →
    Ordered g d ((constructors d k).map Prod.fst) ∧
    ∃ label, labelAt d k = some label ∧ Found g d.names label (ps.map parameter) .universe
  constructors : ∀ k t, (k,t) ∈ d.sig →
    ∃ label, labelAt d k = some label ∧
      Found g d.names label (t.params.map parameter) (.pattern t.result)

private theorem objects_ok {g d} (ok : objects g d) : Objects g d := by
  simp only [objects,ordered,Bool.and_eq_true,List.all_eq_true,Option.any_eq_true,
    beq_iff_eq] at ok
  refine ⟨ok.1.1,?_,?_⟩
  · intro k ps mem
    obtain ⟨prior,label,hit,read⟩ := ok.1.2 _ mem
    exact ⟨prior,label,hit,found read⟩
  · intro k t mem
    obtain ⟨label,hit,read⟩ := ok.2 _ mem
    exact ⟨label,hit,found read⟩

def families (d : Checked) := d.group.members.map (·.family)
def required (d : Checked) := d.names ++ families d ++ d.group.members.flatMap ruleNames

def link (metadata : List String) (g : Rows) (d : Checked) :=
  metadata == annotations d &&
  decide ((labels g).Nodup ∧ (labels g).Perm (required d)) &&
  order g (families d) == families d &&
  (objects g d && d.group.members.all (member g d))

structure Aligned (metadata : List String) (g : Rows) (d : Checked) : Prop where
  positions : metadata = annotations d
  unique : (labels g).Nodup
  complete : (labels g).Perm (required d)
  ordered : order g (families d) = families d
  signature : Objects g d
  members : ∀ q ∈ d.group.members, Member g d q

theorem aligned {metadata g d} (ok : link metadata g d) : Aligned metadata g d := by
  simp only [link,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2.1,ok.1.1.2.2,ok.1.2,objects_ok ok.2.1,fun q h => member_ok (ok.2.2 q h)⟩

def check (metadata : List String) (graph plan : String) : Option Checked := do
  let d ← Data.check plan
  let g ← EventText.tableBody "NO-LF-1" graph 1048576
  guard (link metadata g d)
  return d

theorem checked {metadata graph plan d} (ok : check metadata graph plan = some d) :
    Data.check plan = some d ∧ Valid d ∧
      ∃ g, EventText.tableBody "NO-LF-1" graph 1048576 = some g ∧ Aligned metadata g d := by
  simp [check,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨_,parse,g,read,good,rfl⟩ := ok
  exact ⟨parse,Data.checked parse,g,read,aligned good⟩

-- The selected clause really occurs in the checked declaration order.
-- Its entire telescope belongs to that same source, even the premises
-- that did not contribute an input to the initial match.
theorem first {metadata graph plan d q xs} (ok : check metadata graph plan = some d)
    (inside : q ∈ d.group.members)
    (inputs : arguments d.sig (d.family q.family).params xs) :
    ∃ g, ∃ i : Nat, ∃ r : Clause, ∃ args, EventText.tableBody "NO-LF-1" graph 1048576 = some g ∧
      q.clauses[i]? = some r ∧ (order g (ruleNames q))[i]? = some r.name ∧
      Rule g d q r ∧ Fold.select xs q.clauses = some (r,args) ∧ Fold.First xs q.clauses r := by
  obtain ⟨_,valid,g,read,linked⟩ := checked ok
  obtain ⟨r,args,picked,priority,member,_⟩ := valid.first inside inputs
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨index,bound⟩ := (linked.members q inside).rule hit
  exact ⟨g,i,r,args,read,hit,index,bound,picked,priority⟩

theorem outcome {metadata graph plan d words xs args} (ok : check metadata graph plan = some d)
    (ready : prepare d words = some (xs,args)) :
    (∃ text, attempt plan words = .ok text ∧ Printed d words text) ∨
      ∃ short, attempt plan words = .error (.exhausted short) :=
  Data.outcome (checked ok).1 ready

def certificate (metadata : List String) (graph plan : String) (words : List String) := do
  let d ← check metadata graph plan
  issue d words

theorem certified {metadata graph plan words text}
    (ok : certificate metadata graph plan words = some text) :
    ∃ d g, Data.check plan = some d ∧ Valid d ∧
      EventText.tableBody "NO-LF-1" graph 1048576 = some g ∧
      Aligned metadata g d ∧ Printed d words text := by
  simp only [certificate,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,linked,result⟩ := ok
  obtain ⟨parse,valid,g,read,source⟩ := checked linked
  exact ⟨d,g,parse,valid,read,source,issued valid result⟩

#print axioms declared
#print axioms resolved
#print axioms Rule.slot
#print axioms Member.rule
#print axioms checked
#print axioms first
#print axioms outcome
#print axioms certified

end No.Coverage.Schedule.Source

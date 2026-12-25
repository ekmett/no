import MixedClause
import MixedDomains
import ScheduleGround

/- One constructor table supplies every member of a first-order schedule.
   Each binder retains the visibility and type of its source declaration.
   The ordinary matrix and descent witnesses stay in the schedule itself. -/
namespace No.Coverage.Schedule.Data

structure Checked where
  group : Group
  names : List String
  sig : Signature
  family : String → Telescope
  bindings : Clause → Env
  unique : names.Nodup
  labels : ∀ k t, sig.lookup k = some t → k % 2 = 0 ∧ ∃ name, names[k/2]? = some name

def hasTable (text : String) : Bool :=
  text.utf8ByteSize ≤ 1048576 && (text.trim.splitOn "\n")[2]? == some "signature"

structure Valid (d : Checked) : Prop where
  covered : ∀ q ∈ d.group.members, d.group.covered q = true
  patterns : clauses d.sig d.family d.bindings d.group = true
  profiles : ∀ q ∈ d.group.members, q.world = [] ∧ shapes q.toPlan = true ∧
    matchesInputs d.sig (d.family q.family).params q.toPlan = true

theorem Valid.coverage {d : Checked} (ok : Valid d) {q} (member : q ∈ d.group.members) :
    CoverageAt d.group.dispatch q.toPlan :=
  Group.coverage ok.covered member

theorem Valid.ordered {d : Checked} (ok : Valid d) : d.group.ordered = true :=
  Group.ordered_of_coverage ok.covered

private structure Table where
  sorts : List (Nat × List Parameter) := []
  constructors : Signature := []
  relations : List (String × Telescope) := []
  rules : List (String × List (Nat × Parameter)) := []

private def binding (line : String) : Option (Nat × Parameter) := do
  let "bind"::index::q::role::words := line.splitOn " " | failure
  let hidden ← match role with
    | "implicit" => some true
    | "visible" => some false
    | _ => none
  let i ← number index
  let [a] ← readTerms words | failure
  guard (inScope i a)
  return (i,⟨← grade q,hidden,a⟩)

-- A clause's erased arguments keep their original levels across the
-- proof positions. The other telescopes have no omitted arguments.
private def readTable (lines : List String) : Option Table := do
  let mut db : Table := {}
  for entry in lines.splitBy (fun _ r => r.startsWith "bind ") do
    let header :: tail := entry | failure
    guard (tail.length ≤ 256)
    let fields ← tail.mapM binding
    let tags := header.splitOn " "
    if let ["rule",name] := tags then
      db := {db with rules := (name,fields)::db.rules}
    else
      guard (fields.zipIdx.all fun (b,i) => b.1 == i)
      let ps := fields.map Prod.snd
      match tags with
      | ["sort",id] =>
        let [.symbol k] ← readTerms [id] | failure
        db := {db with sorts := (k,ps)::db.sorts}
      | "constructor" :: terms =>
        let [.symbol k,t] ← readTerms terms | failure
        db := {db with constructors := (k,⟨ps,t⟩)::db.constructors}
      | "relation" :: name :: terms =>
        let [t] ← readTerms terms | failure
        db := {db with relations := (name,⟨ps,t⟩)::db.relations}
      | _ => failure
  return ⟨db.sorts.reverse,db.constructors.reverse,db.relations.reverse,db.rules.reverse⟩

-- Only the named members are callable. An absent declaration has a
-- deliberately out-of-scope result and cannot pass the application check.
private def Table.family (db : Table) (f : String) :=
  (db.relations.lookup f).getD ⟨[],.var 0⟩

private def Table.bindings (db : Table) (r : Clause) : Env :=
  let params := (db.rules.lookup r.name).getD []
  fun i => (params.lookup i).map Parameter.domain

private def rule (db : Table) (r : Clause) :=
  let slots := r.slots.zipIdx.filterMap fun (b,i) => match b with
    | .param h => some (i,h)
    | .premise .. => none
  (db.rules.lookup r.name).any fun ps =>
    ps.map (fun p => (p.1,p.2.hidden)) == slots &&
    ps.all fun (_,p) => decide (p.grade = .zero) &&
      domain db.sorts db.constructors (db.bindings r) p.domain

private def declarations (g : Group) (names : List String) (db : Table) :=
  db.relations.map Prod.fst == g.members.map (·.family) &&
  db.rules.map Prod.fst == g.members.flatMap (fun p => p.clauses.map Clause.name) &&
  g.members.all fun q =>
    let profile := db.family q.family
    q.names == names && decide (q.output = profile.result) &&
      wellFormed db.sorts db.constructors profile &&
      matchesOutput db.constructors q.toPlan && q.clauses.all (rule db)

private def attach (g : Group) (lines : List String) : Option Checked := do
  let q ← g.members.head?
  let db ← readTable lines
  guard (declarations g q.names db)
  if unique : q.names.Nodup then
    if valid : registry q.names db.sorts db.constructors then
      return ⟨g,q.names,db.constructors,db.family,db.bindings,unique,labels valid⟩
    else failure
  else failure

private def accepted (d : Checked) :=
  d.group.members.all d.group.covered &&
  clauses d.sig d.family d.bindings d.group &&
  d.group.members.all fun q => q.world.isEmpty && shapes q.toPlan &&
    matchesInputs d.sig (d.family q.family).params q.toPlan

def check (text : String) : Option Checked := do
  let g ← Ground.readSchedule text
  let (decls,_) ← splitSignature ((text.trim.splitOn "\n").drop 2)
  let d ← attach g decls
  guard (accepted d)
  return d

-- The generalized interpreter uses exactly the schedule that passed
-- the ordinary parser, with the same dictionary and result per member.
private theorem attached {g lines d} (ok : attach g lines = some d) :
    d.group = g ∧ ∀ q ∈ d.group.members,
      q.names = d.names ∧ q.output = (d.family q.family).result ∧ matchesOutput d.sig q.toPlan := by
  unfold attach at ok
  obtain ⟨q,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨db,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,pass,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  split at rest <;> try contradiction
  cases rest
  have same : declarations g q.names db = true := by simpa [guard] using pass
  refine ⟨rfl,?_⟩
  intro p hp
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp same).2 p hp
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at checked
  exact ⟨checked.1.1.1.1,checked.1.1.1.2,checked.1.2⟩

theorem projection {text d} (ok : check text = some d) :
    Ground.Parsed Ground.readSchedule text d.group ∧ Valid d ∧ ∀ q ∈ d.group.members,
      q.names = d.names ∧ q.output = (d.family q.family).result ∧ matchesOutput d.sig q.toPlan := by
  unfold check at ok
  obtain ⟨g,read,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,linked,rest⟩ := Option.bind_eq_some_iff.mp rest
  simp [guard,Option.bind_eq_some_iff,accepted,List.all_eq_true] at rest
  obtain ⟨⟨covered,typed,profiles⟩,rfl⟩ := rest
  obtain ⟨rfl,bound⟩ := attached linked
  exact ⟨⟨read⟩,⟨covered,typed,by simpa only [and_assoc] using profiles⟩,bound⟩

theorem checked {text d} (ok : check text = some d) : Valid d := (projection ok).2.1

#print axioms Valid.ordered
#print axioms projection
#print axioms checked

end No.Coverage.Schedule.Data

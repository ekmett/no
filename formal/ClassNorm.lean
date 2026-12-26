import ClassLawAction

/- Source-only checking of concrete enum applications. The expected
   carrier selects each head. The selected declaration supplies the
   expected type for its next argument. The equality caller validates
   the resulting raw term using its normal lexical and provider rules. -/
namespace No.ClassNorm
set_option autoImplicit false
open EventText
open ModuleAssembly (resolve qualifier)
open ModuleClassAssembly (Assembly)
open ModuleClassDeclarations (Certificate)
open ModuleClassHeads (Inventory)
open Explicit (Raw)
open ClassEqualitySource (Request)
open RefineSource (Expr)

variable {src : ModuleSource.Source} (q : Request src)
    {a : Assembly} {c : Certificate a.probe} (inv : Inventory a c)

def context (a : Assembly) (k : Nat) (cmd : Command) : ClassEqualityCaller.Context src :=
  ⟨q.state,q.scope,q.bound,a,k,cmd.term⟩

private def lookup (x : String) := resolve q.scope (qualifier src.entry) x

structure Answer where
  carrier : String
  constructor : String
  deriving DecidableEq, Repr

structure Result (a : Assembly) (c : Certificate a.probe) (cmd : Command) (answer : Answer) where
  data : DataBlock
  atom : Nat
  index : Nat
  term : Raw
  flow : Usage.Flow
  active : Bool
  declared : data ∈ a.probe.header.data
  head : data.head = .atom atom
  named : a.probe.header.atoms[atom]? = some data.name
  written : lookup q cmd.carrier = some data.name
  visible : data.name ∈ a.visible
  carrier : answer.carrier = data.name
  slot : data.ctors[index]? = some (answer.constructor,.atom atom)
  authorized : ClassEqualityCaller.Valid (context q a atom cmd) c term active
  typed : (Foundation.signature c.registration).check (Form.atom atom).dataRaw term = some flow
  used : Usage.run flow [] = some []
  computed : ClassEvaluation.reduce (ClassEvaluation.environment c.registration) 256 term =
    some (.atom (objectKey (data.first+index)))

def evaluate (cmd : Command) (budget : Nat) :
    Option ({ans // Nonempty (Result q a c cmd ans)} × Nat) := do
  let h := a.probe.header
  -- Charge candidate production before any declaration lookups.
  let cost := ModuleClassHeads.cost inv (ModuleClassTransitions.outer c) 0
  let charge := (1 + cmd.words.length) * cost
  guard (charge ≤ budget)
  let label ← lookup q cmd.carrier
  let k ← h.atoms.idxOf? label
  let ⟨d,mem⟩ ← (h.data.find? (·.name == label)).attach
  if ok : d.head = .atom k ∧ h.atoms[k]? = some d.name ∧
      lookup q cmd.carrier = some d.name ∧ d.name ∈ a.visible then
    let (t,_) ← ClassEqualityCaller.build q inv 256 k cmd.term
    let (⟨on,valid⟩,left) ← ClassEqualityCaller.replay (context q a k cmd) c inv t (budget-charge)
    let ⟨u,typed⟩ ← ((Foundation.signature c.registration).check (Form.atom k).dataRaw t).attach
    if closed : Usage.run u [] = some [] then
      let ⟨(.atom y,used),evaluation⟩ ←
        (ClassEvaluation.measure (ClassEvaluation.environment c.registration) (min left 256) t).attach
        | failure
      let j := y/3 - d.first
      let ⟨(name,ty),slot⟩ ← (d.ctors[j]?).attach
      if same : y = objectKey (d.first+j) ∧ ty = .atom k then
        have paid := ClassEvaluation.measured evaluation
        have result := (paid.2 256).mpr (Nat.le_trans paid.1 (Nat.min_le_right ..))
        have ctor : d.ctors[j]? = some (name,.atom k) := by rw [← same.2]; exact slot
        return (⟨⟨d.name,name⟩,⟨⟨d,k,j,t,u,on,List.mem_of_find?_eq_some mem,ok.1,ok.2.1,
          ok.2.2.1,ok.2.2.2,rfl,ctor,valid,typed,closed,
          by rw [← same.1]; exact result⟩⟩⟩,left-used)
  failure

-- Every command has one answer at the same position, including
-- duplicate requests. The graph does not provide any of these terms.
inductive Batch (a : Assembly) (c : Certificate a.probe) : List Command → List Answer → Prop
  | nil : Batch a c [] []
  | cons {x xs y ys} : Nonempty (Result q a c x y) → Batch a c xs ys →
      Batch a c (x::xs) (y::ys)

private def batch :
    (xs : List Command) → Nat → Option ({ys // Batch q a c xs ys} × Nat)
  | [],n => some (⟨[],.nil⟩,n)
  | x::xs,n => do
    let (⟨y,checked⟩,m) ← evaluate q inv x n
    let (⟨ys,rest⟩,left) ← batch xs m
    return (⟨y::ys,.cons checked rest⟩,left)

def run (a : Assembly) (c : Certificate a.probe) (xs : List Command) (budget : Nat) :
    Option ({ys // Batch q a c xs ys} × Nat) := do
  match xs with
  | [] => return (⟨[],.nil⟩,budget)
  | y::ys => batch q (← ModuleClassHeads.inventory a c) (y::ys) budget

-- Only when declarations follow a group do we need a registration
-- before the final one. The fixed name reserves the same namespace
-- as the proof goal. The first annotation supplies its carrier.
def prior (members : List String) (carrier : String) : ModuleSource.Source :=
  {src with entry := {src.entry with
    tokens := members ++ ["%synth",q.claim.name,":",carrier,";"]}}

inductive Ordered (final : Certificate q.assembly.probe) :
    List String → List Group → List Answer → Prop
  | last {past ys} : ClassLaw.All q final q.claim.layout.last.laws →
      Batch q q.assembly final q.claim.layout.last.commands ys →
      Ordered final past [] ys
  | laws {past : List String} {g : Group} {gs : List Group} {ys rest} :
      g.laws.isEmpty = false → ClassLaw.All q final g.laws →
      Batch q q.assembly final g.commands ys →
      Ordered final (past ++ g.declarations) gs rest →
      Ordered final past (g::gs) (ys ++ rest)
  | step {past : List String} {g : Group} {gs : List Group} {x xs ys rest}
      {a : Assembly} (c : Certificate a.probe) :
      g.laws.isEmpty = true → g.commands = x :: xs →
      ClassUnary.finish q.state (prior q (past ++ g.declarations) x.carrier).entry = some a →
      RefineSource.Library src (past ++ g.declarations) q.claim.name q.scope a →
      Batch q a c g.commands ys →
      Ordered final (past ++ g.declarations) gs rest →
      Ordered final past (g::gs) (ys ++ rest)

-- A declaration boundary costs its complete prefix, including the
-- imported text. Charge before appending or preparing the registration.
-- Consecutive commands share both the certificate and head inventory.
private def stages (final : Certificate q.assembly.probe) (imports : Nat) :
    (past : List String) → (groups : List Group) → Nat → Nat →
      Option ({ys // Ordered q final past groups ys} × Nat)
  | _,[],_,work => do
    let ⟨work,laws⟩ ← ClassLaw.check q final q.claim.layout.last.laws work
    let (⟨ys,valid⟩,left) ← run q q.assembly final q.claim.layout.last.commands work
    return (⟨ys,.last laws valid⟩,left)
  | past,g::gs,allowed,work => do
    if empty : g.laws.isEmpty then
      let ⟨(x::_),eq⟩ ← (some g.commands).attach | failure
      let charge := imports + past.length + g.declarations.length + 1
      guard (charge ≤ allowed)
      let members := past ++ g.declarations
      let unit := prior q members x.carrier
      let ⟨a,assembled⟩ ← (ClassUnary.finish q.state unit.entry).attach
      if auth : RefineSource.Library src members q.claim.name q.scope a then
        let c ← ModuleClassDeclarations.prepare a.probe
        let (⟨ys,valid⟩,left) ← run q a c g.commands work
        let (⟨zs,next⟩,done) ← stages final imports members gs (allowed-charge) left
        return (⟨ys ++ zs,.step c empty (Option.some.inj eq) assembled auth valid next⟩,done)
      failure
    else
      -- Layout.stable ensures all ordinary declarations precede
      -- the first law. The remaining groups share the final frame.
      let ⟨work,laws⟩ ← ClassLaw.check q final g.laws work
      let (⟨ys,valid⟩,left) ← run q q.assembly final g.commands work
      let (⟨zs,next⟩,done) ← stages final imports (past ++ g.declarations) gs allowed left
      return (⟨ys ++ zs,.laws (Bool.eq_false_iff.mpr empty) laws valid next⟩,done)

def before (final : Certificate q.assembly.probe) :
    Option ({ys // Ordered q final [] q.claim.layout.earlier ys} × Nat) :=
  let imports := src.files.foldl (fun n u => n + u.tokens.length + 1) 0
  stages q final imports [] q.claim.layout.earlier ({} : SignaturePrefix).budget 16384

theorem Batch.length {q : Request src} {xs ys} (ok : Batch q a c xs ys) :
    ys.length = xs.length := by
  induction ok <;> simp_all

theorem Ordered.length {q : Request src} {final : Certificate q.assembly.probe} {past gs ys}
    (ok : Ordered q final past gs ys) :
    ys.length = (gs.flatMap Group.commands).length + q.claim.layout.last.commands.length := by
  induction ok with
  | last _ tail => simpa using tail.length
  | step _ _ _ _ _ calls _ ih | laws _ _ calls _ ih =>
    simp only [List.length_append,List.flatMap_cons,calls.length,ih,Nat.add_assoc]

theorem Ordered.all {q : Request src} {final : Certificate q.assembly.probe} {past gs ys}
    (ok : Ordered q final past gs ys) :
    ClassLaw.All q final ((gs ++ [q.claim.layout.last]).flatMap Group.laws) := by
  induction ok with
  | last laws _ => simpa using laws
  | step _ empty _ _ _ _ _ ih =>
    simp only [List.isEmpty_iff] at empty
    simpa only [List.cons_append,List.flatMap_cons,empty,List.nil_append] using ih
  | laws _ laws _ _ ih =>
    rw [List.cons_append,List.flatMap_cons]
    exact List.forall_mem_append.mpr ⟨laws,ih⟩

#print axioms Ordered.all
#print axioms Batch.length
#print axioms Ordered.length
#print axioms evaluate
#print axioms before

-- The first request cannot use the second provider. Switching the
-- carrier selects another result. Keep duplicates and the trailing
-- command in order, separate from the proof's own comparison.
#guard Id.run do
  let read := fun early late => do
    let text := "%use foundation\n%data bit : type where\n  high : bit\n  low : bit\n" ++
      "%data flag : type where\n  raised : flag\n%class initial a where\n  start : a\n" ++
      "%instance initial bit where\n  start = low\n" ++ early ++
      "%instance initial flag where\n  start = raised\n" ++
      "%norm start : flag\n%norm start : flag\n%synth use : eq bit start low\n" ++ late
    let unit ← (ModuleSource.parse none text).toOption
    let q ← ClassEqualitySource.read ⟨[],unit⟩
    let c ← ModuleClassDeclarations.prepare q.assembly.probe
    let (a,left) ← before q c
    let (b,_) ← run q q.assembly c q.claim.layout.afterGoal left
    return (a.val,b.val)
  let early := "%norm start : bit\n"
  let late := "%norm high : bit\n"
  let raised : Answer := ⟨"flag","raised"⟩
  return read early late == some ([⟨"bit","low"⟩,raised,raised],[⟨"bit","high"⟩]) &&
    (read "%norm start : flag\n" late).isNone &&
    (read early "%norm high : flag\n").isNone &&
    (read early "%norm missing : bit\n").isNone &&
    (read early "%norm start : bit extra\n").isNone
end No.ClassNorm

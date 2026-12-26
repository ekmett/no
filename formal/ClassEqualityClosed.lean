import ClassNorm

/- Check the caller actually written inside the equality and the
   witness selected by the same graph. The graph cannot supply an
   alternate evaluation environment or choose the expected result. -/
namespace No.ClassEqualityClosed
set_option autoImplicit false
open EventText
open ModuleClassDeclarations (Certificate)
open ClassEqualitySource (Request)
open Explicit (Raw)

variable {src : ModuleSource.Source}

structure Reading (q : Request src) (c : Certificate q.assembly.probe) (dag : String) where
  before : List ClassNorm.Answer
  after : List ClassNorm.Answer
  earlier : ClassNorm.Ordered q c [] q.claim.layout.earlier before
  later : ClassNorm.Batch q q.assembly c q.claim.layout.afterGoal after
  graph : Graph
  sites : List BodySite
  intro : Foundation.Intro
  view : Classes.View c.registration graph sites
  lhs : Raw
  flow : Usage.Flow
  decoded : Classes.readEquality c.registration q.carrier q.rhs dag = some (graph,sites,intro)
  expanded : graph.expand 256 graph.root = some lhs
  scope : ModuleClassClosed.Scoped q.assembly c.registration graph sites lhs
  viewed : Classes.view c.registration graph sites = some view
  exactTerm : lhs = ModuleClassPath.erase 0 view.checked.caller.term
  caller : ClassEqualityCaller.Valid (ClassEqualityCaller.context q) c lhs
  typed : (Foundation.signature c.registration).check q.carrier lhs = some flow
  used : Usage.run flow [] = some []
  computed : ClassEvaluation.reduce (ClassEvaluation.environment c.registration) 256 lhs = some q.rhs

def read (q : Request src) (c : Certificate q.assembly.probe) (dag : String) :
    Option (Reading q c dag) := do
  let (⟨before,earlier⟩,left) ← ClassNorm.before q c
  let r := c.registration
  let ⟨(g,sites,i),decoded⟩ ← (Classes.readEquality r q.carrier q.rhs dag).attach
  let ⟨lhs,expanded⟩ ← (g.expand 256 g.root).attach
  if scope : ModuleClassClosed.visible q.assembly r g sites lhs then
    let ⟨v,viewed⟩ ← (Classes.view r g sites).attach
    if ok : lhs = ModuleClassPath.erase 0 v.checked.caller.term ∧
        ClassEqualityCaller.check q c lhs = true then
      let ⟨flow,typed⟩ ← ((Foundation.signature r).check q.carrier lhs).attach
      if pass : Usage.run flow [] = some [] ∧
          ClassEvaluation.reduce (ClassEvaluation.environment r) 256 lhs = some q.rhs then
        let (⟨after,later⟩,_) ← ClassNorm.run q q.assembly c q.claim.layout.afterGoal left
        return ⟨before,after,earlier,later,g,sites,i,v,lhs,flow,decoded,expanded,
          ModuleClassClosed.visible_iff.mp scope,
          viewed,ok.1,ClassEqualityCaller.checked ok.2,typed,pass.1,pass.2⟩
  failure

def check (src : ModuleSource.Source) (dag : String) : Bool := (do
  let q ← ClassEqualitySource.read src
  let c ← ModuleClassDeclarations.prepare q.assembly.probe
  let _ ← read q c dag
  some () : Option Unit).isSome

theorem check_iff {dag : String} :
    check src dag = true ↔ ∃ (q : Request src) (c : Certificate q.assembly.probe)
      (r : Reading q c dag), ClassEqualitySource.read src = some q ∧
        ModuleClassDeclarations.prepare q.assembly.probe = some c ∧ read q c dag = some r := by
  simp only [check,Option.isSome_iff_exists,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,q,parsed,c,prepared,r,loaded,_⟩
    exact ⟨q,c,r,parsed,prepared,loaded⟩
  · rintro ⟨q,c,r,parsed,prepared,loaded⟩
    exact ⟨(),q,parsed,c,prepared,r,loaded,trivial⟩

#print axioms read
#print axioms check_iff
end No.ClassEqualityClosed

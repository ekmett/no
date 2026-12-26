import ActiveNames

/- The checked caller retains the anonymous entry's scope. Spelling
   a selected slot canonically neither needs an open nor permits a
   new import. The uppercase witness binders cannot capture that name. -/
namespace No.RefinedReadback
set_option autoImplicit false
open EventText
open ModuleAssembly (qualifier resolve)
open ModuleApplications (RefinedProgram)
open RefineSource (Request)

variable {src : ModuleSource.Source}

private theorem entry (q : Request src) :
    LFSyntax.constantName q.claim.name = true ∧
    ∀ x ∈ q.assembly.visible, x ∉ ["nat","int","add","mul"] →
      LFReference.Valid x ∧ resolve q.scope (qualifier src.entry) x = some x := by
  have bound : ModuleAssembly.bind q.state.exports q.caller.entry = some q.scope := by
    rw [q.lowered]
    exact q.bound
  have facts := ModuleClassAssembly.names q.assembled (by rw [q.files]; exact q.loaded) bound
  rw [q.goalName,q.lowered] at facts
  exact facts

theorem goal {q : Request src} (_ok : RefineSource.read src = some q) :
    LFSyntax.constantName q.claim.name = true := (entry q).1

private theorem external (u : ModuleSource.Unit) {x : String}
    (name : LFSyntax.constantName x = true) :
    qualifier u ++ x ∉ ["nat","int","add","mul"] := by
  unfold qualifier
  cases u.owner with
  | none =>
    simp only [Option.elim_none,String.empty_append]
    intro hit
    simp at hit
    rcases hit with rfl|rfl|rfl|rfl <;> revert name <;> decide
  | some m =>
    intro hit
    have clean : ∀ y ∈ ["nat","int","add","mul"], ':' ∉ y.data := by
      simp
    apply clean _ hit
    simp [String.data_append]

theorem lexical {snap : ModuleSnapshot.Snapshot} {r : RefinedProgram snap src}
    {j : Nat} {name : String}
    (ok : GoldModules.Authorized r.request r.certificate r.inventory.dict j)
    (slot : (r.certificate.registration.header.objects.map Prod.fst)[j]? = some name) :
    LFReference.Valid name ∧
      resolve r.request.scope (qualifier src.entry) name = some name ∧
      name ∉ ["R","K","X","P","Z"] := by
  obtain ⟨_,atJ,visible⟩ := ok.1.head
  cases Option.some.inj (slot.symm.trans atJ)
  have origin := List.mem_of_getElem? (ok.origin slot)
  obtain ⟨_,decl,_,_,methods,helpers,_⟩ := ModuleClassAssembly.declared r.request.assembled
  rw [methods,helpers] at origin
  obtain ⟨u,_,_,_,_,_,_,_,parsed⟩ := decl.readClass
  obtain ⟨x,good,spelling⟩ := (Classes.readClass_names parsed).2 _ origin
  have regular := external u good
  rw [← spelling] at regular
  obtain ⟨valid,resolved⟩ := (entry r.request).2 _ visible regular
  exact ⟨valid,resolved,valid.fresh⟩

-- Anonymous dictionaries are never printed. Every name available
-- to the caller is distinct from both the binders and the imported
-- foundation vocabulary, including the goal name itself.
theorem entry_fresh (q : Request src) {name : String}
    (mem : name ∈ q.claim.name :: q.assembly.visible) :
    name ∉ ["R","K","X","P","Z"] ∧ name ∉ Foundation.reserved := by
  refine ⟨?_,fun h => (q.authority.2.2 name h).1 mem⟩
  rcases List.mem_cons.mp mem with rfl|hit
  · exact LFReference.Valid.fresh (.inl (entry q).1)
  by_cases base : name ∈ ["nat","int","add","mul"]
  · simp at base
    rcases base with rfl|rfl|rfl|rfl <;> decide
  exact ((entry q).2 _ hit base).1.fresh

-- Even when X is the source binder and the owner, X::eq remains a
-- direct reference. Opening it conflicts with the foundation's eq.
#guard Id.run do
  let check := fun (method opens localDecl : String) => Id.run do
    let code := "%data lamp : type where\n  on : lamp\n  off : lamp\n" ++
      "%class switch a where\n  " ++ method ++ " : a -o a\n" ++
      "%instance switch lamp where\n  " ++ method ++ " X = X\n"
    let .ok unit := ModuleSource.parse (some "X") code | return false
    let entry := "%import X\n" ++ opens ++ "%use foundation\n" ++ localDecl ++
      "%synth answer : refine (X::lamp -o X::lamp) (X => eq X::lamp (X X::on) X::off)"
    let .ok main := ModuleSource.parse none entry | return false
    let some q := RefineSource.read ⟨[unit],main⟩ | return false
    let name := "X::" ++ method
    return q.assembly.visible.contains name && resolve q.scope (qualifier main) name == some name
  let opened := "%open X\n"
  return check "eq" "" "" && !check "eq" opened "" && !check "X" "" "" &&
    check "toggle" opened "" && !check "toggle" opened "%data lamp : type where\n  up : lamp\n"

#print axioms entry_fresh
#print axioms goal
#print axioms lexical
end No.RefinedReadback

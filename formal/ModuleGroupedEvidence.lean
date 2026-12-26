import ModuleGroupedPlan
import ModuleClassValidity

namespace No.ModuleGroupedPlan
set_option autoImplicit false
open EventText
open Classes.Grouped (Action)
open ModuleClassAssembly.Grouped (Assembly)
open ModuleClassDeclarations.Grouped (Certificate)
open Index (Proof)

variable {a : Assembly} {c : Certificate a}

theorem Legal.coherent {n on e} (ok : Legal a c n on e) : ClassDispatch.OK c.catalog n e := by
  have start := (ClassDispatch.Catalog.made c.built).1
  induction ok with
  | bound lt => exact .atom (Nat.lt_add_right _ lt)
  | ctor seed =>
    exact .atom (Nat.add_lt_add_left (start.symm ▸ seed.ordinary) _)
  | call hit => exact .call ⟨_,_,_,_,hit.trace,hit.contract,rfl,hit.slots⟩
  | lam _ ih => exact .lam ih
  | app _ _ l r => exact .app l r
  | pair _ _ l r => exact .pair l r

-- A dispatch and its eta expansion are distinct callers, even if
-- evaluation would produce the same answers. Hidden dictionaries do
-- not affect the typed head key used by the plan's inverse.
theorem Call.key {n f k ds e} (call : Call a c n f k ds e) :
    TypedPlan.key e = some (n + f.slot,some k) := by
  suffices ∀ {ts us x}, ClassDispatch.Applied (n + f.slot) ts us x → ts = [k] →
      TypedPlan.key x = some (n + f.slot,some k) from
    this (ClassDispatch.trace_iff.mp call.trace) rfl
  intro ts us x applied
  induction applied with
  | head => simp
  | evidence _ ih => exact ih
  | carrier prior _ =>
    intro same
    have empty {ts us x} (p : ClassDispatch.Applied (n + f.slot) ts us x) :
        ts = [] → us = [] → x = Proof.localVar (n + f.slot) := by
      cases p <;> simp
    simp [List.append_eq_singleton_iff] at same
    rw [empty prior same.1 rfl,same.2]
    rfl

theorem Program.distinct (p : Program a c) {frame : String} {xs ys left right : List Nat}
    (l : Record.prepare (p.q.plan frame) left = some xs)
    (r : Record.prepare (p.q.plan frame) right = some ys)
    (okL : Record.check (p.q.plan frame) left = true)
    (okR : Record.check (p.q.plan frame) right = true)
    {f k ds q body} (bare : Call a c 0 f k ds (p.q.evidence (Record.values xs)))
    (expanded : p.q.evidence (Record.values ys) = .lam q body) :
    left ≠ right := by
  intro same
  have key := bare.key
  have term := (PlanTree.unique p.q l r okL okR).mpr same
  simp [term,expanded,TypedPlan.key] at key

-- The indicated subterm is a complete dispatch. Depth counts local
-- binders, so every dictionary has its exact de Bruijn offset.
set_option autoImplicit true in
inductive Occurs : Nat → Proof → Nat → Proof → Prop where
  | here : Occurs n e n e
  | lam : Occurs (n+1) x m e → Occurs n (.lam q x) m e
  | fn : Occurs n f m e → Occurs n (.app q t f x) m e
  | arg : Occurs n x m e → Occurs n (.app q t f x) m e
  | left : Occurs n x m e → Occurs n (.pair x y) m e
  | right : Occurs n y m e → Occurs n (.pair x y) m e

def Dispatch (a : Assembly) (c : Certificate a) (n : Nat) (e : Proof) :=
  ∃ m t f k ds, Occurs n e m t ∧ Call a c m f k ds t

theorem Legal.dispatch {n e} (ok : Legal a c n true e) : Dispatch a c n e := by
  suffices ∀ {n on e}, Legal a c n on e → on = true → Dispatch a c n e from this ok rfl
  intro n on e h active
  induction h with
  | ctor | bound => contradiction
  | call hit => exact ⟨_,_,_,_,_,.here,hit⟩
  | lam _ ih =>
    obtain ⟨_,_,_,_,_,occ,hit⟩ := ih active
    exact ⟨_,_,_,_,_,.lam occ,hit⟩
  | app _ _ l r =>
    rcases Bool.or_eq_true_iff.mp active with x | y
    · obtain ⟨_,_,_,_,_,occ,hit⟩ := l x
      exact ⟨_,_,_,_,_,.fn occ,hit⟩
    · obtain ⟨_,_,_,_,_,occ,hit⟩ := r y
      exact ⟨_,_,_,_,_,.arg occ,hit⟩
  | pair _ _ l r =>
    rcases Bool.or_eq_true_iff.mp active with x | y
    · obtain ⟨_,_,_,_,_,occ,hit⟩ := l x
      exact ⟨_,_,_,_,_,.left occ,hit⟩
    · obtain ⟨_,_,_,_,_,occ,hit⟩ := r y
      exact ⟨_,_,_,_,_,.right occ,hit⟩

theorem Program.replay (p : Program a c) {frame : String} {words xs : List Nat}
    (ready : Record.prepare (p.q.plan frame) words = some xs)
    (checked : Record.check (p.q.plan frame) words = true) :
    Legal a c 0 true (p.q.evidence (Record.values xs)) :=
  ModuleClassPlan.replay p.q (G:=Legal a c 0 true) p.legal ready checked

-- Resolve each ordered demand at its own source position, including
-- methods whose dispatch passes through a chain of forwarding helpers.
theorem Call.source {src n k ds e} {f : Action} (ok : Call a c n f k ds e)
    (built : ModuleClassAssembly.Grouped.assemble src = some a) :
    (∃ name, (a.bundle.header.objects.map Prod.fst)[f.slot]? = some name ∧
      ModuleClassAssembly.Grouped.Visible src name) ∧
    (∃ name, a.bundle.header.atoms[k]? = some name ∧ ModuleClassAssembly.Grouped.Visible src name) ∧
    Nonempty (Classes.RegisteredEntry a.bundle.header c.declarations (f.slot,f.body)) ∧
    ds.length = f.keys.length ∧ (∀ i cls : Nat, f.keys[i]? = some cls →
      ∃ slot, ds[i]? = some (n+slot) ∧ c.Supplied src cls k slot) := by
  obtain ⟨method,atHead,visible⟩ := ok.head
  obtain ⟨carrier,atKey,seen⟩ := ok.atom
  obtain ⟨s,direct⟩ := ok.direct
  have allowed := (ModuleClassAssembly.Grouped.assembled built).2.1
  refine ⟨⟨_,atHead,allowed _ visible⟩,⟨_,atKey,allowed _ seen⟩,?_,
    by simpa [Action.contract] using (ClassDispatch.expected_iff.mp ok.slots).1,
    fun _ _ hit => c.demand built ok.slots direct hit⟩
  have inside : (f.slot,f.body) ∈ a.bundle.entries := by
    simp only [Classes.Grouped.Bundle.entries,List.mem_append]
    rcases List.mem_append.mp ok.registered with method | helper
    · exact .inl (.inl (List.mem_map_of_mem method))
    · exact .inr (List.mem_map_of_mem helper)
  obtain ⟨b,_⟩ := c.bodies _ inside
  exact ⟨b⟩

#print axioms Call.key
#print axioms Program.distinct
#print axioms Call.source
#print axioms Legal.coherent
#print axioms Legal.dispatch
#print axioms Program.replay
end No.ModuleGroupedPlan

namespace No.ModuleGroupedEvidence
set_option autoImplicit false
open EventText.ModuleClassAssembly.Grouped (Assembly)
open ModuleClassDeclarations.Grouped (Certificate)
open ModuleGroupedPlan (Legal Dispatch Program)

structure Evidence (a : Assembly) (c : Certificate a) (e : Index.Proof) : Prop where
  legal : Legal a c 0 true e
  coherent : ClassDispatch.OK c.catalog 0 e
  dispatch : Dispatch a c 0 e
  verified : Index.verify (c.declarations.map Index.normal) (Index.normal c.target) e
  usage : Usage.run (e.flow (Index.signature (c.declarations.map Index.normal))) [] = some []
  meaning : ∀ v R ρ δ μ, IndexPositive.Meaning a.bundle.header v R ρ (Index.normal c.target) δ μ
  clear : IndexPositive.blocked a.bundle.header (Index.normal c.target) = false

theorem evidence {a : Assembly} {c : Certificate a} (p : Program a c)
    {frame : String} {words xs : List Nat}
    (ready : Record.prepare (p.q.plan frame) words = some xs)
    (checked : Record.check (p.q.plan frame) words = true) :
    Evidence a c (p.q.evidence (Record.values xs)) := by
  have legal := p.replay ready checked
  have typed := PlanTree.transfer (source := frame) p.q ready checked
  rw [p.declarations,p.target] at typed
  obtain ⟨usage,meaning,clear⟩ := c.closed typed
  exact ⟨legal,legal.coherent,legal.dispatch,typed,usage,meaning,clear⟩

#print axioms evidence
end No.ModuleGroupedEvidence

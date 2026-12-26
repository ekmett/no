import ModuleClassScope
import ModuleClassClosedSound
import ClassBundleSound

namespace No.EventText.ModuleClassClosed.Grouped
set_option autoImplicit false
open ModuleClassAssembly.Grouped (Assembly Provider)
open Classes.Grouped (Bundle Action Evidence View)
open Explicit (Raw)
open Eliminators (Ref refs)
open ClassDispatch (Catalog)

variable {a : Assembly} {g : Graph} {sites : List BodySite} {body : Raw}
  {key i j q : Nat} {n : String} {b : Bundle}

private theorem listed {α : Type} {entries : List (Nat × α)} {e : α}
    (hit : entries.lookup j = some e) : (j,e) ∈ entries := by
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  simp [eq]

theorem position_some (hit : position b key = some i) :
    ∃ d, b.instances[i]? = some d ∧ key = objectKey d.slot := by
  unfold position at hit
  split at hit <;> try contradiction
  rw [Catalog.slotIndex_eq] at hit
  obtain ⟨⟨d,k⟩,found,eq⟩ := List.mem_map.mp (listed hit)
  obtain ⟨same,rfl⟩ := Prod.mk.inj eq
  exact ⟨d,List.mem_zipIdx_iff_getElem?.mp found,by rw [objectKey,same]; omega⟩

theorem position_none :
    position b key = none ↔ ∀ d ∈ b.instances, key ≠ objectKey d.slot := by
  constructor
  · intro miss d inside eq
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp inside
    have mem : (d,i) ∈ b.instances.zipIdx := List.mem_zipIdx_iff_getElem?.mpr slot
    subst key
    unfold position at miss
    rw [if_pos (by unfold objectKey; omega),Catalog.slotIndex_eq,List.lookup_eq_none_iff] at miss
    have no := miss _ (List.mem_map_of_mem mem)
    simp [objectKey] at no
    omega
  · intro absent
    cases found : position b key with
    | none => rfl
    | some i =>
      obtain ⟨d,slot,eq⟩ := position_some found
      exact False.elim (absent d (List.mem_of_getElem? slot) eq)

-- Recover the original action and its declaration at this occurrence.
-- Counts computed from a helper's type or from its position would not
-- distinguish helpers with different ordered evidence requirements.
def ActionAt (v : View b g sites) (j q : Nat) :=
  ∃ f ∈ b.functions, f.slot = j ∧ f.keys.length = q ∧
    ∃ site ∈ sites, Nonempty (Classes.Body v.state (j,f.body) site)

theorem action_at (v : View a.bundle g sites) (role : (table a sites).arity j = some q) :
    ActionAt v j q := by
  simp only [table] at role
  split at role <;> try contradiction
  rename_i live
  rw [Catalog.slotIndex_eq] at role
  obtain ⟨f,member,eq⟩ := List.mem_map.mp (listed role)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  refine ⟨f,member,rfl,rfl,v.site (List.mem_filter.mpr ⟨?_,live⟩)⟩
  simp only [Classes.Grouped.Bundle.entries,List.mem_append]
  rcases List.mem_append.mp member with h|h
  · exact .inl (.inl (List.mem_map_of_mem h))
  · exact .inr (List.mem_map_of_mem h)

-- The definition site is required in the submitted graph. An instance
-- checked only by its source body cannot support a hidden argument.
def Origin (a : Assembly) (v : View a.bundle g sites) (key : Nat) (n : String) :=
  (position a.bundle key = none ∧ n ∈ a.visible) ∨
  ∃ (i : Nat) (d : Evidence) (p : Provider), a.bundle.instances[i]? = some d ∧ a.providers[i]? = some p ∧
    key = objectKey d.slot ∧ Direct a.imports p ∧
    n = Classes.instanceName p.row.owner p.row.inst.carrier ∧
    ∃ site ∈ sites, Nonempty (Classes.Body v.state (d.slot,d.body) site)

theorem Allowed.origin (ok : Allowed a sites key n) (v : View a.bundle g sites) :
    Origin a v key n := by
  unfold Allowed at ok
  split at ok
  · exact .inl ⟨by assumption,ok⟩
  · rename_i i hit
    obtain ⟨d,slot,rfl⟩ := position_some hit
    obtain ⟨live,p,provider,direct,name⟩ := ok
    have used : d.slot ∈ sites.map BodySite.slot := by
      rwa [show objectKey d.slot / 3 = d.slot by unfold objectKey; omega] at live
    refine .inr ⟨i,d,p,slot,provider,rfl,direct,name,v.site (List.mem_filter.mpr ⟨?_,?_⟩)⟩
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr
        (.inr (List.mem_map_of_mem (List.mem_of_getElem? slot)))))
    · simpa [Std.HashSet.contains_ofList] using used

theorem Scoped.authorized (scope : Scoped a g sites body) (v : View a.bundle g sites) :
    Forcing.Authorized (table a sites)
      (fun ref => ∃ key n, ref = Ref.global key ∧ ModuleClosed.name a.bundle.header g key = some n ∧
        Origin a v key n) 0 false body := by
  apply Forcing.authorize
  intro ref hit
  obtain ⟨key,n,global,found,ok⟩ := scope ref hit
  exact ⟨key,n,global,found,ok.origin v⟩

#print axioms position_some
#print axioms position_none
#print axioms action_at
#print axioms Allowed.origin
#print axioms Scoped.authorized

-- Only the first type argument of a marked child can be omitted.
-- In particular every object key on the spine or in its operands
-- retains its ordinary authorization.
set_option autoImplicit true in
private inductive Marked : Raw → Prop where
  | start : Marked (.app (.atom k) (.atom (3*c)))
  | more : Marked f → Marked (.app f x)

private theorem marked_apps {f : Raw} (h : Marked f) (xs : List Raw) :
    Marked (Eliminators.apps f xs) := by
  induction xs generalizing f with
  | nil => exact h
  | cons _ _ ih => exact ih (.more h)

private theorem objects {t : Forcing.Table} {P : Ref → Prop} {depth : Nat}
    {skip : Bool} {x : Raw} (ok : Forcing.Authorized t P depth skip x)
    (safe : skip → Marked x ∨ ∃ k, x = .atom k) (used : Ref.global (objectKey j) ∈ refs depth x) :
    P (.global (objectKey j)) := by
  induction ok with
  | ordinary all => exact all _ used
  | lam _ ih | proj _ ih => exact ih (by simp) used
  | pair _ _ l r =>
    rw [refs,List.mem_append] at used
    exact used.elim (l (by simp)) (r (by simp))
  | app _ _ l r =>
    rw [refs,List.mem_append] at used
    apply used.elim _ (r (by simp))
    apply l
    intro yes
    rcases safe yes with marked|⟨_,bad⟩
    · cases marked with
      | start => exact .inr ⟨_,rfl⟩
      | more h => exact .inl h
    · contradiction
  | forced rule _ _ l r =>
    rw [refs,List.mem_append] at used
    apply used.elim (l (by simp))
    apply r
    intro _
    obtain ⟨_,_,_,_,_,ys,_,_,_,_,_,_,_,eq,_⟩ := rule
    rw [eq]
    exact .inl (marked_apps (.more .start) ys)
  | carrier h =>
    rcases safe rfl with marked|⟨_,bad⟩
    · cases marked with
      | start =>
        simp only [refs,List.mem_append,List.mem_singleton,Ref.global.injEq] at used
        rcases used with eq|eq
        · exact eq.symm ▸ h
        · unfold objectKey at eq
          omega
      | more prior => cases prior
    · contradiction

private theorem distinct (v : View b g sites) : (b.instances.map Evidence.slot).Nodup := by
  have all := (List.mergeSort_perm b.positions _).nodup_iff.mp
    (v.coverage.symm ▸ List.nodup_range)
  have entries := (List.nodup_append.mp all).2.1
  simp only [Classes.Grouped.Bundle.entries,List.map_append,List.map_map] at entries
  exact (List.nodup_append.mp (List.nodup_append.mp entries).1).2.1

def Supplied (a : Assembly) (v : View a.bundle g sites) (i : Nat) (d : Evidence) :=
  ∃ p, a.providers[i]? = some p ∧ Direct a.imports p ∧
    ModuleClosed.name a.bundle.header g (objectKey d.slot) =
      some (Classes.instanceName p.row.owner p.row.inst.carrier) ∧
    ∃ site ∈ sites, Nonempty (Classes.Body v.state (d.slot,d.body) site)

theorem Scoped.provider (scope : Scoped a g sites body) (v : View a.bundle g sites)
    {d : Evidence} (entry : a.bundle.instances[i]? = some d)
    (used : Ref.global (objectKey d.slot) ∈ refs 0 body) : Supplied a v i d := by
  obtain ⟨key,n,eq,resolved,origin⟩ := objects (scope.authorized v) (by simp) used
  cases eq
  rcases origin with ⟨ordinary,_⟩ | ⟨j,e,p,slot,provided,same,direct,rfl,typed⟩
  · exact False.elim (position_none.mp ordinary d (List.mem_of_getElem? entry) rfl)
  have equal : d.slot = e.slot := by unfold objectKey at same; omega
  have index : i = j := List.getElem?_inj
    (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp entry).choose)
    (distinct v) (by simp [List.getElem?_map,entry,slot,equal])
  subst j
  cases Option.some.inj (entry.symm.trans slot)
  exact ⟨p,provided,direct,resolved,typed⟩

#print axioms Scoped.provider

open Index (Proof)
open IndexEvents (Roles)

-- Occurrences follow the checked caller syntax. Under a lambda both
-- the head and the dictionaries are shifted by one object binder.
set_option autoImplicit true in
inductive Occurs (n : Nat) (term : Proof) : Nat → Proof → Prop where
  | here : Occurs n term n term
  | lam : Occurs n term (d+1) e → Occurs n term d (.lam grade e)
  | fn : Occurs n term d f → Occurs n term d (.app grade ty f x)
  | arg : Occurs n term d x → Occurs n term d (.app grade ty f x)
  | left : Occurs n term d x → Occurs n term d (.pair x y)
  | right : Occurs n term d y → Occurs n term d (.pair x y)
  | fst : Occurs n term d x → Occurs n term d (.fst ty x)
  | snd : Occurs n term d x → Occurs n term d (.snd ty x)

private def Uses (g : Graph) (j depth : Nat) (e : Proof) :=
  ∀ {ks : Roles} {k fuel d : Nat} {t : Raw}, depth = ks.count .proof →
    IndexEvents.Reads g ks k e → g.expand fuel k = some t → Ref.global (objectKey j) ∈ refs d t

private theorem variable_used (n : Nat) : Uses g j n (.localVar (n+j)) := by
  intro ks k fuel d t count read expanded
  generalize same : n+j = i at read
  cases read with
  | var _ slot =>
    rename_i idx _
    obtain ⟨bound,atIndex⟩ := List.getElem?_eq_some_iff.mp slot
    have len := congrArg (List.count Index.Kind.proof) (List.take_append_drop idx ks)
    rw [List.count_append,List.drop_eq_getElem_cons bound,atIndex,List.count_cons_self] at len
    omega
  | global site =>
    cases fuel <;> try contradiction
    simp only [Graph.expand,site,Option.some.injEq] at expanded
    rename_i id _
    have eq : id = j := by omega
    simp [← expanded,eq,refs]

private theorem uses_app {f x : Proof} {ty : Index.Ty} {grade : Kernel.Grade} {n : Nat}
    (child : Uses g j n f ∨ Uses g j n x) : Uses g j n (.app grade ty f x) := by
  intro ks k fuel d t count read expanded
  cases fuel <;> try contradiction
  cases read with
  | app site fn arg =>
    simp only [Graph.expand,site,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at expanded
    obtain ⟨_,l,_,r,rfl⟩ := expanded
    rw [refs,List.mem_append]
    rcases child with u|u
    · exact .inl (u count fn l)
    · exact .inr (u count arg r)

private theorem applied {m n : Nat} {ts ds : List Nat} {e : Proof}
    (seen : ClassDispatch.Applied m ts ds e) (hit : n+j ∈ ds) : Uses g j n e := by
  induction seen with
  | head | carrier => contradiction
  | evidence _ prior =>
    rcases List.mem_append.mp hit with earlier|last
    · exact uses_app (.inl (prior earlier))
    · cases List.mem_singleton.mp last
      exact uses_app (.inr (variable_used n))

private theorem transfer {n m : Nat} {t e : Proof} (inside : Occurs n t m e)
    (hit : Uses g j n t) : Uses g j m e := by
  induction inside with
  | here => exact hit
  | fn _ ih => exact uses_app (.inl ih)
  | arg _ ih => exact uses_app (.inr ih)
  | left _ ih | right _ ih =>
    intro ks k fuel d x count read expanded
    cases fuel <;> try contradiction
    cases read with
    | pair site l r =>
      simp only [Graph.expand,site,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at expanded
      obtain ⟨_,left,_,right,rfl⟩ := expanded
      rw [refs,List.mem_append]
      first | exact .inl (ih count l left) | exact .inr (ih count r right)
  | lam _ ih | fst _ ih | snd _ ih =>
    intro ks k fuel d x count read expanded
    cases fuel <;> try contradiction
    cases read
    rename_i site child
    simp only [Graph.expand,site,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at expanded
    obtain ⟨_,raw,rfl⟩ := expanded
    rw [refs]
    exact ih (by simp [count]) child raw

-- Each demand of each complete call in the checked caller selects the
-- provider at its source ordinal, including beneath enclosing binders.
theorem Scoped.ordered (scope : Scoped a g sites body) (v : View a.bundle g sites)
    (expanded : g.expand 256 g.root = some body)
    {c : Catalog} {depth : Nat} {term : Proof}
    (built : a.bundle.catalog sites = some c)
    (inside : Occurs depth term 0 v.checked.caller.term) (call : ClassDispatch.Call c depth term) :
    ∃ f ∈ a.bundle.functions, ∃ k ds, ClassDispatch.trace term = some (depth+f.slot,[k],ds) ∧
      (∃ site ∈ sites, Nonempty (Classes.Body v.state (f.slot,f.body) site)) ∧
      ds.length = f.keys.length ∧
      ∀ i cls : Nat, f.keys[i]? = some cls →
        ∃ (j : Nat) (d : Evidence), a.bundle.instances[j]? = some d ∧ d.family = cls ∧
          d.carrier = k ∧ ds[i]? = some (depth+d.slot) ∧ Supplied a v j d := by
  obtain ⟨f,found,k,ds,trace,typed,len,slots⟩ := v.invoke built call
  refine ⟨f,found,k,ds,trace,typed,len,?_⟩
  intro i cls atKey
  obtain ⟨d,mem,owner,carrier,actual,_⟩ := slots i cls atKey
  obtain ⟨j,entry⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨j,d,entry,owner,carrier,actual,scope.provider v entry ?_⟩
  have read := v.checked.caller.source
  rw [v.graph] at read
  exact transfer inside (applied (ClassDispatch.trace_iff.mp trace)
    (List.mem_of_getElem? actual)) rfl read expanded

#print axioms Scoped.ordered

-- The same typed authorities justify the two heads at a forced site.
-- An ordinary parent belongs to the data prefix. A constrained parent
-- must already have received its carrier and every evidence argument.
theorem forced_heads (v : View a.bundle g sites) {f x : Raw}
    (ok : Forcing.Forced (table a sites) f x) :
    ∃ parent child carrier dict xs ys pn cn name dom cod q,
      f = Eliminators.apps (.atom (objectKey parent)) xs ∧
      x = Eliminators.apps (.app (.app (.atom (objectKey child)) (.atom (3*carrier))) (.atom dict)) ys ∧
      a.bundle.header.objects[parent]? = some (pn,dom) ∧
      a.bundle.header.objects[child]? = some (cn,cod) ∧
      a.bundle.header.atoms[carrier]? = some name ∧ 2 ≤ carrier ∧
      (parent < a.bundle.first ∨ ∃ n, ActionAt v parent n ∧ n + 1 ≤ xs.length) ∧
      ActionAt v child (q+1) ∧ q ≤ ys.length ∧
      pn ∈ a.visible ∧ cn ∈ a.visible ∧ name ∉ a.visible ∧
      Forcing.Fixes dom cod xs.length (ys.length-q) carrier (q+1) := by
  obtain ⟨p,c,k,d,xs,ys,pn,cn,name,dom,cod,q,left,right,parent,child,atom,lower,
    role,arity,count,vis,seen,hidden,fixes⟩ := ok
  refine ⟨p,c,k,d,xs,ys,pn,cn,name,dom,cod,q,left,right,?_,?_,?_,lower,?_,
    action_at v arity,count,?_,?_,?_,fixes⟩
  · simpa [table] using parent
  · simpa [table] using child
  · simpa [table] using atom
  · rcases role with ordinary|⟨n,found,supplied⟩
    · exact .inl (of_decide_eq_true ordinary)
    exact .inr ⟨n,action_at v found,supplied⟩
  · simpa [table,Std.HashSet.mem_ofList] using vis
  · simpa [table,Std.HashSet.mem_ofList] using seen
  · simpa [table,Std.HashSet.mem_ofList] using hidden

#print axioms forced_heads
end No.EventText.ModuleClassClosed.Grouped

import DefinitionMeaning
import DefinitionCheck

/- The executable checks in DefinitionCheck reconstruct each body in
   source order. Interpret every declaration using the earlier ones. -/
namespace No.EventText.DefinitionChain
open Index IndexEvents IndexPositive
open Explicit (Raw)

variable {s : Statement} {h : Header} {d : SourceBody} {site : BodySite}

structure Body (h : Header) (s : Statement) (d : SourceBody) (site : BodySite) where
  raw : Raw
  target : Ty
  term : Fragment s.graph [] site.body
  slot : d.slot = site.slot
  edge : 0 < site.body ∧ site.body < site.node
  named : (h.objects.map Prod.fst)[d.slot]? = some d.name
  bound : s.graph.code site.node = some (.global d.slot)
  written : readBody (h.objects.map Prod.fst) ((h.objects.map Prod.snd).toArray) d = some raw
  actual : s.graph.expand 256 site.body = some raw
  prior : Delta.earlier d.slot raw
  declared : s.declarations[d.slot]? = some target
  annotated : annotate s.graph 256 [] [] (s.declarations.take d.slot) site.body (some target) = some term
  verified : Index.verify (s.globals.take d.slot) (normal target) term.term

private theorem body_ok (closed : s.globals.all (Ty.fits 0))
    (ok : (checkBody s (h.objects.map Prod.fst) ((h.objects.map Prod.snd).toArray) s.globals d site).isSome) :
    Nonempty (Body h s d site) := by
  obtain ⟨_,read⟩ := Option.isSome_iff_exists.mp ok
  simp [checkBody,guard,Option.bind_eq_some_iff] at read
  obtain ⟨⟨slot,edge⟩,⟨named,bound⟩,raw,written,⟨actual,prior⟩,ty,declared,e,parsed,⟨fit,typed⟩,run⟩ := read
  refine ⟨⟨raw,ty,e,slot,edge,?_,bound,written,actual,prior,declared,parsed,?_⟩⟩
  · simpa using named
  have target : s.globals[d.slot]? = some (normal ty) := by
    simp [Statement.globals,declared]
  have small := List.all_eq_true.mp closed _ (List.mem_of_getElem? target)
  have prefixOK : (s.globals.take d.slot).all (Ty.fits 0) :=
    List.all_eq_true.mpr fun _ m => List.all_eq_true.mp closed _ (List.mem_of_mem_take m)
  simp [Index.verify,prefixOK,small,fit,typed,run]


-- Sorting the graph references by source slot can change their order.
-- It cannot reuse or discard a declaration. Bodies themselves may share
-- an address, as two definitions may have identical syntax.
structure HeaderCertificate (dag : String) where
  header : Header
  defs : List SourceBody
  sites : List BodySite
  state : Statement
  caller : Program state
  entries : List (SourceBody × BodySite)
  graphRead : definedGraph header defs dag = some (state.graph,sites)
  profile : IndexEvents.model header state.graph = some state
  leading : dataBefore header (header.objects.length - defs.length)
  extent : defs.length ≤ header.objects.length
  order : defs.map SourceBody.slot = List.range' (header.objects.length - defs.length) defs.length
  written : entries.map Prod.fst = defs
  registered : (entries.map Prod.snd).Perm sites
  bound : ∀ e ∈ entries, Nonempty (Body header state e.1 e.2)
  annotated : program state = some caller
  verified : Index.verify state.globals state.goal caller.term

variable {source dag : String} {t : Ty} {defs : List SourceBody}

theorem headerCertificate (accepted : checkHeader h defs dag = some t) :
    ∃ c : HeaderCertificate dag, c.header = h ∧ c.defs = defs ∧ c.state.goal = t := by
  unfold checkHeader at accepted
  obtain ⟨⟨g,sites⟩,graph,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  change checkGraph h defs g sites = some t at accepted
  unfold checkGraph at accepted
  obtain ⟨s,model,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨p,found,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  have same : s.graph = g := by
    simp [IndexEvents.model,Option.bind_eq_some_iff] at model
    obtain ⟨_,_,_,rfl⟩ := model
    rfl
  rw [← same] at graph model
  simp only [guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at accepted
  obtain ⟨_,caller,_,lengths,_,order,_,bodies,rfl⟩ := accepted
  simp [Bool.and_eq_true] at caller lengths order bodies
  have len : defs.length = (ordered sites).length := by simpa [ordered] using lengths.2
  refine ⟨⟨h,defs,sites,s,p,defs.zip (ordered sites),graph,model,order.1,lengths.1,
    order.2,List.map_fst_zip (Nat.le_of_eq len),?_,?_,found,caller⟩,rfl,rfl,rfl⟩
  · rw [List.map_snd_zip (Nat.le_of_eq len.symm)]
    exact List.mergeSort_perm ..
  · intro e mem
    exact body_ok ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp p.fits).1).1)
      (Option.isSome_iff_ne_none.mpr (bodies e.1 e.2 mem))

namespace HeaderCertificate

variable (c : HeaderCertificate dag)

theorem declared (mem : d ∈ c.defs) :
    ∃ k ∈ c.sites, Nonempty (Body c.header c.state d k) := by
  rw [← c.written] at mem
  obtain ⟨⟨_,k⟩,hit,rfl⟩ := List.mem_map.mp mem
  exact ⟨k,c.registered.mem_iff.mp (List.mem_map_of_mem hit),c.bound _ hit⟩

theorem meaning (v R ρ δ μ) :
    Meaning c.header v R ρ c.state.goal δ μ := by
  apply (Index.verifiedIn c.verified).1
  apply valid_with_bodies c.profile
  intro j a sourceSlot slot external
  have lower : c.header.objects.length - c.defs.length ≤ j :=
    Nat.le_of_not_gt fun early => external (generated_before c.leading early)
  have mem : j ∈ c.defs.map SourceBody.slot := by
    have size := c.extent
    rw [c.order,List.mem_range']
    exact ⟨j - (c.header.objects.length - c.defs.length),by omega,by simp; omega⟩
  obtain ⟨d,found,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,_,⟨b⟩⟩ := c.declared found
  have same : a = normal b.target := Option.some.inj (slot.symm.trans (by
    simp [Statement.globals,b.declared]))
  subst a
  exact .inl ⟨_,b.verified⟩

theorem not_blocked : blocked c.header c.state.goal = false :=
  Bool.eq_false_iff.mpr fun bad => no_blocked bad
    (c.meaning (fun _ => False) (fun _ _ => False) (fun _ => 0) (fun _ => False) noMotives)

end HeaderCertificate

-- Source recognition and scope are the caller's responsibility here.
-- The graph, each strict prefix and the final program still check together.
theorem checkedHeader (ok : checkHeader h defs dag = some t) :
    ∃ c : HeaderCertificate dag, c.header = h ∧ c.defs = defs ∧ c.state.goal = t ∧
      Usage.run c.caller.flow [] = some [] ∧
      (∀ v R ρ δ μ, Meaning h v R ρ t δ μ) ∧ blocked h t = false := by
  obtain ⟨c,rfl,rfl,rfl⟩ := headerCertificate ok
  exact ⟨c,rfl,rfl,rfl,(Index.verifiedIn c.verified).2,c.meaning,c.not_blocked⟩

structure Certificate (source dag : String) extends HeaderCertificate dag where
  sourceRead : definedHeader source = some (header,defs)

theorem certificate (accepted : check source dag = some t) :
    ∃ c : Certificate source dag, c.state.goal = t := by
  unfold check at accepted
  obtain ⟨⟨h,ds⟩,real,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨c,rfl,rfl,eq⟩ := headerCertificate accepted
  exact ⟨⟨c,real⟩,eq⟩

namespace Certificate

variable (c : Certificate source dag)

theorem declared (mem : d ∈ c.defs) :
    ∃ k ∈ c.sites, Nonempty (Body c.header c.state d k) :=
  c.toHeaderCertificate.declared mem

theorem meaning (v R ρ δ μ) :
    Meaning c.header v R ρ c.state.goal δ μ :=
  c.toHeaderCertificate.meaning v R ρ δ μ

theorem not_blocked : blocked c.header c.state.goal = false :=
  c.toHeaderCertificate.not_blocked

end Certificate

theorem checked (ok : check source dag = some t) :
    ∃ c : Certificate source dag, c.state.goal = t ∧
      Usage.run c.caller.flow [] = some [] ∧
      (∀ v R ρ δ μ, Meaning c.header v R ρ t δ μ) ∧ blocked c.header t = false := by
  obtain ⟨c,rfl⟩ := certificate ok
  exact ⟨c,rfl,(Index.verifiedIn c.verified).2,c.meaning,c.not_blocked⟩

theorem reject_void : check source dag ≠ some (.allTy (.tvar 0)) := by
  intro ok
  obtain ⟨_,_,_,meaning,_⟩ := checked ok
  exact meaning (fun _ => False) (fun _ _ => False) (fun _ => 0) (fun _ => False) noMotives False

#print axioms checkedHeader
#print axioms certificate
#print axioms Certificate.declared
#print axioms Certificate.meaning
#print axioms checked
#print axioms reject_void
end No.EventText.DefinitionChain

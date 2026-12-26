import RoutingMember
import RoutingDemand

/- Tokens store binder levels in the full context. Kernel usage
   counts linear slots only. Relate them at every scope change. -/
namespace No.Routing.Proposal
set_option autoImplicit false
open Core Footprint

private def rank (Γ : Scope) (d : Nat) (z : Nat × Nat) :=
  ((grades Γ).take (d-1-z.2)).countP Quantitative.linear

def live (Γ : Scope) (d : Nat) (env : Tokens) (i : Nat) :=
  env.countP (fun z => rank Γ d z == i)

structure Linked (s : Supply) (Γ : Scope) (d : Nat) (env : Tokens) : Prop where
  before : Before env d
  aligned : ∀ z ∈ env, ∃ a n, s[z.1]? = some (a,n) ∧ Γ[d-1-z.2]? = some (a,true)
  once : ∀ i, live Γ d env i ≤ 1

variable {s t : Supply} {a b : Ty} {Γ : Scope} {d k i : Nat} {env mid rest : Tokens}

private theorem Linked.sub (h : Linked s Γ d env) (sub : mid.Sublist env) :
    Linked s Γ d mid :=
  ⟨fun _ y => h.before _ (sub.subset y),fun _ y => h.aligned _ (sub.subset y),
    fun i => Nat.le_trans sub.countP_le (h.once i)⟩

private theorem raised (h : Before env d) (q : Bool) (i : Nat) :
    live ((a,q)::Γ) (d+1) env (if q then i+1 else i) = live Γ d env i := by
  apply List.countP_congr
  intro z mem
  have step : d+1-1-z.2 = (d-1-z.2)+1 := by have := h z mem; omega
  simp only [rank,step]
  cases q <;> simp [grades,Quantitative.linear,grade]

private theorem absent (h : Before env d) :
    live ((a,true)::Γ) (d+1) env 0 = 0 := by
  apply List.countP_eq_zero.mpr
  intro z mem
  have step : d+1-1-z.2 = (d-1-z.2)+1 := by have := h z mem; omega
  simp only [rank,step]
  simp [grades,Quantitative.linear,grade]

private theorem Linked.many (h : Linked s Γ d env) :
    Linked s ((a,false)::Γ) (d+1) env := by
  refine ⟨fun z hz => Nat.lt_succ_of_lt (h.before z hz),?_,
    fun j => Nat.le_trans (Nat.le_of_eq (raised (a:=a) (Γ:=Γ) h.before false j)) (h.once j)⟩
  intro z mem
  obtain ⟨c,n,slot,atZ⟩ := h.aligned _ mem
  refine ⟨c,n,slot,?_⟩
  rw [show d+1-1-z.2 = (d-1-z.2)+1 by have := h.before z mem; omega]
  exact atZ

private theorem put_type (up : put s a = (k,t)) :
    (∃ n, t[k]? = some (a,n)) ∧
      ∀ (i : Nat) (b : Ty) (n : Nat), s[i]? = some (b,n) → ∃ m, t[i]? = some (b,m) := by
  unfold put at up
  split at up
  · rename_i _ find
    cases up
    obtain ⟨lt,eq⟩ := Array.findIdx?_eq_some_iff_findIdx_eq.mp find
    subst k
    have ty := beq_iff_eq.mp (Array.findIdx_getElem (w:=lt))
    constructor
    · rw [Array.getElem?_modify,if_pos rfl,Array.getElem?_eq_getElem lt]; exact ⟨_,rfl⟩
    intro i b n h
    rw [Array.getElem?_modify]
    split
    · next eq =>
      subst i
      rw [Array.getElem?_eq_getElem lt] at h
      rw [Array.getElem?_eq_getElem lt]
      have same : a = b := ty.symm.trans (congrArg Prod.fst (Option.some.inj h))
      simp [same]
    exact ⟨n,h⟩
  · cases up
    refine ⟨⟨1,by simp⟩,fun i b n h => ⟨n,?_⟩⟩
    rw [Array.getElem?_push,if_neg (Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp h).choose)]
    exact h

private theorem enter (h : Before env d) (i : Nat) :
    live ((a,true)::Γ) (d+1) ((k,d)::env) i =
      if i = 0 then 1 else live Γ d env (i-1) := by
  rw [live,List.countP_cons]
  have head : rank ((a,true)::Γ) (d+1) (k,d) = 0 := by simp [rank]
  rw [head]
  cases i with
  | zero =>
    have eq := absent (a:=a) (Γ:=Γ) h
    unfold live at eq
    simp [eq]
  | succ i =>
    have eq := raised (a:=a) (Γ:=Γ) h true i
    unfold live at eq
    simpa using eq

private theorem Linked.bind (h : Linked s Γ d env) (up : put s a = (k,t)) :
    Linked t ((a,true)::Γ) (d+1) ((k,d)::env) := by
  obtain ⟨⟨n,slot⟩,grow⟩ := put_type up
  refine ⟨?_,?_,?_⟩
  · intro z mem
    rcases List.mem_cons.mp mem with rfl|inside
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (h.before _ inside)
  · intro z mem
    rcases List.mem_cons.mp mem with rfl|inside
    · exact ⟨a,n,slot,by simp⟩
    obtain ⟨b,u,atK,atZ⟩ := h.aligned _ inside
    obtain ⟨m,saved⟩ := grow _ _ _ atK
    refine ⟨b,m,saved,?_⟩
    rw [show d+1-1-z.2 = (d-1-z.2)+1 by have := h.before z inside; omega]
    exact atZ
  intro j
  rw [enter h.before]
  split
  · exact Nat.le_refl _
  exact h.once _

variable {p : Pick} {e : Evidence}

private theorem Assigned.sub (h : Assigned d env p e rest) : rest.Sublist env := by
  induction h with
  | unrestricted => exact List.Sublist.refl _
  | linear => exact List.erase_sublist
  | many _ ih | fst _ ih | snd _ ih | pair _ _ ih _ => exact ih
  | app _ sub _ _ _ ih => exact ih.trans sub
  | bind _ before ih =>
    rcases List.sublist_cons_iff.mp ih with yes|⟨tail,rfl,_⟩
    · exact yes
    exact (Nat.lt_irrefl _ (before _ List.mem_cons_self)).elim

-- Allocation replaces an abstract linear key by the nearest available
-- binder. Link the resulting variable to its actual grade and type.
private theorem Linked.read {x : Nat × Nat} {n}
    (valid : Linked s Γ d env) (key : s[k]? = some (a,n))
    (found : env.find? (·.1 == k) = some x) : Γ[d-1-x.2]? = some (a,true) := by
  obtain ⟨_,_,slot,atX⟩ := valid.aligned x (List.mem_of_find?_eq_some found)
  have xk : x.1 == k := List.find?_some (p:=fun t : Nat × Nat => t.1 == k) found
  rw [beq_iff_eq.mp xk] at slot
  cases Option.some.inj (key.symm.trans slot)
  exact atX

theorem FitsRule.member {r : Rule Γ a} (fit : FitsRule r p)
    (h : Assigned d env p e rest) (valid : Linked s Γ d env)
    (auth : Scoped s Γ a p) : Member r e := by
  induction fit generalizing s d env e rest with
  | many =>
    cases h
    cases auth with | many hit => exact .read hit
  | linear =>
    cases h with
    | linear found => cases auth with | linear key => exact .read (valid.read key found)
  | lam _ ih =>
    cases h with
    | many inner => cases auth with | lam child => exact .lam (ih inner valid.many child)
  | bind _ ih =>
    cases h with
    | bind inner _ =>
      cases auth with | bind up child => exact .lam (ih inner (valid.bind up) child)
  | app _ _ left right =>
    cases h with
    | app fn sub arg _ =>
      cases auth with
      | app fs xs => exact .app (left fn valid fs) (right arg (valid.sub sub) xs)
  | pair _ _ l r =>
    cases h with
    | pair hl hr => cases auth with | pair x y => exact .pair (l hl valid x) (r hr valid y)
  | fst _ ih => cases h with
    | fst inner => cases auth with | fst child => exact .fst (ih inner valid child)
  | snd _ ih => cases h with
    | snd inner => cases auth with | snd child => exact .snd (ih inner valid child)
  | left _ ih => exact .left (ih h valid auth)
  | right _ ih => exact .right (ih h valid auth)

theorem Assigned.checked (h : Assigned d env p e rest) (valid : Linked s Γ d env)
    (auth : Scoped s Γ a p) :
    Core.check (types Γ) a e = true ∧
      ∃ used, Uses (Quantitative.flow (grades Γ) a e) used ∧
        ∀ i, used i + live Γ d rest i = live Γ d env i := by
  induction h generalizing s Γ a with
  | unrestricted =>
    cases auth with
    | many hit =>
      refine ⟨by simp [Core.check,types,hit],zero,?_,by simp [zero]⟩
      simp [Quantitative.flow,Quantitative.lookup,grades,hit,grade]
      exact .skip
  | @linear d env k x found =>
    cases auth with
    | linear key =>
      have mem := List.mem_of_find?_eq_some found
      have atX := valid.read key found
      refine ⟨by simp [Core.check,types,atX],singleton (rank Γ d x),?_,?_⟩
      · simp [Quantitative.flow,Quantitative.lookup,grades,atX,rank,grade]
        exact .read
      intro j
      unfold live
      rw [(List.perm_cons_erase mem).countP_eq (fun z => rank Γ d z == j),List.countP_cons]
      simp only [Footprint.singleton,beq_iff_eq]
      by_cases eq : j = rank Γ d x
      · simp [eq,Nat.add_comm]
      simp [eq,Ne.symm eq]
  | many inner ih =>
    cases auth with
    | lam sc =>
      obtain ⟨ok,used,flow,counts⟩ := ih valid.many sc
      refine ⟨ok,used,flow,fun j => ?_⟩
      rw [← raised (a:=_) (valid.sub inner.sub).before false j,← raised (a:=_) valid.before false j]
      exact counts j
  | @bind depth env k b e rest body fresh ih =>
    cases auth with
    | bind up sc =>
      rename_i t domain result
      obtain ⟨ok,used,flow,counts⟩ := ih (valid.bind up) sc
      have first := counts 0
      rw [absent fresh,enter valid.before] at first
      refine ⟨ok,lower used,Uses.bind flow (by simpa using first),fun j => ?_⟩
      have next := counts (j+1)
      rw [enter valid.before] at next
      have step := raised (Γ:=Γ) (a:=domain) fresh true j
      simp only [if_true] at step
      rw [step] at next
      simpa [lower] using next
  | @app d env mid rest q a f t l r fn before arg shared left right =>
    cases auth with
    | app fs xs =>
      obtain ⟨ok,u,hf,c⟩ := left valid fs
      obtain ⟨typed,v,hx,g⟩ := right (valid.sub before) xs
      refine ⟨Bool.and_eq_true_iff.mpr ⟨ok,typed⟩,merge u v,?_,?_⟩
      · have dis : disjoint u v := by
          intro j
          have := valid.once j
          have := c j
          have := g j
          omega
        apply Uses.seq hf _ dis
        cases q with
        | true => exact hx
        | false =>
          have none : v = zero := by
            funext j
            have cost := g j
            rw [shared rfl] at cost
            unfold zero
            omega
          rw [none] at hx ⊢
          exact .many hx
      intro j
      rw [merge,Nat.add_assoc,g,c]
  | pair _ _ l r =>
    cases auth with
    | pair x y =>
      obtain ⟨a,u,h,c⟩ := l valid x
      obtain ⟨b,v,g,f⟩ := r valid y
      have same : u = v := funext fun j => Nat.add_right_cancel ((c j).trans (f j).symm)
      subst v
      exact ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,u,.alt h g,c⟩
  | fst inner ih => cases auth with | fst sc => exact ih valid sc
  | snd inner ih => cases auth with | snd sc => exact ih valid sc

-- The actual first root, with no runtime validation premise. This
-- precedes source naming, event graph recovery and LF projection.
theorem member_root {globals : Ctx} {r : Rule (outer globals) a} {rows : Table}
    {fuel left : Nat} {row : Demand}
    (hit : (gather #[] r).run fuel = some (rows,left))
    (kept : rows[0]? = some (row,p)) (room : cost 0 p ≤ left) :
    ∃ e, propose r fuel = some e ∧ Member r e ∧
      Quantitative.verify globals (List.replicate globals.length .many) a e [] = some [] := by
  obtain ⟨e,selected,auth,assigned⟩ := closed hit kept room
  have linked : Linked #[] (outer globals) 0 [] := by
    constructor <;> simp [Before,live]
  obtain ⟨ok,x,usage,counts⟩ := assigned.checked linked auth
  have none : x = full 0 := by
    funext i
    simpa [live,full,Usage.units] using counts i
  have proof := (Footprint.exhausts 0 _).mpr (none ▸ usage :
    Uses (Quantitative.flow (grades (outer globals)) a e) (full 0))
  have ty : types (outer globals) = globals := by simp [types,outer,Function.comp_def]
  have qs : grades (outer globals) = List.replicate globals.length .many := by
    simp [grades,outer,Function.comp_def,grade,List.map_const']
  rw [ty] at ok
  rw [qs] at proof
  have fit := gathered_fits (by simp [Positive]) hit (Array.mem_of_getElem? kept)
  refine ⟨e,selected,fit.member assigned linked auth,?_⟩
  simpa [Quantitative.verify,ok,List.countP_replicate,Quantitative.linear] using proof

theorem checked_root {globals : Ctx} {r : Rule (outer globals) a} {rows : Table}
    {fuel left : Nat} {row : Demand}
    (hit : (gather #[] r).run fuel = some (rows,left))
    (kept : rows[0]? = some (row,p)) (room : cost 0 p ≤ left) :
    ∃ e, propose r fuel = some e ∧
      Quantitative.verify globals (List.replicate globals.length .many) a e [] = some [] := by
  obtain ⟨e,selected,_,checked⟩ := member_root hit kept room
  exact ⟨e,selected,checked⟩

#print axioms FitsRule.member
#print axioms member_root
#print axioms Assigned.checked
#print axioms checked_root
end No.Routing.Proposal

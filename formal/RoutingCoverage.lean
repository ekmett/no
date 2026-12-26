import Applications
import RoutingRetention
import RoutingUsage

/- Start with concrete evidence decoded from an existing routing rule.
   Count the used linear positions of each type, keeping binder order
   and the grading of function arguments. -/
namespace No.Routing.Proposal
set_option autoImplicit false
open Core Footprint

-- Only the selected syntax matters. A choice may have unused arms
-- outside this fragment.
def Fragment : Evidence → Prop
  | .var _ => True
  | .lam t | .fst _ t | .snd _ t => Fragment t
  | .app _ _ f x | .pair f x => Fragment f ∧ Fragment x
  | _ => False

-- One entry per concrete linear position. Multiple positions may
-- look up the same key, including a freshly introduced binder.
structure Keys (s : Supply) (Γ : Scope) (ks : List Nat) : Prop where
  atRead : ∀ (i : Nat) (a : Ty), (members true Γ)[i]? = some a →
    ∃ k, ks[i]? = some k ∧ s.findIdx? (·.1 == a) = some k
  stock : ∀ k, ks.count k ≤ limit s k

def totals : List Nat → Usage.Counts → Counts
  | [],_ => fun _ => 0
  | k::ks,x => fun j => totals ks (Footprint.lower x) j + if j = k then x 0 else 0

variable {s t : Supply} {a b : Ty} {Γ : Scope} {i k : Nat} {ks : List Nat}
    {u w : Usage.Counts}

private theorem put_preserves (up : put s a = (k,t)) :
    t.findIdx? (·.1 == a) = some k ∧
    ∀ (b : Ty) (i : Nat), s.findIdx? (·.1 == b) = some i → t.findIdx? (·.1 == b) = some i := by
  unfold put at up
  split at up
  · rename_i _ found
    cases up
    have same : (s.modify k (fun v => (a,v.2+1))).map Prod.fst = s.map Prod.fst := by
      apply Array.ext_getElem?
      intro j
      rw [Array.getElem?_map,Array.getElem?_modify,Array.getElem?_map]
      split
      · next eq =>
        subst j
        obtain ⟨lt,atK,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
        rw [Array.getElem?_eq_getElem lt]
        simp [beq_iff_eq.mp atK]
      rfl
    have eq (b : Ty) := congrArg (Array.findIdx? (· == b)) same
    simp only [Array.findIdx?_map,Function.comp_def] at eq
    exact ⟨(eq a).trans found,fun b _ h => (eq b).trans h⟩
  · rename_i absent
    cases up
    constructor
    · simp [Array.findIdx?_push,absent]
    intro b i h
    simp [Array.findIdx?_push,h]

private theorem Keys.bind (keys : Keys s Γ ks) (up : put s a = (k,t)) :
    Keys t ((a,true)::Γ) (k::ks) := by
  obtain ⟨here,prior⟩ := put_preserves up
  constructor
  · rintro (_|j) b hit
    · have : b = a := by simpa [members,eq_comm] using hit
      exact this.symm ▸ ⟨k,rfl,here⟩
    obtain ⟨i,pos,h⟩ := keys.atRead j b (by simpa [members] using hit)
    exact ⟨i,pos,prior _ _ h⟩
  intro j
  rw [(grow up).2,List.count_cons,one]
  exact Nat.add_le_add (keys.stock _) (by by_cases eq : j = k; simp [eq]; simp [eq,Ne.symm eq])

private theorem Keys.many (keys : Keys s Γ ks) : Keys s ((a,false)::Γ) ks :=
  ⟨by simpa [members] using keys.atRead,keys.stock⟩

private theorem Keys.fits {f : Usage.Flow} (h : Keys s Γ ks) (valid : Uses f u) :
    Fits s (totals ks u) := by
  intro j
  apply Nat.le_trans _ (h.stock j)
  clear h
  have small := valid.bit
  clear valid
  induction ks generalizing u with
  | nil => simp [totals]
  | cons k ks ih =>
    have le := ih (u:=Footprint.lower u) (fun j => small (j+1))
    rw [totals,List.count_cons]
    apply Nat.add_le_add le
    by_cases same : j = k
    · subst j; simpa using small 0
    simp [same]

private theorem totals_zero (ks) : totals ks zero = fun _ => 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [totals,show Footprint.lower zero = zero by rfl,ih,zero]

private theorem totals_one (hit : ks[i]? = some k) :
    totals ks (Footprint.singleton i) = one k := by
  induction ks generalizing i with
  | nil => cases hit
  | cons j ks ih =>
    cases i with
    | zero =>
      cases hit
      rw [totals,show Footprint.lower (Footprint.singleton 0) = zero by
        funext i; simp [Footprint.lower,Footprint.singleton,zero],totals_zero]
      simp [Footprint.singleton]; rfl
    | succ i =>
      have eq : Footprint.lower (Footprint.singleton (i+1)) = Footprint.singleton i := by
        funext j; simp [Footprint.lower,Footprint.singleton]
      rw [totals,eq,ih (i:=i) hit]
      simp [Footprint.singleton]

private theorem totals_merge (ks : List Nat) (u w) :
    totals ks (merge u w) = fun j => totals ks u j + totals ks w j := by
  induction ks generalizing u w with
  | nil => rfl
  | cons k ks ih =>
    funext j
    rw [totals,totals,totals,show Footprint.lower (merge u w) =
      merge (Footprint.lower u) (Footprint.lower w) from rfl,ih]
    dsimp only [merge]; split <;> omega

-- Restore skips exactly the positions of the other grade. A checked
-- variable cannot be the index returned by falling off the list.
private theorem restored {q : Bool}
    (hit : (types Γ)[restore q Γ i]? = some a) :
    Γ[restore q Γ i]? = some (a,q) ∧ (members q Γ)[i]? = some a := by
  induction Γ generalizing i with
  | nil => simp [types] at hit
  | cons y Γ ih =>
    obtain ⟨b,t⟩ := y
    by_cases eq : t = q
    · subst t
      cases i with
      | zero => simp [types,restore] at hit; simp [members,restore,hit]
      | succ i =>
        simp only [types,List.map_cons,restore,if_true,List.getElem?_cons_succ] at hit
        simpa [members,restore] using ih hit
    simp only [types,List.map_cons,restore,if_neg eq,List.getElem?_cons_succ] at hit
    simpa [members,restore,eq] using ih hit

def Realized (Γ : Scope) (a : Ty) (e : Evidence) (u : Usage.Counts) :=
  Fragment e ∧ Core.check (types Γ) a e = true ∧ Uses (Quantitative.flow (grades Γ) a e) u

private theorem at_variable {q : Bool}
    (keys : Keys s Γ ks) (ok : Realized Γ a (.var (restore q Γ i)) u) :
    Feasible s (Γ:=Γ) (a:=a) (.read q) (totals ks u) := by
  obtain ⟨_,typed,usage⟩ := ok
  have hit : (types Γ)[restore q Γ i]? = some a := of_decide_eq_true typed
  obtain ⟨slot,member⟩ := restored hit
  obtain ⟨_,gradeAt,rank⟩ := restore_hit member
  simp only [Quantitative.flow,Quantitative.lookup,gradeAt] at usage
  cases q
  · cases usage
    rw [totals_zero]
    exact .many (List.mem_of_getElem? slot)
  rw [rank rfl] at usage
  cases usage
  obtain ⟨k,atI,find⟩ := keys.atRead i a member
  rw [totals_one atI]
  exact .linear find

private theorem application {f r : Evidence} {q : Bool} (valid : Realized Γ b (.app (grade q) a f r) u) :
    ∃ x y, Realized Γ (.arr a b (grade q)) f x ∧ Realized Γ a r y ∧
      (q = false → y = zero) ∧ u = merge x y := by
  obtain ⟨⟨l,r⟩,typed,usage⟩ := valid
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp typed
  cases usage with
  | seq head arg split =>
    cases q
    · cases arg with
      | many body => exact ⟨_,_,⟨l,left,head⟩,⟨r,right,body⟩,fun _ => rfl,rfl⟩
    exact ⟨_,_,⟨l,left,head⟩,⟨r,right,arg⟩,by simp,rfl⟩

-- No claim about unchosen syntax. Even a choice with a blocked arm
-- contributes every vector attained through the other arm.
theorem feasible {r : Rule Γ a} {exponent on : Nat} {v : Values}
    (keys : Keys s Γ ks)
    (ok : Realized Γ a ((build exponent r on i).term v) u) :
    Feasible s r (totals ks u) := by
  have fits := keys.fits ok.2.2
  induction r generalizing ks s u on i with
  | @read Γ a lin =>
    cases lin
    · exact at_variable (i:=(ChoiceTape.lookup (available Γ false a) on i).pick v) keys ok
    exact at_variable (i:=(v (ReadMask.lookup (Permutation.mask (available Γ true a)) on i).weight).log2) keys ok
  | @lam domain Γ out q body ih =>
    cases q
    · obtain ⟨syntax',typed,uses⟩ := ok
      have good : Realized ((domain,false)::Γ) out ((build exponent body on i).term v) u :=
        ⟨syntax',typed,uses⟩
      exact .lam (ih keys.many good fits)
    obtain ⟨syntax',typed,uses⟩ := ok
    cases up : put s domain with
    | mk k inner =>
      cases uses with
      | @bind _ z child once =>
        have good : Realized ((domain,true)::Γ) out ((build exponent body on (i+3)).term v) z :=
          ⟨syntax',typed,child⟩
        have extended := keys.bind up
        have earlier := ih extended good (extended.fits good.2.2)
        apply Feasible.bind up _ fits
        simpa only [totals,once,one] using earlier
  | @app Γ domain result q f t lf rx =>
    let j := if q then i+2 else i
    let k := j + (build exponent f on j).slots.length
    have term : (build exponent (Rule.app q f t) on i).term v =
        .app (grade q) domain ((build exponent f on j).term v) ((build exponent t on k).term v) :=
      by cases q <;> rfl
    rw [term] at ok
    obtain ⟨x,y,fn,arg,none,rfl⟩ := application ok
    rw [totals_merge] at fits ⊢
    refine .app (lf keys fn (keys.fits fn.2.2)) (rx keys arg (keys.fits arg.2.2)) ?_ fits
    exact fun h => by rw [none h,totals_zero]
  | @pair Γ a b l r lhs rhs =>
    have term : (build exponent (.pair l r) on i).term v =
        .pair ((build exponent l on i).term v)
          ((build exponent r on (i+(build exponent l on i).slots.length)).term v) := rfl
    rw [term] at ok
    obtain ⟨⟨x,y⟩,typed,uses⟩ := ok
    obtain ⟨lt,rt⟩ := Bool.and_eq_true_iff.mp typed
    cases uses with
    | alt xl yr =>
      exact .pair (lhs keys ⟨x,lt,xl⟩ fits) (rhs keys ⟨y,rt,yr⟩ fits)
  | fst p ih | snd p ih =>
    obtain ⟨a,b,c⟩ := ok
    first
    | exact .fst (ih (on:=on) (i:=i) keys ⟨a,b,c⟩ fits)
    | exact .snd (ih (on:=on) (i:=i) keys ⟨a,b,c⟩ fits)
  | choice l r ll rr =>
    simp only [build] at ok
    split at ok
    · exact .left (ll keys ok fits)
    exact .right (rr keys ok fits)
  | inl t _ | inr t _ | cases _ _ _ _ _ _ => exact False.elim ok.1

theorem covered {r : Rule Γ a} {exponent on fuel left : Nat} {v : Values} {rows : Table}
    (keys : Keys s Γ ks) (hit : (gather s r).run fuel = some (rows,left))
    (ok : Realized Γ a ((build exponent r on i).term v) u) :
    Retains s rows (totals ks u) :=
  retained (feasible keys ok) hit

variable {globals : Ctx} {source : String} {inputs xs : List Nat} {fuel left : Nat} {rows : Table}

-- Transfer from the exact arithmetic record. An empty context of linear
-- binders has a single possible demand, even for a reusable signature.
theorem record_covered {r : Rule (outer globals) a}
    (ready : Record.prepare ((assemble r r.bits).plan source r.bits) inputs = some xs)
    (valid : Record.check ((assemble r r.bits).plan source r.bits) inputs = true)
    (syntaxOk : Fragment ((assemble r r.bits).term (Record.values xs)))
    (hit : (gather #[] r).run fuel = some (rows,left)) :
    ∃ p, rows[0]? = some (#[],p) := by
  have checked := transfer r ready valid
  have ty : types (outer globals) = globals := by simp [types,outer,Function.comp_def]
  have qs : grades (outer globals) = List.replicate globals.length .many := by
    simp [grades,outer,Function.comp_def,grade,List.map_const']
  unfold Quantitative.verify at checked
  split at checked <;> try contradiction
  rename_i tests
  obtain ⟨_,uses,_⟩ := Footprint.extract checked
  have none : members true (outer globals) = [] := by
    suffices ∀ gs, members true (outer gs) = [] from this globals
    intro gs
    induction gs with
    | nil => rfl
    | cons x xs ih => simpa [outer,members] using ih
  have keys : Keys #[] (outer globals) [] := by
    constructor
    · simp [none]
    simp
  rw [← qs] at uses
  have shape := covered (exponent:=r.bits-1) (on:=1) (i:=(prefixSlots r.bits).length)
    (v:=Record.values xs) keys hit ⟨syntaxOk,ty.symm ▸ tests.2.2,uses⟩
  obtain ⟨_,_,_,_,mem⟩ := shape
  have has : ∃ first, rows[0]? = some first := ⟨_,Array.getElem?_eq_getElem (Array.size_pos_of_mem mem)⟩
  obtain ⟨⟨d,p⟩,found⟩ := has
  have kept := gathered (by simp [Positive]) hit _ (Array.mem_of_getElem? found)
  have empty : d = #[] := Array.eq_empty_of_size_eq_zero kept.size
  exact ⟨p,by rw [found,empty]⟩

-- The compiler stores a rule only for its routing path. The chosen
-- representative may differ from the accepted term. This conclusion
-- precedes conversion to source syntax, projection and display.
theorem compiler_covered {sig : EventText.Signature} (c : Applications.Compiler source sig)
    (routing : c.route.isSome) (ready : Record.prepare c.tape inputs = some xs)
    (valid : Record.check c.tape inputs = true)
    (syntaxOk : Fragment (c.evidence (Record.values xs)))
    (hit : (gather #[] (c.route.get routing).val).run fuel = some (rows,left)) :
    ∃ p, rows[0]? = some (#[],p) ∧ (cost 0 p ≤ left →
      ∃ e, propose (c.route.get routing).val fuel = some e ∧
        Quantitative.verify sig.globals (List.replicate sig.globals.length .many)
          sig.target.ty e [] = some []) := by
  obtain ⟨tape,_,read⟩ := (c.route.get routing).property
  rw [tape] at ready valid
  rw [read] at syntaxOk
  obtain ⟨p,found⟩ := record_covered ready valid syntaxOk hit
  exact ⟨p,found,checked_root hit found⟩

#print axioms feasible
#print axioms covered
#print axioms record_covered
#print axioms compiler_covered
end No.Routing.Proposal

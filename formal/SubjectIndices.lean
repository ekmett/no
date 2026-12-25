import SubjectSplit
import CoverageMatrix
import AliasVisit

/- Recheck a chosen nullary constructor against all occurrences of
   the subject. Only resolved, typed operands of one caller participate
   in this comparison. An unresolved projection cannot refute a slot. -/
namespace No.Eliminators.SubjectSplit
open Explicit (Raw)
open Coverage Schedule

-- Each placeholder i stands for the argument expression at one site.
-- ANF may reuse a computed wire at different expected scalar types.
def coordinate (wire : Nat → Nat) (direct : Nat → Bool) (i : Nat) :=
  (wire i, if direct (wire i) then none else some i)

variable {α : Type} {key : Nat → Nat × Option Nat} {read : Nat → α}
  {all kept : List (Nat × α)}

def Fits (read : Nat → α) (rows : List (Nat × α)) :=
  ∀ r ∈ rows, read r.1 = r.2

def Consistent (key : Nat → Nat × Option Nat) (rows : List (Nat × α)) :=
  ∀ a ∈ rows, ∀ b ∈ rows, key a.1 = key b.1 → a.2 = b.2

-- Values are conversion classes at the actual domains. Choosing among
-- the supplied spellings can change visibility. It must not change the
-- value, and a missing representative cannot close the branch.
theorem group (shared : ∀ a ∈ all, ∀ b ∈ all, key a.1 = key b.1 → read a.1 = read b.1)
    (source : kept ⊆ all) (covers : ∀ a ∈ all, ∃ b ∈ kept, key a.1 = key b.1) :
    Fits read all ↔ Consistent key all ∧ Fits read kept := by
  constructor
  · intro ok
    exact ⟨fun a ha b hb eq => (ok a ha).symm.trans ((shared a ha b hb eq).trans (ok b hb)),
      fun a ha => ok a (source ha)⟩
  · rintro ⟨agree,ok⟩ a ha
    obtain ⟨b,hb,eq⟩ := covers a ha
    exact (shared a ha b (source hb) eq).trans ((ok b hb).trans (agree a ha b (source hb) eq).symm)

-- Replacing the spelling used for a shared coordinate needs both
-- checked term and domain agreement. Visibility itself is external.
theorem spelling {bindings : List (Nat × P)} {a b : Nat × P}
    (ok : Consistent key bindings) (ha : a ∈ bindings) (hb : b ∈ bindings)
    (same : key a.1 = key b.1) {σ : Signature} {x y A B : Raw} {u}
    (source : σ.agrees x (DataView.raw a.2)) (other : σ.agrees y (DataView.raw b.2))
    (typed : σ.check A x = some u) (domain : σ.agrees A B) :
    σ.check B x = some u ∧ EventText.Join σ.env x y ∧
      ∀ t, σ.agrees t x ↔ σ.agrees t y := by
  rw [ok a ha b hb same] at source
  have eq : σ.agrees x y := Eq.trans source (Eq.symm other)
  refine ⟨Signature.convert typed domain,Signature.common eq,?_⟩
  unfold Signature.agrees at *
  intro t
  rw [eq]

-- Rigid first-order trees after exposing aliases. Coverage.bindings
-- alone drops shape mismatches and thus cannot certify success.
def shape : P → P → Prop
  | .var _,_ => True
  | .symbol i,.symbol j => i = j
  | .app f x,.app g y => shape f g ∧ shape x y
  | _,_ => False

private theorem decomposed (s : Sub) (p t : P) :
    act s p = t ↔ shape p t ∧ Fits s (bindings p t) := by
  induction p generalizing t <;> cases t <;>
    simp_all [act,shape,Fits,bindings] <;> grind

-- One written index and one declared index. Multiple sites may use
-- the same constructor result, with different caller expressions.
structure IndexPair where
  written : P
  declared : P
  pattern : P
  expected : P

def IndexPair.checked (g : Graph.Table) (stop n : Nat) (r : IndexPair) :=
  DataView.project g stop n r.written = some r.pattern ∧
  DataView.project g stop n r.declared = some r.expected ∧
  Closed r.declared ∧ Closed r.expected

def IndexPair.holds (g : Graph.Table) (stop : Nat) (args : List Raw) (r : IndexPair) :=
  (g.signature stop).agrees (instantiate args 0 (DataView.raw r.written)) (DataView.raw r.declared)

private theorem fixed {p : P} (h : Closed p) (args : List Raw) (s : Sub) :
    instantiate args 0 (DataView.raw p) = DataView.raw p ∧ act s p = p := by
  induction p with
  | var => simp [Closed,vars] at h
  | symbol => rw [DataView.raw]; split <;> simp [instantiate,act]
  | app f x l r =>
    simp only [Closed,vars,List.append_eq_nil_iff] at h
    simp [DataView.raw,instantiate,act,l h.1,r h.2]

variable {g : Graph.Table} {stop : Nat} {args : List Raw} {vs : List P} {sites : List IndexPair}

def requirements (sites : List IndexPair) :=
  sites.flatMap fun r => bindings r.pattern r.expected

-- An equivalence for each actual valuation. Consistency of isolated
-- expressions gives no witness for their shared original inputs.
theorem joint {wire : Nat → Nat} {direct : Nat → Bool}
    (scopeOK : g.scoped) (inputs : DataView.operands g stop args = some vs)
    (checked : ∀ r ∈ sites, r.checked g stop args.length)
    (shared : ∀ a ∈ requirements sites, ∀ b ∈ requirements sites,
      wire a.1 = wire b.1 → direct (wire a.1) → assignment vs a.1 = assignment vs b.1)
    {rows : List (Nat × P)} (source : rows ⊆ requirements sites)
    (covers : ∀ a ∈ requirements sites, ∃ b ∈ rows,
      coordinate wire direct a.1 = coordinate wire direct b.1) :
    (∀ r ∈ sites, r.holds g stop args) ↔
      (∀ r ∈ sites, shape r.pattern r.expected) ∧
      Consistent (coordinate wire direct) (requirements sites) ∧ Fits (assignment vs) rows := by
  have repeated : ∀ a ∈ requirements sites, ∀ b ∈ requirements sites,
      coordinate wire direct a.1 = coordinate wire direct b.1 →
        assignment vs a.1 = assignment vs b.1 := by
    intro a ha b hb eq
    simp only [coordinate,Prod.mk.injEq] at eq
    by_cases h : direct (wire a.1)
    · exact shared a ha b hb eq.1 h
    · have same : a.1 = b.1 := by simpa [← eq.1,h] using eq.2
      rw [same]
  rw [← group repeated source covers]
  have each (r : IndexPair) (hr : r ∈ sites) :
      r.holds g stop args ↔ shape r.pattern r.expected ∧
        Fits (assignment vs) (bindings r.pattern r.expected) := by
    obtain ⟨left,right,closed,target⟩ := checked r hr
    have law := DataView.equation scopeOK inputs left right
    rw [(fixed closed args (assignment vs)).1] at law
    simp only [Satisfies,List.forall_mem_singleton,(fixed target args (assignment vs)).2] at law
    exact law.trans (decomposed ..)
  simp only [requirements,Fits,List.mem_flatMap]
  constructor
  · intro ok
    refine ⟨fun r hr => ((each r hr).mp (ok r hr)).1,?_⟩
    rintro a ⟨r,hr,ha⟩
    exact ((each r hr).mp (ok r hr)).2 a ha
  · rintro ⟨agree,ok⟩ r hr
    exact (each r hr).mpr ⟨agree r hr,fun a ha => ok a ⟨r,hr,ha⟩⟩

-- Feed a particular occurrence's ordered indices to dispatch. One
-- declaration prefix must serve the projections and the registered call.
theorem agreed_spine {env : Prefix} (same : env.body = (g.signature stop).env.body)
    (ok : ∀ r ∈ sites, r.holds g stop args) :
    let norm := canonical env (g.signature stop).fuel
    (sites.map (fun r => instantiate args 0 (DataView.raw r.written))).map norm =
      (sites.map (fun r => DataView.raw r.declared)).map norm := by
  intro norm
  rw [List.map_map,List.map_map]
  refine List.map_congr_left fun r hr => ?_
  simp only [Function.comp_apply,norm,canonical,aliases_eq same]
  exact congrArg EventText.indexKey (ok r hr)

open LiteralSpine WordPool ClaimBindings

-- A resolved cast and a signed literal have the same scalar key.
-- Neither can stand for the natural read merely because the word agrees.
theorem scalar {a : Arena} {ofNat i j : Nat} {x y : Head}
    (registered : a[ofNat]? = some .widening) (left : At a ofNat i x)
    (right : At a ofNat j y) (distinct : i ≠ j) (fuel : Nat) :
    (∃ rest, AliasVisit.equal a ofNat i j fuel = some (true,rest)) ↔
      AliasVisit.cost x y ≤ fuel ∧ payload x = payload y := by
  rw [AliasVisit.equal_eq registered left right distinct]
  split
  · rename_i h
    cases x <;> cases y <;> simp [h,payload]
  · rename_i h
    simp [h]

theorem mixed (wire : Nat) (w : Word) (direct : Bool) :
    Consistent (coordinate (fun _ => wire) (fun _ => direct))
      [(0,payload (.nat w)),(1,payload (.cast w))] ↔ direct = false := by
  cases direct <;> simp [Consistent,coordinate,payload]

#print axioms group
#print axioms spelling
#print axioms joint
#print axioms agreed_spine
#print axioms scalar
#print axioms mixed
end No.Eliminators.SubjectSplit

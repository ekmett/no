import OpenLawNeed
import OpenLawTransport
import OpenLawTyping
import Footprint

/- A planner supplies a real checked branch for each free subtree.
   Fixed leaves already carry their original typing and resource checks.
   Composition never relies on a choice of any other branch. -/
namespace No.OpenLaw
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Telescope Scoped Forward products refs)
open EventText (closeLams)
open EventText.Subject.Replay (Has wrap carry)
open Usage (Flow)

variable {q : Request} {s : Service q} {a b x y : Raw}

private theorem alternative {bs : Telescope} {u v : Flow} {r t : Usage.Env}
    (l : Usage.run (wrap bs u) r = some t) (h : Usage.run (wrap bs v) r = some t) :
    Usage.run (wrap bs (.alt u v)) r = some t := by
  induction bs generalizing r t with
  | nil =>
    change Usage.run u r = some t at l
    change Usage.run v r = some t at h
    change Usage.run (.alt u v) r = some t
    simp [Usage.run,l,h]
  | cons b bs ih =>
    obtain ⟨grade,ty⟩ := b
    cases grade
    · exact ih l h
    · have both := ih (Usage.open_binder l) (Usage.open_binder h)
      change Usage.run (.bind (wrap bs (.alt u v))) r = some t
      simp [Usage.run,both]
    · exact ih l h

theorem Service.Branch.pair (l : s.Branch a x) (r : s.Branch b y) :
    s.Branch (.both a b) (.pair x y) := by
  obtain ⟨lx,_,lc,lp⟩ := l
  obtain ⟨ry,_,rc,rp⟩ := r
  refine ⟨?_,_,.pair lc rc,alternative lp rp⟩
  simpa [Scoped,refs,or_imp,forall_and] using And.intro lx ry

theorem Need.Valid.assemble {n : Need} (valid : n.Valid s a)
    (provided : n.Supplied s a x) : n.Fits x ∧ s.Branch a x := by
  induction valid generalizing x with
  | free => exact ⟨trivial,provided⟩
  | fixed checked =>
    rw [Supplied] at provided
    subst x
    exact ⟨rfl,checked⟩
  | both _ _ l r =>
    cases x <;> try contradiction
    obtain ⟨left,right⟩ := provided
    obtain ⟨ml,tl⟩ := l left
    obtain ⟨mr,tr⟩ := r right
    exact ⟨⟨ml,mr⟩,tl.pair tr⟩

theorem Service.Branch.close (ok : s.Branch a x) :
    ∃ u, Has s.signature (closeLams s.binders.length x) (products s.binders a) u ∧
      ∀ rest, Usage.run u rest = some rest := by
  obtain ⟨_,u,checked,paid⟩ := ok
  have valid : ∀ rest, Usage.run (wrap s.binders u) rest = some rest := by
    have used := (Footprint.exhausts 0 _).mp paid
    have empty : Footprint.full 0 = Footprint.zero := by
      funext i; simp [Footprint.full,Footprint.zero,Usage.units]
    rw [empty] at used
    rw [used.run_eq .skip]
    exact fun _ => rfl
  exact ⟨_,(carry (σ:=s.signature) (bs:=s.binders) checked valid rfl).full,valid⟩

variable {body : Raw} {law : Claim}

theorem Observation.proven (o : Observation s law) (scope : Scoped s.binders.length body)
    (selected : select law.directions body = some law.witness) :
    Proven (s.after body) keys (law.equation o.checked.domains) := by
  apply o.checked.installed (by rw [s.exactSignature]; rfl) s.prior.2 (s.library .refl)
  · rw [o.same]
    intro b mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  · rw [o.called,o.origin]
    exact observe_exact (key:=callerKey) rfl scope selected
  · rw [o.stated]
    exact .refl

variable {src : EventText.ModuleSource.Source} (c : Constraints src)

-- The same term checks at the original and expanded types and supplies
-- the definition for all subsequent equations, including repeated pins.
structure Certified (c : Constraints src) (body : Raw) : Prop where
  matchesCaller : c.matches (closeLams c.frame.binders.length body)
  term : ∃ u,
    Has c.frame.signature (closeLams c.frame.binders.length body)
      c.request.layout.header.target.dataRaw u ∧
    Has c.frame.signature (closeLams c.frame.binders.length body)
      c.frame.expanded.dataRaw u ∧ ∀ rest, Usage.run u rest = some rest
  claims : ∀ a ∈ c.request.claims, Proved (c.frame.after body) a

theorem Constraints.assemble (supplied : c.need.Supplied c.frame c.frame.result body) :
    Certified c body := by
  obtain ⟨matchesBody,checked⟩ := c.valid.assemble supplied
  have selected := (c.fits_iff body).mp matchesBody
  obtain ⟨u,typed,paid⟩ := checked.close
  rw [← c.frame.shape] at typed
  refine ⟨(c.matches_iff _).mpr ⟨_,rfl,selected⟩,
    ⟨u,.convert typed ⟨_,.refl,c.frame.exposed⟩,typed,paid⟩,?_⟩
  intro a member
  obtain ⟨o⟩ := c.observed a member
  exact ⟨_,o.proven checked.1 (selected a member)⟩

theorem Certified.equation {c : Constraints src} (h : Certified c body) (a : Claim)
    (mem : a ∈ c.request.claims) :
    let σ := c.frame.after body
    (∃ ds u, Has ((a.equation ds).locals σ)
      (Foundation.equal keys a.carrier a.lhs a.rhs) .universe u ∧
      ∀ rest, Usage.run u rest = some rest) ∧
    ∃ u, Has σ (closeLams a.bs.length (Foundation.witness keys a.carrier a.witness))
      (products a.bs (Foundation.equal keys a.carrier a.lhs a.rhs)) u ∧
      Usage.run u [] = some [] := by
  obtain ⟨ds,proof⟩ := h.claims a mem
  exact ⟨⟨ds,proof.goalUnder (c.frame.library .eq)⟩,proof.typed⟩

-- If all the result branches are fixed, the public equations already
-- determine a caller. No extra choice is needed to exhibit the term.
def Need.Determined : Need → Prop
  | .free => False
  | .fixed _ => True
  | .both l r => l.Determined ∧ r.Determined

private theorem unique {n : Need} (ok : n.Valid s a) (all : n.Determined) :
    ∃ t, n.Supplied s a t ∧ ∀ x, n.Fits x ↔ x = t := by
  induction ok with
  | free => contradiction
  | @fixed a x _ =>
    exact ⟨x,rfl,fun _ => by rw [Need.Fits,eq_comm]⟩
  | both _ _ l r =>
    obtain ⟨x,lx,ox⟩ := l all.1
    obtain ⟨y,ry,oy⟩ := r all.2
    refine ⟨.pair x y,⟨lx,ry⟩,?_⟩
    intro z
    cases z <;> simp [Need.Fits,ox,oy]

theorem Constraints.determined (all : c.need.Determined) :
    ∃ t, Certified c t ∧
      ∀ caller, c.matches caller ↔ caller = closeLams c.frame.binders.length t := by
  obtain ⟨t,provided,only⟩ := unique c.valid all
  have cert := c.assemble provided
  refine ⟨t,cert,fun caller => ?_⟩
  constructor
  · intro hit
    obtain ⟨b,rfl,found⟩ := (c.matches_iff caller).mp hit
    rw [(only b).mp ((c.fits_iff b).mpr found)]
  · rintro rfl
    exact cert.matchesCaller

#print axioms Constraints.determined
#print axioms Need.Valid.assemble
#print axioms Constraints.assemble
#print axioms Certified.equation
end No.OpenLaw

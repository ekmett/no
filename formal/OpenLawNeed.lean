import OpenLawObservation
import SubjectChoice

/- These equivalences constrain the exact caller syntax. They are
   independent of typing, normalization and the choice of an encoding. -/
namespace No.OpenLaw
set_option autoImplicit false
open Explicit (Raw)

namespace Need
variable {old next : Need} {ps : Path} {x y t : Raw}

theorem accepts_iff : old.accepts t ↔ old.Fits t := by
  induction old generalizing t with
  | free | fixed => simp [accepts,Fits]
  | both l r hl hr => cases t <;> simp [accepts,Fits,hl,hr]

-- Inserting one constraint is precisely intersection. In particular,
-- observations on different arms do not restrict each other's values.
theorem insert_iff (ok : old.insert ps x = some next) :
    next.Fits t ↔ old.Fits t ∧ select ps t = some x := by
  induction ps generalizing old next t with
  | nil =>
    cases old with
    | free => cases ok; simp [Fits,select,eq_comm]
    | fixed =>
      simp [insert] at ok
      obtain ⟨rfl,rfl⟩ := ok
      simp [Fits,select,eq_comm]
    | both => contradiction
  | cons side ps ih =>
    cases old <;> cases side <;> simp [insert,Option.bind_eq_some_iff] at ok
    all_goals
      obtain ⟨_,step,rfl⟩ := ok
      cases t <;> simp [Fits,select,ih step,and_assoc,and_left_comm,and_comm]

theorem conflict (ok : old.insert ps x = some next) (diff : x ≠ y) :
    next.insert ps y = none := by
  induction ps generalizing old next with
  | nil =>
    cases old with
    | free => cases ok; simp [insert,diff]
    | fixed =>
      simp [insert] at ok
      obtain ⟨rfl,rfl⟩ := ok
      simp [insert,diff]
    | both => contradiction
  | cons side ps ih =>
    cases old <;> cases side <;> simp [insert,Option.bind_eq_some_iff] at ok
    all_goals
      obtain ⟨_,step,rfl⟩ := ok
      simp [insert,ih step]

-- Every pinned leaf has its own checked body under the original
-- telescope. Free subtrees may be handled by another caller planner.
inductive Valid {q : Request} (s : Service q) : Need → Raw → Prop where
  | free {a : Raw} : Valid s .free a
  | fixed {a x : Raw} : s.Branch a x → Valid s (.fixed x) a
  | both {l r : Need} {a b : Raw} : Valid s l a → Valid s r b → Valid s (.both l r) (.both a b)

theorem insert_valid {q : Request} {s : Service q} {ty a : Raw}
    (h : Valid s old ty) (ok : old.insert ps x = some next)
    (atType : component ps ty = some a) (checked : s.Branch a x) :
    Valid s next ty := by
  induction ps generalizing old next ty with
  | nil =>
    have eq : ty = a := by cases ty <;> simp [component] at atType <;> assumption
    subst ty
    cases old with
    | free => cases ok; exact .fixed checked
    | fixed =>
      simp [insert] at ok
      obtain ⟨_,rfl⟩ := ok
      exact .fixed checked
    | both => contradiction
  | cons side ps ih =>
    cases side
    · cases ty <;> try contradiction
      cases h <;> try contradiction
      all_goals
        simp [insert,Option.bind_eq_some_iff] at ok
        obtain ⟨_,step,rfl⟩ := ok
        refine .both ?_ (ih ?_ step atType) <;> first | assumption | exact .free
    · cases ty <;> try contradiction
      cases h <;> try contradiction
      all_goals
        simp [insert,Option.bind_eq_some_iff] at ok
        obtain ⟨_,step,rfl⟩ := ok
        refine .both (ih ?_ step atType) ?_ <;> first | assumption | exact .free

end Need

variable {q : Request} {s : Service q}

private theorem captured {as : List Claim} {start stop : Need × Budget}
    (ok : as.foldlM (add s) start = some stop) :
    (∀ t, stop.1.Fits t ↔ start.1.Fits t ∧ ∀ a ∈ as, select a.directions t = some a.witness) ∧
    (∀ a ∈ as, Nonempty (Observation s a)) ∧
    (Need.Valid s start.1 s.result → Need.Valid s stop.1 s.result) := by
  induction as generalizing start with
  | nil => cases ok; simp
  | cons a as ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨state,hit,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨o,b⟩,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨next,pin,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨matchesAll,later,valid⟩ := ih tail
    simp only [matchesAll,List.forall_mem_cons,Need.insert_iff pin,o.origin,and_assoc]
    exact ⟨fun _ => trivial,⟨o⟩,later,
      fun h => valid (Need.insert_valid h pin o.carrier o.required)⟩

variable {src : EventText.ModuleSource.Source} (c : Constraints src)

theorem Constraints.fits_iff (t : Raw) :
    c.need.Fits t ↔ ∀ a ∈ c.request.claims, select a.directions t = some a.witness := by
  simpa [Need.Fits] using (captured c.checked).1 t

theorem Constraints.observed (a : Claim) (member : a ∈ c.request.claims) :
    Nonempty (Observation c.frame a) :=
  (captured c.checked).2.1 a member

theorem Constraints.valid : Need.Valid c.frame c.need c.frame.result :=
  (captured c.checked).2.2 .free

theorem Constraints.matches_iff (caller : Raw) :
    c.matches caller ↔ ∃ t, caller = EventText.closeLams c.frame.binders.length t ∧
      ∀ a ∈ c.request.claims, select a.directions t = some a.witness := by
  simp only [Constraints.matches,Option.any_eq_true,Need.accepts_iff,c.fits_iff]
  constructor
  · rintro ⟨t,hit,all⟩
    exact ⟨t,EventText.strip_exact hit,all⟩
  · rintro ⟨t,rfl,all⟩
    exact ⟨t,EventText.Subject.Replay.strip_lams _ _,all⟩

#print axioms Need.insert_iff
#print axioms Need.conflict
#print axioms Constraints.valid
#print axioms Constraints.observed
#print axioms Constraints.matches_iff
end No.OpenLaw

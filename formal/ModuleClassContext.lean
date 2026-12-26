import ModuleClassHeads

/- A request names one operand of a visible call. Only a completed
   spine can consume it. Introductions and operands of a private
   specialization start with no request. -/
namespace No.ModuleClassContext
set_option autoImplicit false
open EventText EventText.Classes EventText.ModuleClassAssembly
open ModuleClassDeclarations (Certificate)
open ModuleClassHeads
open Index (Proof)
open PlanTree (Scope)
open ModuleClassClosed.Forcing (atArg)

abbrev Request := Option (Nat × Nat)

inductive Phase where
  | prefixOf (o : Origin)
  | ready (r : Request)
  deriving DecidableEq

def request : Origin → Request
  | .visible slot given => some (slot,given)
  | _ => none

def advance : Origin → Origin
  | .plain => .plain
  | .visible slot given => .visible slot (given+1)
  | .privateCall slot extra carrier => .privateCall slot (extra+1) carrier

def permitted {p : Probe} (c : Certificate p) : Origin → Request → Bool
  | .privateCall child extra carrier, some (parent,given) =>
    match c.registration.header.objects[parent]?,c.registration.header.objects[child]? with
    | some (_,f),some (_,g) => atArg f g given extra carrier
    | _,_ => false
  | .privateCall .., none => false
  | _,_ => true

variable {a : Assembly} {c : Certificate a.probe}

set_option autoImplicit true in
inductive Valid (a : Assembly) (c : Certificate a.probe) : Phase → Nat → Bool → Proof → Prop where
  | leaf : Leaf a c n o on e → Valid a c (.prefixOf o) n on e
  | app : Valid a c (.prefixOf o) n i f → Valid a c (.ready (request o)) n j x →
      Valid a c (.prefixOf (advance o)) n (i || j) (.app q t f x)
  | pair : Valid a c (.ready none) n i x → Valid a c (.ready none) n j y →
      Valid a c (.ready r) n (i || j) (.pair x y)
  | lam : Valid a c (.ready none) (n+1) on x → Valid a c (.ready r) n on (.lam q x)
  | finish : Valid a c (.prefixOf o) n on e → permitted c o r →
      Valid a c (.ready r) n on e

theorem Valid.start {s : Scope} (h : Candidate a c s) :
    Valid a c (.prefixOf h.origin) s.objects.length h.active h.term :=
  .leaf h.legal

variable {p : Phase} {n : Nat} {on : Bool} {e : Proof}

theorem Valid.isActive (h : Valid a c p n on e) : active e = on := by
  induction h with
  | leaf leaf =>
    cases leaf with
    | plain ok => exact ok.isActive
    | _ => rfl
  | _ => simp_all [active]

theorem Valid.coherent (h : Valid a c p n on e) : Coherent c.registration n e := by
  induction h with
  | leaf leaf =>
    cases leaf with
    | plain ok => exact ok.coherent
    | visible ok => exact (Legal.call ok).coherent
    | privateCall ok _ _ =>
      rcases ok.selects _ with method | helper
      · exact .method method
      · exact .helper helper
  | app _ _ f x => exact .app f x
  | pair _ _ x y => exact .pair x y
  | lam _ x => exact .lam x
  | finish _ _ x => exact x

-- A visible prefix already supplies a dispatch. A hidden specialization
-- alone cannot witness the obligation at the root.
private def needsDispatch : Phase → Bool → Bool
  | .prefixOf .plain, on | .ready none, on => on
  | .prefixOf (.visible ..), _ => true
  | _, _ => false

private theorem witness (h : Valid a c p n on e) (need : needsDispatch p on) :
    ∃ depth m k d, OccursAt n e depth m k d ∧ Call a c m k d := by
  induction h with
  | leaf leaf =>
    cases leaf with
    | visible ok => exact ⟨_,_,_,_,.call rfl rfl,ok⟩
    | _ => contradiction
  | @app o n i f j x q t _ _ l r =>
    cases o with
    | privateCall => contradiction
    | visible =>
      obtain ⟨_,_,_,_,occ,call⟩ := l rfl
      exact ⟨_,_,_,_,.fn occ,call⟩
    | plain =>
      rcases Bool.or_eq_true_iff.mp need with left | right
      · obtain ⟨_,_,_,_,occ,call⟩ := l left
        exact ⟨_,_,_,_,.fn occ,call⟩
      · obtain ⟨_,_,_,_,occ,call⟩ := r right
        exact ⟨_,_,_,_,.arg occ,call⟩
  | @pair n i x j y r _ _ l h =>
    cases r <;> try contradiction
    rcases Bool.or_eq_true_iff.mp need with left | right
    · obtain ⟨_,_,_,_,occ,call⟩ := l left
      exact ⟨_,_,_,_,.left occ,call⟩
    · obtain ⟨_,_,_,_,occ,call⟩ := h right
      exact ⟨_,_,_,_,.right occ,call⟩
  | @lam n on x r q _ ih =>
    cases r <;> try contradiction
    obtain ⟨_,_,_,_,occ,call⟩ := ih need
    exact ⟨_,_,_,_,.lam occ,call⟩
  | @finish o n on e r _ ok ih =>
    cases r <;> try contradiction
    cases o <;> first | contradiction | exact ih rfl | exact ih need

theorem Valid.dispatch (h : Valid a c (.ready none) n true e) :
    ∃ depth m k d, OccursAt n e depth m k d ∧ Call a c m k d :=
  witness h rfl

#print axioms permitted
#print axioms Valid.isActive
#print axioms Valid.coherent
#print axioms Valid.dispatch
end No.ModuleClassContext

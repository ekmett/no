import LFRelativeUsage
import LFExactDispatchSound

/- Necessary resource conditions on a suffix of independent linear
   search premises. The inputs are rigid result families and dense
   numbers for the currently available linear locals, including heads.
   Unknown result heads, partial residual requests and other search
   modes are outside this test. -/
namespace No.OrdinarySupport
open Usage (Flow run)
open LFRelative (footprint full_iff)
open LFRelative.ExactCover (obstructed obstructed_sound)
set_option autoImplicit false

inductive Family where
  | nat | int | named (id : Nat)
  deriving DecidableEq

-- An arrow is one explicit, nondependent quantity-one binder with
-- a rigid input family. Other includes binary and hidden applications.
inductive Shape where
  | atom
  | arrow (domain : Family)
  | other
  deriving DecidableEq

structure Head where
  result : Family
  shape : Shape
  token : Option Nat

def accepts (goal result : Family) : Bool :=
  decide (goal = result ∨ (goal = .int ∧ result = .nat))

def Head.flow (h : Head) := (h.token.map Flow.read).getD .skip

def deliver (goal result : Family) (f : Flow) :=
  if goal = result then f else Flow.seq .skip f

-- A syntactic atom might still hide work through implicit arguments.
-- Admit any flow for such a head. An applicable one blocks pruning.
inductive Bare (hs : List Head) (goal : Family) : Flow → Prop where
  | free {f} : run f [] = some [] → Bare hs goal f
  | atom (h : Head) : h ∈ hs → accepts goal h.result → h.shape = .atom →
      Bare hs goal (deliver goal h.result h.flow)
  | other (h : Head) {f} : h ∈ hs → accepts goal h.result → h.shape = .other →
      Bare hs goal f

-- Short probes can insert a final widening. Recursive backward search
-- requires an exact result family. Multiple explicit or implicit
-- premises are covered by the unrestricted case of Bare.
inductive Ordinary (hs : List Head) : Family → Flow → Prop where
  -- Free unary heads preserving a rigid family can be discarded.
  -- Their live argument still contributes its entire usage.
  | same {g f u} : run u [] = some [] → Ordinary hs g f → Ordinary hs g (.seq u f)
  | bare {g f} : Bare hs g f → Ordinary hs g f
  | short (h : Head) {g d f} : h ∈ hs → accepts g h.result → h.shape = .arrow d →
      Bare hs d f → Ordinary hs g (deliver g h.result (.seq h.flow f))
  | backward (h : Head) {d f} : h ∈ hs → h.shape = .arrow d →
      Ordinary hs d f → Ordinary hs h.result (.seq h.flow f)

def allowed (hs : List Head) (g : Family) : Bool :=
  hs.all fun h => !accepts g h.result || match h.shape with
    | .atom => true
    | .other => false
    | .arrow d =>
      hs.all fun a => !accepts d a.result || match a.shape with
        | .atom => true
        | .arrow _ => decide (h.result ≠ g)
        | .other => false

variable {g d : Family} {hs : List Head} {f : Flow}

-- If a short probe widens the result of a skipped, free nat loop,
-- the same two skips are possible with the widening next to the atom.
theorem widened_loop (input : Bare hs .nat f) :
    Ordinary hs .int (.seq .skip (.seq .skip f)) := by
  apply Ordinary.same rfl
  apply Ordinary.bare
  cases input with
  | free hit => exact .free (by simp [run,hit])
  | atom h mem actual shape =>
    have nat : h.result = .nat := by simpa [accepts,eq_comm] using actual
    rw [deliver,if_pos nat.symm]
    have offered := Bare.atom (goal:=.int) h mem (by simp [accepts,nat]) shape
    simpa [deliver,nat] using offered
  | other h mem actual shape =>
    have nat : h.result = .nat := by simpa [accepts,eq_comm] using actual
    exact .other h mem (by simp [accepts,nat]) shape

#print axioms widened_loop

private theorem head (h : Head) : footprint h.flow = some h.token.toList := by
  unfold Head.flow
  cases h.token <;> rfl

private theorem cast (a b : Family) (f : Flow) :
    footprint (deliver a b f) = footprint f := by
  unfold deliver
  split
  · rfl
  · cases h : footprint f <;> simp [footprint,h]

private theorem no_reads (ok : run f [] = some []) : footprint f = some [] := by
  obtain ⟨xs,hit,_,paid⟩ := (LFRelative.residual_iff ..).mp ok
  have empty : xs = [] := List.perm_nil.mp (List.perm_iff_count.mpr (fun i => by
    simpa [Usage.units] using paid i))
  rwa [empty] at hit

private theorem match_head {h : Head} (ok : allowed hs g) (mem : h ∈ hs)
    (fits : accepts g h.result) :
    match h.shape with
    | .atom => True
    | .other => False
    | .arrow dom => ∀ a ∈ hs, accepts dom a.result →
        match a.shape with
        | .atom => True
        | .arrow _ => h.result ≠ g
        | .other => False := by
  have hit := List.all_eq_true.mp ok h mem
  cases shape : h.shape <;> simp [fits,shape,List.all_eq_true] at hit ⊢
  intro a seen may
  have compatible := hit a seen
  cases eq : a.shape <;> simp [eq,may] at compatible ⊢ <;> assumption

-- The two roles are independent. Keeping a function and an argument
-- that cannot be combined adds covers, which only weakens rejection.
private def function (g : Family) (h : Head) := accepts g h.result &&
  match h.shape with | .arrow _ => true | _ => false

private def argument (hs : List Head) (g : Family) (a : Head) :=
  decide (a.shape = .atom) && (accepts g a.result || hs.any fun h =>
    accepts g h.result && match h.shape with
      | .arrow d => accepts d a.result
      | _ => false)

def optional (xs : List Nat) := [] :: xs.map fun i => [i]

private def slots (hs : List Head) (p : Head → Bool) :=
  hs.filterMap fun h => if p h then h.token else none

private def role (hs : List Head) (p : Head → Bool) := [optional (slots hs p)]

def roles (hs : List Head) (g : Family) :=
  [slots hs (function g), slots hs (argument hs g)]

def ports (hs : List Head) (g : Family) := (roles hs g).map optional

def plan (hs : List Head) (gs : List Family) :=
  if gs.all (allowed hs) then some (gs.flatMap (ports hs)) else none

private def Offers (ps : List LFRelative.ExactCover.Hall.Port) (xs : List Nat) :=
  ∃ js rows, LFRelative.Select.selected ps js = some rows ∧ rows.flatten = xs

private theorem Offers.append {ps qs xs ys} (a : Offers ps xs) (b : Offers qs ys) :
    Offers (ps ++ qs) (xs ++ ys) := by
  obtain ⟨is,us,left,rfl⟩ := a
  obtain ⟨js,vs,right,rfl⟩ := b
  refine ⟨is ++ js,us ++ vs,?_,by simp⟩
  induction ps generalizing is us with
  | nil => cases is <;> cases left; exact right
  | cons p ps ih =>
    cases is with
    | nil => contradiction
    | cons i is =>
      obtain ⟨a,hit,rest⟩ := Option.bind_eq_some_iff.mp left
      obtain ⟨u,tail,last⟩ := Option.bind_eq_some_iff.mp rest
      cases last
      simp [LFRelative.Select.selected,hit,ih _ _ tail]

private theorem pick {p : Head → Bool} {t : Option Nat}
    (ok : ∀ i, t = some i → ∃ a ∈ hs, p a = true ∧ a.token = some i) :
    Offers (role hs p) t.toList := by
  cases t with
  | none => exact ⟨[0],[[]],rfl,rfl⟩
  | some i =>
    obtain ⟨a,mem,test,token⟩ := ok i rfl
    have listed : i ∈ slots hs p :=
      List.mem_filterMap.mpr ⟨a,mem,by simp [test,token]⟩
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp listed
    refine ⟨[j+1],[[i]],?_,rfl⟩
    simp only [role,optional,LFRelative.Select.selected,List.getElem?_cons_succ,
      List.getElem?_map,hit]
    rfl

private theorem leaf (proof : Bare hs d f)
    (eligible : ∀ a ∈ hs, accepts d a.result →
      a.shape ≠ .other ∧ (a.shape = .atom → argument hs g a = true)) :
    ∃ xs, footprint f = some xs ∧ Offers (role hs (argument hs g)) xs := by
  cases proof with
  | free ok => exact ⟨_,no_reads ok,pick (t:=none) (by simp)⟩
  | atom a mem hit shape =>
    rw [cast,head]
    exact ⟨_,rfl,pick fun _ eq => ⟨a,mem,(eligible _ mem hit).2 shape,eq⟩⟩
  | other a mem hit shape => exact False.elim ((eligible a mem hit).1 shape)

private theorem unary {h : Head} (mem : h ∈ hs) (accept : accepts g h.result)
    (shape : h.shape = .arrow d) (ok : allowed hs g) (proof : Bare hs d f) :
    ∃ xs, footprint (.seq h.flow f) = some xs ∧ Offers (ports hs g) xs := by
  have all := match_head ok mem accept
  rw [shape] at all
  obtain ⟨xs,found,choice⟩ := leaf (g:=g) proof (by
    intro a seen matchArg
    refine ⟨fun other => ?_,fun atom => ?_⟩
    · have bad := all a seen matchArg
      rw [other] at bad
      contradiction
    · apply Bool.and_eq_true_iff.mpr
      exact ⟨decide_eq_true atom,Bool.or_eq_true_iff.mpr
        (.inr (List.any_eq_true.mpr ⟨h,mem,by simp [accept,shape,matchArg]⟩))⟩)
  have fn : Offers (role hs (function g)) h.token.toList :=
    pick fun _ eq => ⟨h,mem,by simp [function,accept,shape],eq⟩
  exact ⟨_,by simp [footprint,head,found],fn.append choice⟩

private theorem collapse (proof : Ordinary hs d f)
    (ban : ∀ a ∈ hs, accepts d a.result → ∀ x, a.shape ≠ .arrow x) :
    ∃ u, Bare hs d u ∧ footprint f = footprint u := by
  induction proof with
  | same free _ ih =>
    obtain ⟨u,used,eq⟩ := ih ban
    refine ⟨u,used,?_⟩
    cases a : footprint u <;> simp [footprint,no_reads free,eq,a]
  | bare hit => exact ⟨_,hit,rfl⟩
  | short a mem yes shape _ => exact False.elim (ban a mem yes _ shape)
  | backward a mem shape _ _ => exact False.elim (ban a mem (by simp [accepts]) _ shape)

private theorem rows (ok : allowed hs g) (proof : Ordinary hs g f) :
    ∃ xs, footprint f = some xs ∧ Offers (ports hs g) xs := by
  induction proof with
  | same free _ ih =>
    obtain ⟨xs,seen,choice⟩ := ih ok
    exact ⟨xs,by simp [footprint,no_reads free,seen],choice⟩
  | @bare g f seen =>
    obtain ⟨xs,found,choice⟩ := leaf (g:=g) seen (by
      intro a mem hit
      refine ⟨fun other => ?_,fun atom => by simp [argument,atom,hit]⟩
      have bad := match_head ok mem hit
      rw [other] at bad
      contradiction)
    have free : Offers (role hs (function g)) [] := pick (t:=none) (by simp)
    exact ⟨_,found,free.append choice⟩
  | short h mem hit shape input =>
    rw [cast]
    exact unary mem hit shape ok input
  | backward h mem shape input _ =>
    have hit : accepts h.result h.result := by simp [accepts]
    have all := match_head ok mem hit
    rw [shape] at all
    obtain ⟨u,bare,same⟩ := collapse input (by
      intro a here matchArg x arrow
      have bad := all a here matchArg
      simp [arrow] at bad)
    obtain ⟨xs,used,choice⟩ := unary mem hit shape ok bare
    exact ⟨xs,by rwa [footprint,same,← footprint],choice⟩

inductive Suffix (hs : List Head) : List Family → Flow → Prop where
  | done : Suffix hs [] .skip
  | more {g gs u v} : Ordinary hs g u → Suffix hs gs v → Suffix hs (g::gs) (.seq u v)

variable {gs : List Family} {n fuel : Nat} {ps : List LFRelative.ExactCover.Hall.Port}

private theorem combine (proof : Suffix hs gs f) (ok : gs.all (allowed hs)) :
    ∃ xs, footprint f = some xs ∧ Offers (gs.flatMap (ports hs)) xs := by
  induction proof with
  | done => exact ⟨[],rfl,[],[],rfl,rfl⟩
  | more step _ ih =>
    obtain ⟨yes,next⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨xs,head,a⟩ := rows yes step
    obtain ⟨ys,tail,b⟩ := ih next
    rw [List.flatMap_cons]
    exact ⟨_,by simp [footprint,head,tail],a.append b⟩

def Exhausts (n : Nat) (f : Flow) :=
  run f (List.replicate n true) = some (List.replicate n false)

theorem necessary (built : plan hs gs = some ps)
    (proof : Suffix hs gs f) (used : Exhausts n f) :
    ∃ js rs, LFRelative.Select.selected ps js = some rs ∧ rs.flatten.Perm (List.range n) := by
  unfold plan at built
  split at built <;> try contradiction
  rename_i ok
  cases built
  obtain ⟨_,summary,js,rs,choice,rfl⟩ := combine proof ok
  exact ⟨js,rs,choice,(full_iff summary n).mp used⟩

theorem hall {seen : Std.HashSet Nat} (built : plan hs gs = some ps)
    (cut : obstructed n ps seen) :
    ¬ ∃ u, Suffix hs gs u ∧ Exhausts n u := by
  rintro ⟨u,proof,used⟩
  exact obstructed_sound cut (necessary built proof used)

theorem absent (built : plan hs gs = some ps)
    (no : LFRelative.ExactCover.Dispatch.solve n [ps] fuel = .absent) :
    ¬ ∃ u, Suffix hs gs u ∧ Exhausts n u := by
  rintro ⟨u,proof,used⟩
  obtain ⟨js,rs,choice,all⟩ := necessary built proof used
  exact LFRelative.ExactCover.Dispatch.absent no ⟨⟨0,js⟩,ps,rs,rfl,choice,all⟩

#print axioms necessary
#print axioms hall
#print axioms absent

-- The result is specific to ordinary search. As an LF term,
-- f g x => of_nat (f (g x)) is well typed and consumes all three
-- inputs. One short probe for int cannot nest the two nat arrows.
#guard Id.run do
  let fn := Explicit.Raw.pi .one .nat .nat
  let goal := Explicit.Raw.pi .one fn (.pi .one fn (.pi .one .nat LFRelative.intTy))
  let term := Explicit.Raw.lam (.lam (.lam
    (.app LFRelative.widen (.app (.var 2) (.app (.var 1) (.var 0))))))
  let s : LFRelative.Source := ⟨[],"goal",goal,[]⟩
  let some u := s.signature.check goal term | return false
  let heads := [Head.mk .nat (.arrow .nat) (some 0), ⟨.nat,.arrow .nat,some 1⟩,
    ⟨.nat,.atom,some 2⟩]
  let some ps := plan heads [.int] | return false
  return run u [] == some [] && LFRelative.ExactCover.overfull 3 ps &&
    (plan heads [.nat]).isNone

-- Hidden premises can consume locals even in one syntactic operand.
-- A partial residual is also insufficient for the exhaustion theorem.
#guard Id.run do
  let d := Family.named 3
  let fn := Head.mk .nat (.arrow d) none
  let atom := Head.mk d .atom (some 0)
  let some ps := plan [fn,atom] [.int] | return false
  return (plan [fn,⟨d,.other,some 0⟩] [.int]).isNone &&
    run (.read 0) [true,true] == some [false,true] && LFRelative.ExactCover.overfull 2 ps

end No.OrdinarySupport

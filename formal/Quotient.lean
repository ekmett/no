import EliminatorUsage
import Positivity

/- The mixed LF products installed by %use foundation. Graph positions
   give the identities of the primitives and of the checked eq definition.
   As in the data step, binder spellings and visibility are immaterial. -/
namespace No.Quotient
open Explicit (Raw)
open Eliminators Usage
open Kernel (Grade)

structure Ids where
  eq : Nat
  quot : Nat
  intro : Nat
  elim : Nat

structure Products where
  equality : Raw
  transport : Raw
  formation : Raw
  intro : Raw
  sound : Raw
  elim : Raw
  deriving DecidableEq

def family (d : Ids) (a r : Raw) := apps (.atom d.quot) [a,r]
def pack (d : Ids) (a r x : Raw) := apps (.atom d.intro) [a,r,x]
def equal (d : Ids) (a x y : Raw) := apps (.atom d.eq) [a,x,y]

-- The second binder takes a relation on the first. The relation need
-- not be an equivalence. Its witnesses generate equations.
private def relation := Raw.pi .many (.var 0) (.pi .many (.var 1) .universe)
private def over (b : Raw) := Raw.pi .zero .universe (.pi .zero relation b)

def expected (d : Ids) : Products where
  equality := .pi .zero .universe (.pi .zero (.var 0) (.pi .zero (.var 1) .universe))
  transport := .lam (.lam (.lam (.pi .zero (.pi .many (.var 2) .universe)
    (.pi .one (.app (.var 0) (.var 2)) (.app (.var 1) (.var 2))))))
  formation := over .universe
  intro := over (.pi .one (.var 1) (family d (.var 2) (.var 1)))
  sound := over (.pi .zero (.var 1) (.pi .zero (.var 2)
    (.pi .one (apps (.var 2) [.var 1,.var 0])
      (equal d (family d (.var 4) (.var 3)) (pack d (.var 4) (.var 3) (.var 2))
        (pack d (.var 4) (.var 3) (.var 1))))))
  elim := over (.pi .zero .universe (.pi .one (.pi .one (.var 2) (.var 1))
    (.pi .zero (.pi .zero (.var 3) (.pi .zero (.var 4)
      (.pi .one (apps (.var 4) [.var 1,.var 0])
        (equal d (.var 4) (.app (.var 3) (.var 2)) (.app (.var 3) (.var 1))))))
      (.pi .one (family d (.var 4) (.var 3)) (.var 3)))))

-- Expose transparent aliases on the application spine. The bound is
-- independent of the number of arguments. No reduction inside fields.
def expose (p : Prefix) : Nat → Raw → Raw
  | 0, t => t
  | n+1, t =>
    match (spine t).1 with
    | .atom i =>
      match p.body i with
      | some b => expose p n (apps b (spine t).2)
      | none => t
    | _ => t

private theorem congr {p f g} (h : Forward p f g) (xs) : Forward p (apps f xs) (apps g xs) := by
  induction xs generalizing f g with
  | nil => exact h
  | cons _ _ ih => exact ih (.app h .refl)

theorem exposed (p n t) : Forward p t (expose p n t) := by
  induction n generalizing t with
  | zero => exact .refl
  | succ n ih =>
    rw [expose]
    split
    · rename_i i head
      split
      · rename_i b defn
        apply Forward.trans _ (ih _)
        have red := congr (Forward.delta defn) (spine t).2
        rwa [← head,spine_eq] at red
      · exact .refl
    · exact .refl

-- Both evaluators force the subject only after finding the installed
-- lift at arity six. They rely on typing for agreement of the two
-- erased (type, relation) pairs, which need not be syntactically equal.
structure Call where
  a : Raw
  r : Raw
  b : Raw
  f : Raw
  respects : Raw
  a' : Raw
  r' : Raw
  x : Raw

def Call.redex (c : Call) (d : Ids) :=
  liftClass d.elim d.intro c.a c.r c.b c.f c.respects c.a' c.r' c.x

def matchCall (d : Ids) (p : Prefix) (n : Nat) (lhs : Raw) : Option Call := do
  let some [a,r,b,f,h,t] := direct d.elim (expose p n lhs) | failure
  let some [a',r',x] := direct d.intro (expose p n t) | failure
  return ⟨a,r,b,f,h,a',r',x⟩

private theorem head {i t xs} (ok : direct i t = some xs) : t = apps (.atom i) xs := by
  simp [direct] at ok
  rw [← ok.1,← ok.2,spine_eq]

theorem matched {d p n lhs c} (ok : matchCall d p n lhs = some c) :
    Forward p lhs (c.redex d) := by
  unfold matchCall at ok
  split at ok <;> try contradiction
  rename_i a r b f h t he
  have old := head he
  split at ok <;> try contradiction
  rename_i a' r' x hit
  cases ok
  have fn := exposed p n lhs
  have arg := exposed p n t
  rw [old] at fn
  rw [head hit] at arg
  exact .trans fn (.app .refl arg)

-- Read directly from a validated telescope. The argument supplied
-- last is the first de Bruijn entry in the substitution.
def domain (ty : Raw) (prior : List Raw) : Option (Grade × Raw) := do
  let (q,a) ← (telescope ty).1[prior.length]?
  return (q,instantiate prior.reverse 0 a)

def result (ty : Raw) (xs : List Raw) := instantiate xs.reverse 0 (telescope ty).2

def applied (ty : Raw) (args : List Flow) : Flow :=
  ((telescope ty).1.zip args).foldl
    (fun prev b => .seq prev (Quantitative.arg b.1.1 b.2)) .skip

def step (d : Ids) (s : Products) (p : Prefix) (n : Nat) (lhs : Raw) : Option Raw := do
  guard (s = expected d ∧ p.quotient = some (d.elim,d.intro))
  let c ← matchCall d p n lhs
  return .app c.f c.x

-- Matching the products does not confer the privilege of reducing.
-- User postulates can have the same types as the installed constants.
theorem uninstalled {p : Prefix} {d : Ids} (absent : p.quotient ≠ some (d.elim,d.intro))
    (s n t) : step d s p n t = none := by
  simp [step,guard,absent]

-- The graph supplies opaque declaration IDs. Every saturated instance
-- of the representative equation then takes a step, even in an open scope.
theorem principal {d : Ids} {p : Prefix} (elim : p.body d.elim = none)
    (intro : p.body d.intro = none) (installed : p.quotient = some (d.elim,d.intro))
    (n : Nat) (c : Call) :
    step d (expected d) p n (c.redex d) = some (.app c.f c.x) := by
  cases n <;>
    simp [step,guard,installed,matchCall,Call.redex,liftClass,direct,expose,spine_apps,spine,elim,intro]

-- Give every operand its own flow. In particular, the same graph node
-- can occur as both an erased argument and a live argument.
theorem checked {d s p n lhs rhs} (ok : step d s p n lhs = some rhs) :
    s = expected d ∧ Forward p lhs rhs ∧
    ∃ c : Call, Forward p lhs (c.redex d) ∧ rhs = .app c.f c.x ∧
      domain s.intro [c.a',c.r'] = some (.one,c.a') ∧
      result s.intro [c.a',c.r',c.x] = family d c.a' c.r' ∧
      domain s.elim [c.a,c.r,c.b] = some (.one,.pi .one c.a (lift 1 0 c.b)) ∧
      domain s.elim [c.a,c.r,c.b,c.f,c.respects] = some (.one,family d c.a c.r) ∧
      result s.elim [c.a,c.r,c.b,c.f,c.respects,pack d c.a' c.r' c.x] =
        instantiate [c.x] 0 (lift 1 0 c.b) ∧
      ∀ a r b f h a' r' x,
        run (applied s.elim [a,r,b,f,h,applied s.intro [a',r',x]]) = run (.seq f x) := by
  simp [step,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨rfl,installed⟩,c,hit,rfl⟩ := ok
  have aliases := matched hit
  refine ⟨rfl,.trans aliases (.quotient installed),c,aliases,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [domain,expected,over,telescope,instantiate,Eliminators.read]
  · simp [result,expected,over,telescope,instantiate,Eliminators.read,family,apps]
  · simp [domain,expected,over,telescope,instantiate,Eliminators.read]
  · simp [domain,expected,over,telescope,instantiate,Eliminators.read,family,apps]
  · have cleared := cancel_lift [c.x] [] 0 c.b
    rw [← serial_parallel []] at cleared
    simpa [result,expected,over,telescope,instantiate,Eliminators.read] using cleared.symm
  · intro a r b f h a' r' x
    funext env
    simp [applied,expected,over,telescope,Quantitative.arg,run]

-- The checked equality declaration has the Leibniz interpretation.
-- Its result transports one premise for a generating edge. The proof
-- supplied to lift must transport between the images of those endpoints.
theorem signatures {s d} (ok : s = expected d) (a r b f x y h : Raw) :
    domain s.sound [a,r,x,y] = some (.one,apps r [x,y]) ∧
    result s.sound [a,r,x,y,h] = equal d (family d a r) (pack d a r x) (pack d a r y) ∧
    domain s.elim [a,r,b,f] = some (.zero,
      .pi .zero a (.pi .zero (lift 1 0 a)
        (.pi .one (apps (lift 2 0 r) [.var 1,.var 0])
          (equal d (lift 3 0 b) (.app (lift 3 0 f) (.var 2)) (.app (lift 3 0 f) (.var 1)))))) ∧
    ∀ read : Raw → Flow, run (applied s.sound ([a,r,x,y,h].map read)) = run (read h) := by
  subst s
  simp [domain,result,expected,over,telescope,instantiate,Eliminators.read,equal,family,pack,apps]
  intro read
  funext env
  simp [applied,telescope,Quantitative.arg,run]

-- A set-level interpretation of this fragment. Generators can carry
-- data and need no reflexivity, symmetry or transitivity. The proof of
-- factorization below uses only their inhabitedness.
section
variable {A B : Type}

abbrev Transport (x y : A) := ∀ P : A → Type, P x → P y

def transport {x y : A} (e : x = y) : Transport x y := fun _ u => e ▸ u

theorem toEq {x y : A} (t : Transport x y) : x = y :=
  (t (fun z => PLift (x = z)) ⟨rfl⟩).down

variable (R : A → A → Type)

def Classes := Quot fun x y => Nonempty (R x y)

def classOf (x : A) : Classes R := Quot.mk _ x

def sound (x y : A) (edge : R x y) : Transport (classOf R x) (classOf R y) :=
  transport (Quot.sound ⟨edge⟩)

abbrev Respects (f : A → B) := ∀ x y, R x y → Transport (f x) (f y)

def descend (f : A → B) (h : Respects R f) : Classes R → B :=
  Quot.lift f (fun x y edge => edge.elim fun r => toEq (h x y r))

theorem representative (f : A → B) (h : Respects R f) (x : A) :
    descend R f h (classOf R x) = f x := rfl

-- The erased obligation is necessary as well as sufficient. A map
-- on classes satisfying the representative equation is uniquely fixed,
-- so its behavior cannot depend on the proof supplied to lift.
theorem factors (f : A → B) :
    Nonempty (Respects R f) ↔
      ∃ g : Classes R → B, (∀ x, g (classOf R x) = f x) ∧
        ∀ g' : Classes R → B, (∀ x, g' (classOf R x) = f x) → g' = g := by
  constructor
  · rintro ⟨h⟩
    refine ⟨descend R f h,representative R f h,fun g' e => ?_⟩
    funext q
    exact Quot.ind (β := fun t => g' t = descend R f h t) e q
  · rintro ⟨g,law,_⟩
    refine ⟨fun x y edge => transport ?_⟩
    rw [← law, ← law, toEq (sound R x y edge)]
end

#print axioms signatures
#print axioms representative
#print axioms factors
#print axioms exposed
#print axioms matched
#print axioms uninstalled
#print axioms principal
#print axioms checked
end No.Quotient

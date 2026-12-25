import Injectivity

/- What can the caller determine before a premise runs? Use two
   assignments agreeing on observations already available. The
   premise's inputs must agree, but the outputs are free to differ
   until the premise has run. Thus we never assume determinism. -/
namespace No.Modes
open No.Core

-- A signature's computational heads need only respect conversion.
-- A rigid binary constructor has the cancellation law as well.
structure Family where
  apply : Ty → Ty → Ty
  congr : ∀ {a b c d}, Conv a c → Conv b d → Conv (apply a b) (apply c d)

structure Constructor extends Family where
  cancel : ∀ {a b c d}, Conv (apply a b) (apply c d) → Conv a c ∧ Conv b d

inductive Pattern where
  | var (i : Nat)
  | fixed (t : Ty)
  | neg (p : Pattern)
  | rigid (f : Constructor) (p q : Pattern)
  | app (f : Family) (p q : Pattern)

abbrev Env := Nat → Ty

def value (s : Env) : Pattern → Ty
  | .var i => s i
  | .fixed t => t
  | .neg p => .neg (value s p)
  | .rigid f p q => f.apply (value s p) (value s q)
  | .app f p q => f.apply (value s p) (value s q)

def vars (recover : Bool) : Pattern → List Nat
  | .var i => [i]
  | .fixed _ => []
  | .neg p => vars recover p
  | .rigid _ p q => vars recover p ++ vars recover q
  | .app _ p q => if recover then [] else vars recover p ++ vars recover q

def Known (s t : Env) (ks : List Nat) := ∀ i ∈ ks, Conv (s i) (t i)

def Agree (s t : Env) (ps : List Pattern) :=
  ∀ p ∈ ps, Conv (value s p) (value t p)

theorem required {s t p} (h : Known s t (vars false p)) :
    Conv (value s p) (value t p) := by
  induction p with
  | var i => exact h i (by simp [vars])
  | fixed => exact .refl
  | neg _ ih => exact .negCong (ih h)
  | rigid f _ _ l r | app f _ _ l r =>
    simp only [Known,vars,Bool.false_eq_true,if_false,List.forall_mem_append] at h
    exact f.congr (l h.1) (r h.2)

theorem recovered {s t p} (h : Conv (value s p) (value t p)) :
    Known s t (vars true p) := by
  induction p with
  | var => simpa [vars,Known] using h
  | fixed | app => simp [vars,Known]
  | neg _ ih => exact ih (Conv.neg_iff.mp h)
  | rigid f _ _ l r =>
    obtain ⟨x,y⟩ := f.cancel h
    exact List.forall_mem_append.mpr ⟨l x,r y⟩

def learn (ps : List Pattern) := ps.flatMap (vars true)
def ready (ks : List Nat) (ps : List Pattern) :=
  ps.all fun p => (vars false p).all (ks.contains ·)

theorem learn_ok {s t ps} (h : Agree s t ps) : Known s t (learn ps) := by
  intro i hi
  obtain ⟨p,member,atP⟩ := List.mem_flatMap.mp hi
  exact recovered (h p member) i atP

theorem ready_ok {s t ks ps} (ok : ready ks ps = true) (fixed : Known s t ks) :
    Agree s t ps := by
  simp [ready,List.all_eq_true] at ok
  exact fun p hp => required (fun i hi => fixed i (ok p hp i hi))

structure Call where
  inputs : List Pattern
  outputs : List Pattern

def check (result : List Pattern) (ks : List Nat) : List Call → Bool
  | [] => ready ks result
  | c::cs => ready ks c.inputs && check result (learn c.outputs ++ ks) cs

-- Outputs become observations only after checking the inputs of this
-- call. The premise may have many successes or none.
def Safe (s t : Env) (result : List Pattern) : List Call → Prop
  | [] => Agree s t result
  | c::cs => Agree s t c.inputs ∧ (Agree s t c.outputs → Safe s t result cs)

theorem safe {ks s t cs result} (ok : check result ks cs = true) (agree : Known s t ks) :
    Safe s t result cs := by
  induction cs generalizing ks with
  | nil => exact ready_ok ok agree
  | cons c cs ih =>
    obtain ⟨input,rest⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨ready_ok input agree,fun observed => ih rest ?_⟩
    exact List.forall_mem_append.mpr ⟨learn_ok observed,agree⟩

def validate (head : Call) (cs : List Call) :=
  let known := learn head.inputs
  ready known head.inputs && check head.outputs known cs

theorem valid_clause {head cs} (ok : validate head cs = true)
    {s t} (inputs : Agree s t head.inputs) : Safe s t head.outputs cs :=
  safe (Bool.and_eq_true_iff.mp ok).2 (learn_ok inputs)

private def constant : Family := ⟨fun _ _ => .nat,fun _ _ => .refl⟩

theorem no_arbitrary_recovery :
    ∃ (s t : Env) (f : Family), Agree s t [.app f (.var 0) (.var 1)] ∧
      ¬ Known s t [0] := by
  refine ⟨fun _ => .nat,fun _ => .void,constant,?_,?_⟩
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact .refl
  · intro bad
    exact (by decide : ¬ Conv .nat .void) (bad 0 (by simp))

-- Data dependencies in evApp and presApp have the same shape.
-- The first two premises can be exchanged. The third needs the
-- results of both, possibly under an arbitrary application.
private def pair : Constructor where
  apply := .both
  congr := Conv.bothCong
  cancel := Conv.both_iff.mp

private def head : Call := ⟨[.rigid pair (.var 0) (.var 1)],[.var 4]⟩
private def left : Call := ⟨[.var 0],[.var 2]⟩
private def right : Call := ⟨[.var 1],[.var 3]⟩
private def finish (f : Family) : Call := ⟨[.app f (.var 2) (.var 3)],[.var 4]⟩

theorem schedule (f : Family) :
    validate head [left,right,finish f] = true ∧
    validate head [right,left,finish f] = true ∧
    validate head [left,finish f,right] = false ∧
    validate head [right,finish f,left] = false ∧
    validate head [finish f,left,right] = false ∧
    validate head [finish f,right,left] = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms schedule
#print axioms required
#print axioms recovered
#print axioms valid_clause
#print axioms no_arbitrary_recovery
end No.Modes

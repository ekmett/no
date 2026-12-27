import LFSequenceSpine

/- Preserve the neutral prefix verbatim. Appended fields use the
   original binder order, including fields at grade zero. -/
namespace No.LFSequencePlan.Eta
set_option autoImplicit false
open Explicit (Raw)

def supported : Raw → Bool
  | .atom _ | .var _ | .num _ | .decide => true
  | .app f x => supported f && supported x
  | .lam b => supported b
  | _ => false

def expand : Nat → Raw → Raw
  | 0,t => t
  | n+1,t => .lam (expand n (.app t (.var n)))

private def body : Raw → Nat × Raw
  | .lam b => let (k,x) := body b; (k+1,x)
  | t => (0,t)

private def trim : Nat → Raw → Option Raw
  | 0,t => some t
  | n+1,.app f _ => trim n f
  | _,_ => none

-- Recover a prefix only for independent replay. Neither projection
-- nor choice identity uses the recovered term as the key.
def peel (t : Raw) : Option (Nat × Raw) := do
  let .lam b := t | failure
  let (k,x) := body b
  let u ← trim (k+1) x
  guard (u matches .app ..)
  guard (t = expand (k+1) u)
  return (k+1,u)

def core (t : Raw) := ((peel t).map Prod.snd).getD t

@[simp] theorem core_app (f x : Raw) : core (.app f x) = .app f x := rfl

theorem peel_ok {t u : Raw} {n : Nat} (hit : peel t = some (n,u)) :
    t = expand n u ∧ 0 < n ∧ ∃ f x, u = .app f x := by
  unfold peel at hit
  split at hit <;> try contradiction
  simp [guard,Option.bind_eq_some_iff] at hit
  grind

-- Reading a generated expansion recovers both the exact prefix and
-- the number of separately represented applications to fresh locals.
private theorem body_expand (k : Nat) (f x : Raw) :
    (body (expand k (.app f x))).1 = k ∧
      ∀ n, trim (k+n) (body (expand k (.app f x))).2 = trim n (.app f x) := by
  induction k generalizing f x with
  | zero => simp [expand,body]
  | succ k ih =>
    obtain ⟨count,rest⟩ := ih (.app f x) (.var k)
    simp only [expand,body,count,true_and]
    intro n
    rw [Nat.succ_add,← Nat.add_succ,rest,trim]

theorem peel_expand (n : Nat) (f x : Raw) :
    peel (expand (n+1) (.app f x)) = some (n+1,.app f x) := by
  obtain ⟨count,rest⟩ := body_expand n (.app f x) (.var n)
  simp [peel,expand,count,rest 1,trim,guard]

#print axioms peel_expand

open EventText.CoreReduct (dimensions extent)
open Index.Dimensions (Dim next join)

-- One variable, one application and one lambda per new field.
def size (source : Dim) (n : Nat) : Dim :=
  (source.1 + 3*n, source.2 + 2*n)

private theorem under (t : Raw) (d : Nat) : extent [] (d+1) t = extent [] d t := by
  induction t generalizing d <;> simp_all [extent]

theorem expand_size (n : Nat) (t : Raw) :
    dimensions (expand n t) = size (dimensions t) n := by
  induction n generalizing t with
  | zero => simp [size,expand]
  | succ n ih =>
    have lam (b : Raw) : dimensions (.lam b) = next (dimensions b) := by
      simp only [dimensions,extent,under]
    have pos : 1 ≤ (dimensions t).2 := by
      cases t <;> simp [dimensions,extent,next,join]
    have app : dimensions (.app t (.var n)) =
        ((dimensions t).1+2,(dimensions t).2+1) := by
      change join (dimensions t) (1,1) = _
      simp [join,Nat.max_eq_left pos]
    rw [expand,lam,ih,app]
    simp only [size,next,Prod.mk.injEq]
    omega

#print axioms expand_size

#print axioms peel_ok
end No.LFSequencePlan.Eta

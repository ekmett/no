import OpenLawChecks
import RawPreflight

/- Expose ordinary atom and natural-family aliases at the domains of
   open laws. Every definition must come from the supplied prefix. -/
namespace No.OpenLaw
set_option autoImplicit false
open Explicit (Raw)
open EventText (Form indexRaw strip strip_exact closeLams)
open EventText.CoreReduct (visit visit_ok)
open Eliminators (Prefix Forward Telescope products instantiate apps)

-- Store operands in substitution order. Both views retain the same
-- argument positions, including repetitions and open variables.
private structure Call (t : Raw) where
  key : Nat
  args : List Raw
  form : Form
  raw : form.dataRaw = t
  spine : apps (.atom key) args.reverse = t

private def index : (t : Raw) → Option {i : Index.Ix // indexRaw i = t}
  | .var n => some ⟨.var n,rfl⟩
  | .num n => some ⟨.lit n,rfl⟩
  | _ => none

private def call : (t : Raw) → Option (Call t)
  | .atom k =>
    if stamp : k % 3 = 1 then
      some ⟨k,[],.head (k/3),by simp [Form.dataRaw]; omega,rfl⟩
    else if stamp : k % 3 = 0 ∧ 0 < k then
      some ⟨k,[],.atom (k/3),by
        cases h : k/3 with
        | zero => omega
        | succ i => simp [Form.dataRaw]; omega,rfl⟩
    else none
  | .app f x => do
    let h ← call f
    guard (h.key % 3 = 1)
    let ⟨i,ok⟩ ← index x
    return ⟨h.key,x::h.args,.natArg h.form i,
      by rw [Form.dataRaw,h.raw,ok],
      by simpa [apps] using congrArg (Raw.app · x) h.spine⟩
  | _ => none

private theorem expose {p : Prefix} {t defn b : Raw} (c : Call t)
    (found : p.body c.key = some defn) (stripped : strip c.args.length defn = some b) :
    Forward p t (instantiate c.args 0 b) := by
  have hit : p.body c.key = some (closeLams c.args.reverse.length b) := by
    rw [found,List.length_reverse,strip_exact stripped]
  have fwd : Forward p (apps (.atom c.key) c.args.reverse)
      (instantiate c.args.reverse.reverse 0 b) := by
    apply Foundation.applyDefinition
    rw [hit,Option.some.injEq]
    induction c.args.reverse.length with
    | zero => rfl
    | succ n ih => exact congrArg Raw.lam ih
  simpa only [c.spine,List.reverse_reverse] using fwd

private abbrev Expanded (p : Prefix) (t : Raw) (fuel : Nat) :=
  {x : Form × Nat // Forward p t x.1.dataRaw ∧ x.2 ≤ fuel}

-- The input tree was charged by visit. Before opening an alias charge
-- its entire body, including every lambda. Substitution replaces only
-- single nodes with single nodes and contracts the whole prefix at once.
private def walk (p : Prefix) : Nat → (t : Raw) → (fuel : Nat) → Option (Expanded p t fuel)
  | 0,_,_ => none
  | _+1,.nat,fuel => some ⟨(.atom 0,fuel),.refl,Nat.le_refl _⟩
  | d+1,.pi q a b,fuel => do
    let ⟨(x,left),hx,cx⟩ ← walk p d a fuel
    let ⟨(y,rest),hy,cy⟩ ← walk p d b left
    return ⟨(.arr true q x y,rest),.pi hx hy,Nat.le_trans cy cx⟩
  | d+1,.both a b,fuel => do
    let ⟨(x,left),hx,cx⟩ ← walk p d a fuel
    let ⟨(y,rest),hy,cy⟩ ← walk p d b left
    return ⟨(.both x y,rest),.both hx hy,Nat.le_trans cy cx⟩
  | d+1,t,fuel => do
    let c ← call t
    guard (c.args.length ≤ d ∧ (c.key % 3 = 1 → c.args ≠ []))
    match found : p.body c.key with
    | none => return ⟨(c.form,fuel),by rw [c.raw]; exact .refl,Nat.le_refl _⟩
    | some defn =>
      let ⟨left,paid⟩ ← (visit defn fuel).attach
      let ⟨b,hit⟩ ← (strip c.args.length defn).attach
      let ⟨out,expanded,bound⟩ ← walk p d (instantiate c.args 0 b) left
      return ⟨out,.trans (expose c found hit) expanded,
        Nat.le_trans bound (Nat.le_of_lt (visit_ok paid).1)⟩

private def expandAt (p : Prefix) (d : Nat) (t : Raw) (fuel : Nat) :
    Option (Expanded p t fuel) := do
  let ⟨left,paid⟩ ← (visit t fuel).attach
  let ⟨out,expanded,bound⟩ ← walk p d t left
  return ⟨out,expanded,Nat.le_trans bound (Nat.le_of_lt (visit_ok paid).1)⟩

def expand (p : Prefix) (t : Raw) (fuel : Nat) :
    Option {x : Form × Nat // Forward p t x.1.dataRaw ∧ x.2 ≤ fuel} := do
  let ⟨out,step,bound⟩ ← expandAt p 256 t (min fuel 32768)
  return ⟨out,step,Nat.le_trans bound (Nat.min_le_left ..)⟩

private abbrev Domains (p : Prefix) (bs : Telescope) (fuel : Nat) :=
  {x : Telescope × Nat // (∀ t, Forward p (products bs t) (products x.1 t)) ∧
    x.1.length = bs.length ∧ x.2 ≤ fuel}

-- Every binder consumes one product node and one level of depth.
-- The body of the law remains untouched.
private def domains (p : Prefix) :
    Nat → (bs : Telescope) → (fuel : Nat) → Option (Domains p bs fuel)
  | _,[],fuel => some ⟨([],fuel),fun _ => .refl,rfl,Nat.le_refl _⟩
  | d+1,(q,a)::bs,fuel+1 => do
    let ⟨(x,left),hit,bound⟩ ← expandAt p d a fuel
    let ⟨(ys,rest),more,len,budget⟩ ← domains p d bs left
    return ⟨((q,x.dataRaw)::ys,rest),fun t => .pi hit (more t),congrArg Nat.succ len,
      Nat.le_succ_of_le (Nat.le_trans budget bound)⟩
  | _,_,_ => none

def expandDomains (p : Prefix) (bs : Telescope) (fuel : Nat) :
    Option {x : Telescope × Nat // (∀ t, Forward p (products bs t) (products x.1 t)) ∧
      x.1.length = bs.length ∧ x.2 ≤ fuel} := do
  let ⟨out,step,len,bound⟩ ← domains p 256 bs (min fuel 32768)
  return ⟨out,step,len,Nat.le_trans bound (Nat.min_le_left ..)⟩

#print axioms expand
#print axioms expandDomains
end No.OpenLaw

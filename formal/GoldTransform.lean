import GoldWord
import FastExtend

/- Keep intermediate residues in machine words across the inverse
   and forward passes. The source, twiddles and final array retain
   their existing types. -/
namespace No.GoldTransform
open Goldilocks (F)
open GoldWord (Word pack unpack add sub mul)
set_option autoImplicit false

private def zero : Word := pack 0

@[inline] def run (v : Nat → Word) (p : FastExtend.Plan F) (i d : Nat) :=
  FastExtend.runWith zero (fun x z => mul (pack z) x) add sub v p i d

attribute [local instance] Lean.Grind.Semiring.natCast

def table (k : Nat) (h g s : F) (v : Nat → F) :=
  let n := 2^k
  let inv := run (fun i => pack (v i)) (FastExtend.plan k h) 0 1
  let scale := pack (((n : Nat) : F)⁻¹)
  let twist := FastExtend.powers s n 1 #[]
  let f := fun i => if i < n then
      mul (mul (inv[i]?.getD zero) scale) (pack (twist[i]?.getD 0)) else zero
  (run f (FastExtend.plan (k+2) g) 0 1).map unpack

private theorem take {T E : Type} [Lean.Grind.Field E] {decode : T → E} {z : T}
    (hz : decode z = 0) (a : Array T) (j : Nat) :
    decode (a[j]?.getD z) = (a.map decode)[j]?.getD 0 := by
  rw [Array.getElem?_map]
  cases a[j]? with
  | none => exact hz
  | some _ => rfl

private theorem mapped {A B : Type} {n} (f : Fin n → A) (g : A → B) :
    (Array.ofFn f).map g = Array.ofFn (fun i => g (f i)) := by
  apply Array.ext
  · simp
  · intros; simp

theorem runWith_eq {T E : Type} [Lean.Grind.Field E] (decode : T → E)
    (z : T) (scale : Word → T → T) (plus minus : T → T → T)
    (action : E → F → E) (sum diff : E → E → E)
    (hz : decode z = 0)
    (ha : ∀ w t, decode (scale (pack w) t) = action (decode t) w)
    (hp : ∀ a b, decode (plus a b) = sum (decode a) (decode b))
    (hm : ∀ a b, decode (minus a b) = diff (decode a) (decode b))
    (v : Nat → T) (p : FastExtend.Plan F) (i d : Nat) :
    (FastExtend.runWith z (fun x w => scale (pack w) x) plus minus v p i d).map decode =
      FastExtend.run action sum diff (fun j => decode (v j)) p i d := by
  unfold FastExtend.run
  induction p generalizing i d with
  | leaf => simp [FastExtend.runWith]
  | stage n w child ih =>
    rw [FastExtend.runWith,FastExtend.runWith,mapped]
    apply congrArg Array.ofFn
    funext j
    simp only [apply_ite decode,hp,hm,take hz,mapped,ha,ih]

theorem run_eq (v : Nat → Word) (p : FastExtend.Plan F) (i d : Nat) :
    (run v p i d).map unpack =
      FastExtend.run (fun x z => z*x) (·+·) (·-·) (fun j => unpack (v j)) p i d :=
  runWith_eq unpack zero mul add sub _ _ _ (GoldWord.unpack_pack 0)
    (by simp [GoldWord.unpack_mul,GoldWord.unpack_pack]) GoldWord.unpack_add GoldWord.unpack_sub v p i d

theorem table_eq (k : Nat) (h g s : F) (v : Nat → F) :
    table k h g s v = FastExtend.table k h g s v := by
  simp only [table,run_eq,apply_ite unpack,GoldWord.unpack_mul,take (z:=zero) (GoldWord.unpack_pack 0),GoldWord.unpack_pack]
  simp only [GoldWord.unpack_pack,zero]
  rfl

#print axioms runWith_eq
#print axioms run_eq
#print axioms table_eq
end No.GoldTransform

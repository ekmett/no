import GoldCubicDraws
import Encoding

/- Read consecutive little-endian 64-bit words from a finite XOF
   prefix. Incomplete words contribute no draw. Reject a noncanonical
   coordinate without discarding any preceding accepted coordinates. -/
namespace No.GoldSampler
open Encoding
open Goldilocks (p F)
open GoldCubic (E)

abbrev Word := Fin (2^64)

def chunks : Nat → Bytes → List Word
  | 0, _ => []
  | n+1, bs => Fin.ofNat (2^64) (decode (bs.take 8)) :: chunks n (bs.drop 8)

def words (bs : Bytes) := chunks (bs.length/8) bs

def sample (w : Word) : Option F :=
  if h : w.val < p then some (show Fin p from ⟨w.val,h⟩) else none

def coefficients (ws : List Word) := ws.filterMap sample

def triples : List F → List E
  | a::b::c::xs => ⟨a,b,c⟩ :: triples xs
  | _ => []

def results (ws : List Word) := triples (coefficients ws)

def challenges (n : Nat) (bs : Bytes) : Option (List E) :=
  let ys := results (words bs)
  if n ≤ ys.length then some (ys.take n) else none

def challenge (bs : Bytes) : Option E := (results (words bs)).head?

theorem length (n : Nat) (bs : Bytes) : (chunks n bs).length = n := by
  induction n generalizing bs <;> simp_all [chunks]

theorem restore (n : Nat) (bs : Bytes) (size : bs.length = 8*n) :
    (chunks n bs).flatMap (fun x => little 8 x.val) = bs := by
  induction n generalizing bs with
  | zero => simp_all [chunks]
  | succ n ih =>
    have fit : (bs.take 8).length = 8 := by rw [List.length_take]; omega
    have bound := decode_lt (bs.take 8)
    rw [fit] at bound
    have eq := little_decode (bs.take 8)
    rw [fit] at eq
    rw [chunks,List.flatMap_cons,Fin.val_ofNat,
      Nat.mod_eq_of_lt (show decode (bs.take 8) < 2^64 from bound),eq,
      ih _ (by rw [List.length_drop]; omega),List.take_append_drop]

theorem one (bs : Bytes) : challenges 1 bs = (challenge bs).map (fun a => [a]) := by
  unfold challenges challenge
  cases results (words bs) <;> simp

def flatten (ys : List E) := ys.flatMap fun y => [y.c0,y.c1,y.c2]

theorem flatten_length (ys : List E) : (flatten ys).length = 3*ys.length := by
  simp [flatten,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem triples_length (xs : List F) : (triples xs).length = xs.length / 3 := by
  match xs with
  | [] | [_] | [_,_] => simp [triples]
  | _::_::_::ys => rw [triples,List.length_cons,triples_length ys]; simp; omega

theorem triples_prefix (ys : List E) (xs : List F) :
    ys <+: triples xs ↔ flatten ys <+: xs := by
  induction ys generalizing xs with
  | nil => simp [flatten]
  | cons y ys ih =>
    cases y
    rcases xs with _|⟨a,_|⟨b,_|⟨c,xs⟩⟩⟩ <;>
      simp [flatten,triples,List.cons_prefix_cons,ih,and_assoc]

theorem success (n : Nat) (bs : Bytes) :
    (challenges n bs).isSome ↔ 3*n ≤ (coefficients (words bs)).length := by
  simp [challenges,results,triples_length]
  omega

#guard
  let b := [p,1,2^64-1,2,p-1,0,4,p,5].flatMap (little 8)
  let first := GoldCubic.ofTriple (1,2,p-1)
  let second := GoldCubic.ofTriple (0,4,5)
  challenge b == some first && challenges 2 b == some [first,second] &&
    challenges 2 (b.take (b.length-1)) == none && challenges 0 [] == some []

#print axioms restore
#print axioms success
end No.GoldSampler

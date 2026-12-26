import BatchHybrid
import SingleRelease

/- All releases share one background XOF suite. Each overlay uses
   fresh independent leaf replies at its own nonce. A repeated nonce
   is allowed by the distribution lemma, but cannot be isolated by
   the disjointness lemma. -/
namespace No.BatchSuite
open Encoding (Bytes)
open ProtectedPrefix (height gold)
open NativeFri (Suite)
open SingleRelease (Source Space Allocated nonces)
open ProverBytes.Draw (copiesOf)
open BatchHybrid (product)
noncomputable section

abbrev Overlay := Bytes × SaltedOracle.Oracle

def install (P : Record.Plan) (base : Suite) : List Overlay → Suite
  | [] => base
  | (b,o)::xs => ProtectedOverlay.install (install P base xs) b (height P) (gold P) o

theorem xof (P : Record.Plan) (base : Suite) (xs : List Overlay) (law : NativeJoint.Xof base) :
    NativeJoint.Xof (install P base xs) := by
  induction xs with
  | nil => exact law
  | cons x xs ih => exact ProtectedOverlay.xof _ _ _ _ _ ih

theorem append (P : Record.Plan) (base : Suite) (l r : List Overlay) :
    install P base (l ++ r) = install P (install P base r) l := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x; rw [List.cons_append,install,ih,install]

variable {P : Record.Plan}

def coins (s : Space P) (b : Bytes) : List Overlay :=
  (SaltedOracle.population (ProtectedCausal.base P) (s.keys b)).map fun x => (b,x.2)

private theorem commute (P : Record.Plan) (base : Suite) (left right : Overlay)
    (apart : left.1 ≠ right.1) :
    install P base [left,right] = install P base [right,left] := by
  obtain ⟨b,o⟩ := left
  obtain ⟨c,q⟩ := right
  have same : (install P base [(b,o),(c,q)]).b3 = (install P base [(c,q),(b,o)]).b3 := by
    funext msg n
    simp only [install,ProtectedOverlay.install]
    cases l : ProtectedOverlay.lookup b (height P) (gold P) msg <;>
      cases r : ProtectedOverlay.lookup c (height P) (gold P) msg <;> try rfl
    exact False.elim (apart (ProtectedOverlay.same_nonce l r))
  exact congrArg (fun f => NativeFri.Suite.mk f base.shake) same

theorem focus (P : Record.Plan) (base : Suite) (l r : List Overlay)
    (b : Bytes) (o : SaltedOracle.Oracle)
    (fresh : ∀ x ∈ l ++ r, x.1 ≠ b) :
    install P base (l ++ (b,o)::r) =
      ProtectedOverlay.install (install P base (l++r)) b (height P) (gold P) o := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ne := fresh x List.mem_cons_self
    obtain ⟨a,u⟩ := x
    rw [List.cons_append,List.cons_append,install,
      ih (fun y h => fresh y (List.mem_cons_of_mem _ h))]
    exact commute P (install P base (l++r)) (a,u) (b,o) ne


-- Installation is right-associated. With duplicate nonces the first
-- matching entry supplies block zero for every use of that nonce.
def oracleAt (b : Bytes) (os : List Overlay) : SaltedOracle.Oracle :=
  ((os.find? fun x => decide (x.1 = b)).map Prod.snd).getD (fun _ => 0)

theorem focused (l r : List Overlay) (b : Bytes) (o : SaltedOracle.Oracle)
    (fresh : ∀ x ∈ l ++ r, x.1 ≠ b) :
    oracleAt b (l ++ (b,o)::r) = o := by
  induction l with
  | nil => simp [oracleAt]
  | cons x l ih =>
    have ne := fresh x List.mem_cons_self
    simpa only [oracleAt,List.cons_append,List.find?_cons,decide_eq_false ne] using
      ih (fun y mem => fresh y (List.mem_cons_of_mem _ mem))

private theorem twice (P : Record.Plan) (base : Suite) (b : Bytes) (o : SaltedOracle.Oracle) :
    install P base [(b,o),(b,o)] = install P base [(b,o)] := by
  have same : (install P base [(b,o),(b,o)]).b3 = (install P base [(b,o)]).b3 := by
    funext msg n
    simp only [install,ProtectedOverlay.install]
    cases ProtectedOverlay.lookup b (height P) (gold P) msg with
    | none => rfl
    | some k =>
      dsimp only
      rw [List.drop_take,List.drop_left' (show (ProtectedWire.Shape.word (o k)).length = 32 from
        Encoding.little_length ..)]
      simp only [List.take_append,ProtectedWire.Shape.word,Encoding.little_length,
        List.take_take,Nat.min_self]
  exact congrArg (fun f => NativeFri.Suite.mk f base.shake) same

theorem active (P : Record.Plan) (base : Suite) (os : List Overlay) (b : Bytes)
    (hit : b ∈ os.map Prod.fst) :
    ProtectedOverlay.install (install P base os) b (height P) (gold P) (oracleAt b os) =
      install P base os := by
  induction os with
  | nil => contradiction
  | cons x os ih =>
    obtain ⟨a,o⟩ := x
    by_cases eq : a = b
    · subst a
      rw [show oracleAt b ((b,o)::os) = o by simp [oracleAt]]
      exact twice P (install P base os) b o
    · have old := ih ((List.mem_cons.mp hit).resolve_left (Ne.symm eq))
      rw [show oracleAt b ((a,o)::os) = oracleAt b os by simp [oracleAt,eq]]
      refine (commute P (install P base os) (b,oracleAt b os) (a,o) (Ne.symm eq)).trans ?_
      exact congrArg (fun h => ProtectedOverlay.install h a (height P) (gold P) o) old
variable {s : Space P} {c : Source P} {addresses : NativeRaw.Support} {blocks : Nat}
    (ok : Allocated c s addresses blocks)

include ok in
private theorem one {b : Bytes} (mem : b ∈ nonces) :
    ((s.suites.map NativeWorld.hashes).flatMap fun h =>
      (coins s b).map fun x => install P h [x]).Perm
        (copiesOf (coins s b).length (s.suites.map NativeWorld.hashes)) := by
  have h := (ok.uniform b mem).2
  simp only [ProtectedXof.Manifest.pool,SingleRelease.Space.manifest,
    List.map_flatMap,List.map_map,Function.comp_def] at h
  simp only [coins,List.flatMap_map,List.map_map,List.length_map,Function.comp_def]
  exact h

private theorem copies {A : Type} {xs ys : List A} {k : Nat}
    (h : xs.Perm (copiesOf k ys)) (n : Nat) :
    (copiesOf n xs).Perm (copiesOf (n*k) ys) := by
  classical
  apply List.perm_iff_count.mpr
  intro a
  rw [copiesOf,copiesOf,List.count_flatten,List.count_flatten,List.map_replicate,
    List.map_replicate,List.sum_replicate_nat,List.sum_replicate_nat,List.perm_iff_count.mp h,
    copiesOf,List.count_flatten,List.map_replicate,List.sum_replicate_nat,Nat.mul_assoc]

def Uniform (s : Space P) (xs : List Overlay) :=
  (xs.flatMap fun os => s.suites.map fun x => install P (NativeWorld.hashes x) [os]).Perm
    (copiesOf xs.length (s.suites.map NativeWorld.hashes))

private theorem exchange (xs : List Overlay) :
    (xs.flatMap fun os => s.suites.map fun x => install P (NativeWorld.hashes x) [os]).Perm
      ((s.suites.map NativeWorld.hashes).flatMap fun h => xs.map fun x => install P h [x]) := by
  rw [List.flatMap_map]
  exact MaskedView.swap xs s.suites (fun os x => install P (NativeWorld.hashes x) [os])

-- Install the last release first and average over the very same base
-- suite for every release. No condition on the sampled suite is needed.
theorem combine {I : Type} (xs : I → List Overlay) {bs : List I}
    (law : ∀ b ∈ bs, Uniform s (xs b)) :
    ((product (bs.map xs)).flatMap fun os =>
      s.suites.map fun x => install P (NativeWorld.hashes x) os).Perm
        (copiesOf (product (bs.map xs)).length (s.suites.map NativeWorld.hashes)) := by
  induction bs with
  | nil =>
    simp only [List.map_nil,product,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      install,List.length_cons,List.length_nil,copiesOf,Nat.zero_add,List.replicate_one,List.flatten_singleton]
    exact .refl _
  | cons b bs ih =>
    have earlier := ih (fun _ h => law _ (.tail _ h))
    have single := (exchange _).symm.trans (law b List.mem_cons_self)
    let os := product (bs.map xs)
    let suites := os.flatMap fun ys => s.suites.map fun x => install P (NativeWorld.hashes x) ys
    let add := fun (x : Overlay) (h : Suite) => install P h [x]
    have lift := ProtectedCounts.lift_copies (fun h => (xs b).map fun x => add x h) earlier
    have head := MaskedView.swap (xs b) suites add
    have all := (head.trans lift).trans (copies single os.length)
    rw [List.map_cons,product]
    have len : ((xs b).flatMap fun x => os.map (x :: ·)).length =
        os.length * (xs b).length := by
      simp [List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
    rw [len]
    simpa only [List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,
      Function.comp_def,add,suites,os,install] using all

include ok in
theorem uniform {bs : List Bytes} (sub : bs ⊆ nonces) :
    ((product (bs.map (coins s))).flatMap fun os =>
      s.suites.map fun x => install P (NativeWorld.hashes x) os).Perm
        (copiesOf (product (bs.map (coins s))).length (s.suites.map NativeWorld.hashes)) :=
  combine _ (fun _ h => (exchange _).trans (one ok (sub h)))

def draws (s : Space P) (b : Bytes) :=
  s.tapes.flatMap fun _ => (ProtectedCausal.base P).independent.flatMap fun _ => coins s b

private theorem independent {A : Type} (xs : List A) {ys : List Overlay} (law : Uniform s ys) :
    Uniform s (xs.flatMap fun _ => ys) := by
  rw [Uniform,List.flatMap_assoc,List.length_flatMap,List.map_const',List.sum_replicate_nat]
  simpa only [List.flatMap_def,List.map_const',copiesOf] using copies law xs.length

include ok in
theorem uniform_draws {b : Bytes} (mem : b ∈ nonces) : Uniform s (draws s b) :=
  independent _ (independent _ ((exchange _).trans (one ok mem)))

include ok in
theorem uniform_ordinary {bs : List Bytes} (sub : bs ⊆ nonces) :
    ((product (bs.map (draws s))).flatMap fun os =>
      s.suites.map fun x => install P (NativeWorld.hashes x) os).Perm
        (copiesOf (product (bs.map (draws s))).length (s.suites.map NativeWorld.hashes)) :=
  combine _ (fun _ h => uniform_draws ok (sub h))

#print axioms xof
#print axioms append
#print axioms focus
#print axioms focused
#print axioms active
#print axioms uniform
#print axioms uniform_ordinary
end
end No.BatchSuite

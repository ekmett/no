import OrdinaryPrivacy
import Std.Data.HashMap.Lemmas

/- An adaptive observer can request a new background answer or reuse
   an earlier answer. Only a new key consumes a tape coordinate.
   The support and the list of tapes appear only in the law. -/
namespace No.SimulationBackground
open SaltedBatch (Key Word Schedule)
open SaltedOracle (Oracle backgrounds)
open OrdinaryPrivacy (queries)
open ProverBytes.Draw (copiesOf)

variable {A : Type} {n : Nat}

-- Keep all key fields. In particular a changed salt or full row
-- (including the framing bytes) at the same site is a different key.
private abbrev Address := Nat × Nat × Nat × Nat × Encoding.Bytes
private def address (k : Key) : Address :=
  (k.site.1.stage,k.site.1.purpose,k.site.2,k.salt.val,k.row)

private theorem injective {i j : Key} : address i = address j ↔ i = j := by
  rcases i with ⟨⟨⟨u,v⟩,l⟩,x,r⟩
  rcases j with ⟨⟨⟨a,b⟩,m⟩,y,s⟩
  simp [address,Fin.ext_iff,and_assoc]

private abbrev Cache := Std.HashMap Address Word

structure Result (A : Type) where
  value : A
  reads : Nat
  draws : Nat

-- The dictionary size is also the next tape position. There is no
-- preallocation proportional to the budget or the finite key space.
private def visit (draw : Nat → Word) :
    {n : Nat} → Schedule.Reads A n → Cache → Nat → Result A
  | _, .done x, m, i => ⟨x,i,m.size⟩
  | _, .ask k next, m, i =>
    let a := address k
    match m[a]? with
    | some w => visit draw (next w) m (i+1)
    | none =>
      let w := draw m.size
      visit draw (next w) (m.insert a w) (i+1)

def measure (q : Schedule.Reads A n) (draw : Nat → Word) := visit draw q {} 0
def run (q : Schedule.Reads A n) (draw : Nat → Word) := (measure q draw).value

private theorem size (m : Cache) (a : Address) (w : Word) (miss : m[a]? = none) :
    (m.insert a w).size = m.size + 1 := by
  rw [Std.HashMap.size_insert,if_neg (by simp [← Std.HashMap.isSome_getElem?_iff_mem,miss])]

private theorem cost (draw : Nat → Word) (q : Schedule.Reads A n) (m : Cache) (i : Nat)
    (used : m.size ≤ i) :
    let out := visit draw q m i
    out.draws ≤ out.reads ∧ out.reads ≤ i+n := by
  induction q generalizing m i with
  | done => exact ⟨used,Nat.le_add_right ..⟩
  | @ask j k next ih =>
    rw [visit]
    dsimp only
    rw [show i + (j + 1) = i+1+j by omega]
    split
    · exact ih _ _ _ (by omega)
    · rename_i miss
      exact ih _ _ _ (by rw [size _ _ _ miss]; omega)

theorem work (q : Schedule.Reads A n) (draw : Nat → Word) :
    let out := measure q draw
    out.draws ≤ out.reads ∧ out.reads ≤ n := by
  simpa only [Nat.zero_add] using cost draw q {} 0 (by simp)

private def cons (x : Word) (t : Nat → Word) : Nat → Word
  | 0 => x
  | i+1 => t i

private noncomputable def alphabet := List.finRange (2^256)

noncomputable def seeds : Nat → List (Nat → Word)
  | 0 => [fun _ => 0]
  | n+1 => alphabet.flatMap fun x => (seeds n).map (cons x)

theorem length (n : Nat) : (seeds n).length = (2^256)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [seeds,List.length_flatMap]
    have width : alphabet.length = 2^256 := List.length_finRange
    generalize alphabet = letters at width ⊢
    simp only [List.length_map,ih,List.map_const',List.sum_replicate_nat,width]
    exact Nat.pow_succ'.symm

theorem live (n : Nat) : 0 < (seeds n).length := by
  rw [length]
  exact Nat.pow_pos (Nat.two_pow_pos _)

private theorem increases (q : Schedule.Reads A n) (m : Cache) (i : Nat) (t : Nat → Word) :
    m.size ≤ (visit t q m i).draws := by
  induction q generalizing m i with
  | done => exact Nat.le_refl _
  | ask k next ih =>
    rw [visit]
    dsimp only
    split
    · exact ih _ _ _
    · exact Nat.le_trans Std.HashMap.size_le_size_insert (ih _ _ _)

-- No values beyond the first distinct-key count are needed, even
-- when the query sequence depends on the answers.
private theorem agree (q : Schedule.Reads A n) (m : Cache) (i : Nat) (t u : Nat → Word)
    (same : ∀ j, m.size ≤ j → j < (visit t q m i).draws → t j = u j) :
    visit t q m i = visit u q m i := by
  induction q generalizing m i with
  | done => rfl
  | ask k next ih =>
    rw [visit,visit]
    rw [visit] at same
    dsimp only at same ⊢
    cases seen : m[address k]? with
    | some w => rw [seen] at same; exact ih w _ _ same
    | none =>
      rw [seen] at same
      let m' := m.insert (address k) (t m.size)
      have inc : m.size < m'.size := Nat.le_of_eq (size _ _ _ seen).symm
      have hit := same _ (Nat.le_refl _) (Nat.lt_of_lt_of_le inc
        (increases (next (t m.size)) m' (i+1) t))
      dsimp only
      rw [← hit]
      exact ih _ _ _ (fun j lo hi => same j (Nat.le_trans (Nat.le_of_lt inc) lo) hi)

theorem prefix_eq (q : Schedule.Reads A n) (draw other : Nat → Word)
    (same : ∀ j < (measure q draw).draws, draw j = other j) :
    measure q draw = measure q other :=
  agree q {} 0 draw other (fun j _ hj => same j hj)

-- A suffix starts just past the words already memoized.
private def rest (q : Schedule.Reads A n) (m : Cache) (i : Nat) (t : Nat → Word) :=
  (visit (fun j => t (j-m.size)) q m i).value

private theorem miss (k : Key) (next : Word → Schedule.Reads A n) (m : Cache) (i : Nat)
    (w : Word) (t : Nat → Word) (new : m[address k]? = none) :
    rest (.ask k next) m i (cons w t) =
      rest (next w) (m.insert (address k) w) (i+1) t := by
  simp only [rest,visit,new,Nat.sub_self,cons]
  apply congrArg Result.value
  apply agree
  intro j lo _
  rw [size _ _ _ new] at lo ⊢
  rw [show j-m.size = (j-(m.size+1))+1 by omega]

open Classical
noncomputable section

private def grid (ks : List Key) :=
  alphabet.flatMap fun w => (backgrounds ks).map (w,·)

private def put (o : Oracle) (k : Key) (w : Word) : Oracle :=
  fun j => if j = k then w else o j

-- Trade an independent coordinate for one previously unseen table
-- entry. The old entry remains in the product, so this is reversible.
private def swap (k : Key) (v : Word × Oracle) :=
  (v.2 k, put v.2 k v.1)

private theorem twice (k : Key) (v : Word × Oracle) : swap k (swap k v) = v := by
  apply Prod.ext
  · simp [swap,put]
  · funext j
    by_cases h : j = k <;> simp [swap,put,h]

private theorem grid_mem (ks : List Key) (x : Word × Oracle) :
    x ∈ grid ks ↔ x.2 ∈ backgrounds ks := by
  have letter : x.1 ∈ alphabet :=
    List.mem_ofFn.mpr ⟨x.1,rfl⟩
  cases x
  simp only [grid,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  grind

private theorem grid_perm {ks : List Key} {k : Key} (nd : ks.Nodup) (hit : k ∈ ks) :
    ((grid ks).map (swap k)).Perm (grid ks) := by
  have once : (grid ks).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro t _
      exact List.pairwise_map.mpr ((SaltedOracle.background_unique ks nd).imp
        fun ne eq => ne (Prod.mk.inj eq).2)
    · apply (SaltedOracle.alphabet_unique (2^256)).imp
      intro x y ne a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact fun eq => ne (Prod.mk.inj eq).1
  apply AnswerSupport.perm_of_cover
  · apply List.pairwise_map.mpr
    exact once.imp fun ne eq => ne (by simpa only [twice] using congrArg (swap k) eq)
  · exact List.length_map ..
  intro x mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  rw [grid_mem,SaltedOracle.background_member] at hv ⊢
  intro j absent
  have neq : j ≠ k := fun eq => absent (eq.symm ▸ hit)
  exact (if_neg neq).trans (hv _ absent)

private def overlay (m : Cache) (o : Oracle) (k : Key) : Word :=
  m[address k]?.getD (o k)

private theorem set (k : Key) (m : Cache) (new : m[address k]? = none) (o : Oracle) (w : Word) :
    overlay (m.insert (address k) w) o = overlay m (put o k w) := by
  funext j
  by_cases equal : k = j
  · subst j
    simp [overlay,new,put]
  · have neq := Ne.symm equal
    simp [overlay,put,Std.HashMap.getElem?_insert,injective,neq,equal]

-- A single realized adaptive path has consistent replies, regardless
-- of how the input words were obtained. Extend the cache at each miss.
private theorem realizes (q : Schedule.Reads A n) (draw : Nat → Word) (m : Cache) (i : Nat) :
    ∃ o, (visit draw q m i).value = q.run (overlay m o) := by
  induction q generalizing m i with
  | done => exact ⟨fun _ => 0,rfl⟩
  | ask k next ih =>
    rw [visit]
    dsimp only
    cases h : m[address k]? with
    | some w =>
      obtain ⟨o,eq⟩ := ih w m (i+1)
      refine ⟨o,?_⟩
      rw [Schedule.Reads.run,show overlay m o k = w by simp [overlay,h]]
      exact eq
    | none =>
      let w := draw m.size
      obtain ⟨o,eq⟩ := ih w (m.insert (address k) w) (i+1)
      refine ⟨put o k w,?_⟩
      rw [Schedule.Reads.run,show overlay m (put o k w) k = w by simp [overlay,put,h]]
      rw [set k m h] at eq
      exact eq

theorem realized (q : Schedule.Reads A n) (draw : Nat → Word) :
    ∃ o, run q draw = q.run o := by
  obtain ⟨o,eq⟩ := realizes q draw {} 0
  exact ⟨_,eq⟩

private theorem expose {ks : List Key} {k : Key} (nd : ks.Nodup) (hit : k ∈ ks)
    (next : Word → Schedule.Reads A n) (m : Cache) (new : m[address k]? = none) :
    (alphabet.flatMap fun w => (backgrounds ks).map fun o =>
      (next w).run (overlay (m.insert (address k) w) o)).Perm
    (alphabet.flatMap fun _ => (backgrounds ks).map fun o =>
      (Schedule.Reads.ask k next).run (overlay m o)) := by
  let f := fun z : Word × Oracle => (Schedule.Reads.ask k next).run (overlay m z.2)
  let g := fun z : Word × Oracle => (next z.1).run (overlay (m.insert (address k) z.1) z.2)
  have equal : f ∘ swap k = g := by
    funext z
    simp only [f,g,Function.comp_def,swap,Schedule.Reads.run,set k m new]
    rw [show overlay m (put z.2 k z.1) k = z.1 by simp [overlay,put,new]]
  have perm := (grid_perm nd hit).map f
  rw [List.map_map,equal] at perm
  simpa only [grid,f,g,List.map_flatMap,List.map_map,Function.comp_def] using perm

private theorem transpose {X Y : Type} (xs : List X) (ys : List Y) (f : X → Y → List A) :
    (xs.flatMap fun x => ys.flatMap (f x)).Perm
    (ys.flatMap fun y => xs.flatMap fun x => f x y) := by
  simpa only [List.flatMap_def,List.flatten_flatten,List.map_map,Function.comp_def] using
    (MaskedView.swap xs ys f).flatten

private theorem rows {ks : List Key} (nd : ks.Nodup) (q : Schedule.Reads A n)
    (allowed : queries q ⊆ ks) (m : Cache) (i b : Nat) (enough : n ≤ b) :
    ((seeds b).flatMap fun t => (backgrounds ks).map fun _ => rest q m i t).Perm
    ((seeds b).flatMap fun _ => (backgrounds ks).map fun o => q.run (overlay m o)) := by
  induction q generalizing m i b with
  | done => exact List.Perm.refl _
  | @ask j k next ih =>
    rw [queries] at allowed
    have hit := allowed List.mem_cons_self
    have more (w) : queries (next w) ⊆ ks := fun _ mem => allowed <|
      List.mem_cons_of_mem _ <| List.mem_flatMap.mpr ⟨w,List.mem_ofFn.mpr ⟨w,rfl⟩,mem⟩
    cases h : m[address k]? with
    | some w =>
      simpa only [rest,visit,h,Schedule.Reads.run,overlay,Option.getD_some] using
        ih w (more w) m (i+1) b (by omega)
    | none =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [seeds,List.flatMap_assoc,List.flatMap_map,miss k next m i _ _ h]
        refine List.Perm.trans (GoldView.Script.groups _ _ _ fun w _ =>
          ih w (more w) (m.insert (address k) w) (i+1) b (by omega)) ?_
        refine List.Perm.trans (transpose alphabet (seeds b) _) ?_
        refine List.Perm.trans ?_ (transpose alphabet (seeds b) _).symm
        exact GoldView.Script.groups _ _ _ fun _ _ => expose nd hit next m h

-- Retaining an unused copy of the other population on each side
-- gives literal equality of multiplicities, including short branches.
theorem exact (q : Schedule.Reads A n) (ks : List Key) (nd : ks.Nodup)
    (support : queries q ⊆ ks) :
    (copiesOf (backgrounds ks).length ((seeds n).map (run q))).Perm
      (copiesOf (seeds n).length ((backgrounds ks).map fun o => q.run o)) := by
  have same := rows nd q support {} 0 n (Nat.le_refl _)
  have eq (o : Oracle) : overlay {} o = o := by funext k; simp [overlay]
  have rest_eq (t : Nat → Word) : rest q {} 0 t = run q t := by
    simp [rest,run,measure]
  simp only [eq,rest_eq] at same
  have turn := (MaskedView.swap (seeds n) (backgrounds ks) (fun t _ => run q t)).symm
  simpa only [List.flatMap_def,List.map_const',copiesOf] using turn.trans same
end

-- Repeating a key consumes no coordinate. A changed salt or
-- row at the same site does, and the unused budget is immaterial.
#guard
  let key : Key := ⟨(⟨0,0⟩,3),0,[7]⟩
  let q : Schedule.Reads (List Word) 4096 :=
    .ask key fun a => .ask key fun b =>
    .ask {key with salt := b} fun c =>
    .ask {key with row := [c.val.toUInt8]} fun d =>
    .ask key fun e => .done [a,b,c,d,e]
  let out := measure q (fun j => Fin.ofNat _ (10+j))
  out.value == [10,10,11,12,10] && out.reads == 5 && out.draws == 3

#print axioms realized
#print axioms work
#print axioms prefix_eq
#print axioms length
#print axioms exact
end No.SimulationBackground

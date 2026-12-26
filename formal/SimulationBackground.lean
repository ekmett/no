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
private def drive (draw : Nat → Option Word) :
    {n : Nat} → Schedule.Reads A n → Cache → Nat → Option (Result A)
  | _, .done x, m, i => some ⟨x,i,m.size⟩
  | _, .ask k next, m, i =>
    let a := address k
    match m[a]? with
    | some w => drive draw (next w) m (i+1)
    | none =>
      match draw m.size with
      | none => none
      | some w => drive draw (next w) (m.insert a w) (i+1)

def checked (q : Schedule.Reads A n) (draw : Nat → Option Word) := drive draw q {} 0

private theorem total (t : Nat → Word) (q : Schedule.Reads A n) (m : Cache) (i : Nat) :
    (drive (some ∘ t) q m i).isSome := by
  induction q generalizing m i with
  | done => rfl
  | ask k next ih =>
    rw [drive]
    split <;> exact ih ..

private def visit (t : Nat → Word) (q : Schedule.Reads A n) (m : Cache) (i : Nat) :=
  (drive (some ∘ t) q m i).get (total t q m i)

private theorem filled (t : Nat → Word) (q : Schedule.Reads A n) (m : Cache) (i : Nat) :
    drive (some ∘ t) q m i = some (visit t q m i) :=
  (Option.some_get _).symm

private theorem visit_ask (t : Nat → Word) (k : Key) (next : Word → Schedule.Reads A n)
    (m : Cache) (i : Nat) :
    visit t (.ask k next) m i =
      match m[address k]? with
      | some w => visit t (next w) m (i+1)
      | none => visit t (next (t m.size)) (m.insert (address k) (t m.size)) (i+1) := by
  apply Option.some.inj
  rw [← filled,drive]
  split <;> exact filled ..

def measure (q : Schedule.Reads A n) (draw : Nat → Word) := visit draw q {} 0
def run (q : Schedule.Reads A n) (draw : Nat → Word) := (measure q draw).value

private theorem size (m : Cache) (a : Address) (w : Word) (miss : m[a]? = none) :
    (m.insert a w).size = m.size + 1 := by
  rw [Std.HashMap.size_insert,if_neg (by simp [← Std.HashMap.isSome_getElem?_iff_mem,miss])]

-- A draw is required only at the first occurrence of a key on the
-- adaptive path. The oracle fixes both its answer and the continuation.
open Classical in
def Agrees (draw : Nat → Word) (o : Oracle) :
    {n : Nat} → Schedule.Reads A n → List Key → Prop
  | _, .done _, _ => True
  | _, .ask k next, seen =>
    (k ∉ seen → draw seen.length = o k) ∧
    Agrees draw o (next (o k)) (if k ∈ seen then seen else k::seen)

private theorem visit_agrees (q : Schedule.Reads A n) (draw : Nat → Word) (o : Oracle)
    (m : Cache) (i : Nat) (seen : List Key)
    (len : m.size = seen.length)
    (hit : ∀ k ∈ seen, m[address k]? = some (o k))
    (miss : ∀ k ∉ seen, m[address k]? = none)
    (ok : Agrees draw o q seen) :
    (visit draw q m i).value = q.run o := by
  induction q generalizing m i seen with
  | done => rfl
  | ask k next ih =>
    rw [visit_ask,Schedule.Reads.run]
    obtain ⟨new,tail⟩ := ok
    by_cases used : k ∈ seen
    · rw [hit k used]
      rw [if_pos used] at tail
      exact ih _ _ _ _ len hit miss tail
    · have absent := miss k used
      rw [if_neg used] at tail
      rw [absent]
      simp only [len,new used]
      apply ih _ _ _ _ _ _ _ tail
      · rw [size _ _ _ absent,len,List.length_cons]
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | h
        · simp
        · have ne : address k ≠ address j := fun eq => used ((injective.mp eq).symm ▸ h)
          simpa [Std.HashMap.getElem?_insert,ne] using hit j h
      · intro j hj
        have ne : address k ≠ address j := fun eq =>
          hj (List.mem_cons.mpr (.inl (injective.mp eq).symm))
        simpa [Std.HashMap.getElem?_insert,ne] using miss j (fun h => hj (List.mem_cons_of_mem k h))

theorem run_agrees (q : Schedule.Reads A n) (draw : Nat → Word) (o : Oracle)
    (ok : Agrees draw o q []) : run q draw = q.run o :=
  visit_agrees q draw o {} 0 [] (by simp) (by simp) (by simp) ok

theorem run_const (q : Schedule.Reads A n) (w : Word) :
    run q (fun _ => w) = q.run (fun _ => w) := by
  apply run_agrees
  generalize ([] : List Key) = seen
  induction q generalizing seen with
  | done => trivial
  | ask k next ih => exact ⟨fun _ => rfl,ih _ _⟩

#print axioms run_agrees
#print axioms run_const

private theorem cost (draw : Nat → Word) (q : Schedule.Reads A n) (m : Cache) (i : Nat)
    (used : m.size ≤ i) :
    let out := visit draw q m i
    out.draws ≤ out.reads ∧ out.reads ≤ i+n := by
  induction q generalizing m i with
  | done => exact ⟨used,Nat.le_add_right ..⟩
  | @ask j k next ih =>
    rw [visit_ask]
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
    rw [visit_ask]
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
    rw [visit_ask,visit_ask]
    rw [visit_ask] at same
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

-- Use a total extension only in the proof. Missing words halt the
-- executable before it evaluates the continuation of that request.
private theorem drive_iff (q : Schedule.Reads A n) (m : Cache) (i : Nat)
    (draw : Nat → Option Word) (out : Result A) :
    let t := fun j => (draw j).getD 0
    drive draw q m i = some out ↔ visit t q m i = out ∧
      ∀ j, m.size ≤ j → j < out.draws → draw j = some (t j) := by
  intro t
  induction q generalizing m i with
  | done x =>
    change some (Result.mk x i m.size) = some out ↔ Result.mk x i m.size = out ∧ _
    rw [Option.some.injEq]
    exact ⟨fun eq => ⟨eq,by subst out; intro j lo hi; exact False.elim (Nat.not_lt_of_le lo hi)⟩,
      And.left⟩
  | ask k next ih =>
    rw [drive,visit_ask]
    cases seen : m[address k]? with
    | some w => exact ih w _ _
    | none =>
      let w := t m.size
      let m' := m.insert (address k) w
      have plus : m'.size = m.size+1 := size _ _ _ seen
      have inc : m.size < (visit t (next w) m' (i+1)).draws :=
        Nat.le_trans (Nat.le_of_eq plus.symm) (increases ..)
      cases entry : draw m.size with
      | none =>
        refine ⟨by intro h; contradiction,?_⟩
        rintro ⟨rfl,valid⟩
        have bad := valid _ (Nat.le_refl _) inc
        rw [entry] at bad
        contradiction
      | some word =>
        have eq : w = word := by simp [w,t,entry]
        subst word
        change drive draw (next w) m' (i+1) = some out ↔ visit t (next w) m' (i+1) = out ∧ _
        rw [ih,plus]
        apply and_congr_right
        intro _
        constructor
        · intro valid j lo hi
          rcases Nat.eq_or_lt_of_le lo with rfl|lt
          · exact entry
          · exact valid _ lt hi
        · exact fun valid j lo hi => valid j (Nat.le_of_succ_le lo) hi

theorem checked_iff {q : Schedule.Reads A n} {draw : Nat → Option Word} {out : Result A} :
    checked q draw = some out ↔
      ∃ t, measure q t = out ∧ ∀ j < out.draws, draw j = some (t j) := by
  have path := drive_iff q {} 0 draw out
  dsimp only at path
  rw [checked,path]
  simp only [Std.HashMap.size_empty,Nat.zero_le,forall_const]
  constructor
  · exact fun ok => ⟨_,ok⟩
  · rintro ⟨t,rfl,valid⟩
    have same (j) (lt : j < (measure q t).draws) : t j = (draw j).getD 0 := by
      rw [valid _ lt]; rfl
    exact ⟨(prefix_eq q _ _ same).symm,fun j lt => (valid j lt).trans (congrArg some (same j lt))⟩

#print axioms checked_iff

-- An early stop can discard a branch. Any successful run preserves
-- the same keys, answers and counters as the original schedule.
inductive Cuts : {n : Nat} → Schedule.Reads (Option A) n → Schedule.Reads A n → Prop
  | done {n : Nat} {a : A} : Cuts (n:=n) (.done (some a)) (.done a)
  | abort {n : Nat} {q : Schedule.Reads A n} : Cuts (.done none) q
  | ask {n : Nat} {k : Key} {left : Word → Schedule.Reads (Option A) n}
      {right : Word → Schedule.Reads A n} (all : ∀ w, Cuts (left w) (right w)) :
      Cuts (.ask k left) (.ask k right)

private theorem Cuts.visit_eq {q : Schedule.Reads (Option A) n} {q' : Schedule.Reads A n}
    (h : Cuts q q') (t : Nat → Word) (m : Cache) (i : Nat) {a : A}
    (ok : (visit t q m i).value = some a) :
    visit t q' m i = ⟨a,(visit t q m i).reads,(visit t q m i).draws⟩ := by
  induction h generalizing m i with
  | @done _ x =>
    change some x = some a at ok
    cases Option.some.inj ok
    rfl
  | abort => change none = some a at ok; contradiction
  | @ask _ k left right all ih =>
    rw [visit_ask] at ok
    rw [visit_ask,visit_ask]
    cases seen : m[address k]? <;> rw [seen] at ok <;> exact ih _ _ _ ok

theorem Cuts.measure_eq {q : Schedule.Reads (Option A) n} {q' : Schedule.Reads A n}
    (h : Cuts q q') (draw : Nat → Word) {a : A} (ok : (measure q draw).value = some a) :
    measure q' draw = ⟨a,(measure q draw).reads,(measure q draw).draws⟩ :=
  h.visit_eq draw {} 0 ok

#print axioms Cuts.measure_eq

-- A suffix starts just past the words already memoized.
private def rest (q : Schedule.Reads A n) (m : Cache) (i : Nat) (t : Nat → Word) :=
  (visit (fun j => t (j-m.size)) q m i).value

private theorem miss (k : Key) (next : Word → Schedule.Reads A n) (m : Cache) (i : Nat)
    (w : Word) (t : Nat → Word) (new : m[address k]? = none) :
    rest (.ask k next) m i (cons w t) =
      rest (next w) (m.insert (address k) w) (i+1) t := by
  simp only [rest,visit_ask,new,Nat.sub_self,cons]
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
    rw [visit_ask]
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
      simpa only [rest,visit_ask,h,Schedule.Reads.run,overlay,Option.getD_some] using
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

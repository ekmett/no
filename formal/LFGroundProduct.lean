import LFGroundOpen

/- An application inherits its context at a linear argument. Erasure
   skips the entire subtree. Beneath an unrestricted argument, a read
   is forbidden until erasure intervenes. Each occurrence keeps its
   own position in the ordered argument list. -/
namespace No.LFRelative.Ground.Open
set_option autoImplicit false
open Explicit (Raw)
open Kernel (Grade)

def specialize (q : Grade) (r : Rule) : Rule :=
  ⟨r.head,r.args.map (fun a => (a.1,key (descend q a.1) a.2)),key q r.out⟩

-- A local has a synthetic head beyond the declarations. Reading it
-- consumes its own slot, except when the whole occurrence is erased.
def product (p : Spec) : List Rule :=
  (p.rules.flatMap fun r => [specialize .one r,specialize .zero r,specialize .many r]) ++
  (p.locals.zipIdx.flatMap fun a =>
    let r := a.1.rule (p.cut+a.2)
    [specialize .one r,specialize .zero r])

-- The earlier atomic case has the same synthetic slot numbers,
-- order and charged alternatives, including repeated input types.
theorem atomic_product (rs : List Rule) (ks : List Nat) (g cut : Nat) :
    product ⟨rs,ks.map (fun k => ⟨[],k⟩),g,cut⟩ =
      (rs.flatMap fun r => [specialize .one r,specialize .zero r,specialize .many r]) ++
      (ks.zipIdx.flatMap fun a => [⟨cut+a.2,[],key .one a.1⟩,⟨cut+a.2,[],key .zero a.1⟩]) := by
  simp only [product,List.zipIdx_map,List.flatMap_map]
  rfl

@[simp] theorem key_eq {q r : Grade} {k j : Nat} :
    key q k = key r j ↔ q = r ∧ k = j := by
  cases q <;> cases r <;> simp [key] <;> omega

theorem key_lt {i n : Nat} (q : Grade) (h : i < n) : key q i < 3*n := by
  cases q <;> simp only [key] <;> omega

theorem charge_key (cut : Nat) (q : Grade) (k head : Nat) :
    charge cut (key q k) head = if cut ≤ head ∧ q = .one then [head-cut] else [] := by
  cases q <;> simp [charge,key,Nat.add_mod]

theorem mem_product {r : Rule} {p : Spec} :
    r ∈ product p ↔ (∃ q s, s ∈ p.rules ∧ r = specialize q s) ∨
      ∃ j, ∃ d : Domain, ∃ q, p.locals[j]? = some d ∧ q ≠ .many ∧ r = specialize q (d.rule (p.cut+j)) := by
  simp only [product,List.mem_append,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  apply or_congr
  · constructor
    · rintro ⟨s,mem,rfl|rfl|rfl⟩
      · exact ⟨.one,s,mem,rfl⟩
      · exact ⟨.zero,s,mem,rfl⟩
      · exact ⟨.many,s,mem,rfl⟩
    · rintro ⟨q,s,mem,rfl⟩
      exact ⟨s,mem,by cases q <;> simp⟩
  · constructor
    · rintro ⟨⟨k,j⟩,seen,rfl|rfl⟩
      · exact ⟨j,k,.one,List.mk_mem_zipIdx_iff_getElem?.mp seen,by decide,rfl⟩
      · exact ⟨j,k,.zero,List.mk_mem_zipIdx_iff_getElem?.mp seen,by decide,rfl⟩
    · rintro ⟨j,k,q,hit,ok,rfl⟩
      refine ⟨(k,j),List.mk_mem_zipIdx_iff_getElem?.mpr hit,?_⟩
      cases q <;> first | contradiction | exact .inl rfl | exact .inr rfl

variable {rs : List Rule} {cut k h : Nat} {t : Raw} {xs : List Nat}

theorem Paid.erase (p : Paid rs cut k h t xs) : Derives rs k h t :=
  Paid.rec (motive_1 := fun i n e _ _ => Derives rs i n e)
    (motive_2 := fun n ks ts _ _ => Args rs n ks ts)
    (fun mem _ proof => .node mem proof) Args.nil (fun _ _ a b => .cons a b) p

theorem paid_of_derives (cut : Nat) (p : Derives rs k h t) : ∃ xs, Paid rs cut k h t xs :=
  Derives.rec (motive_1 := fun i n e _ => ∃ ys, Paid rs cut i n e ys)
    (motive_2 := fun n ks ts _ => ∃ ys, PaidArgs rs cut n ks ts ys)
    (fun mem _ ⟨_,proof⟩ => ⟨_,.node mem proof⟩)
    ⟨[],.nil⟩ (fun _ _ ⟨_,a⟩ ⟨_,b⟩ => ⟨_,.cons a b⟩) p

-- Specialization retains the source order, binder grades and every
-- repeated premise. Only the index of the required family changes.
theorem specialized_args (q : Grade) (r : Rule) :
    (specialize q r).args.map Prod.fst = r.args.map Prod.fst ∧
    (specialize q r).needs = r.args.map (fun a => key (descend q a.1) a.2) := by
  simp only [specialize,Rule.needs,List.map_map,Function.comp_def,and_self]

private theorem inherited {p : Spec} {r : Rule} (mem : r ∈ product p)
    (off : r.out % 3 ≠ 0) : ∀ i ∈ r.needs, i % 3 ≠ 0 := by
  have : ∃ q a, r = specialize q a := by
    rcases mem_product.mp mem with ⟨q,a,_,rfl⟩|⟨j,d,q,_,_,rfl⟩
    · exact ⟨q,a,rfl⟩
    · exact ⟨q,d.rule (p.cut+j),rfl⟩
  obtain ⟨q,a,rfl⟩ := this
  rw [(specialized_args q a).2]
  intro i hit
  obtain ⟨⟨g,k⟩,_,rfl⟩ := List.mem_map.mp hit
  cases q <;> cases g <;> simp [key,descend,specialize,Nat.add_mod] at off ⊢

theorem Paid.quiet {p : Spec} {q : Grade}
    (proof : Paid (product p) p.cut (key q k) h t xs) (off : q ≠ .one) :
    xs = [] := by
  have silent : key q k % 3 ≠ 0 := by cases q <;> simp [key,Nat.add_mod] at off ⊢
  suffices ∀ {i n e ys}, Paid (product p) p.cut i n e ys → i % 3 ≠ 0 → ys = []
    from this proof silent
  intro i n e ys hit
  induction hit using Paid.rec
    (motive_2 := fun _ is _ zs _ => (∀ j ∈ is, j % 3 ≠ 0) → zs = []) with
  | node mem _ ih =>
    intro skip
    rw [ih (inherited mem skip)]
    simp [charge,skip]
  | nil => rfl
  | cons _ _ head tail skip =>
    obtain ⟨x,xs⟩ := List.forall_mem_cons.mp skip
    rw [head x,tail xs,List.append_nil]

-- The three uses of one family must remain separate. Unrestricted
-- evaluation prohibits local reads but an erased subargument can
-- still mention a local. The converse nesting also stays erased.
#guard Id.run do
  let r : Rule := ⟨8,[(.one,3),(.zero,3),(.many,3)],5⟩
  let p : Spec := ⟨[r],[⟨[],3⟩,⟨[],3⟩],5,9⟩
  let rs := product p
  return (specialize .one r).needs == [key .one 3,key .zero 3,key .many 3] &&
    (specialize .many r).needs == [key .many 3,key .zero 3,key .many 3] &&
    (specialize .zero r).needs == List.replicate 3 (key .zero 3) &&
    rs.contains ⟨9,[],key .one 3⟩ && rs.contains ⟨10,[],key .one 3⟩ &&
    rs.contains ⟨10,[],key .zero 3⟩ && !rs.contains ⟨10,[],key .many 3⟩ &&
    charge 9 (key .one 3) 10 == [1] && charge 9 (key .zero 3) 10 == []

-- A live function consumes its own input as well as requiring
-- the listed subtrees. Its erased copy requests only erased trees.
#guard Id.run do
  let d : Domain := ⟨[(.one,3),(.zero,4),(.many,3)],4⟩
  let p : Spec := ⟨[],[d],4,5⟩
  let [live,ignored] := product p | return false
  return live.head == 5 && charge p.cut live.out live.head == [0] &&
    live.needs == [key .one 3,key .zero 4,key .many 3] &&
    ignored.head == 5 && charge p.cut ignored.out ignored.head == [] &&
    ignored.needs == [key .zero 3,key .zero 4,key .zero 3]

#print axioms atomic_product
#print axioms product
#print axioms mem_product
#print axioms key_eq
#print axioms key_lt
#print axioms charge_key
#print axioms Paid.erase
#print axioms paid_of_derives
#print axioms specialized_args
#print axioms Paid.quiet
end No.LFRelative.Ground.Open

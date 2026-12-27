import LFSequenceAlias
import LFSequenceOpenSound

/- The target is the original declared type. The only conditional
   evidence is a join for each requested equality in the same completed
   history. Each variable keeps its first domain and operand. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry InScope)
open LFRelative.Sequence (History scope Query Realizes Matches)
open LFRelative.Sequence.Capture (Bank Extends)
open Eliminators (Signature Scoped)
open EventText (Join)

namespace Alias
private def Holds (σ : Signature) (base : Nat) (xs : Needs) :=
  ∀ p ∈ xs, Join σ.env (.atom (base+p.1)) (.atom p.2)

private def Bounded (base count : Nat) (xs : Needs) :=
  ∀ p ∈ xs, p.1 < count ∧ p.2 < base+count

variable {base count i j k : Nat} {xs ys : Needs} {b c : Bank}
    {ds : Array Entry} {m t a : Raw}

private theorem compare_ok (hit : compare base count i j xs = some ys) :
    (Bounded base count xs → Bounded base count ys) ∧
    ∀ σ, Holds σ base ys → Holds σ base xs ∧ Join σ.env (.atom i) (.atom j) := by
  by_cases eq : i = j
  · subst j; simp [compare] at hit; subst ys
    exact ⟨id,fun _ ok => ⟨ok,_,.refl,.refl⟩⟩
  simp [compare,eq,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨lim,rest⟩ := hit
  split at rest
  · cases rest
    refine ⟨fun ok => List.forall_mem_cons.mpr ⟨by dsimp; omega,ok⟩,?_⟩
    intro σ ok
    obtain ⟨eq,rest⟩ := List.forall_mem_cons.mp ok
    dsimp only at eq
    rw [show base+(i-base) = i by omega] at eq
    exact ⟨rest,eq⟩
  simp [Option.bind_eq_some_iff] at rest
  obtain ⟨le,rfl⟩ := rest
  refine ⟨fun ok => List.forall_mem_cons.mpr ⟨by dsimp; omega,ok⟩,?_⟩
  intro σ ok
  obtain ⟨eq,rest⟩ := List.forall_mem_cons.mp ok
  dsimp only at eq
  rw [Nat.add_sub_of_le le] at eq
  obtain ⟨v,l,r⟩ := eq
  exact ⟨rest,v,r,l⟩

private def BoundedAll (base count : Nat) (xs : Claims) :=
  Bounded base count xs.names ∧ ∀ p ∈ xs.literals, p.1 < count ∧ p.2 < 2^256

private def HoldsAll (σ : Signature) (base : Nat) (xs : Claims) :=
  Holds σ base xs.names ∧ ∀ p ∈ xs.literals, Join σ.env (.atom (base+p.1)) (.num p.2)

variable {xs ys : Claims} {value : Raw}

private theorem mixed_ok (live : base ≤ i ∧ i < base+count ∧ j < 2^256) :
    let ys := {xs with literals := (i-base,j)::xs.literals}
    (BoundedAll base count xs → BoundedAll base count ys) ∧
      ∀ σ, HoldsAll σ base ys → HoldsAll σ base xs ∧ Join σ.env (.atom i) (.num j) := by
  refine ⟨fun ok => ⟨ok.1,List.forall_mem_cons.mpr ⟨by dsimp; omega,ok.2⟩⟩,?_⟩
  intro σ h
  obtain ⟨current,prev⟩ := List.forall_mem_cons.mp h.2
  dsimp only at current
  rw [Nat.add_sub_of_le live.1] at current
  exact ⟨⟨h.1,prev⟩,current⟩

private theorem agree_ok (hit : agree base count a xs m t = some ys) :
    (BoundedAll base count xs → BoundedAll base count ys) ∧
    ∀ σ, HoldsAll σ base ys → HoldsAll σ base xs ∧ Join σ.env m t := by
  unfold agree at hit
  split at hit
  · rename_i i j
    simp [Option.bind_eq_some_iff] at hit
    obtain ⟨_,checked,rfl⟩ := hit
    obtain ⟨bound,ok⟩ := compare_ok checked
    refine ⟨fun prev => ⟨bound prev.1,prev.2⟩,?_⟩
    intro σ h
    obtain ⟨first,joined⟩ := ok σ h.1
    exact ⟨⟨first,h.2⟩,joined⟩
  · rename_i i j
    split at hit <;> try contradiction
    subst j; cases hit
    exact ⟨id,fun _ h => ⟨h,_,.refl,.refl⟩⟩
  · simp [guard,Option.bind_eq_some_iff] at hit
    obtain ⟨⟨_,live⟩,rfl⟩ := hit
    exact mixed_ok live
  · simp [guard,Option.bind_eq_some_iff] at hit
    obtain ⟨⟨_,live⟩,rfl⟩ := hit
    obtain ⟨bound,ok⟩ := mixed_ok (xs:=xs) live
    refine ⟨bound,?_⟩
    intro σ h
    obtain ⟨prev,u,l,r⟩ := ok σ h
    exact ⟨prev,u,r,l⟩
  · contradiction

private theorem field_ok (hit : field base count a t b xs m = some (c,ys))
    (named : LFRelative.Sequence.named t) :
    (BoundedAll base count xs → BoundedAll base count ys) ∧ Extends b c ∧
    ∀ σ, Matches σ c t t a → HoldsAll σ base ys → HoldsAll σ base xs ∧ Matches σ c m t a := by
  unfold field at hit
  split at hit
  · rename_i h
    obtain ⟨_,slot,more⟩ := Option.bind_eq_some_iff.mp hit
    split at more
    · cases more
      refine ⟨id,?_,?_⟩
      · intro j p prior
        have ne : h ≠ j := by rintro rfl; rw [slot] at prior; cases prior
        exact (Array.getElem?_setIfInBounds_ne ne).trans prior
      intro σ atom ok
      have inside := (Array.getElem?_eq_some_iff.mp slot).choose
      refine ⟨ok,.hole named ⟨_,_,?_,⟨_,.refl,.refl⟩,⟨_,.refl,.refl⟩⟩ atom.typed.choose_spec⟩
      simp [inside]
    · simp [guard,Option.bind_eq_some_iff] at more
      obtain ⟨rfl,eq,rfl⟩ := more
      obtain ⟨bound,ok⟩ := agree_ok eq
      refine ⟨bound,.refl _,?_⟩
      intro σ atom all
      obtain ⟨prev,joined⟩ := ok σ all
      exact ⟨prev,.hole named ⟨_,_,slot,⟨_,.refl,.refl⟩,joined⟩ atom.typed.choose_spec⟩
  · split at hit <;> try contradiction
    subst m; cases hit
    exact ⟨id,.refl _,fun _ actual ok => ⟨ok,actual⟩⟩

-- Reading a saturated flat spine backwards, each residual product
-- is closed. Its original grade is retained, and pushing the exact
-- operand leaves the closed codomain unchanged.
private theorem spine_ok (hit : spine ds base count b m t = some (a,c,xs)) :
    BoundedAll base count xs ∧
    ∀ σ : Signature, σ.globals = (LFRelative.arrayPrefix ds ds.size).globals →
      Scoped 0 a → HoldsAll σ base xs → Matches σ c m t a := by
  induction m,t using spine.induct generalizing a c xs with
  | case1 i j =>
    simp [spine,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨rfl,_,decl,rfl,rfl,rfl⟩ := hit
    refine ⟨by simp [BoundedAll,Bounded],?_⟩
    intro σ globals _ _
    exact .head (globals.symm ▸ Schema.prior_ok decl)
  | case2 f x g i ih =>
    rw [spine] at hit
    obtain ⟨_,earlier,more⟩ := Option.bind_eq_some_iff.mp hit
    split at more <;> try contradiction
    rename_i grade dom body bank asks
    simp [guard,Option.bind_eq_some_iff] at more
    obtain ⟨valid,d,ys,arg,rfl,rfl,rfl⟩ := more
    obtain ⟨decl,sort⟩ := Schema.namedField_ok valid
    obtain ⟨before,head⟩ := ih earlier
    obtain ⟨bounded,moreSlots,ok⟩ := field_ok arg rfl
    refine ⟨bounded before,?_⟩
    intro σ globals closed all
    obtain ⟨prev,hx⟩ := ok σ (.head (globals.symm ▸ decl)) all
    have whole : Scoped 0 (.pi grade dom body) := by
      intro j mem
      rcases sort with rfl|⟨k,rfl,_⟩ <;>
        simp [Eliminators.refs] at mem <;>
        exact False.elim ((closed.mono (Nat.zero_le 1)).no_bound _ mem)
    have proof := Matches.push ((head σ globals whole prev).extend moreSlots) .refl hx
    rwa [closed.instantiate_fixed] at proof
  | case3 f x g i ih =>
    rw [spine] at hit
    obtain ⟨_,earlier,more⟩ := Option.bind_eq_some_iff.mp hit
    split at more <;> try contradiction
    rename_i grade body bank asks
    simp [guard,Option.bind_eq_some_iff] at more
    obtain ⟨small,_,_,arg,rfl,rfl,rfl⟩ := more
    obtain ⟨before,head⟩ := ih earlier
    obtain ⟨bounded,moreSlots,ok⟩ := field_ok arg (decide_eq_true small)
    refine ⟨bounded before,?_⟩
    intro σ globals closed all
    obtain ⟨prev,hx⟩ := ok σ (.literal small) all
    have whole : Scoped 0 (.pi grade .nat body) := by
      intro j mem
      simp [Eliminators.refs] at mem
      exact False.elim ((closed.mono (Nat.zero_le 1)).no_bound _ mem)
    have proof := Matches.push ((head σ globals whole prev).extend moreSlots) .refl hx
    rwa [closed.instantiate_fixed] at proof
  | case4 m t noHead noArg noNum =>
    rw [spine.eq_4 _ _ _ _ _ _ noHead noArg noNum] at hit
    contradiction

end Alias

variable {ds : Array Entry} {start count : Nat} {q : Query} {actual : Raw}
    {needs : Alias.Claims}

private theorem alias_checked (hit : aliasNeeds ds start count q actual = some needs) :
    q.arity ≠ 0 ∧ Schema.formed ds ds.size actual ∧
    ∃ b, b.size = q.arity ∧ b.all Option.isSome ∧
      Alias.spine ds (start+3) count (Array.replicate q.arity none)
        q.goal actual = some (.universe,b,needs) := by
  unfold aliasNeeds at hit
  obtain ⟨_,bounds,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,formation,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,read,more⟩ := Option.bind_eq_some_iff.mp rest
  split at more <;> try contradiction
  simp [guard] at bounds formation
  obtain ⟨_,covered,done⟩ := Option.bind_eq_some_iff.mp more
  unfold guard at covered
  split at covered <;> try contradiction
  rename_i full
  cases done
  exact ⟨bounds.1,formation,_,full.1,full.2,read⟩

theorem aliasNeeds_bounds (hit : aliasNeeds ds start count q actual = some needs) :
    (∀ p ∈ needs.names, p.1 < count ∧ p.2 < start+3+count) ∧
    (∀ p ∈ needs.literals, p.1 < count ∧ p.2 < 2^256) := by
  obtain ⟨_,_,_,_,_,spine⟩ := alias_checked hit
  exact (Alias.spine_ok spine).1

theorem aliasNeeds_ok (hit : aliasNeeds ds start count q actual = some needs)
    (past : History) (size : past.size = ds.size)
    (joins : ∀ p ∈ needs.names,
      Join (scope ds past).env (.atom (start+3+p.1)) (.atom p.2))
    (nums : ∀ p ∈ needs.literals,
      Join (scope ds past).env (.atom (start+3+p.1)) (.num p.2)) :
    InScope ds.size actual ∧ (scope ds past).formed actual = some .object ∧
      Realizes (scope ds past) q actual := by
  obtain ⟨openTerm,formed,b,slots,full,spine⟩ := alias_checked hit
  refine ⟨Schema.formed_scope formed,Schema.formed_ok formed past size,?_⟩
  rw [Realizes,if_neg openTerm]
  refine ⟨b,slots,full,(Alias.spine_ok spine).2 _ ?_ (by simp [Scoped,Eliminators.refs]) ⟨joins,nums⟩⟩
  exact (Transport.installed ds.size size).same.symm

#print axioms aliasNeeds_bounds
#print axioms aliasNeeds_ok
end No.LFSequencePlan

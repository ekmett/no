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

private theorem field_ok (hit : field base count a (i+3) b xs m = some (c,ys)) :
    (Bounded base count xs → Bounded base count ys) ∧ Extends b c ∧
    ∀ σ : Signature, σ.globals (i+3) = some a → Holds σ base ys →
      Holds σ base xs ∧ Matches σ c m (.atom (i+3)) a := by
  cases m <;> try contradiction
  case atom j =>
    rw [field] at hit
    split at hit <;> try contradiction
    subst j
    cases hit
    exact ⟨id,.refl _,fun _ read ok => ⟨ok,.head read⟩⟩
  case var h =>
    rw [field] at hit
    obtain ⟨_,slot,more⟩ := Option.bind_eq_some_iff.mp hit
    split at more
    · cases more
      refine ⟨id,?_,?_⟩
      · intro j p prior
        have ne : h ≠ j := by rintro rfl; rw [slot] at prior; cases prior
        exact (Array.getElem?_setIfInBounds_ne ne).trans prior
      intro σ read ok
      have inside := (Array.getElem?_eq_some_iff.mp slot).choose
      refine ⟨ok,.hole rfl ⟨_,_,?_,⟨_,.refl,.refl⟩,⟨_,.refl,.refl⟩⟩ (.global read)⟩
      simp [inside]
    · rename_i d j
      simp [guard,Option.bind_eq_some_iff] at more
      obtain ⟨rfl,eq,rfl⟩ := more
      obtain ⟨bounded,accept⟩ := compare_ok eq
      refine ⟨bounded,.refl _,?_⟩
      intro σ read ok
      obtain ⟨prev,same⟩ := accept σ ok
      exact ⟨prev,.hole rfl ⟨_,_,slot,⟨_,.refl,.refl⟩,same⟩ (.global read)⟩
    · contradiction

private theorem literal_ok (small : i < 2^256) (hit : literal i b m = some c) :
    Extends b c ∧ ∀ σ : Signature, Matches σ c m (.num i) .nat := by
  have named : LFRelative.Sequence.named (.num i) := decide_eq_true small
  cases m <;> try contradiction
  case num j =>
    rw [literal] at hit
    split at hit <;> try contradiction
    subst j
    cases hit
    exact ⟨.refl _,fun _ => .literal small⟩
  case var h =>
    rw [literal] at hit
    obtain ⟨_,slot,more⟩ := Option.bind_eq_some_iff.mp hit
    split at more
    · cases more
      constructor
      · intro j p prior
        have ne : h ≠ j := by rintro rfl; rw [slot] at prior; cases prior
        exact (Array.getElem?_setIfInBounds_ne ne).trans prior
      intro σ
      have inside := (Array.getElem?_eq_some_iff.mp slot).choose
      refine .hole named ⟨_,_,?_,⟨_,.refl,.refl⟩,⟨_,.refl,.refl⟩⟩ .numeral
      simp [inside]
    · rename_i j
      split at more <;> try contradiction
      subst j
      cases more
      exact ⟨.refl _,fun _ =>
        .hole named ⟨_,_,slot,⟨_,.refl,.refl⟩,⟨_,.refl,.refl⟩⟩ .numeral⟩
    · contradiction

-- Reading a saturated flat spine backwards, each residual product
-- is closed. Its original grade is retained, and pushing the exact
-- operand leaves the closed codomain unchanged.
private theorem spine_ok (hit : spine ds base count b m t = some (a,c,xs)) :
    Bounded base count xs ∧
    ∀ σ : Signature, σ.globals = (LFRelative.arrayPrefix ds ds.size).globals →
      Scoped 0 a → Holds σ base xs → Matches σ c m t a := by
  induction m,t using spine.induct generalizing a c xs with
  | case1 i j =>
    simp [spine,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨rfl,_,decl,rfl,rfl,rfl⟩ := hit
    refine ⟨by simp [Bounded],?_⟩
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
    obtain ⟨bounded,moreSlots,ok⟩ := field_ok arg
    refine ⟨bounded before,?_⟩
    intro σ globals closed all
    obtain ⟨prev,hx⟩ := ok σ (globals.symm ▸ decl) all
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
    obtain ⟨small,_,arg,rfl,rfl,rfl⟩ := more
    obtain ⟨before,head⟩ := ih earlier
    obtain ⟨moreSlots,ok⟩ := literal_ok small arg
    refine ⟨before,?_⟩
    intro σ globals closed all
    have whole : Scoped 0 (.pi grade .nat body) := by
      intro j mem
      simp [Eliminators.refs] at mem
      exact False.elim ((closed.mono (Nat.zero_le 1)).no_bound _ mem)
    have proof := Matches.push ((head σ globals whole all).extend moreSlots) .refl (ok σ)
    rwa [closed.instantiate_fixed] at proof
  | case4 m t noHead noArg noNum =>
    rw [spine.eq_4 _ _ _ _ _ _ noHead noArg noNum] at hit
    contradiction

end Alias

variable {ds : Array Entry} {start count : Nat} {q : Query} {actual : Raw}
    {needs : List (Nat × Nat)}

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
    ∀ p ∈ needs, p.1 < count ∧ p.2 < start+3+count := by
  obtain ⟨_,_,_,_,_,spine⟩ := alias_checked hit
  exact (Alias.spine_ok spine).1

theorem aliasNeeds_ok (hit : aliasNeeds ds start count q actual = some needs)
    (past : History) (size : past.size = ds.size)
    (joins : ∀ p ∈ needs,
      Join (scope ds past).env (.atom (start+3+p.1)) (.atom p.2)) :
    InScope ds.size actual ∧ (scope ds past).formed actual = some .object ∧
      Realizes (scope ds past) q actual := by
  obtain ⟨openTerm,formed,b,slots,full,spine⟩ := alias_checked hit
  refine ⟨Schema.formed_scope formed,Schema.formed_ok formed past size,?_⟩
  rw [Realizes,if_neg openTerm]
  refine ⟨b,slots,full,(Alias.spine_ok spine).2 _ ?_ (by simp [Scoped,Eliminators.refs]) joins⟩
  exact (Transport.installed ds.size size).same.symm

#print axioms aliasNeeds_bounds
#print axioms aliasNeeds_ok
end No.LFSequencePlan

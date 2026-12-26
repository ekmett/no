import IndexedCaller
import LFProducerRecoverySound

/- Graph projection pins the annotations of the mixed proof. The
   accepting assignment supplies its typing and resource check. -/
namespace No.LFProducer.IndexedCaller
set_option autoImplicit false
open Explicit (Raw)
open Applications (Target Program)
open Index (Proof)
open Record (values)
variable {source path : String} {old : Target source path} {ws : List Nat} {t : Raw}
open Index (Ix)
open IndexEvents (Roles readIx)
open EventText (indexRaw)
open Recovery (Shape)

private theorem index_slot (ks : Roles) (i d : Nat) :
    slot .index ks i d = .unsupported ∨
    ∃ j, slot .index ks i d = .ref (d+j) ∧ ks[j]? = some .index ∧
      (ks.take j).count .index = i := by
  induction ks generalizing i d with
  | nil => left; simp [slot]
  | cons k ks ih =>
    by_cases same : k = .index
    · subst k
      cases i with
      | zero => exact .inr ⟨0,by simp [slot],rfl,rfl⟩
      | succ i =>
        rcases ih i (d+1) with bad | ⟨j,hit,kind,count⟩
        · left; simp [slot,bad]
        right; refine ⟨j+1,?_⟩
        simp [slot,hit,kind,count,show d+1+j = d+(j+1) by omega]
    · rcases ih i (d+1) with bad | ⟨j,hit,kind,count⟩
      · left; simp [slot,same,bad]
      right; refine ⟨j+1,?_⟩
      simp [slot,same,hit,kind,count,show d+1+j = d+(j+1) by omega]

private theorem split_app {e f x : Item} {d : Nat} {raw : Raw}
    (head : view e = .app f x) (s : Shape view d e raw) :
    ∃ a b, raw = .app a b ∧ Shape view d f a ∧ Shape view d x b := by
  cases s <;> simp_all
  exact ⟨_,_,⟨rfl,rfl⟩,by assumption,by assumption⟩

-- Neither arithmetic nor conversion enters this inverse. Restoring
-- the mixed lexical slots reproduces the entire ordered index tree.
theorem natural_exact {ks : Roles} {x : Ix}
    (s : Shape view ks.length (.proof ks (.natural x)) t) :
    ∃ y, t = indexRaw y ∧ readIx ks y = some x := by
  induction x generalizing t with
  | var i =>
    rcases index_slot ks i 0 with bad | ⟨j,hit,kind,count⟩
    · cases s <;> simp [view,bad] at *
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp kind
    refine ⟨.var j,?_,by simp [readIx,guard,kind,count]⟩
    cases s <;> simp [view,hit,indexRaw] at * <;> omega
  | lit n =>
    by_cases small : n < 2^256
    · refine ⟨.lit n,?_,rfl⟩
      cases s <;> simp [view,small] at *
      subst_vars; rfl
    · cases s <;> simp [view,small] at *
  | add x y left right | mul x y left right =>
    obtain ⟨fn,b,rfl,hf,hb⟩ := split_app (by rw [view]) s
    obtain ⟨op,a,rfl,ho,ha⟩ := split_app (by rw [view]) hf
    obtain ⟨i,rfl,hi⟩ := left ha
    obtain ⟨j,rfl,hj⟩ := right hb
    cases ho <;> simp [view] at *
    subst_vars
    first
    | exact ⟨.add i j,rfl,by simp [readIx,hi,hj]⟩
    | exact ⟨.mul i j,rfl,by simp [readIx,hi,hj]⟩

theorem atNat_exact {ks : Roles} {q : Kernel.Grade} {b : Index.Ty} {f : Proof} {x : Ix}
    (s : Shape view ks.length (.proof ks (.atNat q b f x)) t) :
    ∃ a y, t = .app a (indexRaw y) ∧ Shape view ks.length (.proof ks f) a ∧
      readIx ks y = some x := by
  obtain ⟨a,u,rfl,ha,hu⟩ := split_app (by rw [view]) s
  obtain ⟨y,rfl,back⟩ := natural_exact hu
  exact ⟨a,y,rfl,ha,back⟩

#print axioms natural_exact
#print axioms atNat_exact

structure Assignment (old : Target source path) (ws xs : List Nat) (t : Raw)
    (e : Proof) : Prop where
  ready : Record.prepare old.program.tape ws = some xs
  checked : Record.check old.program.tape ws = true
  valid : old.program.Valid (values xs)
  shape : Recovery.Shape view 0 (.proof [] e) t
  graph : ∃ g, EventText.sourceGraph old.header t = some g ∧
    (∃ o, old.program.openGraph g = some o ∧ o.words = ws ∧ o.xs = xs) ∧
    old.program.Reads g (values xs) ∧ old.program.Annotated g (values xs)

def Origin (old : Target source path) (ws : List Nat) (t : Raw) : Prop :=
  ∃ xs e, Assignment old ws xs t e ∧
    ∃ c, old.program = .mixed c ∧ c.evidence (values xs) = e

private theorem mixed {h : EventText.Header} {p : Program source h} {decode : Values → Proof}
    (found : decoder p = some decode) (v : Values) :
    ∃ c, p = .mixed c ∧ c.evidence v = decode v := by
  cases p with
  | core _ _ _ => cases found
  | mixed c => cases found; exact ⟨c,rfl,rfl⟩

theorem recovered (hit : recover old ws = some t) : Origin old ws t := by
  simp only [recover,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨decode,found,cells,filled,⟨term,_⟩,walk,g,graph,o,opened,ok⟩ := hit
  simp [guard] at ok
  obtain ⟨same,rfl⟩ := ok
  obtain ⟨xs,ready,checked,rfl⟩ := Record.checkedValues_iff.mp filled
  have eq := Option.some.inj (ready.symm.trans (same ▸ o.ready))
  refine ⟨xs,decode (values xs),⟨ready,checked,old.program.sound ready checked,
    Recovery.walk_sound walk,g,graph,⟨o,opened,same,eq.symm⟩,?_⟩,mixed found _⟩
  rw [eq]
  exact ⟨o.origin,old.program.annotation opened⟩

theorem unique_words {other : List Nat} (l : Origin old ws t) (r : Origin old other t) :
    ws = other := by
  obtain ⟨_,_,a,_⟩ := l
  obtain ⟨_,_,b,_⟩ := r
  obtain ⟨_,hg,⟨_,ho,left,_⟩,_⟩ := a.graph
  obtain ⟨_,hk,⟨_,hp,right,_⟩,_⟩ := b.graph
  cases Option.some.inj (hg.symm.trans hk)
  cases Option.some.inj (ho.symm.trans hp)
  exact left.symm.trans right

#print axioms recovered
#print axioms unique_words
end No.LFProducer.IndexedCaller

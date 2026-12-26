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

private theorem scoped_slot {role : Index.Kind} (localOnly : role ≠ .proof) (ks : Roles) (i d : Nat) :
    slot role ks i d = .unsupported ∨
    ∃ j, slot role ks i d = .ref (d+j) ∧ ks[j]? = some role ∧
      (ks.take j).count role = i := by
  induction ks generalizing i d with
  | nil => left; simp [slot,localOnly]
  | cons k ks ih =>
    by_cases same : k = role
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
    rcases scoped_slot (role:=.index) (by decide) ks i 0 with bad | ⟨j,hit,kind,count⟩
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
-- Recover the two eligible type forms from the raw graph key. The
-- source graph independently checks the atom is present in its header.
def rigid : Raw → Option EventText.Form
  | .var j => some (.bound j)
  | .atom k => if k % 3 = 0 then some (.atom (k/3)) else none
  | _ => none

private theorem type_exact {ks : Roles} {a : Index.Ty}
    (s : Shape view ks.length (.argument ks a) t) :
    ∃ u, rigid t = some u ∧ IndexEvents.readTy ks u = some a := by
  cases a with
  | tvar i =>
    rcases scoped_slot (role:=.typeVar) (by decide) ks i 0 with bad | ⟨j,hit,kind,count⟩
    · cases s <;> simp [view,bad] at *
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp kind
    refine ⟨.bound j,?_,?_⟩
    · cases s <;> simp [view,hit] at *
      · subst_vars; rfl
      · omega
    · have resolve : IndexEvents.resolve ks (.bound j) .nil = some (.tvar i) := by
        simp [IndexEvents.resolve,guard,kind,count]
      unfold IndexEvents.readTy
      rw [resolve]
      rfl
  | base ty =>
    cases ty with
    | nat =>
      cases s <;> simp [view] at *
      subst_vars
      exact ⟨.atom 0,rfl,rfl⟩
    | atom i =>
      cases i with
      | zero => cases s <;> simp [view] at *
      | succ i =>
        cases s <;> simp [view] at *
        subst_vars
        exact ⟨.atom (i+1),by simp [Recovery.Primitive.raw,rigid],rfl⟩
    | _ => cases s <;> simp [view] at *
  | _ => cases s <;> simp [view] at *

theorem atTy_exact {ks : Roles} {a b : Index.Ty} {f : Proof}
    (s : Shape view ks.length (.proof ks (.atTy b a f)) t) :
    ∃ u x arg, t = .app u x ∧ Shape view ks.length (.proof ks f) u ∧
      rigid x = some arg ∧ IndexEvents.readTy ks arg = some a := by
  obtain ⟨u,x,rfl,hf,hx⟩ := split_app (by rw [view]) s
  obtain ⟨arg,term,exactType⟩ := type_exact hx
  exact ⟨u,x,arg,rfl,hf,term,exactType⟩

#print axioms atTy_exact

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

-- The actual graph builder validates every rigid name, including
-- occurrences under lambdas and on either side of an application.
private theorem declared {h : EventText.Header} {fuel i : Nat} {s out : EventText.Rows} {raw : Raw}
    (hit : (EventText.indexBody h fuel raw).run s = some (i,out)) (d k : Nat)
    (used : Eliminators.Ref.global (3*k) ∈ Eliminators.refs d raw) :
    ∃ name, h.atoms[k]? = some name := by
  induction fuel generalizing d raw s i out with
  | zero => cases hit
  | succ n ih =>
    cases raw <;> simp [Eliminators.refs] at used
    case atom =>
      subst_vars
      rw [EventText.indexBody] at hit
      cases eq : h.atoms[k]? with
      | none =>
        have disjoint : 3*k ≠ EventText.objectKey k := by unfold EventText.objectKey; omega
        simp [disjoint,eq,Nat.mul_comm k 3,guard] at hit
        cases hit
      | some x => exact ⟨x,rfl⟩
    case app | pair =>
      simp [EventText.indexBody,StateT.run_bind,Option.bind_eq_some_iff] at hit
      obtain ⟨_,_,left,_,_,right,_⟩ := hit
      exact used.elim (ih left d) (ih right d)
    case lam | proj =>
      simp [EventText.indexBody,StateT.run_bind,Option.bind_eq_some_iff] at hit
      obtain ⟨_,_,sub,_⟩ := hit
      exact ih sub _ used
    all_goals cases hit

theorem Origin.named {i : Nat} (ok : Origin old ws t)
    (used : Eliminators.Ref.global (3*i) ∈ Eliminators.refs 0 t) :
    ∃ name, old.header.atoms[i]? = some name := by
  obtain ⟨_,_,assign,_⟩ := ok
  obtain ⟨_,graph,_⟩ := assign.graph
  obtain ⟨⟨_,_⟩,hit,_⟩ := Option.bind_eq_some_iff.mp graph
  exact declared hit 0 i used

#print axioms Origin.named
end No.LFProducer.IndexedCaller

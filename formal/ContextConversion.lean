import ContextEvidence
import ContextReduction

/- A separate comparison after conversion. Keep the original LF rows
   on both sides. The common reduct witnesses equality. Checking
   resource usage still requires the original source occurrences. -/
namespace No.Stlc.Hoas.Contextual
open No.Coverage.Schedule.Source (Rows)
open Eliminators (lift Forward)

-- The source checker still checks every occurrence for typing and
-- usage. Also reject an escaping index before any beta contraction,
-- even when the binder's body would discard the entire argument.
private def inside (n : Nat) (t : Explicit.Raw) : Bool :=
  (Eliminators.refs 0 t).all fun
    | .global _ => true
    | .bound i => decide (i < n)

private theorem scopedAt {n t} (ok : inside n t) : Eliminators.Scoped n t :=
  fun i h => of_decide_eq_true (List.all_eq_true.mp ok (.bound i) h)

def depth (x : Located) (extra : Nat) :=
  (telescope x.seen.plan x.seen.roles x.seen.path).length + extra

def convertible (x : Located) (fuel : Nat) : Test := fun extra i expected =>
  (syntaxAt x.rows i).any fun actual =>
    inside (depth x extra) expected && inside (depth x extra) actual &&
    agrees (environment x.rows) fuel expected actual

def Joins (x : Located) (extra i : Nat) (expected : Explicit.Raw) :=
  Eliminators.Scoped (depth x extra) expected ∧ ∃ actual t : Explicit.Raw,
    Occurs x.rows i actual ∧ Eliminators.Scoped (depth x extra) actual ∧
    Forward (environment x.rows) expected t ∧ Forward (environment x.rows) actual t

theorem joins {x fuel extra i expected} (ok : convertible x fuel extra i expected) :
    Joins x extra i expected := by
  simp only [convertible,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨actual,seen,⟨left,right⟩,equal⟩ := ok
  obtain ⟨t,h⟩ := common equal
  exact ⟨scopedAt left,actual,t,observed seen,scopedAt right,h⟩

def convert (fuel : Nat) (text name dag : String) : Option (Located × Evidence) := do
  let x ← locate text name dag
  return (x,← compareBy x (convertible x fuel))

theorem converted {fuel text name dag x e} (hit : convert fuel text name dag = some (x,e)) :
    check text name dag = some x.seen ∧ Bound text name dag x.seen ∧
    Eliminators.Ordered (environment x.rows) x.rows.length ∧
    Joined x e (Joins x) (fun i a => Joins x 1 i (lift 1 0 a)) ∧
    ∃ ty tm : Nat,
      EventText.tableBody "NO-LF-1" dag 1048576 =
        some (x.rows ++ [s!"bind {name} {ty} {tm}"]) ∧
      focus x.seen.plan x.rows 0 ty tm (telescope x.seen.plan x.seen.roles x.seen.path) =
        some (x.ty,x.term) := by
  simp [convert,Option.bind_eq_some_iff] at hit
  obtain ⟨read,valid⟩ := hit
  obtain ⟨bound,position⟩ := located read
  exact ⟨by simp [check,read],bound,ordered x.rows,
    comparedBy valid (fun _ _ _ => joins) (fun _ _ => joins),position⟩

-- The inner application can discard its argument. Scope is a
-- requirement even in this case.
private def discarded := Explicit.Raw.app (.lam (.var 1)) (.var 7)
#guard agrees (environment []) 1 discarded (.var 0)
#guard !inside 1 discarded

#print axioms joins
#print axioms converted
end No.Stlc.Hoas.Contextual

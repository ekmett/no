import ProtectedPrivacy
import ProtectedWire
import SaltedOracle

/- A fixed branch determines the header at each tree. A successful
   prefix comparison strips just that header. A miss answers directly
   from the original background, with no query to the payload oracle. -/
namespace No.FramedReads
open Encoding SaltedBatch SaltedBatch.Schedule
open ProtectedWire (Shape)

open SaltedOracle (Oracle)
noncomputable section

variable {A : Type} {n : Nat}

def header (p : Shape) (tag : Tag) : Bytes :=
  match tag.stage,tag.purpose with
  | 0,0 => p.header .bits
  | 1,0 => p.header .trace
  | 1,1 => p.header .aux
  | 2,0 => p.header .helper
  | 2,1 => p.header .mask
  | _,_ => []

def frame (p : Shape) (row : SaltedBatch.Rows) : SaltedBatch.Rows := fun i => header p i.1 ++ row i

theorem frame_at (p : Shape) (row : SaltedBatch.Rows) (t : SaltedMerkle.Tree) (i : Nat) :
    frame p row (t.tag,i) = p.header t ++ row (t.tag,i) := by
  cases t <;> rfl

def shift (p : Shape) (bg : Oracle) : Oracle :=
  fun k => bg {k with row := header p k.site.1 ++ k.row}

private def strip (p : Shape) (k : Key) :=
  {k with row := k.row.drop (header p k.site.1).length}

-- On an invalid prefix the simulated query budget need not decrease.
-- Retain its upper bound while continuing at the actual fallback answer.
private def adapt (p : Shape) (bg : Oracle) :
    {i j : Nat} → Schedule.Reads A i → i ≤ j → Schedule.Reads A j
  | _, _, .done x, _ => .done x
  | _+1, _+1, .ask k next, le =>
    if header p k.site.1 <+: k.row then
      .ask (strip p k) fun w => adapt p bg (next w) (Nat.le_of_succ_le_succ le)
    else adapt p bg (next (bg k)) (Nat.le_trans (Nat.le_succ _) le)

def wrap (p : Shape) (bg : Oracle) (obs : ProtectedPrivacy.Observer A n) : ProtectedPrivacy.Observer A n :=
  fun v => adapt p bg (obs v) (Nat.le_refl _)

-- Convert a payload oracle back to a complete framed oracle.
-- An invalid header keeps its original background reply.
def framed (p : Shape) (bg o : Oracle) : Oracle := fun k =>
  if header p k.site.1 <+: k.row then o (strip p k) else bg k

theorem wrap_run (p : Shape) (bg o : Oracle) (obs : ProtectedPrivacy.Observer A n)
    (v : Option Bytes) : (wrap p bg obs v).run o = (obs v).run (framed p bg o) := by
  suffices ∀ {i j : Nat} (q : Schedule.Reads A i) (le : i ≤ j),
      (adapt p bg q le).run o = q.run (framed p bg o) from this (obs v) (Nat.le_refl _)
  intro i j q
  induction q generalizing j with
  | done => intro; rw [adapt]; rfl
  | ask k next ih =>
    cases j with
    | zero => omega
    | succ j =>
      intro le
      rw [Schedule.Reads.run,adapt]
      split
      · rename_i h
        rw [Schedule.Reads.run,framed,if_pos h]
        exact ih _ _
      · rename_i h
        rw [framed,if_neg h]
        exact ih _ _

-- Matching the complete framed row is equivalent to matching the
-- stripped payload after validating its header. A miss uses the exact
-- original key in the background table.
theorem ideal (p : Shape) (bg : Oracle) (s : Schedule) (salts labels : Salts)
    (node : Parents) (row : SaltedBatch.Rows) :
    framed p bg (s.ideal ⟨salts,labels,shift p bg,node⟩ row) =
      s.ideal ⟨salts,labels,bg,node⟩ (frame p row) := by
  funext k
  rw [framed]
  split
  · rename_i ok
    obtain ⟨i,salt,b⟩ := k
    change header p i.1 <+: b at ok
    obtain ⟨tail,rfl⟩ := ok
    simp only [Schedule.ideal,strip,shift,frame,List.drop_left,List.append_cancel_left_eq]
  · rename_i miss
    rw [Schedule.ideal,if_neg]
    intro hit
    exact miss ⟨row k.site,hit.2.2.2.symm⟩

variable (p : Shape) (bg : Oracle) (obs : ProtectedPrivacy.Observer A n)
  (pick : p.base.Choice) (salts labels : Salts) (node : Parents)
  (v : Option Bytes) (row rowsFramed : SaltedBatch.Rows)
  (agree : ∀ i, p.base.live i → rowsFramed i = frame p row i)

include agree in
private theorem miss (k : Key) (bad : ¬ header p k.site.1 <+: k.row) :
    p.base.real ⟨salts,labels,bg,node⟩ rowsFramed salts k = bg k := by
  rw [Schedule.real,if_neg]
  intro hit
  apply bad
  exact ⟨row k.site,(hit.2.2.trans (agree _ hit.1)).symm⟩

include agree in
private theorem hit (k : Key) (ok : header p k.site.1 <+: k.row) :
    p.base.real ⟨salts,labels,bg,node⟩ rowsFramed salts k =
      (p.base.select pick).real ⟨salts,labels,shift p bg,node⟩ row salts (strip p k) := by
  obtain ⟨i,s,b⟩ := k
  change header p i.1 <+: b at ok
  obtain ⟨tail,rfl⟩ := ok
  simp only [Schedule.real,Schedule.salt,strip,shift,List.drop_left,ite_self]
  have same : (p.base.select pick).live i ↔ p.base.live i := Iff.rfl
  by_cases live : p.base.live i
  · simp only [same,live,agree i live,frame,List.append_cancel_left_eq]
  · simp only [same,live,false_and,if_false]

include agree in
theorem real :
    (obs v).run (p.base.real ⟨salts,labels,bg,node⟩ rowsFramed salts) =
      (wrap p bg obs v).run ((p.base.select pick).real
        ⟨salts,labels,shift p bg,node⟩ row salts) := by
  rw [wrap_run]
  apply congrArg (fun o => (obs v).run o)
  funext k
  rw [framed]
  split
  · exact hit p bg pick salts labels node row rowsFramed agree k (by assumption)
  · exact miss p bg salts labels node row rowsFramed agree k (by assumption)

#print axioms ideal
#print axioms wrap_run
#print axioms frame_at
#print axioms real
end
end No.FramedReads

import Selection

/- Contexts along the actual head path. A pair selection is consumed.
   Ordinary frames remain, and a demanded subject retains the reached
   application prefix even if a projection selected its operator. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)

namespace Demand

inductive Path : Raw → List Demand → Raw → Prop
  | here : Path t [] t
  | pick : Selection src x → Path x fs t → Path src fs t
  | frame (f : Demand) : Path x fs t → Path (f.fill x) (f::fs) t
  | subject : HeadPath slot fn xs → Path x fs t →
      Path (.app fn x) (.subject (apps (.atom (objectKey slot)) xs)::fs) t

namespace Path

variable {src x t : Raw} {fs gs : List Demand}

theorem occurs {key} (path : Path src fs t)
    (hit : Ref.global (objectKey key) ∈ refs 0 t) :
    Ref.global (objectKey key) ∈ refs 0 src := by
  induction path with
  | here => exact hit
  | pick sel _ ih => exact sel.refs 0 (ih hit)
  | frame f _ ih => cases f <;> simp [fill,refs,ih hit]
  | subject _ _ ih => exact List.mem_append_right _ (ih hit)

theorem forward (path : Path src fs t) (env) : Forward env src (plug fs t) := by
  induction path with
  | here => exact .refl
  | pick sel _ ih => exact .trans (sel.forward env) ih
  | frame f _ ih =>
    cases f with
    | arg => exact .app ih .refl
    | proj => exact .proj ih
    | cases => exact .cases ih .refl .refl
    | subject => exact .app .refl ih
  | subject head _ ih => exact .app (head.forward env) ih

theorem append (left : Path src fs x) (right : Path x gs t) :
    Path src (fs ++ gs) t := by
  induction left with
  | here => exact right
  | pick sel _ ih => exact .pick sel (ih right)
  | frame f _ ih => exact .frame f (ih right)
  | subject head _ ih => exact .subject head (ih right)

theorem plain (fs : List Demand) (x : Raw) : Path (plug fs x) fs x := by
  induction fs with
  | nil => exact .here
  | cons f fs ih => exact .frame f ih

theorem size (path : Path src fs t) : sizeOf t ≤ sizeOf src := by
  induction path with
  | here => exact Nat.le_refl _
  | pick sel _ ih => exact Nat.le_trans ih sel.size
  | frame f _ ih => cases f <;> simp [fill] <;> omega
  | subject => simp; omega

end Path
end Demand

theorem HeadPath.subject {slot t xs x h} (path : HeadPath slot t (xs ++ [x,h])) :
    Demand.Path t [.arg h,.subject (apps (.atom (objectKey slot)) xs)] x := by
  rw [show [x,h] = [x] ++ [h] from rfl,← List.append_assoc] at path
  obtain ⟨_,top,first⟩ := path.pop
  obtain ⟨_,inside,head⟩ := first.pop
  exact .pick top (.frame (.arg h) (.pick inside (.subject head .here)))

#print axioms Demand.Path.forward
#print axioms Demand.Path.occurs
#print axioms HeadPath.subject
end No.EventText

/- Follow only ordinary elimination frames from a selected operator.
   A projection consumed at a real pair leaves no residual frame. -/
namespace No.EventText
open Explicit (Raw)
open Eliminators (apps)

theorem Selection.trans {x y z} (first : Selection x y) (next : Selection y z) :
    Selection x z := by
  induction first generalizing z with
  | same => exact next
  | left pair _ _ ih => exact .left pair (ih next)
  | right pair _ _ ih => exact .right pair (ih next)

namespace Demand

inductive Trail (slot : Nat) : Raw → List Demand → Prop where
  | atom : Selection t (.atom (objectKey slot)) → Trail slot t []
  | frame (f : Demand) : f.outer → Selection t (f.fill x) → Trail slot x fs →
      Trail slot t (f::fs)

namespace Trail

theorem cut {slot t fs rem} (tr : Trail slot t (fs ++ rem)) :
    ∃ u, Path t fs u ∧ Trail slot u rem := by
  induction fs generalizing t with
  | nil => exact ⟨_,.here,tr⟩
  | cons f fs ih =>
    cases tr with
    | frame _ _ sel rest =>
      obtain ⟨u,path,tail⟩ := ih rest
      exact ⟨u,.pick sel (.frame f path),tail⟩

theorem args {slot t xs} (tr : Trail slot t (xs.map arg).reverse) :
    HeadPath slot t xs := by
  rw [←List.map_reverse] at tr
  generalize eq : xs.reverse = ys at tr
  rw [show xs = ys.reverse from by simp [←eq]]
  clear eq xs
  induction ys generalizing t with
  | nil =>
    cases tr with
    | atom sel => exact .atom sel
  | cons x ys ih =>
    cases tr with
    | frame _ _ sel rest =>
      rw [List.reverse_cons]
      exact .app sel (ih rest)

-- Reinsert a consumed projection below the residual frames. If the
-- result is a pair, every intervening frame must itself be a projection
-- exposing that pair. Other eliminations cannot synthesize a pair here.
private theorem toPair {fs : List Demand} {p q a b} (sel : Selection p q)
    (pair : Selection (plug fs q) (.pair a b)) : Selection (plug fs p) (.pair a b) := by
  induction fs generalizing a b with
  | nil => exact sel.trans pair
  | cons f fs ih =>
    cases f with
    | proj side =>
      simp only [plug_cons,fill] at pair ⊢
      cases pair with
      | left part arm => exact .left (ih part) arm
      | right part arm => exact .right (ih part) arm
    | _ =>
      simp only [plug_cons,fill] at pair
      cases pair

private theorem through {f : Demand} {fs : List Demand} {p q y} (sel : Selection p q)
    (out : Selection (plug (f::fs) q) y) :
    y = plug (f::fs) q ∨ Selection (plug (f::fs) p) y := by
  cases f with
  | proj side =>
    simp only [plug_cons,fill] at out ⊢
    cases out with
    | same => exact .inl rfl
    | left pair arm => exact .inr (.left (toPair sel pair) arm)
    | right pair arm => exact .inr (.right (toPair sel pair) arm)
  | _ =>
    simp only [plug_cons,fill] at out
    cases out
    exact .inl rfl

-- Excluding subject frames makes the hole of an application unique.
private theorem outer_inj {f g : Demand} {x y} (l : f.outer) (r : g.outer)
    (eq : f.fill x = g.fill y) : f = g ∧ x = y := by
  cases f <;> cases g <;> simp [fill,outer] at * <;> grind

theorem insert {slot p q fs after} (trace : Trail slot (plug fs q) after)
    (straight : fs.all outer) (sel : Selection p q) : Trail slot (plug fs p) after := by
  induction fs generalizing after with
  | nil =>
    cases trace with
    | atom pick => exact .atom (sel.trans pick)
    | frame f ok pick tail => exact .frame f ok (sel.trans pick) tail
  | cons f fs ih =>
    obtain ⟨here,more⟩ := Bool.and_eq_true_iff.mp straight
    cases trace with
    | atom pick =>
      rcases through sel pick with eq | found
      · cases f <;> simp [plug_cons,fill] at eq
      · exact .atom found
    | frame g ok pick tail =>
      rcases through sel pick with eq | found
      · obtain ⟨rfl,rfl⟩ := outer_inj ok here eq
        exact .frame _ ok .same (ih tail more)
      · exact .frame g ok found tail

#print axioms cut
#print axioms args
#print axioms insert
end Trail
namespace Path

-- Peel one surviving frame, collecting any consumed projections. A
-- subject can come with a selected function prefix, so retain its
-- certificate alongside the original argument.
private theorem front {src f fs t} (path : Path src (f::fs) t) :
    ∃ x, (Selection src (f.fill x) ∨
      ∃ slot xs fn, f = Demand.subject (apps (.atom (objectKey slot)) xs) ∧
        HeadPath slot fn xs ∧ Selection src (.app fn x)) ∧ Path x fs t := by
  generalize eq : f::fs = all at path
  induction path with
  | here => contradiction
  | pick sel _ ih =>
    obtain ⟨x,frame,rest⟩ := ih eq
    refine ⟨x,?_,rest⟩
    rcases frame with plain | ⟨slot,xs,fn,which,head,step⟩
    · exact .inl (sel.trans plain)
    · exact .inr ⟨slot,xs,fn,which,head,sel.trans step⟩
  | frame f rest =>
    cases eq
    exact ⟨_,.inl .same,rest⟩
  | subject head rest =>
    cases eq
    exact ⟨_,.inr ⟨_,_,_,rfl,head,.same⟩,rest⟩

theorem cut {src fs rem t} (path : Path src (fs ++ rem) t) :
    ∃ u, Path src fs u ∧ Path u rem t := by
  induction fs generalizing src with
  | nil => exact ⟨_,.here,path⟩
  | cons f fs ih =>
    obtain ⟨x,frame,rest⟩ := front path
    obtain ⟨u,before,tail⟩ := ih rest
    refine ⟨u,?_,tail⟩
    rcases frame with plain | ⟨_,_,_,rfl,head,sel⟩
    · exact .pick plain (.frame f before)
    · exact .pick sel (.subject head before)

theorem call {src h slot xs fs t}
    (path : Path src (.arg h :: .subject (apps (.atom (objectKey slot)) xs) :: fs) t) :
    ∃ operand, HeadPath slot src (xs ++ [operand,h]) ∧ Path operand fs t := by
  obtain ⟨partialCall,top,rest⟩ := front path
  obtain ⟨operand,lower,tail⟩ := front rest
  rcases top with sel | ⟨_,_,_,bad,_⟩
  · refine ⟨operand,?_,tail⟩
    rw [show [operand,h] = [operand] ++ [h] from rfl,← List.append_assoc]
    apply HeadPath.app (f:=partialCall) sel
    rcases lower with plain | ⟨_,_,_,eq,head,chosen⟩
    · exact .app plain (.plain _ _)
    · obtain ⟨rfl,rfl⟩ := HeadPath.inj (Demand.subject.inj eq)
      exact .app chosen head
  · contradiction

#print axioms cut
#print axioms call
end Path
end Demand
end No.EventText

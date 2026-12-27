import ChoiceViewEquality
import ChoiceSwitchSound

namespace No.ChoiceRelation.Resolved.Local
set_option autoImplicit false
open ChoiceTape (Within)
open Partial (Link Reduction)
open Ordered (Segment Batch)

variable {e : Equation} {ns js pad tail : List Nat} {k i u v : Nat}

private theorem first (bound : Within ns js)
    (site : ns[e.site]? = some k) (fx : e.x.Fits ns)
    (here : (js ++ tail)[i]? = some u) :
    (u < 2*e.x.labels.length ∧ ((e.trigger k).keys i).Agrees (js ++ tail) ∧
      ((e.trigger k).positions i).Agrees (js ++ tail)) ↔
    u = marked js.toArray (decide (js[e.site]? = some e.ordinal)) e.x := by
  have fit : (e.trigger k).Fits ns := by
    simpa [Link.Fits,Endpoint.Fits,Equation.trigger,site] using fx
  have h := Partial.masked_iff bound fit here
  have len : (e.trigger k).right.labels.length = e.x.labels.length := by simp [Equation.trigger]
  rw [len] at h
  rw [h]
  obtain ⟨j,jh,lt⟩ := Switch.chosen bound site
  obtain ⟨x,xh,xlt⟩ := Switch.chosen bound fx
  by_cases yes : j = e.ordinal
  · subst j
    simp [Link.Agrees,Equation.trigger,Endpoint.lookup,Link.pick,marked,jh,xh, List.getElem?_range lt,xlt]
  ·
    simp [Link.Agrees,Equation.trigger,Endpoint.lookup,Link.pick,marked,jh,xh,
      List.getElem?_range lt,xlt,yes]

private theorem second (bound : Within ns js)
    (fx : e.x.Fits ns) (fy : e.y.Fits ns)
    (offset : js.length + pad.length = i)
    (hu : u = marked js.toArray (decide (js[e.site]? = some e.ordinal)) e.x)
    (small : u < 2*e.x.labels.length) :
    (v < 2*e.y.labels.length ∧
      ((e.send i).keys (i+1)).Agrees (js ++ pad ++ [u,v] ++ tail) ∧
      ((e.send i).positions (i+1)).Agrees (js ++ pad ++ [u,v] ++ tail)) ↔
    e.Holds js ∧ v = marked js.toArray (decide (js[e.site]? = some e.ordinal)) e.y := by
  let more := pad.map Nat.succ ++ [2*e.x.labels.length]
  have prev : Within (ns ++ more) (js ++ (pad ++ [u])) := by
    have ok (xs : List Nat) : Within (xs.map Nat.succ) xs := by
      induction xs with
      | nil => exact .nil
      | cons j js ih => exact .cons (Nat.lt_succ_self j) ih
    exact bound.append ((ok pad).append (.cons small .nil))
  have pos : (js ++ (pad ++ [u]))[i]? = some u := by
    rw [← List.append_assoc,← offset,← List.length_append,List.getElem?_append_right (Nat.le_refl _)]
    simp
  have length : ns.length + pad.length = i := by rwa [← bound.length_eq]
  have fit : (e.send i).Fits (ns ++ more) := by
    refine ⟨?_,Switch.older fy more⟩
    simp [Equation.send,more,←List.append_assoc,←length,Nat.two_mul]
  have slot : (js ++ (pad ++ [u]) ++ v::tail)[i+1]? = some v := by
    have eq : (js ++ (pad ++ [u])).length = i+1 := by simp [←offset,Nat.add_assoc]
    rw [←eq,List.getElem?_append_right (Nat.le_refl _)]
    simp
  have h := Partial.masked_iff prev fit slot
  rw [show js ++ (pad ++ [u]) ++ v::tail = js ++ pad ++ [u,v] ++ tail by simp] at h
  rw [show (e.send i).right = e.y from rfl] at h
  rw [h]
  obtain ⟨x,xh,xlt⟩ := Switch.chosen bound fx
  obtain ⟨y,yh,_⟩ := Switch.chosen bound fy
  have entry := List.getElem?_eq_getElem xlt
  by_cases on_ : js[e.site]? = some e.ordinal
  · simp [marked,on_,xh] at hu
    have key : (e.send i).labels[u]? = some (some e.x.labels[x]) := by
      rw [Equation.send,hu]
      simp [List.getElem?_append_right (show (List.replicate e.x.labels.length (none : Option Nat)).length ≤ e.x.labels.length+x by simp),entry]
    simp only [Link.Agrees,Link.pick,show (e.send i).row = i from rfl,show (e.send i).right = e.y from rfl,List.getElem?_toArray,pos, Option.getD_some,key]
    simp [Equation.Holds,on_,marked,key,
      Switch.older yh (pad ++ [u]),Endpoint.lookup,xh,yh,entry,eq_comm]
  · simp [marked,on_,xh] at hu
    have key : (e.send i).labels[u]? = some none := by
      rw [Equation.send,hu]
      simp [List.getElem?_append_left (show x < (List.replicate e.x.labels.length (none : Option Nat)).length by simpa using xlt),xlt]
    simp only [Link.Agrees,Link.pick,show (e.send i).row = i from rfl,show (e.send i).right = e.y from rfl,List.getElem?_toArray,pos, Option.getD_some,key]
    simp [Equation.Holds,on_,marked,key,
      Switch.older yh (pad ++ [u]),Endpoint.lookup,xh,yh]

theorem Equation.exact (site : ns[e.site]? = some k) (fx : e.x.Fits ns)
    (fy : e.y.Fits ns) : (e.mask k i).Exact ns i e.Holds := by
  refine ⟨fun _ => rfl,?_⟩
  intro a pad xs tail bound offset length
  obtain ⟨u,v,rfl⟩ : ∃ u v, xs = [u,v] := by
    match xs with
    | [u,v] => exact ⟨_,_,rfl⟩
    | [] | [_] | _::_::_::_ => simp [mask] at length
  have here : (a ++ (pad ++ [u,v] ++ tail))[i]? = some u := by
    rw [List.append_assoc pad,← List.append_assoc,←offset,←List.length_append,List.getElem?_append_right (Nat.le_refl _)]
    simp
  have x := first bound site fx here
  rw [show a ++ (pad ++ [u,v] ++ tail) = a ++ pad ++ [u,v] ++ tail by simp] at x
  simp only [mask,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    List.getElem?_toArray,List.cons.injEq]
  constructor
  · rintro ⟨within,h₁,h₂,h₃,h₄⟩
    cases within with
    | cons small more =>
      cases more with
      | cons lt _ =>
        have hu := x.mp ⟨small,h₁,h₂⟩
        have hy := (second bound fx fy offset hu small).mp ⟨lt,h₃,h₄⟩
        exact ⟨hy.1,hu,hy.2⟩
  · rintro ⟨holds,hu,hv⟩
    obtain ⟨small,h₁,h₂⟩ := x.mpr hu
    obtain ⟨lt,h₃,h₄⟩ := (second bound fx fy offset hu small).mpr ⟨holds,hv⟩
    exact ⟨.cons small (.cons lt .nil),h₁,h₂,h₃,h₄⟩

private theorem batch {es : List Equation} {ss : List Segment} {room refs : Nat}
    (hit : masks ns.toArray es i room refs = some ss) :
    Batch ns i ss (es.map Equation.Holds) := by
  induction es generalizing ss i room refs with
  | nil => simp [masks] at hit; subst ss; exact .nil
  | cons e es ih =>
    rw [masks] at hit
    simp [guard,Option.bind_eq_some_iff] at hit
    obtain ⟨k,site,⟨_,x,y⟩,_,more,next,rfl⟩ := hit
    exact .cons (e.exact site x y) (ih next)

theorem constrained {es : List Equation} {p q : Reduction}
    (hit : constrain p es = some q) :
    ∃ ss, preflight p.sizes p.tests ∧ Batch p.sizes p.sizes.length ss (es.map Equation.Holds)
      ∧ q = Ordered.join p ss := by
  simp [constrain,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨ok,_,ss,built,rfl⟩ := hit
  exact ⟨ss,ok,batch built,rfl⟩

#print axioms Equation.exact
#print axioms constrained
end No.ChoiceRelation.Resolved.Local

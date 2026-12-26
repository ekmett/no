import RoutingWeight
import RoutingMatch

/- Place an inverse assignment inside a larger valuation. Every cell,
   including those of disabled alternatives, must fit the public word. -/
namespace No.Routing
set_option autoImplicit false
open Core Record
open Compare (Stores)
open Footprint (zero merge disjoint lower)

structure Pins (n : Nat) (v : Values) : Prop where
  lo : v 0 = 0
  unit : v 1 = 1
  power : 0 < n → v 2 = 2^(n-1)

def Fills (n i : Nat) (ss : Slots) (ws : List Nat) (P : Values → Prop) :=
  ∃ cells, Binds ss ws cells ∧ (∀ x ∈ cells, FitsWord x) ∧
    ∀ v, Pins n v → Stores v i cells → P v

variable {n on i : Nat} {ss ts : Slots} {ws zs : List Nat} {P Q : Values → Prop}

theorem Fills.append (p : Fills n i ss ws P) (q : Fills n (i+ss.length) ts zs Q) :
    Fills n i (ss ++ ts) (ws ++ zs) (fun v => P v ∧ Q v) := by
  obtain ⟨xs,b,h,f⟩ := p
  obtain ⟨ys,c,k,g⟩ := q
  refine ⟨xs++ys,PermutationTape.bind_append b c,List.forall_mem_append.mpr ⟨h,k⟩,?_⟩
  intro v pins stored
  rw [Compare.stores_append,b.width] at stored
  exact ⟨f v pins stored.1,g v pins stored.2⟩

theorem Fills.push {x} (p : Fills n (i+1) ss ws P) (fits : FitsWord x) :
    Fills n i (none::ss) (x::ws) (fun v => v i = x ∧ P v) := by
  obtain ⟨xs,b,h,f⟩ := p
  exact ⟨x::xs,.variableSlot b,List.forall_mem_cons.mpr ⟨fits,h⟩,
    fun v pins stored => ⟨stored.1,f v pins stored.2⟩⟩

theorem Fills.map (p : Fills n i ss ws P) (f : ∀ v, P v → Q v) : Fills n i ss ws Q := by
  obtain ⟨xs,b,h,ok⟩ := p
  exact ⟨xs,b,h,fun v pins stored => f v (ok v pins stored)⟩

def flag (e : Option Evidence) : Nat := if e.isSome then 1 else 0

def Shows (e : Option Evidence) (t : Evidence) := ∀ u, e = some u → t = u

def Matches (on : Nat) (b : Block) (e : Option Evidence) (o : Output) (v : Values) :=
  v on = flag e → Accept b.gates v ∧ v b.w = o.w ∧ v b.c = o.c ∧ Shows e (b.term v)

structure Image (n on i : Nat) (b : Block) (e : Option Evidence) (u : Usage.Counts)
    (out : Output) : Prop where
  price : Packed u out
  filled : Fills n i b.slots out.cells (Matches on b e out)

def Produces (n on i : Nat) (b : Block) (e : Option Evidence) (u : Usage.Counts) :=
  ∃ out, b.inputs e = some out ∧ Image n on i b e u out

variable {l r : Block} {x y z : Option Evidence} {u v : Usage.Counts} {p q : Output}

theorem Image.sequence (left : Image n on (i+2) l x u p)
    (right : Image n on (i+2+l.slots.length) r y v q)
    (sep : disjoint u v)
    {f : Values → Evidence} {undo : Evidence → Option (Evidence × Evidence)}
    (lx : flag x = flag z) (ry : flag y = flag z)
    (showTerm : ∀ w, Shows x (l.term w) → Shows y (r.term w) → Shows z (f w)) :
    Image n on i (Routing.sequence i l r f undo) z (merge u v) (p.sequence q) := by
  have pack := left.price.add right.price sep
  refine ⟨pack,?_⟩
  have cells := ((left.filled.append right.filled).push pack.cells.2).push pack.cells.1
  refine cells.map ?_
  rintro w ⟨a,b,fl,fr⟩ live
  obtain ⟨gl,wl,cl,tl⟩ := fl (live.trans lx.symm)
  obtain ⟨gr,wr,cr,tr⟩ := fr (live.trans ry.symm)
  refine ⟨?_,a,b,showTerm _ tl tr⟩
  simp only [Routing.sequence,independent]
  refine ⟨⟨gl,gr⟩,?_⟩
  simp [Accept,Gate.holds,a,b,wl,wr,cl,cr,Output.sequence]

theorem Image.paired (left : Image n on i l x u p)
    (right : Image n on (i+l.slots.length) r y u q)
    (lx : flag x = flag z) (ry : flag y = flag z)
    (showTerm : ∀ w, Shows x (l.term w) → Shows y (r.term w) → Shows z (.pair (l.term w) (r.term w))) :
    Image n on i (Routing.paired l r) z u (p.paired q) := by
  obtain ⟨eqW,eqC⟩ := left.price.same right.price
  refine ⟨⟨left.price.shape,left.price.count,left.price.small⟩,(left.filled.append right.filled).map ?_⟩
  rintro w ⟨fl,fr⟩ live
  obtain ⟨gl,wl,cl,tl⟩ := fl (live.trans lx.symm)
  obtain ⟨gr,wr,cr,tr⟩ := fr (live.trans ry.symm)
  refine ⟨?_,wl,cl,showTerm _ tl tr⟩
  simp only [Routing.paired,independent]
  refine ⟨⟨gl,gr⟩,?_⟩
  simp [Accept,Gate.holds,wl,wr,cl,cr,eqW,eqC]

-- Each arm sees a fresh activation address. Both copies of the plan
-- occupy cells, even when neither arm was selected.
def Output.arms (x y : Option Evidence) (p q : Output) : Output :=
  {p.sequence q with cells := flag x :: flag y :: (p.sequence q).cells}

private theorem flag_small (x : Option Evidence) : FitsWord (flag x) := by
  cases x <;> unfold flag FitsWord <;> simp

variable {Γ : Scope} {a b c : Ty} {d : Nat}

theorem Image.choice {f g : Rule Γ a}
    (left : Image n i (i+4) (build d f i (i+4)) x u p)
    (right : Image n (i+1) (i+4+(build d f i (i+4)).slots.length)
      (build d g (i+1) (i+4+(build d f i (i+4)).slots.length)) y v q)
    (sep : disjoint u v) (sides : (x = z ∧ y = none) ∨ (x = none ∧ y = z)) :
    Image n on i (build d (.choice f g) on i) z (merge u v) (Output.arms x y p q) := by
  have price := left.price.add right.price sep
  have cells := ((((left.filled.append right.filled).push price.cells.2).push
    price.cells.1).push (flag_small y)).push (flag_small x)
  refine ⟨⟨price.shape,price.count,price.small⟩,cells.map ?_⟩
  rintro w ⟨act,other,total,count,fl,fr⟩ live
  obtain ⟨gl,wl,cl,tl⟩ := fl act
  obtain ⟨gr,wr,cr,tr⟩ := fr other
  simp only [build,independent]
  refine ⟨⟨⟨gl,gr⟩,?_⟩,total,count,?_⟩
  · simp only [Accept,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      and_true,Gate.holds,act,other,live,wl,wr,cl,cr,total,count,Output.sequence]
    rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [flag]
  intro e hit
  subst z
  rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [if_pos (show w i = 1 from act)]; exact tl _ rfl
  rw [act,if_neg (by decide : flag none ≠ 1)]
  exact tr _ rfl

theorem Produces.wrap (ok : Produces n on i l x u)
    (make : Evidence → Evidence) (undo : Evidence → Option Evidence)
    (back : (x.map make).mapM undo = some x) :
    Produces n on i (Routing.wrap l make undo) (x.map make) u := by
  obtain ⟨o,encode,price,cells⟩ := ok
  refine ⟨o,by simp only [Routing.wrap,back,Option.bind_eq_bind,Option.bind_some,encode],price,
    cells.map ?_⟩
  intro w h active
  obtain ⟨g,f,c,e⟩ := h (by simpa [flag] using active)
  refine ⟨g,f,c,?_⟩
  intro z hit
  obtain ⟨t,atT,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact congrArg make (e _ atT)

theorem Image.lam {body : Rule ((a,true)::Γ) b}
    (child : Image n on (i+3) (build d body on (i+3)) x u p)
    (used : u 0 = flag x) (off : x = none → u = zero) :
    Image n on i (build d (.lam true body) on i) (x.map Evidence.lam) (lower u) p.close := by
  have packed : Packed (lower u) p.close ∧ p.close.w+p.close.w+flag x = p.w ∧
      p.close.c+flag x = p.c ∧ FitsWord (p.close.w+p.close.w) := by
    cases x with
    | some e => exact child.price.close used
    | none =>
      obtain rfl := off rfl
      obtain ⟨w,c⟩ := child.price.zero
      refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;>
        simp [Output.close,w,c,FitsWord,flag,show lower zero = zero by rfl]
  obtain ⟨price,w,c,even⟩ := packed
  have cells := ((child.filled.push even).push price.cells.2).push price.cells.1
  refine ⟨price,cells.map ?_⟩
  rintro vals ⟨weight,amount,dbl,rest⟩ active
  have live : vals on = flag x := by simpa [flag] using active
  obtain ⟨g,gw,gc,showTerm⟩ := rest live
  simp only [build,independent]
  refine ⟨⟨g,?_⟩,weight,amount,?_⟩
  · simp [Accept,Gate.holds,weight,amount,dbl,live,gw,gc,w,c]
  intro term h
  obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp h
  exact congrArg Evidence.lam (showTerm _ found)

theorem Image.reusable {fn : Rule Γ (.arr a b .many)} {arg : Rule Γ a}
    (left : Image n on i (build d fn on i) x u p)
    (right : Image n on (i+(build d fn on i).slots.length)
      (build d arg on (i+(build d fn on i).slots.length)) y zero q)
    (lx : flag x = flag z) (ry : flag y = flag z)
    (showTerm : ∀ l r, Shows x l → Shows y r → Shows z (.app .many a l r)) :
    Image n on i (build d (.app false fn arg) on i) z u (p.paired q) := by
  obtain ⟨w,c⟩ := right.price.zero
  refine ⟨⟨left.price.shape,left.price.count,left.price.small⟩,?_⟩
  obtain ⟨xs,h,sz,check⟩ := left.filled.append right.filled
  refine ⟨xs,h,sz,?_⟩
  intro vals pins store live
  obtain ⟨fl,fr⟩ := check vals pins store
  obtain ⟨gl,wl,cl,tl⟩ := fl (live.trans lx.symm)
  obtain ⟨gr,wr,cr,tr⟩ := fr (live.trans ry.symm)
  simp only [build,independent]
  exact ⟨⟨⟨gl,gr⟩,by simp [Accept,Gate.holds,wr,cr,w,c,pins.lo]⟩,wl,cl,showTerm _ _ tl tr⟩

inductive Request {Γ a} (r : Rule Γ a) (on : Nat) : Option Evidence → Usage.Counts → Prop where
  | off : on ≠ 1 → Request r on none zero
  | live {e u} : Member r e → Footprint.Uses (Quantitative.flow (grades Γ) a e) u →
      Request r on (some e) u

#print axioms Image.reusable
#print axioms Image.choice
#print axioms Image.lam
end No.Routing

import OpenLawTemplate

/- The LF telescope counts all grades. A permutation index counts
   only its quantity-one entries, in the order used by Usage.read.
   Compare domains after lifting to this single common scope. -/
namespace No.OpenLaw.Template
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Spine Telescope lift instantiate refs Ref Scoped)
open EventText.Subject.Replay (Has wrap)
open LFRelative (footprint)
open ClassEvaluation (neutral)
open Permutation (Matches Assigned addresses)

private def linear (b : Kernel.Grade × Raw) := b.1 == .one

private def collect (i : Nat) : Telescope → List (Nat × Raw)
  | [] => []
  | (g,a)::bs =>
    let tail := collect (i+1) bs
    if g == .one then (i,lift (i+1) 0 a)::tail else tail

def slots (bs : Telescope) := (collect 0 bs.reverse).map Prod.fst
def supply (bs : Telescope) := (collect 0 bs.reverse).map Prod.snd

private theorem size (bs : Telescope) (i : Nat) :
    (collect i bs).length = bs.countP linear := by
  induction bs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨g,a⟩ := x
    cases g <;> simp [collect,linear,ih]

theorem length (bs : Telescope) : (slots bs).length = (supply bs).length := by
  simp [slots,supply]

theorem count (bs : Telescope) :
    (supply bs).length = bs.countP (fun x => x.1 == .one) := by
  simp only [supply,List.length_map,size,List.countP_reverse]
  rfl

private theorem origin {bs : Telescope} {i j k : Nat} {a : Raw}
    (hit : (collect i bs)[j]? = some (k,a)) :
    ∃ d t, k = i+d ∧ bs[d]? = some (.one,t) ∧ a = lift (k+1) 0 t ∧
      (bs.take d).countP linear = j := by
  induction bs generalizing i j with
  | nil => contradiction
  | cons x bs ih =>
    obtain ⟨g,b⟩ := x
    have step (h : (collect (i+1) bs)[j]? = some (k,a)) (notOne : g ≠ .one) :
        ∃ d t, k = i+d ∧ ((g,b)::bs)[d]? = some (.one,t) ∧ a = lift (k+1) 0 t ∧
          (((g,b)::bs).take d).countP linear = j := by
      obtain ⟨d,t,e,u,v,w⟩ := ih h
      exact ⟨d+1,t,by omega,u,v,by simp [linear,notOne] at w ⊢; exact w⟩
    cases g with
    | zero | many => exact step hit (by decide)
    | one =>
      cases j with
      | zero =>
        cases hit
        exact ⟨0,_,rfl,rfl,rfl,rfl⟩
      | succ j =>
        obtain ⟨d,t,e,u,v,w⟩ := ih (i:=i+1) (j:=j) hit
        exact ⟨d+1,t,by omega,u,v,by simp [linear] at w ⊢; exact w⟩

private theorem distinct (bs : Telescope) (i : Nat) :
    ((collect i bs).map Prod.fst).Nodup := by
  induction bs generalizing i with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨g,a⟩ := x
    rw [collect]
    split
    · refine List.nodup_cons.mpr ⟨?_,ih _⟩
      intro h
      obtain ⟨⟨j,b⟩,mem,rfl⟩ := List.mem_map.mp h
      obtain ⟨_,hit⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨_,_,eq,_⟩ := origin hit
      simp at eq; omega
    · exact ih _

theorem slots_distinct (bs : Telescope) : (slots bs).Nodup :=
  distinct _ _

variable {q : Request} {s : Service q} {a : Raw} {j : Nat}

theorem source (known : (supply s.binders)[j]? = some a) :
    ∃ i, (slots s.binders)[j]? = some i ∧ i < s.binders.length ∧
      Has s.context (.var i) a (.read j) := by
  rw [supply,List.getElem?_map] at known
  obtain ⟨⟨i,t⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp known
  obtain ⟨d,b,eq,atD,raised,read⟩ := origin hit
  rw [Nat.zero_add] at eq
  subst d
  have lt := (List.getElem?_eq_some_iff.mp atD).choose
  have found : s.context.locals[i]? = some (.one,b) := by
    rw [Service.context,List.getElem?_append_left lt]
    exact atD
  have flow : Quantitative.lookup (s.context.locals.map Prod.fst) i = .read j := by
    simp only [Quantitative.lookup,List.getElem?_map,found,Option.map_some]
    rw [← List.map_take,Service.context,List.take_append_of_le_length (Nat.le_of_lt lt),List.countP_map]
    exact congrArg Usage.Flow.read read
  refine ⟨i,by simp [slots,hit],by simpa using lt,Has.spine ?_⟩
  subst t
  simp [Signature.check,Signature.infer,Signature.fit,Signature.agrees,found,flow,
    Spine.ty,← Eliminators.serial_parallel [],Eliminators.serial]

#print axioms slots_distinct
#print axioms source
theorem slot_bound {bs : Telescope} {i} (mem : i ∈ slots bs) : i < bs.length := by
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  rw [slots,List.getElem?_map] at hit
  obtain ⟨⟨k,_⟩,row,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨d,_,eq,found,_⟩ := origin row
  rw [Nat.zero_add] at eq
  simpa [eq] using (List.getElem?_eq_some_iff.mp found).choose


-- A fixed term can mention a linear variable under erasure. Its
-- contribution to the live order must nevertheless be empty.
def Local (s : Service q) (x : Raw) :=
  neutral s.binders.length x ∧ Scoped s.binders.length x

inductive Typed (s : Service q) : Template → Raw → Prop where
  | hole {a} : Typed s (.hole a) a
  | fixed {x a u} : Local s x → Has s.context x a u → footprint u = some [] →
      Typed s (.fixed x) a
  | proj {f a b side} : Typed s f (.both a b) → Typed s (.proj side f) (if side then a else b)
  | app {f a b x} : Typed s f (.pi .one a b) → Typed s x a → Ref.bound 0 ∉ refs 0 b →
      Typed s (.app f x) (instantiate [.var 0] 0 b)
  | argument {f g a b x v} : Typed s f (.pi g a b) → Local s x → Has s.context x a v →
      LFRelative.reads g v = some [] → Typed s (.app f (.fixed x)) (instantiate [x] 0 b)
  | convert {f a b} : Typed s f a → EventText.Join s.context.env a b → Typed s f b

private theorem stable {b : Raw} (h : Ref.bound 0 ∉ refs 0 b) (x : Raw) :
    instantiate [x] 0 b = instantiate [.var 0] 0 b := by
  apply Eliminators.agree
  rintro (_|i) mem
  · exact (h mem).elim
  · simp [Eliminators.read]

private theorem Local.app {f x} (left : Local s f) (right : Local s x) :
    Local s (.app f x) := by
  refine ⟨Bool.and_eq_true_iff.mpr ⟨left.1,right.1⟩,?_⟩
  simpa [Scoped,refs,or_imp,forall_and] using And.intro left.2 right.2

variable {p : Template} {js : List Nat}

-- Preserve precise, ordered reads under arbitrary application nesting.
-- This stronger premise allows subtrees to consume proper sublists.
theorem Typed.place (h : Typed s p a) (chosen : Matches (supply s.binders) p.demand js) :
    ∃ x u, (∀ tail, p.place (addresses (slots s.binders) js ++ tail) = some (x,tail)) ∧
      Local s x ∧ Has s.context x a u ∧ footprint u = some js := by
  induction h generalizing js with
  | hole =>
    cases chosen with
    | cons atJ rest =>
      cases rest
      obtain ⟨i,atI,lt,typed⟩ := source atJ
      exact ⟨.var i,_,by simp [addresses,atI,Template.place],
        ⟨decide_eq_true lt,by simp [Scoped,refs,lt]⟩,typed,rfl⟩
  | fixed localX h flow =>
    cases chosen
    exact ⟨_,_,fun _ => rfl,localX,h,flow⟩
  | @proj f a b side _ ih =>
    obtain ⟨x,u,built,localX,typed,flow⟩ := ih chosen
    exact ⟨.proj side x,u,by simp [Template.place,built],localX,.project typed,flow⟩
  | @app f a b x _ _ fresh l r =>
    obtain ⟨left,right,rfl,lf,rx⟩ := Matches.append_iff.mp chosen
    obtain ⟨g,u,bg,lg,ht,fu⟩ := l lf
    obtain ⟨v,w,bv,lv,xt,fw⟩ := r rx
    refine ⟨.app g v,.seq u w,?_,lg.app lv,?_,by simp [footprint,fu,fw]⟩
    · intro tail
      rw [show addresses (slots s.binders) (left ++ right) =
        addresses (slots s.binders) left ++ addresses (slots s.binders) right by simp [addresses],
        List.append_assoc]
      simp [Template.place,bg,bv]
    · rw [← stable fresh v]
      exact .app ht xt
  | @argument f g a b x v _ localX typed free ih =>
    obtain ⟨fn,u,done,localF,head,paid⟩ := ih (by simpa [demand] using chosen)
    refine ⟨.app fn x,_,by simp [Template.place,done],localF.app localX,.app head typed,?_⟩
    unfold LFRelative.reads at free
    simp [footprint,paid,free]
  | convert _ same ih =>
    obtain ⟨x,u,done,localX,head,flow⟩ := ih chosen
    exact ⟨_,_,done,localX,.convert head same,flow⟩

#print axioms Typed.place

-- One simultaneous filling consumes all and only the original live
-- slots. The outer telescope and every dependent type remain unchanged.
theorem Typed.filled (h : Typed s p a) (ok : Assigned (supply s.binders) p.demand js) :
    ∃ x, p.fill (slots s.binders) js = some x ∧
      p.read (slots s.binders) x = some js ∧ neutral s.binders.length x ∧ s.Branch a x := by
  obtain ⟨x,u,built,⟨plain,inside⟩,typed,reads⟩ := h.place ok.1
  have placed := built []
  rw [List.append_nil] at placed
  have formed : p.fill (slots s.binders) js = some x := by simp [fill,placed]
  refine ⟨x,formed,(fill_iff (slots_distinct _)).mp formed,plain,inside,u,typed,?_⟩
  apply (LFRelative.wrap_iff s.binders u 0).mpr
  rw [Nat.zero_add,LFRelative.full_iff reads,←count]
  exact ok.2

theorem Typed.transport {x : Raw} (h : Typed s p a)
    (ok : Assigned (supply s.binders) p.demand js)
    (read : p.read (slots s.binders) x = some js) : s.Branch a x := by
  obtain ⟨_,written,_,_,checked⟩ := h.filled ok
  cases Option.some.inj (written.symm.trans ((fill_iff (slots_distinct _)).mpr read))
  exact checked

#print axioms Typed.filled
#print axioms Typed.transport
end No.OpenLaw.Template

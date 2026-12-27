import OpenLawTemplateTyping

/- Transform fixed syntax as well as holes. Only the hole addresses
   vary with the assignment. An erased occurrence in the fixed part
   remains fixed while filling but participates in LF substitution. -/
namespace No.OpenLaw.Template
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Telescope variables instantiate)
open Permutation (addresses)

private def image (env : List Raw) (i : Nat) :=
  match Eliminators.read env i with
  | .var j => j
  | _ => i

def labels (bs : Telescope) (args : List Raw) :=
  (slots bs).map (image args.reverse)

-- Demand types are checked separately by each row. At comparison
-- time only the resulting syntax and the pattern of holes matter.
def pattern (args : List Raw) : Template → Template
  | .fixed t => .fixed (instantiate args.reverse 0 t)
  | .hole _ => .hole .universe
  | .proj b p => .proj b (pattern args p)
  | .app f x => .app (pattern args f) (pattern args x)

variable {args : List Raw} {n : Nat} {p : Template} {x : Raw} {js is : List Nat}

private theorem image_var (perm : args.Perm (variables n 0)) (i : Nat) :
    instantiate args.reverse 0 (.var i) = .var (image args.reverse i) := by
  simp only [instantiate,Nat.not_lt_zero,↓reduceIte,Nat.sub_zero,Eliminators.lift_zero,image]
  unfold Eliminators.read
  cases h : args.reverse[i]? with
  | none => rfl
  | some t =>
    have mem := ((List.reverse_perm args).trans perm).mem_iff.mp (List.mem_of_getElem? h)
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl

private theorem substituted (perm : args.Perm (variables n 0)) (picked : p.extract x = some is) :
    (pattern args p).extract (instantiate args.reverse 0 x) = some (is.map (image args.reverse)) := by
  induction p generalizing x is with
  | fixed t =>
    simp [extract] at picked
    obtain ⟨rfl,rfl⟩ := picked
    simp [pattern,extract]
  | hole a =>
    cases x <;> simp [extract] at picked
    cases picked
    simp [pattern,image_var perm,extract]
  | proj b p ih =>
    cases x <;> simp [extract] at picked
    obtain ⟨rfl,hit⟩ := picked
    simp [pattern,instantiate,extract,ih hit]
  | app f t l r =>
    cases x <;> simp [extract,Option.bind_eq_some_iff] at picked
    obtain ⟨_,lf,_,rx,rfl⟩ := picked
    simp [pattern,instantiate,extract,l lf,r rx]

private theorem placed {vs} :
    p.fill vs js = some x ↔ p.place (addresses vs js) = some (x,[]) := by
  constructor
  · intro hit
    obtain ⟨⟨_,_ | xs⟩,ok,eq⟩ := Option.bind_eq_some_iff.mp hit
    · cases eq; exact ok
    · contradiction
  · intro ok; simp [fill,ok]

variable {bs : Telescope}

theorem renamed (perm : args.Perm (variables bs.length 0)) (hit : p.fill (slots bs) js = some x) :
    (pattern args p).fill (labels bs args) js = some (instantiate args.reverse 0 x) := by
  obtain ⟨xs,read,out⟩ := place_iff.mp (placed.mp hit)
  rw [List.append_nil] at out
  refine placed.mpr (place_iff.mpr ⟨_,substituted perm read,?_⟩)
  have eq := congrArg (List.map (Option.map (image args.reverse))) out
  simpa [addresses,labels,List.getElem?_map,Function.comp_def] using eq

theorem same_iff {slots1 slots2 js1 js2 : List Nat} {y : Raw}
    (left : p.fill slots1 js1 = some x) (right : p.fill slots2 js2 = some y) :
    x = y ↔ addresses slots1 js1 = addresses slots2 js2 := by
  rw [placed] at left right
  constructor
  · rintro rfl
    obtain ⟨_,a,one⟩ := place_iff.mp left
    obtain ⟨_,b,two⟩ := place_iff.mp right
    rw [one,two,Option.some.inj (a.symm.trans b)]
  · intro eq
    rw [eq,right] at left
    cases left
    rfl

theorem comparison {p' : Template} {ys : List Nat} {args' : List Raw} {y : Raw}
    (perm : args.Perm (variables bs.length 0)) (perm' : args'.Perm (variables bs.length 0))
    (shape : pattern args p = pattern args' p')
    (left : p.fill (slots bs) js = some x) (right : p'.fill (slots bs) ys = some y) :
    instantiate args.reverse 0 x = instantiate args'.reverse 0 y ↔
      addresses (labels bs args) js = addresses (labels bs args') ys := by
  have actual := renamed perm left
  rw [shape] at actual
  exact same_iff actual (renamed perm' right)

#print axioms renamed
#print axioms comparison

private theorem vars_unique (n : Nat) : (variables n 0).Nodup := by
  unfold variables
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  simpa using List.nodup_iff_pairwise_ne.mp ((List.reverse_perm _).nodup_iff.mpr
    (List.nodup_range (n:=n)))

private theorem indexed {i : Nat} (perm : args.Perm (variables n 0)) (lt : i < n) :
    args.reverse[i]? = some (.var (image args.reverse i)) := by
  have bound : i < args.reverse.length := by
    simpa [perm.length_eq,variables] using lt
  have eq := image_var perm i
  simp [instantiate,Eliminators.read,List.getElem?_eq_getElem bound] at eq ⊢
  exact eq

theorem labels_distinct (perm : args.Perm (variables bs.length 0)) :
    (labels bs args).Nodup := by
  rw [labels,List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_iff_getElem]
  intro i j hi hj lt eq
  have nd := ((List.reverse_perm args).trans perm).nodup_iff.mpr (vars_unique _)
  have bi := slot_bound (List.getElem_mem hi)
  have bj := slot_bound (List.getElem_mem hj)
  have left := indexed perm bi
  have right := indexed perm bj
  rw [eq] at left
  have same := List.getElem?_inj (List.getElem?_eq_some_iff.mp left).choose nd (left.trans right.symm)
  exact (List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp (slots_distinct bs))
    i j hi hj lt) same

#print axioms labels_distinct
end No.OpenLaw.Template

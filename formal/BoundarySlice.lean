import SourceComponents
import BoundaryChoice

/- A boundary fixes a source coordinate. Keep every original argument,
   including hidden arguments, at its old address. All free aliases of
   the chosen coordinate become constants in the specialized factors. -/
namespace No.AnswerSupport.Components
open SignedText

private def pin (o : Nat) (z : Int) (p : Arg) : Arg :=
  if p.origin == o && p.value.isNone then {p with value := some z} else p

private def replace (q : Query) (o : Nat) (z : Int) : Operand → Operand
  | .arg i n => if origin q i == some o then .lit z n else .arg i n
  | .lit v n => .lit v n
  | .bin op n l r => .bin op n (replace q o z l) (replace q o z r)
  | .widen x => .widen (replace q o z x)

private def factor (q : Query) (o : Nat) (z : Int) (t : Atom) : Atom :=
  {t with lhs := replace q o z t.lhs, rhs := replace q o z t.rhs}

private def fixOrigin (q : Query) (o : Nat) (z : Int) : Query :=
  {q with args := q.args.map (pin o z), atoms := q.atoms.map (factor q o z)}

def specialize (q : Query) (i : Nat) (z : Int) : Query :=
  match origin q i with
  | none => q
  | some o => fixOrigin q o z

@[simp] theorem specialize_size (q i z) : (specialize q i z).args.size = q.args.size := by
  unfold specialize
  split <;> simp [fixOrigin]

-- Source ordinals survive even for coordinates removed from incidence.
@[simp] theorem specialize_sourceIndex (q i z j) :
    sourceIndex (specialize q i z) j = sourceIndex q j := by
  unfold specialize
  split
  · rfl
  · rename_i o _
    have same : Arg.origin ∘ pin o z = Arg.origin := by
      funext p
      simp only [Function.comp_apply,pin]
      split <;> rfl
    simp [sourceIndex,fixOrigin,Option.map_map,same]

private theorem open_slot {q i o} (hit : origin q i = some o) :
    ∃ p : Arg, q.args[i]? = some p ∧ p.origin = o ∧ p.value = none := by
  obtain ⟨p,slot,eq⟩ := Option.bind_eq_some_iff.mp hit
  change (if p.value.isSome then none else some p.origin) = some o at eq
  exact ⟨p,slot,by cases h : p.value <;> simp_all⟩

private theorem bound_at {args : Array Arg} {a : Array Int} {i : Nat} {p : Arg}
    (len : args.size = a.size) (bound : Bindings args a) (hit : args[i]? = some p) :
    a[p.origin]? = a[i]? ∧ (p.value = none ∨ p.value = a[i]?) := by
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
  have hi : i < a.size := len ▸ lt
  have mem : (args[i],a[i]) ∈ args.zip a :=
    Array.mem_of_getElem (i:=i) (h:= by simp; omega) Array.getElem_zip
  rw [Array.getElem?_eq_getElem hi]
  exact (bound _ mem).2

private theorem bindings_iff {q i o z a} (hit : origin q i = some o) (len : q.args.size = a.size) :
    Bindings (q.args.map (pin o z)) a ↔ Bindings q.args a ∧ a[i]? = some z := by
  obtain ⟨p,slot,src,clear⟩ := open_slot hit
  have zip : (q.args.map (pin o z)).zip a =
      (q.args.zip a).map (fun t => (pin o z t.1,t.2)) := by
    apply Array.ext (by simp)
    intro j _ _
    simp
  constructor
  · intro bound
    have atPin := bound_at (a:=a) (args:=q.args.map (pin o z)) (p:=pin o z p) (i:=i)
      (by simpa using len) bound (by simp [slot])
    refine ⟨?_,by symm; simpa [pin,src,clear] using atPin.2⟩
    simp only [Bindings,zip,Array.forall_mem_map] at bound
    intro t mem
    have h := bound t mem
    by_cases selected : t.1.origin = o ∧ t.1.value = none
    · simp [pin,selected.1,selected.2] at h ⊢
      exact ⟨h.1,h.2.1⟩
    · simpa [pin,selected] using h
  · rintro ⟨bound,fixed⟩
    have atOrigin : a[o]? = some z := by
      rw [← src,(bound_at len bound slot).1,fixed]
    simp only [Bindings,zip,Array.forall_mem_map]
    intro t mem
    have h := bound t mem
    by_cases selected : t.1.origin = o ∧ t.1.value = none
    · simp [pin,selected.1,selected.2,atOrigin] at h ⊢
      exact h
    · simpa [pin,selected] using h

private theorem values {q i o z} {a : Array Int}
    (hit : origin q i = some o) (len : q.args.size = a.size)
    (bound : Bindings q.args a) (chosen : a[i]? = some z) {j} (read : origin q j = some o) :
    a[j]? = some z := by
  obtain ⟨p,slot,src,_⟩ := open_slot hit
  obtain ⟨r,pos,key,_⟩ := open_slot read
  rw [← (bound_at len bound pos).1,key,← src,(bound_at len bound slot).1,chosen]

private theorem factor_iff {q o z} {a : Array Int}
    (same : ∀ {j}, origin q j = some o → a[j]? = some z) (t : Atom) :
    (factor q o z t).holds a ↔ t.holds a := by
  have run (x : Operand) : (replace q o z x).run a = x.run a := by
    induction x with
    | arg j n =>
      by_cases h : origin q j = some o
      · simp [replace,h,Operand.run,same h]
      · simp [replace,h]
    | lit => rfl
    | widen _ ih => exact ih
    | bin _ _ _ _ l r => simp only [replace,Operand.run,l,r]
  simp only [factor,Atom.holds,Atom.left,Atom.right,← Operand.run_eq,run]

theorem specialize_iff {q i o z a} (hit : origin q i = some o) :
    Statement (specialize q i z) a ↔ Statement q a ∧ a[i]? = some z := by
  have sz : (specialize q i z).args.size = q.args.size := specialize_size _ _ _
  rw [specialize,hit] at sz ⊢
  change Statement (fixOrigin q o z) a ↔ _
  constructor
  · intro ok
    have len : q.args.size = a.size := sz.symm.trans ok.1
    obtain ⟨bound,atSlot⟩ := (bindings_iff hit len).mp ok.2.1
    refine ⟨⟨len,bound,?_⟩,atSlot⟩
    intro t mem
    exact (factor_iff (values hit len bound atSlot) t).mp
      (ok.2.2 _ (Array.mem_map_of_mem mem))
  · rintro ⟨ok,atSlot⟩
    refine ⟨sz.trans ok.1,(bindings_iff hit ok.1).mpr ⟨ok.2.1,atSlot⟩,?_⟩
    change ∀ t ∈ q.atoms.map (factor q o z), t.holds a
    rw [Array.forall_mem_map]
    exact fun t mem => (factor_iff (values hit ok.1 ok.2.1 atSlot) t).mpr (ok.2.2 t mem)

theorem specialize_ok {q a i z} (stmt : Statement q a) (value : a[i]?.getD 0 = z) :
    Statement (specialize q i z) a := by
  cases h : origin q i with
  | none => simpa [specialize,h] using stmt
  | some o =>
    obtain ⟨p,slot,_⟩ := open_slot h
    have valid := (Array.getElem?_eq_some_iff.mp slot).choose
    have inside : i < a.size := stmt.1 ▸ valid
    simp only [Array.getElem?_eq_getElem inside,Option.getD_some] at value ⊢
    exact (specialize_iff h).mpr ⟨stmt,(Array.getElem?_eq_getElem inside).trans (congrArg some value)⟩

-- The flag identifying a free original coordinate does not retain the
-- literal chosen for it. Other origins remain at their old addresses.
private theorem origin_fixed (q o z j) : origin (fixOrigin q o z) j =
    (origin q j).filter (· != o) := by
  let f (a : Arg) := if a.value.isSome then none else some a.origin
  change ((q.args.map (pin o z))[j]?.bind f) = (q.args[j]?.bind f).filter _
  rw [Array.getElem?_map]
  cases slot : q.args[j]? with
  | none => rfl
  | some p =>
    cases v : p.value <;> by_cases h : p.origin = o <;> simp [pin,f,v,h,Option.filter]

theorem specialize_origin (q i z j) : origin (specialize q i z) j =
    (origin q j).filter (fun x => some x != origin q i) := by
  unfold specialize
  cases h : origin q i with
  | none => cases origin q j <;> simp [Option.filter]
  | some o =>
    rw [origin_fixed]
    cases origin q j with
    | none => rfl
    | some p => by_cases eq : p = o <;> simp [eq,Option.filter]

-- Filtering origin occurrences preserves repetitions and order. A
-- widening is transparent, regardless of its child's arithmetic.
private theorem replace_ports (q o z x) :
    (reads (replace q o z x).erase).filterMap (origin (fixOrigin q o z)) =
    (reads x.erase).filterMap (origin (fixOrigin q o z)) := by
  induction x with
  | arg j n =>
    by_cases h : origin q j = some o
    · simp [replace,h,Operand.erase,reads,origin_fixed]
    · simp [replace,h]
  | lit => rfl
  | widen _ ih => exact ih
  | bin _ _ _ _ l r => simp only [replace,Operand.erase,reads,List.filterMap_append,l,r]

theorem specialize_ports (q i z) :
    (specialize q i z).atoms.map (ports (specialize q i z)) =
      q.atoms.map (fun t => (ports q t).filter (fun x => some x != origin q i)) := by
  have base (t : Atom) : ports (specialize q i z) t =
      (ports q t).filter (fun x => some x != origin q i) := by
    rw [ports_eq,ports_eq,List.filter_filterMap]
    exact congrArg (fun f => (reads t.left ++ reads t.right).filterMap f)
      (funext (specialize_origin q i z))
  rw [← funext base]
  unfold specialize
  cases origin q i with
  | none => rfl
  | some o =>
    change (q.atoms.map (factor q o z)).map (ports (fixOrigin q o z)) = _
    rw [Array.map_map]
    congr 1
    funext t
    simp only [Function.comp_apply,ports_eq,factor,Atom.left,Atom.right,
      List.filterMap_append,replace_ports]

theorem specialize_partition (q i z) :
    partition (specialize q i z) = partition (specialize q i 0) := by
  apply partition_congr (by simp) (fun j => by simp only [specialize_origin])
  rw [specialize_ports,specialize_ports]

#print axioms specialize_sourceIndex
#print axioms specialize_iff
#print axioms specialize_ok
#print axioms specialize_origin
#print axioms specialize_ports
#print axioms specialize_partition

end No.AnswerSupport.Components

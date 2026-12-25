import DataSignature
import Positivity

/- As the signature reader installs each block, record the actual
   object slots and the global references in its open constructor types.
   The following block cannot define a family mentioned by those types. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)

abbrev Objects := List (String × Form)

structure Installed (os : Objects) (d : DataBlock) : Prop where
  caseAt : os[d.caseSlot]? = some (d.name ++ "_case",d.caseType)
  ctorAt : ∀ {i : Nat} {c}, d.ctors[i]? = some c → os[d.first+i]? = some c

private theorem Installed.extend {os d} (ok : Installed os d) (more : Objects) :
    Installed (os ++ more) d := by
  have keep {i : Nat} {x} (h : os[i]? = some x) : (os ++ more)[i]? = some x := by
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
  exact ⟨keep ok.caseAt,fun h => keep (ok.ctorAt h)⟩

private def mentioned (d : DataBlock) : List Nat :=
  d.family.id :: d.ctors.flatMap (fun c =>
    (refs 0 c.2.dataRaw).filterMap (fun | .global i => some i | _ => none))

def Before (older newer : DataBlock) : Prop :=
  older.caseSlot < newer.first ∧ newer.family.id ∉ mentioned older

structure History (os : Objects) (ds : List DataBlock) : Prop where
  slots : ∀ d ∈ ds, Installed os d
  order : ds.Pairwise Before

-- The two lists grow at the head while parsing. The signature and its
-- proofs of registration use source order.
structure Registry where
  objects : Objects
  blocks : List DataBlock
  seen : Std.HashSet Nat
  history : History objects.reverse blocks.reverse
  recorded : ∀ d ∈ blocks.reverse, ∀ j ∈ mentioned d, j ∈ seen

def Registry.empty : Registry :=
  ⟨[],[],∅,⟨by simp,by simp⟩,by simp⟩

def Registry.declare (r : Registry) (name : String) (a : Form) : Registry where
  objects := (name,a) :: r.objects
  blocks := r.blocks
  seen := r.seen
  history := by
    rw [List.reverse_cons]
    exact ⟨fun d mem => (r.history.slots d mem).extend _,r.history.order⟩
  recorded := r.recorded

def Registry.install (r : Registry) (block : DataBlock) : Option Registry :=
  let d := { block with first := r.objects.length }
  if fresh : d.family.id ∉ r.seen then
    some {
      objects := (d.name ++ "_case",d.caseType) :: (d.ctors.reverse ++ r.objects)
      blocks := d :: r.blocks
      seen := r.seen.insertMany (mentioned d)
      history := by
        simp only [List.reverse_cons,List.reverse_append,List.reverse_reverse,List.append_assoc]
        constructor
        · intro b mem
          rcases List.mem_append.mp mem with old | new
          · exact (r.history.slots b old).extend _
          obtain rfl := List.mem_singleton.mp new
          constructor
          · rw [List.getElem?_append_right (by simp [DataBlock.caseSlot,d]),List.length_reverse]
            simp [DataBlock.caseSlot,d]
          · intro i c hit
            rw [List.getElem?_append_right (by simp [d]),List.length_reverse]
            rw [List.getElem?_append_left (by simpa [d] using (List.getElem?_eq_some_iff.mp hit).choose)]
            simpa [d] using hit
        · refine List.pairwise_append.mpr ⟨r.history.order,by simp,?_⟩
          rintro b old c new
          obtain rfl := List.mem_singleton.mp new
          have bound := (List.getElem?_eq_some_iff.mp (r.history.slots b old).caseAt).choose
          exact ⟨by simpa [d] using bound,fun hit => fresh (r.recorded b old _ hit)⟩
      recorded := by
        rw [List.reverse_cons]
        intro b mem i hit
        apply Std.HashSet.mem_insertMany_list.mpr
        rcases List.mem_append.mp mem with old | new
        · exact .inl (r.recorded b old _ hit)
        · obtain rfl := List.mem_singleton.mp new
          exact .inr (List.contains_iff.mpr hit)
    }
  else none

-- The rank only needs to witness inequalities. Older type heads are at
-- zero. Object keys follow their slots. The current family comes after
-- the preceding cases, before any case for its own block is installed.
def installed (blocks : List DataBlock) : Prefix where
  rank i := if i%3 = 2 then i/3+1 else 0
  body _ := none
  elim i := (blocks.find? (fun b => objectKey b.caseSlot == i)).map
    (fun b => (b.family,.simple))

def prior (earlier : List DataBlock) (current : DataBlock) : Prefix :=
  let p := installed earlier
  { p with rank := fun i => if i = current.family.id then current.first+1 else p.rank i }

private theorem order_before {earlier d later os}
    (hist : History os (earlier ++ d::later)) {b} (old : b ∈ earlier) :
    Before b d :=
  (List.pairwise_append.mp hist.order).2.2 b old d (by simp)

private theorem slot_unique {ds : List DataBlock} (order : ds.Pairwise Before) {x y}
    (a : x ∈ ds) (b : y ∈ ds) (same : x.caseSlot = y.caseSlot) : x = y := by
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    obtain ⟨first,more⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp a with rfl | hx <;> rcases List.mem_cons.mp b with rfl | hy
    · rfl
    · have := (first y hy).1
      unfold DataBlock.caseSlot at *
      omega
    · have := (first x hx).1
      unfold DataBlock.caseSlot at *
      omega
    · exact ih more hx hy

theorem case_entry {earlier} (order : List.Pairwise Before earlier)
    {b} (old : b ∈ earlier) :
    earlier.find? (fun d => objectKey d.caseSlot == objectKey b.caseSlot) = some b := by
  let which := fun a : DataBlock => objectKey a.caseSlot == objectKey b.caseSlot
  have found : (earlier.find? which).isSome := List.find?_isSome.mpr ⟨b,old,by simp [which]⟩
  obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp found
  have key : x.caseSlot = b.caseSlot := by
    have same := List.find?_some hit
    simp [which,objectKey] at same
    omega
  obtain rfl := slot_unique order (List.mem_of_find?_eq_some hit) old key
  exact hit

theorem case_present {earlier} (order : List.Pairwise Before earlier)
    {b} (old : b ∈ earlier) :
    (installed earlier).elim (objectKey b.caseSlot) = some (b.family,.simple) :=
  congrArg (Option.map (fun b : DataBlock => (b.family,Rule.simple))) (case_entry order old)

theorem History.prior_case {earlier d later os}
    (hist : History os (earlier ++ d::later)) {b} (old : b ∈ earlier) :
    (prior earlier d).elim (objectKey b.caseSlot) = some (b.family,.simple) :=
  case_present (List.pairwise_append.mp hist.order).1 old

theorem History.ordered {earlier d later os}
    (hist : History os (earlier ++ d::later)) : Ordered (prior earlier d) d.family.id := by
  constructor
  · intro i t none
    contradiction
  · intro i family m installed
    obtain ⟨b,hit,pair⟩ := Option.map_eq_some_iff.mp installed
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    have op : objectKey b.caseSlot = i := by simpa using List.find?_some hit
    obtain ⟨lt,fresh⟩ := order_before hist (List.mem_of_find?_eq_some hit)
    have old : (prior earlier d).rank i = b.caseSlot+1 := by
      rw [← op]
      simp [prior,EventText.installed,Ne.symm (d.not_object b.caseSlot)]
      unfold objectKey
      split <;> omega
    refine ⟨by rw [old]; simp [prior,lt],?_⟩
    intro c member
    refine ⟨?_,b.checkedCase.2.2.1 c member⟩
    intro j ref
    rw [old]
    obtain ⟨⟨ty,k⟩,slot,rfl⟩ := List.mem_map.mp member
    have inList : ty ∈ b.ctors.map Prod.snd := by
      have mem := List.mem_map_of_mem (f:=Prod.fst) slot
      rwa [List.zipIdx_map_fst] at mem
    obtain ⟨x,bound,rfl⟩ := List.mem_map.mp inList
    change Ref.global j ∈ refs 0 x.2.dataRaw at ref
    have neq : j ≠ d.family.id := by
      rintro rfl
      apply fresh
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨x,bound,List.mem_filterMap.mpr ⟨_,ref,rfl⟩⟩)
    have kind : j%3 ≠ 2 := by
      intro tag
      have e : j = objectKey (j/3) := by unfold objectKey; omega
      exact x.2.not_object (j/3) 0 (e ▸ ref)
    simp [prior,EventText.installed,neq,kind]
  · intro _ _ uninstalled
    contradiction

theorem History.forward {earlier d later os k b} {i : Nat} {name : String} {ty : Form}
    (hist : History os (earlier ++ d::later))
    (ctor : d.ctors[i]? = some (name,ty))
    (kindStep : Forward (prior earlier d) d.family.kind k)
    (ctorStep : Forward (prior earlier d) ty.dataRaw b) :
    clean d.family.id 0 k = true ∧ (telescope k).2 = .universe ∧
    ctorOK d.family.id (telescope k).1.length b = true ∧
      roles d.family.id b = roles d.family.id ty.dataRaw := by
  have mem := List.mem_of_getElem? (d.constructorAt ctor).1
  exact Forward.declaration hist.ordered kindStep ctorStep d.kind.1 d.kind.2
    (d.checkedCase.2.2.1 _ mem)

#print axioms History.ordered
#print axioms History.prior_case
#print axioms History.forward
end No.EventText

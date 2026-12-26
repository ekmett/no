import PathTape

/- The depth bound for positive reachability counts the first step
   separately. Shortening only its tail preserves a nonempty return
   even when the start and target coincide. -/
namespace No.PathTape
set_option autoImplicit false
open UnitFlow (Edge)

variable {rows : List Edge} {s t n u : Nat} {xs vs : List Nat}

-- Record every visited vertex, including the terminal one.
private inductive Simple (rows : List Edge) : Nat → List Nat → Nat → List Nat → Prop where
  | nil {s} : Simple rows s [] s [s]
  | cons {e : Edge} {xs t vs} : e ∈ rows → e.src ∉ vs → Simple rows e.dst xs t vs →
      Simple rows e.src (e.label :: xs) t (e.src :: vs)

private theorem Simple.suffix (p : Simple rows s xs t vs) (hit : u ∈ vs) :
    ∃ ys ws, ys.Sublist xs ∧ Simple rows u ys t ws := by
  induction p with
  | nil =>
    cases List.mem_singleton.mp hit
    exact ⟨[],_,.refl _,.nil⟩
  | cons edge fresh tail ih =>
    rcases List.mem_cons.mp hit with rfl | later
    · exact ⟨_,_,.refl _,.cons edge fresh tail⟩
    obtain ⟨_,_,keep,path⟩ := ih later
    exact ⟨_,_,keep.cons _,path⟩

private theorem simplifyPath (p : Path rows s xs t) :
    ∃ ys ws, ys.Sublist xs ∧ Simple rows s ys t ws := by
  induction p with
  | nil => exact ⟨[],_,.refl _,.nil⟩
  | @cons e _ _ edge _ ih =>
    obtain ⟨_,vertices,keep,tail⟩ := ih
    by_cases again : e.src ∈ vertices
    · obtain ⟨_,_,suffix,path⟩ := tail.suffix again
      exact ⟨_,_,(suffix.trans keep).cons _,path⟩
    exact ⟨_,_,keep.cons₂ _,.cons edge again tail⟩

private theorem Simple.sound (p : Simple rows s xs t vs)
    (bounds : ∀ e ∈ rows, e.dst < n) (start : s < n) :
    Path rows s xs t ∧ vs ⊆ List.range n := by
  induction p with
  | nil => exact ⟨.nil,by simpa using start⟩
  | cons edge _ _ ih =>
    obtain ⟨path,inside⟩ := ih (bounds _ edge)
    exact ⟨.cons edge path,List.cons_subset.mpr ⟨List.mem_range.mpr start,inside⟩⟩

private theorem Simple.bound (p : Simple rows s xs t vs) {pool : List Nat} (inside : vs ⊆ pool) :
    xs.length < pool.length := by
  induction p generalizing pool with
  | nil => exact List.length_pos_of_mem (inside List.mem_cons_self)
  | @cons e _ _ _ _ fresh _ ih =>
    obtain ⟨first,rest⟩ := List.cons_subset.mp inside
    have h := ih (pool := pool.erase e.src) fun v hit =>
      (List.mem_erase_of_ne (by rintro rfl; exact fresh hit : v ≠ e.src)).mpr (rest hit)
    rw [List.length_erase_of_mem first] at h
    simp only [List.length_cons]
    omega

-- This also covers nondeterministic graphs, repeated labels and loops.
theorem Path.shorten (p : Path rows s xs t) (positive : xs ≠ [])
    (bounds : ∀ e ∈ rows, e.dst < n) :
    ∃ ys, ys.Sublist xs ∧ Path rows s ys t ∧ ys ≠ [] ∧ ys.length ≤ n ∧ ys.head? = xs.head? := by
  cases p with
  | nil => contradiction
  | cons edge tail =>
    obtain ⟨ys,_,keep,simple⟩ := simplifyPath tail
    obtain ⟨path,inside⟩ := simple.sound bounds (bounds _ edge)
    have bound := simple.bound inside
    rw [List.length_range] at bound
    exact ⟨_,keep.cons₂ _,.cons edge path,by simp,bound,rfl⟩

#print axioms Path.shorten

variable {b : Block} {pre post : List Nat} {width : Nat}

-- Public literals can surround the block. No other gates constrain
-- this plan, so the block's checked filling suffices for the whole.
def framed (width : Nat) (pre : List Nat) (b : Block) (post : List Nat) : Record.Plan :=
  ⟨width,pre.map some ++ b.slots ++ post.map some,b.gates⟩

-- The surrounding literals leave both the gate addresses and the
-- checked interval of binary values unchanged.
private theorem frame_ok {full body : List Nat}
    (bits : 0 < width) (fit : ∀ x ∈ pre ++ post, x < 2^width)
    (room : ∀ g ∈ b.gates, ∀ j ∈ g.reads, j < pre.length + b.slots.length)
    (binding : Record.Binds b.slots full body) (small : ∀ x ∈ body, x ≤ 1)
    (accepted : Accept b.gates (Record.values (pre ++ body ++ post))) :
    Record.prepare (framed width pre b post) full = some (pre ++ body ++ post) ∧
      Record.check (framed width pre b post) full = true := by
  have layout : Record.Binds (framed width pre b post).slots full (pre ++ body ++ post) := by
    simpa [framed] using PermutationTape.bind_append
      (PermutationTape.bind_append (PermutationTape.public_bind pre) binding)
      (PermutationTape.public_bind post)
  have ok : Record.InRange (framed width pre b post) (pre ++ body ++ post) := by
    obtain ⟨left,right⟩ := List.forall_mem_append.mp fit
    refine ⟨List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨left,?_⟩,right⟩,?_⟩
    · exact fun x h => Nat.lt_of_le_of_lt (small x h) (Nat.one_lt_two_pow (Nat.ne_of_gt bits))
    · intro g mem j hit
      rw [List.length_append,List.length_append,binding.width]
      exact Nat.lt_of_lt_of_le (room g mem j hit) (Nat.le_add_right ..)
  exact ⟨Record.prepare_iff.mpr ⟨layout,ok⟩,Record.check_iff.mpr ⟨_,layout,ok,accepted⟩⟩

private theorem frame_fixed {full cells : List Nat}
    (binding : Record.Binds (framed width pre b post).slots full cells) :
    ∀ j k, b.slots[j]? = some (some k) → Record.values cells (pre.length+j) = k := by
  intro j k hit
  apply binding.literal
  simp only [framed,List.append_assoc]
  rw [List.getElem?_append_right (by simp),List.length_map,Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
  exact hit

theorem reachable (built : build n s t rows pre.length = some b)
    (bits : 0 < width) (fit : ∀ x ∈ pre ++ post, x < 2^width)
    (p : Path rows s xs t) (positive : xs ≠ []) :
    ∃ ys full cells, ys.Sublist xs ∧ Path rows s ys t ∧ ys ≠ [] ∧ ys.length ≤ n ∧
      b.inputs ys = some full ∧ Record.prepare (framed width pre b post) full = some cells ∧
      Record.check (framed width pre b post) full = true ∧ b.choices (Record.values cells) = ys := by
  obtain ⟨ys,keep,path,ne,short,_⟩ := p.shorten positive (built_bounds built)
  obtain ⟨full,body,encoded,binding,small,run⟩ := complete_bits built path ne short
  obtain ⟨accepted,decoded⟩ := run _ (PermutationTape.stored pre body post)
  obtain ⟨ready,ok⟩ := frame_ok bits fit (addresses built) binding small accepted
  exact ⟨ys,full,_,keep,path,ne,short,encoded,ready,ok,decoded⟩

-- Existence is preserved in both directions. An overlong input may
-- require a different sequence of actions to fit the same plan.
theorem reachable_iff (built : build n s t rows pre.length = some b)
    (bits : 0 < width) (fit : ∀ x ∈ pre ++ post, x < 2^width) :
    (∃ full, Record.check (framed width pre b post) full = true) ↔
      ∃ xs, Path rows s xs t ∧ xs ≠ [] := by
  constructor
  · rintro ⟨full,checked⟩
    obtain ⟨cells,binding,_,accepted⟩ := Record.check_iff.mp checked
    obtain ⟨path,ne,_⟩ := sound built (frame_fixed binding) accepted
    exact ⟨_,path,ne⟩
  · rintro ⟨xs,p,ne⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,checked,_⟩ := reachable built bits fit p ne
    exact ⟨_,checked⟩

#print axioms reachable
#print axioms reachable_iff

variable {form : FormBlock}

-- A nonempty sublist of a singleton is still a singleton. Thus loop
-- removal preserves eligibility for either requested function form.
theorem reachableForm (built : buildForm n s t rows pre.length = some form)
    (bits : 0 < width) (fit : ∀ x ∈ pre ++ post, x < 2^width)
    (p : Path rows s xs t) (positive : xs ≠ [])
    (short : Bool) (allowed : short = true → xs.length = 1) :
    ∃ ys full cells, ys.Sublist xs ∧ Path rows s ys t ∧ ys ≠ [] ∧ ys.length ≤ n ∧
      form.formInputs short ys = some full ∧
      Record.prepare (framed width pre form.toBlock post) full = some cells ∧
      Record.check (framed width pre form.toBlock post) full = true ∧
      form.choices (Record.values cells) = ys ∧ form.short (Record.values cells) = short := by
  obtain ⟨ys,keep,path,ne,len,_⟩ := p.shorten positive (built_boundsForm built)
  have one (h : short = true) : ys.length = 1 := by
    have small := keep.length_le
    have size := allowed h
    have := List.length_pos_iff.mpr ne
    omega
  obtain ⟨full,body,encoded,binding,small,run⟩ := completeForm_bits built path ne len short one
  obtain ⟨accepted,decoded,shape⟩ := run _ (PermutationTape.stored pre body post)
  obtain ⟨ready,ok⟩ := frame_ok (b:=form.toBlock) bits fit (addressesForm built) binding small accepted
  exact ⟨ys,full,_,keep,path,ne,len,encoded,ready,ok,decoded,shape⟩

theorem reachableForm_iff (built : buildForm n s t rows pre.length = some form)
    (bits : 0 < width) (fit : ∀ x ∈ pre ++ post, x < 2^width) (short : Bool) :
    (∃ full cells, Record.prepare (framed width pre form.toBlock post) full = some cells ∧
      Record.check (framed width pre form.toBlock post) full = true ∧
      form.short (Record.values cells) = short) ↔
    ∃ xs, Path rows s xs t ∧ xs ≠ [] ∧ (short = true → xs.length = 1) := by
  constructor
  · rintro ⟨full,cells,ready,checked,rfl⟩
    have binding := (Record.prepare_iff.mp ready).1
    obtain ⟨_,other,_,accepted⟩ := Record.check_iff.mp checked
    obtain rfl := binding.unique other
    obtain ⟨path,ne,_,shape,_⟩ := soundForm built (frame_fixed binding) accepted
    exact ⟨_,path,ne,shape⟩
  · rintro ⟨xs,p,ne,shape⟩
    obtain ⟨_,_,_,_,_,_,_,_,ready,ok,_,read⟩ := reachableForm built bits fit p ne short shape
    exact ⟨_,_,ready,ok,read⟩

#print axioms reachableForm
#print axioms reachableForm_iff

-- On a directed n-cycle the first return needs every edge. Each
-- source has a single outgoing edge, labelled by its source index.
def cycle (n : Nat) : List Edge :=
  (List.range n).map fun j => ⟨j,j,if j+1 = n then 0 else j+1⟩

private theorem circuit (k : Nat) (size : s+k+1 = n) :
    Path (cycle n) s (List.range' s (k+1)) 0 := by
  induction k generalizing s with
  | zero =>
    have step : (⟨s,s,0⟩ : Edge) ∈ cycle n :=
      List.mem_map.mpr ⟨s,List.mem_range.mpr (by omega),by simp [size]⟩
    exact .cons step .nil
  | succ k ih =>
    have step : (⟨s,s,s+1⟩ : Edge) ∈ cycle n :=
      List.mem_map.mpr ⟨s,List.mem_range.mpr (by omega),by simp [show s+1 ≠ n by omega]⟩
    exact .cons step (ih (s:=s+1) (by omega))

private theorem nil_eq (p : Path rows s [] t) : s = t := by cases p; rfl

private theorem remaining (p : Path (cycle n) s xs t) (finish : t = 0) (positive : xs ≠ []) :
    n ≤ s + xs.length := by
  induction p with
  | nil => contradiction
  | @cons e xs t edge tail ih =>
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp edge
    simp only [List.length_cons]
    by_cases stop : j+1 = n
    · omega
    have more : xs ≠ [] := by
      intro empty
      subst xs
      have atZero := (nil_eq tail).trans finish
      simp [stop] at atZero
    have next := ih finish more
    simp only [if_neg stop] at next
    omega

theorem sharp (positive : 0 < n) :
    (∀ e ∈ cycle n, e.src < n ∧ e.dst < n) ∧ ((cycle n).map Edge.src).Nodup ∧
    Path (cycle n) 0 (List.range n) 0 ∧
    ∀ ys, Path (cycle n) 0 ys 0 → ys ≠ [] → n ≤ ys.length := by
  refine ⟨?_,?_,?_,fun _ p ne => by simpa using remaining p rfl ne⟩
  · intro e edge
    obtain ⟨j,member,rfl⟩ := List.mem_map.mp edge
    have := List.mem_range.mp member
    simp only
    split <;> omega
  · simp [cycle,Function.comp_def,List.nodup_range]
  · cases n with
    | zero => contradiction
    | succ k => rw [List.range_eq_range']; exact circuit k (by omega)

#print axioms sharp

-- A single lap attains the bound on a block between public literals.
-- The exact two-lap input exceeds the capacity of that same block.
#guard Id.run do
  let some b := build 3 0 0 (cycle 3) 2 | return false
  let some full := b.inputs [0,1,2] | return false
  let plan := framed 16 [17,42] b [9]
  let some cells := Record.prepare plan full | return false
  return Record.check plan full && b.choices (Record.values cells) == [0,1,2] &&
    (b.inputs []).isNone && (b.inputs [0,1,2,0,1,2]).isNone

end No.PathTape

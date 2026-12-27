import LFExactCover

/- A port contributes one row per alternative, even if the alternative
   reads no linear variables. The port column always remains present. -/
namespace No.LFRelative.ExactCover
set_option autoImplicit false

def matrix (ports : List (List (List Nat))) : List Row :=
  ports.zipIdx.flatMap fun (port,i) =>
    port.zipIdx.map fun (xs,j) => ⟨i,j,xs⟩

private def ordered (xs : List Row) :=
  xs.mergeSort fun a b => decide (a.port ≤ b.port)

def recover (xs : List Row) : List Nat := (ordered xs).map Row.choice

variable {ports : List (List (List Nat))} {xs : List Row} {n : Nat}

theorem mem_matrix {r : Row} : r ∈ matrix ports ↔
    ∃ p, ports[r.port]? = some p ∧ p[r.choice]? = some r.reads := by
  obtain ⟨i,j,rs⟩ := r
  simp [matrix,List.mem_flatMap,List.mem_map,List.mk_mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨p,_,hit,_,_,cell,rfl,rfl,rfl⟩
    exact ⟨p,hit,cell⟩
  · rintro ⟨p,hit,cell⟩
    exact ⟨p,_,hit,_,_,cell,rfl,rfl,rfl⟩

private theorem grouped (n : Nat) (xs : List Row) :
    (xs.flatMap (Row.cols n)).Perm
      (xs.flatMap Row.reads ++ (xs.map Row.port).map (n+·)) := by
  induction xs with
  | nil => exact .refl _
  | cons r xs ih =>
    simp only [List.flatMap_cons,Row.cols,List.cons_append,List.map_cons]
    exact ((ih.append_left r.reads).cons _).trans
      (by rw [← List.append_assoc]; exact List.perm_middle.symm)

private theorem separate
    (inside : ∀ p ∈ ports, ∀ rs ∈ p, ∀ i ∈ rs, i < n)
    (h : Covers n (List.range (n+ports.length)) (matrix ports) xs) :
    (xs.flatMap Row.reads).Perm (List.range n) ∧
      (xs.map Row.port).Perm (List.range ports.length) := by
  have all := (grouped n xs).symm.trans h.2
  rw [List.range_add] at all
  have low : ∀ i ∈ xs.flatMap Row.reads, i < n := by
    intro i hi
    obtain ⟨r,mem,hit⟩ := List.mem_flatMap.mp hi
    obtain ⟨p,atPort,atChoice⟩ := mem_matrix.mp (h.1 mem)
    exact inside p (List.mem_of_getElem? atPort) r.reads (List.mem_of_getElem? atChoice) i hit
  have keep (ys : List Nat) (room : ∀ i ∈ ys, i < n) :
      ys.filter (· < n) = ys := List.filter_eq_self.mpr (by simpa using room)
  have drop (ys : List Nat) : (ys.map (n+·)).filter (· < n) = [] := by
    simp [List.filter_eq_nil_iff]
  have left := all.filter (· < n)
  rw [List.filter_append,List.filter_append,keep _ low,keep (List.range n) (by simp),drop,drop,
    List.append_nil,List.append_nil] at left
  refine ⟨left,?_⟩
  have rest := (List.perm_append_left_iff _).mp ((left.symm.append_right _).trans all)
  simpa [List.map_map,Function.comp_def] using rest.map (· - n)

private theorem sorted_ports {k : Nat} (hit : (xs.map Row.port).Perm (List.range k)) :
    (ordered xs).map Row.port = List.range k := by
  apply List.Perm.eq_of_sorted (le:=(· ≤ ·)) (fun _ _ _ _ => Nat.le_antisymm)
    _ List.pairwise_le_range (((List.mergeSort_perm ..).map Row.port).trans hit)
  rw [List.pairwise_map]
  exact (List.sorted_mergeSort (le:=fun a b : Row => decide (a.port ≤ b.port))
    (by simp; intros; omega) (by simp; intros; omega) xs).imp (by simp)

-- A particular row in a cover keeps its own ordinal even when
-- another row of the same port has identical incidence columns.
theorem recover_at {r : Row}
    (inside : ∀ p ∈ ports, ∀ rs ∈ p, ∀ i ∈ rs, i < n)
    (h : Covers n (List.range (n+ports.length)) (matrix ports) xs)
    (mem : r ∈ xs) : (recover xs)[r.port]? = some r.choice := by
  have ord := sorted_ports (separate inside h).2
  have perm : (ordered xs).Perm xs := List.mergeSort_perm ..
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp (perm.mem_iff.mpr mem)
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have len : (ordered xs).length = ports.length := by
    simpa using congrArg List.length ord
  have atPort := congrArg (fun ys : List Nat => ys[i]?) ord
  simp only [List.getElem?_map,hit,Option.map_some,List.getElem?_range (by omega : i < ports.length),
    Option.some.injEq] at atPort
  simp [recover,atPort,hit]

-- Restore the original caller order even if search chose another
-- column first. Every selected row retains its own alternative index.
private theorem read_ordered (length : xs.length = ports.length)
    (live : ∀ (i : Nat) (r : Row), xs[i]? = some r →
      ∃ p, ports[i]? = some p ∧ p[r.choice]? = some r.reads) :
    Select.selected ports (xs.map Row.choice) = some (xs.map Row.reads) := by
  induction ports generalizing xs with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp length
    rfl
  | cons p ports ih =>
    cases xs with
    | nil => contradiction
    | cons r xs =>
      obtain ⟨_,eq,cell⟩ := live 0 r rfl
      cases Option.some.inj eq
      have rest := ih (Nat.succ.inj length) (fun i => live (i+1))
      simp [Select.selected,cell,rest]

theorem recover_ok
    (inside : ∀ p ∈ ports, ∀ rs ∈ p, ∀ i ∈ rs, i < n)
    (h : Covers n (List.range (n+ports.length)) (matrix ports) xs) :
    ∃ rs, Select.selected ports (recover xs) = some rs ∧ rs.flatten.Perm (List.range n) := by
  obtain ⟨used,full⟩ := separate inside h
  have ord := sorted_ports full
  have perm : (ordered xs).Perm xs := List.mergeSort_perm ..
  have len : (ordered xs).length = ports.length := by
    simpa using congrArg List.length ord
  refine ⟨_,read_ordered len ?_,?_⟩
  · intro i r hit
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    have atPort := congrArg (fun ys : List Nat => ys[i]?) ord
    simp only [List.getElem?_map,hit,Option.map_some,List.getElem?_range (by omega : i < ports.length),
      Option.some.injEq] at atPort
    rw [← atPort]
    exact mem_matrix.mp (h.1 (perm.subset (List.mem_of_getElem? hit)))
  · rw [← List.flatMap_def]
    exact (perm.flatMap_right Row.reads).trans used

variable {js : List Nat} {rs : List (List Nat)}

def pack (js : List Nat) (rs : List (List Nat)) (k := 0) : List Row :=
  (js.zip rs).zipIdx k |>.map fun ((j,reads),i) => ⟨i,j,reads⟩

-- Keep original port and choice ordinals, even for repeated read lists.
private theorem realize (sel : Select.selected ports js = some rs) (k : Nat) :
    let ys := pack js rs k
    ys.map Row.port = List.range' k ports.length ∧
      ys.map Row.choice = js ∧ ys.map Row.reads = rs ∧
      ∀ r ∈ ys, ∃ (i : Nat) (p : List (List Nat)),
        r.port = k+i ∧ ports[i]? = some p ∧ p[r.choice]? = some r.reads := by
  induction ports generalizing js rs k with
  | nil =>
    cases js <;> cases sel
    exact ⟨rfl,rfl,rfl,by simp [pack]⟩
  | cons port ports ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      simp only [Select.selected,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at sel
      obtain ⟨reads,cell,tail,rest,rfl⟩ := sel
      obtain ⟨num,ord,all,mem⟩ := ih rest (k+1)
      rw [show pack (j::js) (reads::tail) k = ⟨k,j,reads⟩ :: pack js tail (k+1) by
        simp [pack,List.zipIdx_cons]]
      refine ⟨?_,?_,?_,?_⟩
      · simp [List.range'_succ,num]
      · simp [ord]
      · simp [all]
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|hit
        · exact ⟨0,port,rfl,rfl,cell⟩
        obtain ⟨i,p,addr,lookup,choice⟩ := mem r hit
        exact ⟨i+1,p,by omega,lookup,choice⟩

theorem packed_cover (sel : Select.selected ports js = some rs)
    (used : rs.flatten.Perm (List.range n)) :
    Covers n (List.range (n+ports.length)) (matrix ports) (pack js rs) ∧
    recover (pack js rs) = js := by
  let ys := pack js rs
  obtain ⟨ord,indices,reads,mem⟩ := realize sel 0
  have order : ys.map Row.port = List.range ports.length := by
    simpa [List.range'_eq_map_range] using ord
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro r hit
    obtain ⟨i,p,addr,look,found⟩ := mem r hit
    rw [mem_matrix]
    exact ⟨p,by simpa [addr] using look,found⟩
  · apply (grouped n ys).trans
    rw [List.flatMap_def,reads,order,List.range_add]
    exact used.append_right _
  · have sorted : ys.Pairwise (fun a b => a.port ≤ b.port) :=
      List.pairwise_map.mp (show (ys.map Row.port).Pairwise (· ≤ ·) by
        rw [order]; exact List.pairwise_le_range)
    unfold recover ordered
    rw [List.mergeSort_of_sorted (by simpa using sorted)]
    exact indices

theorem realize_cover (sel : Select.selected ports js = some rs)
    (used : rs.flatten.Perm (List.range n)) :
    ∃ xs, Covers n (List.range (n+ports.length)) (matrix ports) xs ∧ recover xs = js :=
  ⟨_,packed_cover sel used⟩

theorem cover_of_valid (sel : Select.selected ports js = some rs)
    (used : rs.flatten.Perm (List.range n)) :
    ∃ xs, Covers n (List.range (n+ports.length)) (matrix ports) xs := by
  obtain ⟨xs,cover,_⟩ := realize_cover sel used
  exact ⟨xs,cover⟩

-- The range guard separates linear columns from port columns. Without
-- it a read at or above n could stand in for a missing operand.
theorem valid_iff {layout : Select.Layout} {p : Select.Pick}
    (inside : ∀ ps ∈ layout, ∀ port ∈ ps, ∀ rs ∈ port, ∀ x ∈ rs, x < n) :
    Select.Valid n layout p ↔
      ∃ ps xs, layout[p.branch]? = some ps ∧
        Covers n (List.range (n+ps.length)) (matrix ps) xs ∧ recover xs = p.choices := by
  constructor
  · rintro ⟨ps,rs,branch,sel,used⟩
    obtain ⟨xs,ok,eq⟩ := realize_cover sel used
    exact ⟨ps,xs,branch,ok,eq⟩
  · rintro ⟨ps,xs,branch,ok,eq⟩
    obtain ⟨rs,sel,used⟩ := recover_ok (inside ps (List.mem_of_getElem? branch)) ok
    exact ⟨ps,rs,branch,eq ▸ sel,used⟩

-- Preserve a non-first read-free choice when the search order differs
-- from the caller order.
#guard match matrix [[[],[]], [[0]], [[],[0]]] with
  | [_,left,middle,right,_] => recover [right,left,middle] == [1,0,0]
  | _ => false

#print axioms valid_iff
#print axioms matrix
#print axioms recover
#print axioms mem_matrix
#print axioms recover_ok
#print axioms packed_cover
#print axioms realize_cover
#print axioms cover_of_valid
end No.LFRelative.ExactCover

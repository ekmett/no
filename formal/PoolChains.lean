import WordPool

/- Hashes only choose candidate chains. The owning pool identifies
   escaped words and a rewind makes later references stale. -/
namespace No.WordPool

abbrev Hash := Magnitude → Nat
abbrev Heads := Nat → Option Nat

structure Store where
  values : Pool
  links : List (Option Nat)
  heads : Heads

def Store.empty : Store := ⟨#[],[],fun _ => none⟩

private def set (f : Heads) (k : Nat) (v : Option Nat) :=
  fun i => if i = k then v else f i

def Store.push (s : Store) (h : Hash) (e : Entry) : Store :=
  let k := h e.limbs
  ⟨s.values.push e,s.links ++ [s.heads k],set s.heads k (some s.values.size)⟩

def Entry.Valid (e : Entry) :=
  (AnswerKey.Digits.pooled e.limbs).Valid ∧ 0 < number e.limbs ∧
    (e.negative = true ∨ 2^256 - 2^64 ≤ number e.limbs)

-- History records only which entries were allocated and the link
-- installed on each push. Interning below establishes freshness.
inductive History (h : Hash) : Store → Prop
  | empty : History h .empty
  | push {s e} : History h s → e.Valid → e ∉ s.values → History h (s.push h e)

variable {s : Store} {h : Hash}

theorem History.shape (live : History h s) : s.links.length = s.values.size := by
  induction live <;> simp [Store.empty,Store.push, *]

private def walk (links : List (Option Nat)) : Option Nat → Nat → List Nat
  | _,0 => []
  | none,_+1 => []
  | some i,n+1 => i :: walk links (links[i]?).join n

def chain (s : Store) (k : Nat) := walk s.links (s.heads k) s.values.size

-- Appending more links cannot alter traversal from an older head.
-- A scan from the current head visits precisely the matching indices,
-- in strictly descending order, in at most the live number of cells.
private theorem reachable (live : History h s) (k : Nat) (tail fuel)
    (enough : s.values.size ≤ fuel) :
    let js := walk (s.links ++ tail) (s.heads k) fuel
    js.Pairwise (· > ·) ∧
    ∀ i, i ∈ js ↔ ∃ e, s.values[i]? = some e ∧ h e.limbs = k := by
  induction live generalizing tail fuel with
  | empty => cases fuel <;> simp [Store.empty,walk]
  | @push old e prior _ _ ih =>
    have count : old.values.size + 1 ≤ fuel := by simpa [Store.push] using enough
    cases fuel with
    | zero => contradiction
    | succ n =>
      have room : old.values.size ≤ n := Nat.le_of_succ_le_succ count
      simp only [Store.push,List.append_assoc,List.singleton_append,set]
      by_cases matchKey : k = h e.limbs
      · subst k
        have atTop : (old.links ++ old.heads (h e.limbs) :: tail)[old.values.size]? =
            some (old.heads (h e.limbs)) := by
          rw [← prior.shape]
          simp
        obtain ⟨desc,hit⟩ := ih (old.heads (h e.limbs)::tail) n room
        simp only [if_true,walk,atTop,Option.join_some,List.pairwise_cons,List.mem_cons]
        refine ⟨⟨?_,desc⟩,?_⟩
        · intro i hi
          obtain ⟨_,got,_⟩ := (hit i).mp hi
          exact (Array.getElem?_eq_some_iff.mp got).choose
        · intro i
          rw [hit,Array.getElem?_push]
          by_cases last : i = old.values.size
          · simp [last]
          · simp [last]
      · obtain ⟨desc,hit⟩ := ih (old.heads (h e.limbs)::tail) (n+1) (by omega)
        rw [if_neg matchKey]
        refine ⟨desc,?_⟩
        intro i
        rw [hit,Array.getElem?_push]
        by_cases last : i = old.values.size
        · simp [last,Ne.symm matchKey]
        · simp [last]

theorem History.chain_exact (live : History h s) (k) :
    (chain s k).Pairwise (· > ·) ∧
    ∀ i, i ∈ chain s k ↔ ∃ e, s.values[i]? = some e ∧ h e.limbs = k := by
  simpa [chain] using reachable live k [] _ (Nat.le_refl _)

private theorem intern_shape (live : History h s) (e : Entry) :
    let q := (intern s.values (chain s (h e.limbs)) e).2
    q = s.values ∨ q = s.values.push e ∧ e ∉ s.values := by
  unfold intern
  cases hit : (chain s (h e.limbs)).find? (fun i => decide (s.values[i]? = some e)) with
  | some => exact .inl rfl
  | none =>
    refine .inr ⟨rfl,fun mem => ?_⟩
    obtain ⟨i,atI⟩ := Array.mem_iff_getElem?.mp mem
    have visit := ((live.chain_exact _).2 i).mpr ⟨e,atI,rfl⟩
    exact List.find?_eq_none.mp hit i visit (by simpa using atI)

def Store.assign (s : Store) (h : Hash) (xs : Magnitude) (neg : Bool) : Word × Store :=
  let (w,q) := signed s.values (chain s (h xs)) xs neg
  if q.size = s.values.size then (w,s) else (w,s.push h ⟨neg,xs⟩)

theorem History.assign_ok (live : History h s) (room : s.values.size < radix)
    {xs : Magnitude} (trim : (AnswerKey.Digits.pooled xs).Valid) (neg) :
    let (w,t) := s.assign h xs neg
    History h t ∧ signed s.values (chain s (h xs)) xs neg = (w,t.values) ∧
      Stored s.values (w,t.values) xs neg := by
  have facts := signed_ok room trim neg (chain s (h xs))
  let e := Entry.mk neg xs
  have changed : let q := (signed s.values (chain s (h xs)) xs neg).2
                 q = s.values ∨ q = s.values.push e ∧ e ∉ s.values ∧ e.Valid := by
    by_cases empty : xs = []
    · simp [signed,empty]
    have pos : 0 < number xs := by
      have nonzero : 1 ≤ number xs := LimbOrder.lower (base:=AnswerKey.base) (i:=0)
        (by decide) trim (by simpa [List.length_pos_iff] using empty)
      exact nonzero
    rw [signed,if_neg (by simpa)]
    have usePool (ok : e.Valid) :=
      (intern_shape live e).imp_right (fun a => And.intro a.1 (And.intro a.2 ok))
    cases neg with
    | true => exact usePool ⟨trim,pos,.inl rfl⟩
    | false =>
      cases hit : inline xs with
      | some => exact .inl rfl
      | none =>
        have large := inline_some trim
        rw [hit] at large
        exact usePool ⟨trim,pos,.inr (by simpa using large)⟩
  unfold Store.assign
  cases result : signed s.values (chain s (h xs)) xs neg with
  | mk w q =>
    rw [result] at facts changed
    dsimp only at changed
    rcases changed with same|⟨more,fresh,valid⟩
    · simp only [same,if_true]
      rw [same] at facts
      exact ⟨live,trivial,facts⟩
    · simp only [more,Array.size_push,Nat.succ_ne_self,if_false]
      rw [more] at facts
      exact ⟨.push live valid fresh,rfl,facts⟩

private theorem valid_entry (live : History h s) {e} (mem : e ∈ s.values) : e.Valid := by
  induction live with
  | empty => simp [Store.empty] at mem
  | push _ valid _ ih =>
    rcases Array.mem_push.mp mem with old|rfl
    · exact ih old
    · exact valid

private theorem unique_entry (live : History h s) {e} {i j : Nat}
    (left : s.values[i]? = some e) (right : s.values[j]? = some e) : i = j := by
  induction live with
  | empty => simp [Store.empty] at left
  | @push old x _ _ fresh ih =>
    simp only [Store.push,Array.getElem?_push] at left right
    split at left <;> split at right
    · omega
    · obtain rfl := Option.some.inj left
      exact (fresh (Array.mem_iff_getElem?.mpr ⟨_,right⟩)).elim
    · obtain rfl := Option.some.inj right
      exact (fresh (Array.mem_iff_getElem?.mpr ⟨_,left⟩)).elim
    · exact ih left right

private theorem inline_unique {a b : Word} (size : a.length = b.length)
    (same : value a = value b) : a = b := by
  have fit (xs : Word) : ∀ i ∈ xs.map UInt64.toNat, id i < radix := by
    intro i mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    exact x.toNat_lt
  have tie := LimbOrder.fixed id (by simpa using size) (fit a) (fit b)
  simp only [List.map_id] at tie
  change Limbs.value radix _ = Limbs.value radix _ at same
  have digits : a.map UInt64.toNat = b.map UInt64.toNat := by
    rw [← LimbOrder.order_eq,LimbOrder.order,tie,same]
    simp [size]
  simpa [List.map_map,Function.comp_def] using congrArg (List.map Nat.toUInt64) digits

theorem magnitude_unique {a b : Magnitude} (ha : (AnswerKey.Digits.pooled a).Valid)
    (hb : (AnswerKey.Digits.pooled b).Valid) (same : number a = number b) : a = b := by
  have digits : a.map UInt32.toNat = b.map UInt32.toNat := by
    rw [← LimbOrder.order_eq,LimbOrder.canonical (by decide : 0 < AnswerKey.base)
      (AnswerKey.fit _) (AnswerKey.fit _) ha hb]
    change compare (number a) (number b) = .eq
    simp [same]
  simpa [List.map_map,Function.comp_def] using congrArg (List.map Nat.toUInt32) digits

private theorem entry_unique {a b : Entry} (ha : a.Valid) (hb : b.Valid)
    (same : integer a.limbs a.negative = integer b.limbs b.negative) : a = b := by
  have sign : a.negative = b.negative := by
    have := ha.2.1
    have := hb.2.1
    unfold integer at same
    split at same <;> split at same <;> simp_all <;> omega
  have equal : number a.limbs = number b.limbs := by
    rw [sign] at same
    unfold integer at same
    split at same <;> omega
  have limbs := magnitude_unique ha.1 hb.1 equal
  cases a; cases b
  simp_all

private theorem local_index {w : Word} (size : w.length = 4) (tag : escaped w = true) :
    w = index (w.head?.getD 0).toNat := by
  cases w with
  | nil => contradiction
  | cons x xs =>
    have equal : xs = List.replicate 3 cap := by
      rw [List.eq_replicate_iff]
      exact ⟨Nat.succ.inj size,by simpa [escaped,List.all_eq_true] using tag⟩
    subst xs
    simp [index,List.replicate]

private def Small (n : Int) := 0 ≤ n ∧ n < 2^256 - 2^64

private theorem classify (live : History h s) {w : Word} {x}
    (size : w.length = 4) (seen : read s.values w false = some x) :
    (Small x.value ∧ x.value = value w) ∨
      (¬Small x.value ∧ ∃ i e, w = index i ∧ s.values[i]? = some e ∧
        e.Valid ∧ x.value = integer e.limbs e.negative) := by
  by_cases tag : escaped w
  · let i := (w.head?.getD 0).toNat
    cases atI : s.values[(w.head?.getD 0).toNat]? with
    | none => simp [read,tag,atI] at seen
    | some e =>
      simp [read,tag,atI] at seen
      subst x
      have valid := valid_entry live (Array.mem_iff_getElem?.mpr ⟨i,atI⟩)
      have code : (field false e.negative (.pooled e.limbs)).value =
          integer e.limbs e.negative := by cases e.negative <;> rfl
      refine .inr ⟨?_,i,e,local_index size tag,atI,valid,code⟩
      rw [code]
      have pos := valid.2.1
      have pool := valid.2.2
      cases hn : e.negative <;> simp [Small,integer,hn] at pool ⊢ <;> omega
  · simp [read,tag] at seen
    subst x
    have low := mt (reserved size).mpr tag
    left
    change Small (value w : Int) ∧ _ = _
    exact ⟨by unfold Small; omega,rfl⟩

-- Word::same is a numeric equality test inside a single live pool.
-- Neither operand may be a stale or foreign address.
theorem History.same (live : History h s) {a b : Word} {x y}
    (sa : a.length = 4) (sb : b.length = 4)
    (ra : read s.values a false = some x) (rb : read s.values b false = some y) :
    a = b ↔ x.value = y.value := by
  constructor
  · rintro rfl
    exact congrArg _ (Option.some.inj (ra.symm.trans rb))
  · intro eq
    rcases classify live sa ra with left|left <;> rcases classify live sb rb with right|right
    · exact inline_unique (sa.trans sb.symm) (by have := left.2; have := right.2; omega)
    · exact (right.1 (eq ▸ left.1)).elim
    · exact (left.1 (eq.symm ▸ right.1)).elim
    · obtain ⟨i,e,aEq,atI,ve,first⟩ := left.2
      obtain ⟨j,f,bEq,atJ,vf,last⟩ := right.2
      obtain rfl := entry_unique ve vf (first.symm.trans (eq.trans last))
      rw [aEq,bEq,unique_entry live atI atJ]

-- Pool::new interns the cached negative unit before any other entry.
theorem initial (h : Hash) :
    let (w,t) := Store.empty.assign h [1] true
    w = index 0 ∧ History h t := by
  have trim : (AnswerKey.Digits.pooled [1]).Valid := by
    simp [AnswerKey.Digits.Valid,LimbOrder.Trimmed]
  exact ⟨rfl, (History.assign_ok (h:=h) .empty (by decide) trim true).1⟩

theorem History.canonical (live : History h s) {w x}
    (issued : read s.values w false = some x) : x.Valid := by
  by_cases esc : escaped w
  · cases slot : s.values[(w.head?.getD 0).toNat]? with
    | none => simp [read,esc,slot] at issued
    | some e =>
      simp [read,esc,slot] at issued
      subst x
      obtain ⟨trim,positive,_⟩ := valid_entry live (Array.mem_iff_getElem?.mpr ⟨_,slot⟩)
      cases e.negative <;> simp [field,AnswerKey.Cell.Valid,trim] <;> exact positive
  · simp [read,esc] at issued
    subst x
    simp [field,AnswerKey.Cell.Valid,AnswerKey.Digits.Valid]

-- The candidate chain belongs to the destination. Its key comes
-- from the source value, even if its raw address also exists here.
def candidates (s : Store) (h : Hash) (src : Pool) (w : Word) :=
  if escaped w then
    match src[(w.head?.getD 0).toNat]? with
    | some e => chain s (h e.limbs)
    | none => []
  else []

theorem History.imported {src : Store} {hash : Hash} {w : Word} {x}
    (live : History h s) (old : History hash src) (room : s.values.size < radix)
    (size : w.length = 4) (issued : read src.values w false = some x) :
    ∃ u t, importWord s.values src.values w (candidates s h src.values w) = some (u,t.values) ∧
      History h t ∧ Preserves s.values t.values ∧
      ∀ (v : Word) y, v.length = 4 → read t.values v false = some y →
        (u = v ↔ x.value = y.value) := by
  obtain ⟨u,q,moved,keep,shape,reads⟩ :=
    import_ok size issued (old.canonical issued) room (candidates s h src.values w)
  have result : ∃ t, History h t ∧ t.values = q := by
    by_cases esc : escaped w
    · cases slot : src.values[(w.head?.getD 0).toNat]? with
      | none => simp [importWord,esc,slot] at moved
      | some e =>
        have valid := valid_entry old (Array.mem_iff_getElem?.mpr ⟨_,slot⟩)
        have finished := live.assign_ok room (xs:=e.limbs) valid.1 e.negative
        cases run : s.assign h e.limbs e.negative with
        | mk w' t =>
          rw [run] at finished
          obtain ⟨good,out,_⟩ := finished
          simp [importWord,esc,candidates,slot,out] at moved
          exact ⟨t,good,moved.2⟩
    · simp [importWord,esc] at moved
      exact ⟨s,live,moved.2⟩
  obtain ⟨t,ready,rfl⟩ := result
  obtain ⟨a,b,readA,readB,eq,_⟩ := reads false (by simp)
  obtain rfl := Option.some.inj (readA.symm.trans issued)
  exact ⟨u,t,moved,ready,keep,fun v y sz seen => by rw [eq,ready.same shape sz readB seen]⟩

-- Discarding the most recent cell restores precisely the previous
-- head, including an empty bucket. All other heads stay in place.
def Store.pop (s : Store) (h : Hash) : Store :=
  match s.values.back?,s.links.getLast? with
  | some e,some prev => ⟨s.values.pop,s.links.dropLast,set s.heads (h e.limbs) prev⟩
  | _,_ => s

private theorem step_back (s : Store) (h e) : (s.push h e).pop h = s := by
  have undo (heads : Heads) (k i) : set (set heads k i) k (heads k) = heads := by
    funext j
    by_cases eq : j = k <;> simp [set,eq]
  simp [Store.pop,Store.push,undo]

private def discard (h : Hash) (s : Store) : Nat → Store
  | 0 => s
  | n+1 => discard h (s.pop h) n

def Store.rewind (s : Store) (h : Hash) (mark : Nat) :=
  discard h s (s.values.size - mark)

theorem Store.rewind_push (s : Store) (h e) {mark : Nat} (keep : mark ≤ s.values.size) :
    (s.push h e).rewind h mark = s.rewind h mark := by
  have len : (s.push h e).values.size - mark = s.values.size - mark + 1 := by
    simp [Store.push]
    omega
  rw [Store.rewind,len,discard,step_back,Store.rewind]

theorem Store.rewind_here (s : Store) (h) : s.rewind h s.values.size = s := by
  rw [Store.rewind,Nat.sub_self,discard]

-- Copying keeps all retained next links. Rebuild only the bucket heads
-- by visiting the retained entries in ascending index order.
private def rebuild (h : Hash) (values : List Entry) : Heads :=
  values.zipIdx.foldl (fun acc (e,i) => set acc (h e.limbs) (some i)) (fun _ => none)

def Store.copy (s : Store) (h : Hash) (mark : Nat) (_valid : mark ≤ s.values.size) : Store :=
  let values := s.values.toList.take mark
  ⟨values.toArray,s.links.take mark,rebuild h values⟩

private theorem head_eq (live : History h s) : rebuild h s.values.toList = s.heads := by
  induction live with
  | empty => rfl
  | push _ _ _ ih =>
    simp only [Store.push,Array.toList_push,rebuild,List.zipIdx_append,List.foldl_append,
      List.zipIdx_cons,List.zipIdx_nil,List.foldl_cons,List.foldl_nil,
      Array.length_toList,Nat.zero_add]
    rw [← rebuild,ih]

private theorem replay (live : History h s) (mark) :
    History h (s.rewind h mark) ∧
      (s.rewind h mark).values.toList = s.values.toList.take mark ∧
      (s.rewind h mark).links = s.links.take mark := by
  induction live with
  | empty => simp [Store.rewind,Store.empty,discard]; exact .empty
  | @push old e prior valid fresh ih =>
    by_cases keep : mark ≤ old.values.size
    · have back := old.rewind_push h e keep
      have cells : mark ≤ old.values.toList.length := by simpa using keep
      have links : mark ≤ old.links.length := by rw [prior.shape]; exact keep
      rw [back]
      simpa only [Store.push,Array.toList_push,List.take_append_of_le_length cells,
        List.take_append_of_le_length links] using ih
    · have all : (old.push h e).values.size ≤ mark := by simp [Store.push]; omega
      have shape := History.shape (History.push prior valid fresh)
      rw [Store.rewind,Nat.sub_eq_zero_of_le all,discard]
      exact ⟨.push prior valid fresh,(List.take_of_length_le (by simpa using all)).symm,
        (List.take_of_length_le (by rw [shape]; exact all)).symm⟩

theorem History.copy_eq (live : History h s) (mark) (valid : mark ≤ s.values.size) :
    s.copy h mark valid = s.rewind h mark ∧ History h (s.rewind h mark) := by
  obtain ⟨ok,cells,links⟩ := replay live mark
  exact ⟨by rw [Store.copy,← cells,← links,head_eq ok,Array.toArray_toList],ok⟩

-- A reference to a deleted suffix becomes unavailable at the mark.
-- Its raw address can be assigned again in a later history.
theorem History.scope (live : History h s) {w natural x}
    (issued : read s.values w natural = some x) (mark) :
    read (s.rewind h mark).values w natural =
      if escaped w = true ∧ mark ≤ (w.head?.getD 0).toNat then none else some x := by
  have pool := (replay live mark).2.1
  have array := congrArg List.toArray pool
  rw [Array.toArray_toList] at array
  rw [array]
  by_cases esc : escaped w
  · by_cases low : (w.head?.getD 0).toNat < mark
    · simpa [read,esc,List.getElem?_take,low,Nat.not_le_of_gt low] using issued
    · simp [read,esc,List.getElem?_take,low,Nat.le_of_not_gt low]
  · simpa [read,esc] using issued

-- A reference in the retained prefix keeps its original meaning
-- through any subsequent sequence of value-preserving appends.
theorem History.provenance (live : History h s) {w natural x mark}
    (issued : read s.values w natural = some x)
    (within : escaped w = true → (w.head?.getD 0).toNat < mark)
    {later} (stays : Preserves (s.rewind h mark).values later) :
    read later w natural = some x := by
  apply retained stays
  rw [live.scope issued mark,if_neg]
  exact fun gone => Nat.not_le_of_gt (within gone.1) gone.2

-- Force every magnitude into one chain. Reuse a popped address
-- with a different meaning while retaining an earlier one.
#guard Id.run do
  let hash : Hash := fun _ => 0
  let (a,s) := Store.empty.assign hash [1] true
  let mark := s.values.size
  let (b,t) := s.assign hash [2] true
  let (again,u) := t.assign hash [1] true
  let cut := u.rewind hash mark
  let (c,v) := cut.assign hash [3] true
  let some original := read t.values b false | return false
  let some replacement := read v.values c false | return false
  let some kept := read v.values a false | return false
  return a == again && (read cut.values b false).isNone && b == c &&
    original.value == -2 && replacement.value == -3 && kept.value == -1

#print axioms History.shape
#print axioms History.chain_exact
#print axioms History.assign_ok
#print axioms History.same
#print axioms initial
#print axioms History.canonical
#print axioms History.imported
#print axioms Store.rewind_push
#print axioms Store.rewind_here
#print axioms History.copy_eq
#print axioms History.scope
#print axioms History.provenance
end No.WordPool

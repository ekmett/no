import RevisionReuse

/- The Rust session keeps spellings separate from a fixed-width arena.
   The original ID selects a slot. Two slots can hold identical digits. -/
namespace No.TapeRevision
open RecordLimbs

variable {width n i j : Nat} {xs : Edits} {x y : Word}

-- Label the same physical array by source ID. Remapping does not change
-- any address, so equality of two populated slots forces the same ID.
private theorem label (xs : Edits) (i : Nat) :
    (xs.map fun e => (e.1,e.1)).lookup i = (xs.lookup i).map (fun _ => i) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨j,w⟩ := e
    by_cases same : i = j
    · subst i; simp
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr same,ih]

theorem Valid.distinct (ok : Valid width xs)
    (left : (Index.build width xs).read i = some x)
    (right : (Index.build width xs).read j = some y)
    (same : (Index.build width xs).slot i = (Index.build width xs).slot j) : i = j := by
  let tags := xs.map fun e => (e.1,e.1)
  let labelled := Index.build width tags
  have keys : tags.map Prod.fst = xs.map Prod.fst := by simp [tags,List.map_map]
  have slots : labelled.slots = (Index.build width xs).slots :=
    (Index.remap (width:=width) xs (fun i _ => i)).1
  have atKey (k) : labelled.entries[(Index.build width xs).slot k]? =
      ((Index.build width xs).read k).map (fun _ => k) := by
    have addr : labelled.slot k = (Index.build width xs).slot k := by rw [Index.slot,slots]; rfl
    rw [← addr]
    change (Index.build width tags).read k = _
    rw [Index.read_build ok.fits (by rw [keys]; exact ok.inside)
      (by rw [keys]; exact ok.unique),Index.read_build ok.fits ok.inside ok.unique,label]
  have equal := (atKey i).symm.trans ((congrArg (fun k => labelled.entries[k]?) same).trans (atKey j))
  simpa [left,right] using equal

structure Storage where
  tokens : Array String
  limbs : Array UInt64

def store (t : Index Word) : Storage := ⟨t.entries.map Word.token,arena t⟩

def Storage.atSlot (m : Storage) (n k : Nat) : Word :=
  ⟨m.tokens[k]?.getD "",Scratch.slice n m.limbs k⟩

def Storage.Aligned (m : Storage) (n capacity : Nat) :=
  m.tokens.size = capacity ∧ m.limbs.size = capacity * n

theorem aligned (width : Nat) (sizes : Uniform n xs) :
    (store (Index.build width xs)).Aligned n (Index.build width xs).entries.size := by
  refine ⟨by simp [store],?_⟩
  induction xs with
  | nil => simp [store,arena,Index.build]
  | cons e xs ih =>
    obtain ⟨i,w⟩ := e
    obtain ⟨fit,more⟩ := List.forall_mem_cons.mp sizes
    specialize ih more
    simp only [store,arena,List.size_toArray] at ih
    simp [store,arena,Index.build,Index.put,ih,Nat.succ_mul,show w.digits.length = n from fit]

theorem Valid.stored (ok : Valid width xs) (sizes : Uniform n xs)
    (get : (Index.build width xs).read i = some x) :
    let t := Index.build width xs
    t.slot i < t.entries.size ∧ (store t).atSlot n (t.slot i) = x := by
  intro t
  have present : t.slot i ≠ 65535 :=
    fun miss => by cases get.symm.trans ((Index.absent_iff ok.fits ok.inside ok.unique i).mp miss)
  have data := ok.block sizes i
  rw [TapeRevision.block,if_neg present,contents,get] at data
  have hit : t.entries[t.slot i]? = some x := get
  exact ⟨(Array.getElem?_eq_some_iff.mp hit).1,by
    simp [Storage.atSlot,store,hit,show Scratch.slice n (arena t) (t.slot i) = x.digits
      from Option.some.inj data]⟩

abbrev Memory := Array UInt16 × Storage

def Memory.slot (m : Memory) (i : Nat) := (m.1[i]?.getD 65535).toNat

def Memory.read (m : Memory) (n : Nat) : Bank := fun i =>
  if m.slot i = 65535 then none else some (m.2.atSlot n (m.slot i))

def image (t : Index Word) : Memory := (t.slots,store t)

theorem Valid.read_image (ok : Valid width xs) (sizes : Uniform n xs) :
    let t := Index.build width xs
    (image t).read n = t.read := by
  intro t
  funext i
  have off : t.slot i = 65535 ↔ t.read i = none := Index.absent_iff ok.fits ok.inside ok.unique i
  change (if t.slot i = 65535 then none else some ((store t).atSlot n (t.slot i))) = _
  cases found : t.read i with
  | none => rw [if_pos (off.mpr found)]
  | some w =>
    rw [if_neg (fun empty => by cases (off.mp empty).symm.trans found)]
    exact congrArg some (ok.stored sizes found).2

theorem Session.read_image {p : Record.Plan} {h : Snapshot} (prior : Session p n h) :
    (image (packed p h)).read n = (packed p h).read := by
  cases h with
  | none =>
    funext i
    simp [Memory.read,Memory.slot,image,packed,Index.build,Index.read]
  | some old =>
    have saved := prior.stored old rfl
    exact saved.valid.read_image saved.sized

-- Each bank has its own map from original IDs to contiguous slots.
def Memory.staged (retained fresh : Memory) (n : Nat) : Data :=
  fun i => (contents (fresh.read n) i).orElse (fun _ => contents (retained.read n) i)

theorem staged_eq (n : Nat) (retained fresh : Index Word) :
    (image retained).staged (image fresh) n = physical n retained fresh := by
  have same (t : Index Word) (i : Nat) : contents ((image t).read n) i = block n t i := by
    change (if t.slot i = 65535 then none else some ((store t).atSlot n (t.slot i))).map
      Word.digits = block n t i
    unfold block
    split <;> rfl
  funext i
  rw [Memory.staged,same,same]; rfl

-- The token is always written. Absent digits denote a spelling-only
-- edit. Such an edit does not even copy equal limbs.
structure Update where
  slot : Nat
  token : String
  digits : Option Words

def Update.valid (n cap : Nat) (e : Update) :=
  e.slot < cap ∧ ∀ ds ∈ e.digits, ds.length = n

def install (n : Nat) (m : Storage) (e : Update) : Storage :=
  ⟨m.tokens.setIfInBounds e.slot e.token,
    match e.digits with
    | none => m.limbs
    | some ds => Scratch.copy m.limbs (e.slot*n) ds⟩

def Update.effect (e : Update) (old : Word) : Word :=
  ⟨e.token,e.digits.getD old.digits⟩

variable {cap k : Nat} {m : Storage} {e : Update} {es : List Update}

private theorem sized (size : m.Aligned n cap) (e : Update) : (install n m e).Aligned n cap := by
  cases tag : e.digits <;> simp [install,tag,Storage.Aligned,Scratch.copy_size,size.1,size.2]

private theorem observed (size : m.Aligned n cap) (write : Update.valid n cap e)
    (inside : k < cap) :
    (install n m e).atSlot n k =
      if e.slot = k then e.effect (m.atSlot n k) else m.atSlot n k := by
  have room : k < m.tokens.size := size.1.symm ▸ inside
  cases tag : e.digits with
  | none =>
    by_cases eq : e.slot = k <;>
      simp [install,Storage.atSlot,Update.effect,tag,room,eq]
  | some ds =>
    have copied := Scratch.read_copy size.2 write.1 inside (write.2 ds tag)
    by_cases eq : e.slot = k <;>
      simp [install,Storage.atSlot,Update.effect,tag,room,eq] at copied ⊢ <;>
      simp [copied]


def scatter (n : Nat) (m : Storage) (es : List Update) := es.foldl (install n) m

theorem scatter_aligned (size : m.Aligned n cap) :
    (scatter n m es).Aligned n cap := by
  induction es generalizing m with
  | nil => exact size
  | cons e es ih => exact ih (sized size e)

theorem frame (size : m.Aligned n cap) (writes : ∀ a ∈ es, Update.valid n cap a)
    (inside : k < cap) (outside : k ∉ es.map Update.slot) :
    (scatter n m es).atSlot n k = m.atSlot n k := by
  induction es generalizing m with
  | nil => rfl
  | cons a es ih =>
    obtain ⟨valid,tail⟩ := List.forall_mem_cons.mp writes
    simp only [List.map_cons,List.mem_cons,not_or] at outside
    change (scatter n (install n m a) es).atSlot n k = _
    rw [ih (sized size a) tail outside.2,observed size valid inside,
      if_neg (Ne.symm outside.1)]

theorem written_at (size : m.Aligned n cap) (writes : ∀ a ∈ es, Update.valid n cap a)
    (once : (es.map Update.slot).Nodup) (hit : e ∈ es) :
    (scatter n m es).atSlot n e.slot = e.effect (m.atSlot n e.slot) := by
  induction es generalizing m with
  | nil => contradiction
  | cons a es ih =>
    obtain ⟨valid,tail⟩ := List.forall_mem_cons.mp writes
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp once
    change (scatter n (install n m a) es).atSlot n e.slot = _
    rcases List.mem_cons.mp hit with rfl | rest
    · rw [frame (sized size _) tail valid.1 fresh,observed size valid valid.1,if_pos rfl]
    · have neq : a.slot ≠ e.slot :=
        fun eq => fresh (eq.symm ▸ List.mem_map_of_mem rest)
      rw [ih (sized size a) tail distinct rest,observed size valid (tail e rest).1,if_neg neq]

-- A maximal consecutive run of destination slots corresponds to
-- exactly one maximal half-open interval of limb writes.
def touches (es : List Update) (k : Nat) : Prop :=
  ∃ e ∈ es, e.slot = k ∧ e.digits.isSome

def writesLimb (n : Nat) (es : List Update) (j : Nat) : Prop :=
  ∃ e ∈ es, e.digits.isSome ∧ e.slot*n ≤ j ∧ j < (e.slot+1)*n

def Maximal (hit : Nat → Prop) (a b : Nat) :=
  a < b ∧ (∀ i, a ≤ i → i < b → hit i) ∧ (∀ i, i+1 = a → ¬hit i) ∧ ¬hit b

theorem limb_iff (pos : 0 < n) :
    writesLimb n es j ↔ touches es (j/n) := by
  simp only [writesLimb,touches,← Nat.le_div_iff_mul_le pos,← Nat.div_lt_iff_lt_mul pos]
  grind

private theorem prev {a i : Nat} (pos : 0 < n) (last : i+1 = a*n) :
    i/n+1 = a := by
  have left : i/n < a := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have right : i < (i/n+1)*n := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  by_cases lo : i/n + 1 < a
  · have := (Nat.mul_lt_mul_of_pos_right lo pos)
    omega
  · omega

private theorem boundary {a : Nat} (pos : 0 < n)
    (diff : ∀ i, i+1 = a → i/n ≠ a/n) : a/n*n = a := by
  have le := Nat.div_mul_le_self a n
  by_cases hi : a/n*n < a
  · have up : a/n ≤ (a-1)/n := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    have low : (a-1)/n ≤ a/n := Nat.div_le_div_right (by omega)
    exact False.elim (diff (a-1) (by omega) (by omega))
  · omega

theorem intervals {a b : Nat} (pos : 0 < n) :
    Maximal (writesLimb n es) a b ↔
      ∃ l h, a = l*n ∧ b = h*n ∧ Maximal (touches es) l h := by
  simp only [Maximal,limb_iff pos]
  constructor
  · rintro ⟨lt,hit,start,stop⟩
    have lo : a/n*n = a := boundary pos fun i eq same =>
      start i eq (same.symm ▸ hit a (by omega) lt)
    have hi : b/n*n = b := boundary pos fun i eq same =>
      stop (same ▸ hit i (by omega) (by omega))
    have smaller : a/n < b/n := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    refine ⟨a/n,b/n,lo.symm,hi.symm,smaller,?_,?_,stop⟩
    · intro i low high
      have h := hit (i*n) (lo ▸ Nat.mul_le_mul_right n low)
        (hi ▸ Nat.mul_lt_mul_of_pos_right high pos)
      simpa [Nat.mul_div_cancel _ pos] using h
    · intro i last h
      have gt : 0 < a := by
        have := Nat.mul_pos (show 0 < a/n by omega) pos
        omega
      have prior := prev (i:=a-1) (a:=a/n) pos (by omega)
      apply start (a-1) (by omega)
      rwa [show (a-1)/n = i by omega]
  · rintro ⟨l,h,rfl,rfl,lt,hit,start,stop⟩
    refine ⟨Nat.mul_lt_mul_of_pos_right lt pos,?_,?_,?_⟩
    · exact fun i left right => hit _ ((Nat.le_div_iff_mul_le pos).mpr left)
        ((Nat.div_lt_iff_lt_mul pos).mpr right)
    · exact fun i eq => start _ (prev pos eq)
    · simpa [Nat.mul_div_cancel _ pos] using stop

-- Slot equality determines the complete retained arrays, including
-- every limb within each fixed-width word.
theorem Storage.eq_of_slots {other : Storage} (left : m.Aligned n cap)
    (right : other.Aligned n cap)
    (same : ∀ k < cap, m.atSlot n k = other.atSlot n k) : m = other := by
  have tokens : m.tokens = other.tokens := by
    apply Array.ext (left.1.trans right.1.symm)
    intro k a b
    have eq := congrArg Word.token (same k (left.1 ▸ a))
    simpa [atSlot,a,b] using eq
  have limbs : m.limbs = other.limbs := by
    apply Array.ext (left.2.trans right.2.symm)
    intro i a b
    have index : i < cap*n := left.2 ▸ a
    have pos : 0 < n := Nat.pos_of_ne_zero (fun h => by simp [h] at index)
    have live := (Nat.div_lt_iff_lt_mul pos).mpr index
    have split : i/n*n + i%n = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i n
    have eq := congrArg (fun w => w.digits[i%n]?) (same (i/n) live)
    simp only [atSlot,Scratch.slice,Array.getElem?_toList,Array.getElem?_extract,
      left.2,right.2,Nat.min_eq_left (Scratch.window n live),Nat.add_sub_cancel_left,
      if_pos (Nat.mod_lt i pos),split,Array.getElem?_eq_getElem a,
      Array.getElem?_eq_getElem b] at eq
    exact Option.some.inj eq
  cases m; cases other
  simp_all only

#print axioms Valid.read_image
#print axioms Session.read_image
#print axioms staged_eq
#print axioms Storage.eq_of_slots
#print axioms Valid.distinct
#print axioms Valid.stored
#print axioms scatter_aligned
#print axioms frame
#print axioms written_at
#print axioms intervals
end No.TapeRevision

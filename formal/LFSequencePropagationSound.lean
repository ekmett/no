import LFSequencePropagation

/- Each propagated upper bound follows a strictly ranked path to
   a literal upper comparison in the public source. The folds check
   every step independently of the proposed traversal order. -/
namespace No.LFSequencePlan.Numerals
set_option autoImplicit false
open LFRelative (Entry)
open LFRelative.Sequence (Query)
open Explicit (Raw)

variable {ds : Array Entry} {start count i j k n h : Nat}
  {qs : List Query} {rank : Array Nat} {ws : Windows}

def NaturalSlot (ds : Array Entry) (start count i : Nat) :=
  start ≤ i ∧ i < start+count ∧ ∃ d, ds[i]? = some d ∧ d.ty = .nat

def UpperAt (qs : List Query) (i h : Nat) :=
  h < 2^256 ∧ ∃ (j : Nat) (q : Query), qs[j]? = some q ∧ q.arity = 0 ∧
    q.goal = .app (.app .lt (.atom (i+3))) (.num h)

structure Link (ds : Array Entry) (start count : Nat) (qs : List Query)
    (rank : Array Nat) (i k : Nat) : Prop where
  left : NaturalSlot ds start count i
  right : NaturalSlot ds start count k
  written : ∃ (j : Nat) (q : Query), qs[j]? = some q ∧ q.arity = 0 ∧
    q.goal = .app (.app .lt (.atom (i+3))) (.atom (k+3))
  increases : rank[i]?.getD count < rank[k]?.getD count
  active : rank[k]?.getD count < count

inductive Chain (ds : Array Entry) (start count : Nat) (qs : List Query) (rank : Array Nat) :
    Nat → Nat → Nat → Prop where
  | stop {i} : Chain ds start count qs rank i i 0
  | next {i j k d} : Link ds start count qs rank i j → Chain ds start count qs rank j k d →
      Chain ds start count qs rank i k (d+1)

def Path (ds : Array Entry) (start count : Nat) (qs : List Query) (slot n : Nat) :=
  ∃ k d h, 0 < d ∧ d < count ∧ n+d < h ∧ UpperAt qs k h ∧
    NaturalSlot ds start count slot ∧ NaturalSlot ds start count k ∧
    Chain ds start count qs (schedule ds start count qs.toArray).1 slot k d

theorem Chain.rises {d : Nat} (path : Chain ds start count qs rank i k d) :
    rank[i]?.getD count + d ≤ rank[k]?.getD count := by
  induction path with
  | stop => simp
  | next e _ ih => have := e.increases; omega

theorem Chain.no_cycle {d : Nat} (path : Chain ds start count qs rank i i d) : d = 0 := by
  have := path.rises
  omega

private theorem nonempty {d : Nat} (path : Chain ds start count qs rank i k d) (pos : 0 < d) :
    d < count ∧ NaturalSlot ds start count i ∧ NaturalSlot ds start count k := by
  have last : NaturalSlot ds start count k ∧ rank[k]?.getD count < count := by
    induction path with
    | stop => contradiction
    | @next i j k d e tail ih =>
      cases d with
      | zero => cases tail; exact ⟨e.right,e.active⟩
      | succ d => exact ih (Nat.succ_pos _)
  have := path.rises
  refine ⟨by omega,?_,last.1⟩
  cases path with
  | stop => contradiction
  | next e _ => exact e.left

private theorem typedEndpoint (hit : endpoint ds start count i) : NaturalSlot ds start count i := by
  simpa [endpoint,NaturalSlot,Option.any_eq_true,and_assoc] using hit

theorem ranked_link (hit : ranked ds start count qs.toArray rank j = some (i,k)) :
    Link ds start count qs rank i k := by
  simp [ranked,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨a,b,found,lo,x,hi,y,⟨lt,cap⟩,rfl,rfl⟩ := hit
  unfold edge at found
  obtain ⟨q,atQ,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,ground,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i a b goal
  simp [guard,Option.bind_eq_some_iff] at rest
  obtain ⟨⟨l,r⟩,rfl,rfl⟩ := rest
  exact ⟨typedEndpoint l,typedEndpoint r,⟨j,q,by simpa using atQ,
    by simpa [guard] using ground,goal⟩,by simp [x,y,lt],by simp [y,cap]⟩

private abbrev cell (ws : Windows) (i : Nat) := ws[i]?.getD {}

private def Written (q : Query) (i h : Nat) :=
  h < 2^256 ∧ q.arity = 0 ∧ q.goal = .app (.app .lt (.atom (i+3))) (.num h)

-- Recover the actual minimum, independently of the lower endpoint.
-- The terminal slot can have an empty interval.
private theorem direct_step {q : Query}
    (hit : (cell (insert ws q) i).upper = some h) :
    (cell ws i).upper = some h ∨ Written q i h := by
  unfold insert at hit
  split at hit
  · rename_i a b arity form
    split at hit
    · rename_i bounded
      by_cases same : a = i
      · subst a
        simp [cell] at hit
        subst h
        cases orig : (ws[i]?.getD {}).upper with
        | none => right; simpa [Written,form,arity]
        | some old =>
          rcases Nat.le_total b old with le|le
          · right; simpa [Written,form,arity,Nat.min_eq_left le]
          · left; simp [Nat.min_eq_right le]
      · exact .inl (by simpa [cell,Std.HashMap.getElem?_insert,same] using hit)
    · exact .inl hit
  · left
    split at hit
    · simp [cell,Std.HashMap.getElem?_insert] at hit
      split at hit <;> first | exact hit | grind
    · exact hit
  · exact .inl hit

private theorem direct_fold (hit : (cell (qs.foldl insert ws) i).upper = some h) :
    (cell ws i).upper = some h ∨ ∃ q ∈ qs, Written q i h := by
  induction qs generalizing ws with
  | nil => exact .inl hit
  | cons q qs ih =>
    rcases ih (ws:=insert ws q) hit with before|later
    · rcases direct_step before with old|now
      · exact .inl old
      · exact .inr ⟨q,List.mem_cons_self,now⟩
    · exact .inr (by obtain ⟨x,m,hx⟩ := later; exact ⟨x,List.mem_cons_of_mem _ m,hx⟩)

theorem upperAt (hit : ((windows qs)[i]?.getD {}).upper = some h) : UpperAt qs i h := by
  rcases direct_fold (qs:=qs) (ws:={}) hit with empty|⟨q,mem,small,arity,goal⟩
  · simp [cell] at empty
  obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨small,j,q,read,arity,goal⟩

-- Track exact upper origins even when truncated subtraction gives
-- zero. Independently, both passes must respect the original bounds.
private def Origin (ds : Array Entry) (start count : Nat) (qs : List Query)
    (rank : Array Nat) (i bound : Nat) :=
  ∃ k d h, Chain ds start count qs rank i k d ∧ UpperAt qs k h ∧
    bound = h-d ∧ (d = 0 → (cell (windows qs) i).upper = some h)

private theorem Origin.extend {b : Nat} (e : Link ds start count qs rank i j)
    (prev : Origin ds start count qs rank j b) : Origin ds start count qs rank i (b-1) := by
  obtain ⟨k,d,h,path,source,rfl,_⟩ := prev
  exact ⟨k,d+1,h,.next e path,source,by omega,by simp⟩

private def Respected (w : Window) (n : Nat) :=
  w.lower ≤ n ∧ ∀ h, w.upper = some h → n < h

-- A lower endpoint can start at zero without a public literal.
-- Every strict edge adds exactly one to the predecessor bound.
def LowerAt (qs : List Query) (i n : Nat) :=
  n = 0 ∨ ∃ (j : Nat) (q : Query) (l : Nat), qs[j]? = some q ∧ q.arity = 0 ∧
    q.goal = .app (.app .lt (.num l)) (.atom (i+3)) ∧ l < 2^256 ∧ n = l+1

private theorem lower_step {q : Query} (hit : (cell (insert ws q) i).lower = n) :
    (cell ws i).lower = n ∨
    ∃ l, q.arity = 0 ∧ q.goal = .app (.app .lt (.num l)) (.atom (i+3)) ∧
      l < 2^256 ∧ n = l+1 := by
  unfold insert at hit
  split at hit
  · left
    split at hit
    · simp [cell,Std.HashMap.getElem?_insert] at hit
      split at hit <;> first | exact hit | grind
    · exact hit
  · rename_i l a arity goal
    split at hit
    · rename_i small
      by_cases same : a = i
      · subst a
        simp [cell] at hit
        rcases Nat.le_total (l+1) (cell ws i).lower with le|le
        · left; rwa [Nat.max_eq_left le] at hit
        · right; exact ⟨l,arity,goal,small,hit.symm.trans (Nat.max_eq_right le)⟩
      · exact .inl (by simpa [cell,Std.HashMap.getElem?_insert,same] using hit)
    · exact .inl hit
  · exact .inl hit

private theorem lower_fold (hit : (cell (qs.foldl insert ws) i).lower = n) :
    (cell ws i).lower = n ∨ LowerAt qs i n := by
  induction qs generalizing ws with
  | nil => exact .inl hit
  | cons q qs ih =>
    rcases ih (ws:=insert ws q) hit with before|zero|⟨j,t,l,read,rest⟩
    · rcases lower_step before with old|⟨l,h⟩
      · exact .inl old
      · exact .inr (.inr ⟨0,q,l,rfl,h⟩)
    · exact .inr (.inl zero)
    · exact .inr (.inr ⟨j+1,t,l,read,rest⟩)

private theorem Chain.extend {d : Nat} (path : Chain ds start count qs rank i j d)
    (e : Link ds start count qs rank j k) : Chain ds start count qs rank i k (d+1) := by
  induction path with
  | stop => exact .next e .stop
  | next f _ ih => exact .next f (ih e)

private def Inactive (ds : Array Entry) (start count : Nat) (rank : Array Nat) (i : Nat) :=
  ¬NaturalSlot ds start count i ∨ count ≤ rank[i]?.getD count

private structure Tracked (ds : Array Entry) (start count : Nat) (qs : List Query)
    (rank : Array Nat) (ws : Windows) : Prop where
  origin : ∀ {i h}, (cell ws i).upper = some h → Origin ds start count qs rank i h
  prior : ∀ {i n}, Respected (cell ws i) n → Respected (cell (windows qs) i) n
  floor : ∀ i, ∃ k d l, Chain ds start count qs rank k i d ∧ LowerAt qs k l ∧
    (cell ws i).lower = l+d
  keep : ∀ {i}, Inactive ds start count rank i → cell ws i = cell (windows qs) i

private theorem initial : Tracked ds start count qs rank (windows qs) := by
  refine ⟨fun {i h} hit => ⟨i,0,h,.stop,upperAt hit,rfl,fun _ => hit⟩,fun h => h,?_,fun _ => rfl⟩
  intro i
  refine ⟨i,0,(cell (windows qs) i).lower,.stop,?_,rfl⟩
  rcases lower_fold (qs:=qs) (ws:={}) (i:=i) rfl with zero|origin
  · exact .inl (by simpa [cell,windows] using zero.symm)
  · exact origin

private theorem Tracked.lower (prev : Tracked ds start count qs rank ws) (j : Nat) :
    Tracked ds start count qs rank (liftLower ds start count qs.toArray rank ws j) := by
  unfold liftLower
  split
  · exact prev
  rename_i a b edge
  constructor
  · intro i h hit
    apply prev.origin
    by_cases same : b = i <;> simp_all [cell,Std.HashMap.getElem?_insert]
  · intro i n inside
    apply prev.prior
    by_cases same : b = i
    · subst i
      simp [cell,Respected,Nat.max_le] at inside
      exact ⟨inside.1.1,inside.2⟩
    · simpa [cell,Std.HashMap.getElem?_insert,same] using inside
  · intro i
    by_cases same : b = i
    · subst i
      simp only [cell,Std.HashMap.getElem?_insert,beq_self_eq_true,if_true,Option.getD_some]
      rcases Nat.le_total ((cell ws a).lower+1) (cell ws b).lower with le|le
      · rw [Nat.max_eq_left le]
        exact prev.floor b
      obtain ⟨k,d,l,path,base,bound⟩ := prev.floor a
      exact ⟨k,d+1,l,path.extend (ranked_link edge),base,by rw [Nat.max_eq_right le,bound,Nat.add_assoc]⟩
    · simpa [cell,Std.HashMap.getElem?_insert,same] using prev.floor i
  · intro i disabled
    have different : b ≠ i := by
      rintro rfl
      have link := ranked_link edge
      exact Nat.not_lt_of_ge (disabled.resolve_left (fun h => h link.right)) link.active
    simpa [cell,Std.HashMap.getElem?_insert,different] using prev.keep disabled

private theorem Tracked.upper (prev : Tracked ds start count qs rank ws) (j : Nat) :
    Tracked ds start count qs rank (liftUpper ds start count qs.toArray rank ws j) := by
  unfold liftUpper
  split
  · exact prev
  rename_i a b checked
  dsimp only
  split
  · exact prev
  rename_i bound fromB
  have moved := Origin.extend (ranked_link checked) (prev.origin fromB)
  constructor
  · intro i h hit
    by_cases same : a = i
    · subst i
      simp [cell] at hit
      by_cases eq : h = bound-1
      · exact eq.symm ▸ moved
      apply prev.origin
      cases old : (ws[a]?.getD {}).upper <;> simp [old] at hit ⊢ <;> omega
    · apply prev.origin
      simpa [cell,Std.HashMap.getElem?_insert,same] using hit
  · intro i n inside
    apply prev.prior
    by_cases same : a = i
    · subst i
      simp [cell,Respected] at inside
      refine ⟨inside.1,?_⟩
      intro h known
      simp [cell] at known
      simp [known] at inside
      omega
    · simpa [cell,Std.HashMap.getElem?_insert,same] using inside
  · intro i
    by_cases same : a = i
    · subst i; simpa [cell] using prev.floor a
    · simpa [cell,Std.HashMap.getElem?_insert,same] using prev.floor i
  · intro i disabled
    have different : a ≠ i := by
      rintro rfl
      have link := ranked_link checked
      exact Nat.not_lt_of_ge (disabled.resolve_left (fun h => h link.left)) (Nat.lt_trans link.increases link.active)
    simpa [cell,Std.HashMap.getElem?_insert,different] using prev.keep disabled

private theorem Tracked.fold {step : Windows → Nat → Windows}
    (preserve : ∀ {w}, Tracked ds start count qs rank w →
      ∀ j, Tracked ds start count qs rank (step w j))
    (prev : Tracked ds start count qs rank ws) (ids : List Nat) :
    Tracked ds start count qs rank (ids.foldl step ws) := by
  induction ids generalizing ws with
  | nil => exact prev
  | cons j ids ih => exact ih (preserve prev j)

private theorem tracked :
    Tracked ds start count qs (schedule ds start count qs.toArray).1 (propagate ds start count qs) :=
  Tracked.fold Tracked.upper (Tracked.fold Tracked.lower initial _) _

-- An unprocessed vertex retains the sentinel rank. Neither pass
-- changes it, even if the proposal includes one of its edge IDs.
theorem inactive_unchanged
    (off : ¬NaturalSlot ds start count i ∨
      count ≤ (schedule ds start count qs.toArray).1[i]?.getD count) :
    ((propagate ds start count qs)[i]?.getD {}) = ((windows qs)[i]?.getD {}) :=
  tracked.keep off

theorem upper_origin (hit : ((propagate ds start count qs)[i]?.getD {}).upper = some h) :
    ∃ k d bound, Chain ds start count qs (schedule ds start count qs.toArray).1 i k d ∧
      UpperAt qs k bound ∧ h = bound-d ∧ (d = 0 → ((windows qs)[i]?.getD {}).upper = some bound) :=
  tracked.origin hit

theorem lower_origin (ds : Array Entry) (start count : Nat) (qs : List Query) (i : Nat) :
    ∃ k d l, Chain ds start count qs (schedule ds start count qs.toArray).1 k i d ∧
      LowerAt qs k l ∧ ((propagate ds start count qs)[i]?.getD {}).lower = l+d :=
  tracked.floor i

-- This claim concerns numerical satisfaction. A named proof of a
-- comparison need not imply an arithmetic inequality in the source.
structure Numeric (ds : Array Entry) (start count : Nat) (qs : List Query) (v : Nat → Nat) : Prop where
  lower : ∀ {i l}, NaturalSlot ds start count i → LowerAt qs i l → l ≤ v i
  upper : ∀ {i h}, NaturalSlot ds start count i → UpperAt qs i h → v i < h
  strict : ∀ {i k}, NaturalSlot ds start count i → NaturalSlot ds start count k →
    ∀ (j : Nat) (q : Query), qs[j]? = some q → q.arity = 0 →
      q.goal = .app (.app .lt (.atom (i+3))) (.atom (k+3)) → v i < v k

variable {v : Nat → Nat}

theorem Chain.gap {d : Nat} (path : Chain ds start count qs rank i k d)
    (sat : Numeric ds start count qs v) : v i + d ≤ v k := by
  induction path with
  | stop => simp
  | next e _ ih =>
    obtain ⟨j,q,read,ground,goal⟩ := e.written
    have := sat.strict e.left e.right j q read ground goal
    omega

private theorem Chain.endpoints {d : Nat} (path : Chain ds start count qs rank i k d) :
    NaturalSlot ds start count i ↔ NaturalSlot ds start count k := by
  cases d with
  | zero => cases path; rfl
  | succ d =>
    have ends := (nonempty path (Nat.succ_pos d)).2
    exact iff_of_true ends.1 ends.2

-- Any numerical valuation satisfying the actual public inequalities
-- remains in every bounded propagated interval at a natural slot.
theorem conservative (sat : Numeric ds start count qs v) (slot : NaturalSlot ds start count i)
    (bounded : ((propagate ds start count qs)[i]?.getD {}).upper.isSome) :
    admitted (propagate ds start count qs) i (v i) := by
  obtain ⟨h,read⟩ := Option.isSome_iff_exists.mp bounded
  obtain ⟨x,d,l,left,lo,low⟩ := lower_origin ds start count qs i
  obtain ⟨y,e,b,right,hi,high,_⟩ := upper_origin read
  have first := sat.lower (left.endpoints.mpr slot) lo
  have last := sat.upper (right.endpoints.mp slot) hi
  have lowGap := left.gap sat
  have highGap := right.gap sat
  simp only [admitted,Window.accepts,read,low,Option.any_some,Bool.and_eq_true,decide_eq_true_eq]
  omega

#print axioms lower_origin
#print axioms Chain.gap
#print axioms conservative

private theorem admitted_parts (hit : admitted ws i n) :
    Respected (cell ws i) n ∧ ∃ h, (cell ws i).upper = some h := by
  simp [admitted,Window.accepts,Option.any_eq_true] at hit
  obtain ⟨lo,h,eq,lt⟩ := hit
  refine ⟨⟨lo,?_⟩,h,eq⟩
  intro k same
  cases Option.some.inj (eq.symm.trans same)
  exact lt

theorem direct_weaker (ok : admitted (propagate ds start count qs) i n) :
    let w := (windows qs)[i]?.getD {}
    w.lower ≤ n ∧ ∀ h, w.upper = some h → n < h :=
  tracked.prior (admitted_parts ok).1

theorem path_of_admitted (ok : admitted (propagate ds start count qs) i n)
    (fresh : ¬admitted (windows qs) i n) :
    Path ds start count qs i n := by
  obtain ⟨inside,b,bound⟩ := admitted_parts ok
  obtain ⟨k,d,h,path,source,sub,zero⟩ := upper_origin bound
  have less := inside.2 b bound
  have positive : 0 < d := by
    by_cases pos : 0 < d
    · exact pos
    have old := direct_weaker ok
    apply False.elim
    apply fresh
    simp [admitted,Window.accepts,Option.any_eq_true]
    exact ⟨old.1,h,zero (by omega),by omega⟩
  obtain ⟨length,first,last⟩ := nonempty path positive
  exact ⟨k,d,h,positive,length,by omega,source,first,last,path⟩

-- The source order is deliberately opposite the direction of one
-- edge. A separate cycle has no rank and retains its direct bounds.
private def slots : Array Entry := #[⟨"prior",.nat,[]⟩,⟨"x",.nat,[]⟩,⟨"y",.nat,[]⟩,
  ⟨"z",.nat,[]⟩,⟨"u",.nat,[]⟩,⟨"v",.nat,[]⟩,⟨"kind",.universe,[]⟩]

private def ref (i : Nat) := Raw.atom (i+3)
private def less (x y : Raw) : Query := ⟨.app (.app .lt x) y,"",0⟩

#guard Id.run do
  let qs := [less (ref 1) (ref 2),less (ref 3) (ref 1),less (ref 3) (ref 1),
    less (ref 2) (.num 8),less (.num 2) (ref 3),less (ref 4) (ref 5),
    less (ref 5) (ref 4),less (ref 5) (.num 3)]
  let ws := propagate slots 1 6 qs
  let row := fun i => (List.range 9).filter (admitted ws i)
  return row 3 == [3,4,5] && row 1 == [4,5,6] && row 2 == [5,6,7] &&
    row 4 == [] && row 5 == [0,1,2] &&
    (schedule slots 1 6 qs.toArray).1[4]? == some 6 &&
    (List.range 7).all fun i => row i == (List.range 9).filter (admitted (propagate slots 1 6 qs.reverse) i)

-- Neither an out-of-window operand, a wrong sort, an open query
-- nor a disequality transmits a bound.
#guard Id.run do
  let qs := [less (ref 2) (.num 4),less (ref 0) (ref 2),less (ref 6) (ref 2),
    {less (ref 1) (ref 2) with arity := 1},⟨.app (.app .ne (ref 3)) (ref 2),"",0⟩]
  let ws := propagate slots 1 6 qs
  return admitted ws 2 0 && [0,1,3,6].all fun i => !admitted ws i 0

#print axioms ranked_link
#print axioms Chain.rises
#print axioms Chain.no_cycle
#print axioms inactive_unchanged
#print axioms upper_origin
#print axioms direct_weaker
#print axioms path_of_admitted
end No.LFSequencePlan.Numerals

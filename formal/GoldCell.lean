import GoldRaw

/- Partition by the chronological key at one position together with
   all oracle streams outside its group. On a first visit neither the
   new answer nor any subsequent choice is fixed by this partition. -/
namespace No.GoldCell
open NativeWorld (Tape hashes pool)
open NativeRaw (Support part member)
open NativeCalls (Program Entry Request)
open GoldRaw (Key key)
open GoldJournal (Reply observe)
open GoldBlind (Scoped)
open Classical
noncomputable section

def Apart (group : Support) (x y : NativeFri.Suite) :=
  ∀ g m, (g,m) ∉ group → ∀ n, NativeJoint.stream x g m n = NativeJoint.stream y g m n

def First {A : Type} (prog : Program A) (ω : Tape) (i : Nat) (trigger : Key)
    (group : Support) (pre : List Entry) :=
  ∃ e post, (prog.run (hashes ω)).1 = pre ++ e::post ∧ pre.length = i ∧
    key e.query = trigger ∧ ∀ x ∈ pre, key x.query ∉ group

variable {A : Type} {prog : Program A} {x y : Tape} {i horizon : Nat}
    {trigger : Key} {support group : Support} {pre : List Entry}

-- Replay just the strict prefix and the next request. Its reply need
-- not agree. Any earlier width on a member of the group is a use.
theorem First.replay (first : First prog x i trigger group pre)
    (apart : Apart group (hashes x) (hashes y)) : First prog y i trigger group pre := by
  induction prog generalizing i pre with
  | done => obtain ⟨_,_,eq,_⟩ := first; simp [Program.run] at eq
  | ask q next ih =>
    obtain ⟨e,post,eq,len,hit,unused⟩ := first
    cases pre with
    | nil =>
      have head := (List.cons.inj eq).1
      subst e
      exact ⟨⟨q,q.answer (hashes y)⟩,_,rfl,len,hit,unused⟩
    | cons a pre =>
      obtain ⟨head,tail⟩ := List.cons.inj eq
      subst a
      obtain ⟨fresh,rest⟩ := List.forall_mem_cons.mp unused
      have same : q.answer (hashes x) = q.answer (hashes y) := apart _ _ fresh _
      have prior : First (next (q.answer (hashes x))) x pre.length trigger group pre :=
        ⟨e,post,tail,rfl,hit,rest⟩
      obtain ⟨e',after,run,_,target,_⟩ := ih _ prior
      refine ⟨e',after,?_,len,target,unused⟩
      simp only [Program.run,← same,run,List.cons_append]

private def rest (support group : Support) := support.filter fun k => decide (k ∉ group)

private theorem outside {g m} (hx : x ∈ pool support horizon) (hy : y ∈ pool support horizon)
    (absent : (g,m) ∉ support) (n : Nat) :
    NativeJoint.stream (hashes x) g m n = NativeJoint.stream (hashes y) g m n := by
  have zero (j) : x (g,m,j) = y (g,m,j) :=
    (NativeWorld.zero hx (.inl absent)).trans (NativeWorld.zero hy (.inl absent)).symm
  have room : n ≤ n*32 := by omega
  rw [NativeWorld.read _ _ _ room,NativeWorld.read _ _ _ room]
  simp only [NativeWorld.blocks,zero]

private theorem apart_of_eq (hx : x ∈ pool support horizon) (hy : y ∈ pool support horizon)
    (same : observe hashes (rest support group) x = observe hashes (rest support group) y) :
    Apart group (hashes x) (hashes y) := by
  intro g m free n
  by_cases mem : (g,m) ∈ support
  · have known : (g,m) ∈ rest support group := List.mem_filter.mpr ⟨mem,decide_eq_true free⟩
    have hit := congrFun (congrFun (congrFun same g) m) n
    simpa only [observe,if_pos known] using hit
  · exact outside hx hy mem n

private def atKey (prog : Program A) (i : Nat) (x : Tape) :=
  (prog.run (hashes x)).1[i]?.map (fun e => key e.query)

private theorem at_first (first : First prog x i trigger group pre) :
    atKey prog i x = some trigger := by
  obtain ⟨e,post,eq,rfl,hit,_⟩ := first
  rw [atKey,eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,
    List.getElem?_cons_zero,Option.map_some,hit]

variable (family : Key → Support)

private def label (prog : Program A) (i : Nat) (support : Support) (x : Tape) :
    Option (Key × Reply) :=
  (atKey prog i x).map fun k => (k,observe hashes (rest support (family k)) x)

-- On a cell containing a first visit, fixing the chronological key
-- adds no restriction beyond fixing the outside streams themselves.
private theorem fiber (hx : x ∈ pool support horizon)
    (first : First prog x i trigger (family trigger) pre) :
    part (pool support horizon) (label family prog i support) (label family prog i support x) =
      part (pool support horizon) (observe hashes (rest support (family trigger)))
        (observe hashes (rest support (family trigger)) x) := by
  apply List.filter_congr
  intro y hy
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,label,at_first first,Option.map_some]
  constructor
  · intro same
    cases keyAt : atKey prog i y with
    | none => rw [keyAt] at same; contradiction
    | some k =>
      rw [keyAt,Option.map_some,Option.some.injEq,Prod.mk.injEq] at same
      obtain ⟨rfl,same⟩ := same
      exact same
  · intro same
    have later := first.replay (apart_of_eq hx hy same.symm)
    rw [at_first later,Option.map_some,same]

private theorem scope (x : Tape) (outside : Support) :
    Scoped hashes (pool support horizon)
      (part (pool support horizon) (observe hashes outside) (observe hashes outside x)) outside :=
  (Scoped.start hashes (pool support horizon)).branch (List.nil_subset _) _
    (fun _ _ same => GoldJournal.observed same) _

private theorem aggregate {T : Type} {s : List Tape} {bad : Tape → Prop} {N K : Nat}
    (f : Tape → T) (empty : T)
    (bound : ∀ x ∈ s, bad x →
      N * Distance.count (part s f (f x)) bad ≤ K * (part s f (f x)).length) :
    N * Distance.count s bad ≤ K * s.length := by
  have partition : SingleRun.Reveal f
      (fun t _ => N * Distance.count t bad ≤ K*t.length) s := by
    apply NativeRaw.reveal f empty (by simp [Distance.count,Distance.total])
    intro a _
    by_cases hit : ∃ x ∈ part s f a, bad x
    · obtain ⟨x,inCell,yes⟩ := hit
      obtain ⟨mem,rfl⟩ := member.mp inCell
      exact bound x mem yes
    · rw [Distance.count_zero (fun x mem yes => hit ⟨x,mem,yes⟩),Nat.mul_zero]
      exact Nat.zero_le _
  clear bound
  induction partition with
  | answer _ move => exact move
  | @split u l r split _ _ left right =>
    have eq : Distance.count u bad = Distance.count (l++r) bad := by
      rw [← Distance.filter_count,← Distance.filter_count]
      exact (split.filter _).length_eq
    rw [eq,Proximity.count_append,split.length_eq,List.length_append,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add left right

-- The event need only identify one first visit on each bad tape.
-- The estimate applies on its full fiber, including all refusals,
-- unused suffixes, and every alternative outcome after that visit.
theorem count {N K : Nat} {bad : Tape → Prop}
    (hit : ∀ ω ∈ pool support horizon, bad ω →
      ∃ trigger pre, First prog ω i trigger (family trigger) pre ∧ trigger ∈ family trigger)
    (cell : ∀ trigger pre s used, s ⊆ pool support horizon →
      (∀ ω ∈ s, First prog ω i trigger (family trigger) pre) →
      (∀ ω ∈ s, ∀ v ∈ s, Apart (family trigger) (hashes ω) (hashes v)) →
      Scoped hashes (pool support horizon) s used →
      (∀ k ∈ family trigger, k ∉ used) →
      N * Distance.count s bad ≤ K * s.length) :
    N * Distance.count (pool support horizon) bad ≤ K * (pool support horizon).length := by
  apply aggregate (label family prog i support) none
  intro x hx event
  obtain ⟨k,before,first,_⟩ := hit x hx event
  rw [fiber family hx first]
  apply cell k before _ (rest support (family k))
  · exact fun _ h => (member.mp h).1
  · intro y hy
    obtain ⟨mem,same⟩ := member.mp hy
    exact first.replay (apart_of_eq hx mem same.symm)
  · intro u hu v hv
    obtain ⟨a,left⟩ := member.mp hu
    obtain ⟨b,right⟩ := member.mp hv
    exact apart_of_eq a b (left.trans right.symm)
  · exact scope _ _
  · intro a mem known
    exact (of_decide_eq_true (List.mem_filter.mp known).2) mem

#print axioms First.replay
#print axioms count
end
end No.GoldCell

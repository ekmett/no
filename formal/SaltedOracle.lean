import AdaptiveBatch

/- Typed leaf inputs on a finite support fixed before the random
   table is sampled. All other independent coins, including salts
   and the parent oracle, are fixed throughout the argument. -/
namespace No.SaltedOracle
open SaltedBatch
noncomputable section

abbrev Oracle := Key → Word
abbrev Tape := Salts × Oracle

theorem alphabet_unique (d : Nat) : (List.finRange d).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp [Fin.ext_iff,Nat.ne_of_lt lt]

-- Finite independent choices in exactly the order used by
-- Schedule.independent. No executable constructs these populations.
section
variable {U : Type} [BEq U] [LawfulBEq U]

private def get (ks : List U) (vs : List Word) (x : U) :=
  vs[ks.idxOf x]?.getD 0

private noncomputable def tapes (ks : List U) : List (U → Word) :=
  (Sampling.draws (List.finRange (2^256)) ks.length).map (get ks)

private theorem drawn (n : Nat) (ws : List Word) :
    ws ∈ Sampling.draws (List.finRange (2^256)) n ↔ ws.length = n := by
  have letter (x : Word) : x ∈ List.finRange (2^256) :=
    List.mem_iff_getElem.mpr ⟨x.val,by simp,by rw [List.getElem_finRange]; rfl⟩
  generalize List.finRange (2^256) = letters at letter ⊢
  induction n generalizing ws with
  | zero => simp [Sampling.draws]
  | succ n ih =>
    cases ws <;> simp [Sampling.draws,List.mem_flatMap,List.mem_map,letter,ih]

private theorem distinct (n : Nat) (alphabet : List Word) (nd : alphabet.Nodup) :
    (Sampling.draws alphabet n).Nodup := by
  induction n with
  | zero => simp [Sampling.draws]
  | succ n ih =>
    rw [Sampling.draws]
    apply List.pairwise_flatMap.mpr
    constructor
    · exact fun _ _ => List.pairwise_map.mpr (ih.imp (fun ne eq => ne (List.cons.inj eq).2))
    · apply nd.imp
      intro x y ne a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact fun eq => ne (List.cons.inj eq).1

private theorem restore {ks : List U} {vs : List Word} (nd : ks.Nodup)
    (len : vs.length = ks.length) : ks.map (get ks vs) = vs := by
  induction ks generalizing vs with
  | nil => simp_all
  | cons k ks ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
    cases vs with
    | nil => simp at len
    | cons v vs =>
      rw [List.map_cons]
      conv => rhs; arg 2; rw [← ih rest (Nat.succ.inj len)]
      simp only [get,List.idxOf_cons,beq_self_eq_true,cond_true,List.getElem?_cons_zero,
        Option.getD_some,List.cons.injEq,true_and]
      apply List.map_congr_left
      intro i mem
      have ne : k ≠ i := fun eq => absent (eq ▸ mem)
      simp [get,List.idxOf_cons,beq_eq_false_iff_ne.mpr ne]

private theorem once {ks : List U} (nd : ks.Nodup) : (tapes ks).Nodup := by
  have alphabet := alphabet_unique (2^256)
  rw [tapes]
  have length := drawn
  generalize List.finRange (2^256) = seq at alphabet length ⊢
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (distinct ks.length _ alphabet)
  intro x y hx hy ne eq
  exact ne ((restore nd ((length _ _).mp hx)).symm.trans
    ((congrArg (fun f => ks.map f) eq).trans (restore nd ((length _ _).mp hy))))

private theorem allowed {ks : List U} {t : U → Word} :
    t ∈ tapes ks ↔ ∀ x, x ∉ ks → t x = 0 := by
  rw [tapes]
  have length := drawn
  generalize List.finRange (2^256) = seq at length ⊢
  constructor
  · intro hit x outside
    obtain ⟨vs,mem,rfl⟩ := List.mem_map.mp hit
    have after : ks.length ≤ ks.idxOf x := Nat.le_of_not_gt
      (fun h => outside (List.idxOf_lt_length_iff.mp h))
    rw [get,List.getElem?_eq_none (by rw [(length _ _).mp mem]; exact after)]
    rfl
  · intro off
    refine List.mem_map.mpr ⟨ks.map t,(length _ _).mpr (List.length_map ..),?_⟩
    funext x
    specialize off x
    induction ks with
    | nil => simp [get,off]
    | cons k ks ih =>
      by_cases eq : k = x
      · subst k; simp [get]
      · simp only [get,List.map_cons,List.idxOf_cons,beq_eq_false_iff_ne.mpr eq,cond_false,
          List.getElem?_cons_succ]
        exact ih (fun ha => off (by simp [ha,Ne.symm eq]))
end

private local instance keyEq : DecidableEq Key := Classical.typeDecidableEq _

variable (s : Schedule) (support : List Key)

noncomputable def backgrounds : List Oracle := tapes support

theorem background_member (o : Oracle) :
    o ∈ backgrounds support ↔ ∀ k, k ∉ support → o k = 0 := allowed

theorem background_unique (nd : support.Nodup) :
    (backgrounds support).Nodup := once nd

theorem background_length :
    (backgrounds support).length = (2^256)^support.length := by
  rw [backgrounds,tapes,List.length_map,Sampling.total,List.length_finRange]

noncomputable def population : List Tape :=
  s.independent.flatMap fun labels => (backgrounds support).map (labels,·)

theorem size : (population s support).length = (2^256)^(s.sites.length+support.length) := by
  rw [population,List.length_flatMap]
  simp only [List.length_map,List.map_const',List.sum_replicate_nat,
    Schedule.independent_size,backgrounds,tapes,Sampling.total,List.length_finRange,Nat.pow_add]

private theorem sites_unique : s.sites.Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro t _
    exact List.pairwise_map.mpr (List.nodup_range.imp fun ne eq => ne (Prod.mk.inj eq).2)
  · apply s.unique.imp
    intro x y ne a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact fun eq => ne (Prod.mk.inj eq).1

theorem unique (nd : support.Nodup) : (population s support).Nodup := by
  have labels : s.independent.Nodup := once (sites_unique s)
  have tables := background_unique support nd
  apply List.pairwise_flatMap.mpr
  constructor
  · intro t _
    exact List.pairwise_map.mpr (tables.imp fun ne eq => ne (Prod.mk.inj eq).2)
  · apply labels.imp
    intro x y ne a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact fun eq => ne (Prod.mk.inj eq).1

private theorem live (a : Site) : a ∈ s.sites ↔ s.live a := by
  rcases a with ⟨t,i⟩
  simp [Schedule.sites,Schedule.live,List.mem_flatMap]

theorem member (t : Tape) : t ∈ population s support ↔
    (∀ a, ¬s.live a → t.1 a = 0) ∧ (∀ k, k ∉ support → t.2 k = 0) := by
  have inSpace : t ∈ population s support ↔
      t.1 ∈ tapes s.sites ∧ t.2 ∈ tapes support := by
    change t ∈ ((tapes s.sites).flatMap fun a => (tapes support).map (a,·)) ↔ _
    cases t
    simp [List.mem_flatMap,List.mem_map]
  simp only [inSpace,allowed,live]

variable (rank : Site → Nat) (salts : Salts) (rows : Salts → SaltedBatch.Rows)

def input (labels : Salts) (a : Site) : Key := ⟨a,salts a,rows labels a⟩

def Covers :=
  ∀ labels a, s.live a → input salts rows labels a ∈ support

-- A stage can use all earlier occupied labels, but none from its
-- own stage. Give sites distinct ranks to order individual leaves.
def Causal :=
  ∀ a, s.live a → ∀ x y : Salts,
    (∀ b, s.live b → rank b < rank a → x b = y b) → rows x a = rows y a

-- The fixed stages bits, then trace and auxiliary, then helpers and
-- mask can use this restriction before running their row algorithms.
def staged (choose : Site → Salts → Encoding.Bytes) (labels : Salts) (a : Site) :=
  choose a fun b => if s.live b ∧ b.1.stage < a.1.stage then labels b else 0

theorem staged_causal (choose : Site → Salts → Encoding.Bytes) :
    Causal s (fun a => a.1.stage) (staged s choose) := by
  intro a _ x y earlier
  apply congrArg (choose a)
  funext b
  split
  · exact earlier _ ‹_ ∧ _›.1 ‹_ ∧ _›.2
  · rfl

-- One finite support suffices for any fixed finite family of row
-- strategies. Include any additional query inputs before sampling.
theorem manifest (plans : List (Salts → SaltedBatch.Rows)) (extra : List Key) :
    ∃ ks : List Key, ks.Nodup ∧ extra ⊆ ks ∧
      ∀ r ∈ plans, Causal s rank r → ∀ u, Covers s ks u r := by
  let honest := plans.flatMap fun r => s.independent.flatMap fun u =>
    s.independent.flatMap fun l => s.sites.map (input u r l)
  refine ⟨(extra ++ honest).eraseDups,Permutation.nodup_eraseDups _,
    fun _ mem => Permutation.mem_eraseDups.mpr (List.mem_append_left _ mem),?_⟩
  let restrict := fun (x : Salts) a => if s.live a then x a else 0
  have inside (x : Salts) : restrict x ∈ s.independent := by
    apply (allowed (ks:=s.sites)).mpr
    intro a outside
    exact if_neg (fun hit => outside ((live s a).mpr hit))
  intro r possible causal u l a active
  refine Permutation.mem_eraseDups.mpr (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨r,possible,List.mem_flatMap.mpr ⟨_,inside u,
    List.mem_flatMap.mpr ⟨_,inside l,List.mem_map.mpr ⟨a,(live s a).mpr active,?_⟩⟩⟩⟩
  have same : r (restrict l) a = r l a :=
    causal a active _ _ (fun _ hb _ => if_pos hb)
  unfold input
  rw [same,show restrict u a = u a from if_pos active]

-- Ordinary execution queries the chosen key at each site. Off-site
-- entries are zero as in Schedule.independent.
noncomputable def induced (oracle : Oracle) (a : Site) : Word :=
  if s.live a then
    oracle (input salts rows
      (fun b => if _lt : rank b < rank a then induced oracle b else 0) a)
  else 0
termination_by rank a

theorem answer (causal : Causal s rank rows) (oracle : Oracle) (a : Site) (onSite : s.live a) :
    induced s rank salts rows oracle a =
      oracle (input salts rows (induced s rank salts rows oracle) a) := by
  rw [induced,if_pos onSite]
  congr 1
  unfold input
  apply congrArg (Key.mk a (salts a))
  exact causal a onSite _ _ (fun _ _ lt => dif_pos lt)

-- The chosen key at a site cannot coincide with one at any other
-- site, regardless of equal salts or equal rows.
private def swap (chosen : Salts) (t : Tape) : Tape :=
  (fun a => if s.live a then t.2 (input salts rows chosen a) else t.1 a,
   fun k => if s.live k.site ∧ k = input salts rows chosen k.site then t.1 k.site else t.2 k)

private theorem put (chosen : Salts) (t : Tape) {a : Site} (onSite : s.live a) :
    (swap s salts rows chosen t).2 (input salts rows chosen a) = t.1 a :=
  if_pos ⟨onSite,rfl⟩

private theorem twice (chosen : Salts) (t : Tape) :
    swap s salts rows chosen (swap s salts rows chosen t) = t := by
  apply Prod.ext
  · funext a
    by_cases onSite : s.live a
    · exact (if_pos onSite).trans (put s salts rows chosen t onSite)
    · simp [swap,onSite]
  · funext k
    by_cases hit : s.live k.site ∧ k = input salts rows chosen k.site
    · simp only [swap,if_pos hit,if_pos hit.1]
      rw [← hit.2]
    · simp [swap,hit]

private theorem stays (all : Covers s support salts rows) (chosen : Salts)
    {t : Tape} (mem : t ∈ population s support) :
    swap s salts rows chosen t ∈ population s support := by
  obtain ⟨empty,absent⟩ := (member s support _).mp mem
  apply (member s support _).mpr
  constructor
  · intro a off
    simp [swap,off,empty a off]
  · intro k off
    have miss : ¬(s.live k.site ∧ k = input salts rows chosen k.site) :=
      fun hit => off (hit.2.symm ▸ all chosen k.site hit.1)
    simp [swap,miss,absent k off]

-- Exchange all pairs at the keys determined by the original labels.
-- The inverse instead chooses keys using ordinary, earlier replies.
private def program (t : Tape) := swap s salts rows t.1 t
private def undo (t : Tape) := swap s salts rows (induced s rank salts rows t.2) t

private theorem recover (causal : Causal s rank rows) {t : Tape}
    (mem : t ∈ population s support) (a : Site) :
    induced s rank salts rows (program s salts rows t).2 a = t.1 a := by
  by_cases onSite : s.live a
  · rw [answer s rank salts rows causal _ a onSite]
    have same : rows (induced s rank salts rows (program s salts rows t).2) a = rows t.1 a :=
      causal a onSite _ _ (fun b _ _ => recover causal mem b)
    unfold input
    rw [same]
    exact put s salts rows t.1 t onSite
  · rw [induced,if_neg onSite,((member ..).mp mem).1 a onSite]
termination_by rank a

private theorem left (causal : Causal s rank rows) {t : Tape} (mem : t ∈ population s support) :
    undo s rank salts rows (program s salts rows t) = t := by
  unfold undo
  rw [show induced s rank salts rows (program s salts rows t).2 = t.1 from
    funext (recover s support rank salts rows causal mem)]
  exact twice _ _ _ _ _

private theorem right (causal : Causal s rank rows) {t : Tape} (mem : t ∈ population s support) :
    program s salts rows (undo s rank salts rows t) = t := by
  have labels : (undo s rank salts rows t).1 = induced s rank salts rows t.2 := by
    funext a
    by_cases onSite : s.live a
    · exact (if_pos onSite).trans (answer s rank salts rows causal t.2 a onSite).symm
    · rw [induced,if_neg onSite]
      exact (if_neg onSite).trans (((member ..).mp mem).1 a onSite)
  unfold program
  rw [labels]
  exact twice _ _ _ _ _

private theorem perm (nd : support.Nodup) (all : Covers s support salts rows)
    (causal : Causal s rank rows) :
    ((population s support).map (program s salts rows)).Perm (population s support) := by
  classical
  have once := unique s support nd
  have nd' : ((population s support).map (program s salts rows)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ once
    intro a b ha hb ne eq
    have inj := congrArg (undo s rank salts rows) eq
    rw [left s support rank salts rows causal ha,left s support rank salts rows causal hb] at inj
    exact ne inj
  apply List.perm_iff_count.mpr
  intro t
  have iff : t ∈ (population s support).map (program s salts rows) ↔ t ∈ population s support := by
    constructor
    · intro hit
      obtain ⟨u,mem,rfl⟩ := List.mem_map.mp hit
      exact stays s support salts rows all _ mem
    · intro mem
      exact List.mem_map.mpr ⟨undo s rank salts rows t,stays s support salts rows all _ mem,
        right s support rank salts rows causal mem⟩
  simp only [nd'.count,once.count,iff]

variable (node : Parents)

theorem real_eq (t : Tape) :
    s.real ⟨salts,t.1,t.2,node⟩ (rows t.1) salts = (program s salts rows t).2 := by
  funext k
  cases k
  simp [Schedule.real,Schedule.salt,program,swap,input]

-- Equality in distribution even when the observer receives every
-- occupied label AND the entire leaf oracle. The extra label tape
-- on the right is ignored, retaining identical multiplicities.
theorem joint (nd : support.Nodup) (all : Covers s support salts rows)
    (causal : Causal s rank rows) :
    ((population s support).map fun t =>
      (t.1,s.real ⟨salts,t.1,t.2,node⟩ (rows t.1) salts)).Perm
    ((population s support).map fun t =>
      (induced s rank salts rows t.2,t.2)) := by
  have eq := (perm s support rank salts rows nd all causal).map
    (fun t => (induced s rank salts rows t.2,t.2))
  rw [List.map_map] at eq
  apply List.Perm.trans _ eq
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro t mem
  exact Prod.ext (funext (recover s support rank salts rows causal mem)).symm
    (real_eq s salts rows node t)

-- With the ordinary oracle, these are the digests of the actual
-- committed leaves. The prior labels are derived from those queries.
theorem occupied (causal : Causal s rank rows) (oracle : Oracle) :
    let labels := induced s rank salts rows oracle
    s.real ⟨salts,labels,oracle,node⟩ (rows labels) salts = oracle := by
  intro labels
  funext k
  rw [Schedule.real]
  split
  · obtain ⟨live,salt,row⟩ := ‹_ ∧ _ ∧ _›
    simp only [Schedule.salt,ite_self] at salt
    change labels k.site = oracle k
    rw [show labels k.site = oracle (input salts rows labels k.site) from
      answer s rank salts rows causal oracle _ live]
    apply congrArg oracle
    unfold input
    rw [← salt,← row]
  · rfl

open SaltedBatch.Schedule
variable {A V : Type} {n : Nat}
    (view : Roots → Salts → V) (see : Roots → Observer V A n)
    (pick : Roots → V → s.Choice)

-- Adaptive disclosure choices are made after the roots and view.
-- In either experiment all salts were fixed before commitment.
def execute (t : Tape) : A :=
  let c := Coins.mk salts t.1 t.2 node
  let roots := s.commit c (rows t.1) salts
  let v := view roots t.1
  (s.select (pick roots v)).actual c (rows t.1) salts (see roots) v

private theorem execute_eq (t : Tape) :
    execute s salts rows node view see pick t =
    execute s salts rows node view see pick
      (t.1,s.real ⟨salts,t.1,t.2,node⟩ (rows t.1) salts) := by
  simp only [execute,commit_eq,actual]
  rw [packets_eq _ _ _ (rows t.1) _ (fun _ _ _ => rfl),
      packets_eq _ _ _ (rows t.1) _ (fun _ _ _ => rfl)]
  have idempotent (choice : s.Choice) :
      (s.select choice).real ⟨salts,t.1,t.2,node⟩ (rows t.1) salts =
      (s.select choice).real ⟨salts,t.1,s.real ⟨salts,t.1,t.2,node⟩ (rows t.1) salts,node⟩
        (rows t.1) salts := by
    funext k
    simp [real,salt,select,Schedule.live]
    grind
  rw [idempotent]
  rfl

theorem adaptive (nd : support.Nodup) (all : Covers s support salts rows)
    (causal : Causal s rank rows) :
    ((population s support).map (execute s salts rows node view see pick)).Perm
    ((population s support).map fun t =>
      execute s salts rows node view see pick (induced s rank salts rows t.2,t.2)) := by
  have same := (joint s support rank salts rows node nd all causal).map
    (execute s salts rows node view see pick)
  rw [List.map_map,List.map_map] at same
  apply List.Perm.trans _ same
  exact List.Perm.of_eq (List.map_congr_left
    (fun t _ => execute_eq s salts rows node view see pick t))

#print axioms manifest
#print axioms adaptive
#print axioms size
#print axioms answer
#print axioms joint
#print axioms occupied
end
end No.SaltedOracle

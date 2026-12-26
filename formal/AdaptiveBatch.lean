import GoldView
import SaltedBatch

/- The geometry remains public and fixed. Each batch's requested indices
   are a function of the commitment roots and the simulated arithmetic
   observation. In particular they cannot depend on hidden salts or on
   external queries to their leaf addresses. -/
namespace No.SaltedBatch.Schedule
open LateMask
noncomputable section
set_option exponentiation.threshold 520

variable {X Y V A : Type} {k q n : Nat}

-- Both sides draw from fixed populations before applying the public
-- script. The list lengths may differ across sides, but never by script.
private theorem mixture {C : Type} (cs : List C) (xs : List X) (ys : List Y)
    (f : C → X → V) (g : C → Y → V)
    (law : ∀ c, Close k q (xs.map (f c)) (ys.map (g c))) :
    Close k q (FrameView.withMask cs f xs) (FrameView.withMask cs g ys) := by
  intro event
  have sum :
      B * (ys.length * Distance.count (FrameView.withMask cs f xs) event) ≤
      B * (xs.length * Distance.count (FrameView.withMask cs g ys) event) +
      (k*q*xs.length)*ys.length*cs.length := by
    induction cs with
    | nil => simp [FrameView.withMask,Distance.count,Distance.total]
    | cons c cs ih =>
      have one := law c event
      simp only [List.length_map] at one
      unfold FrameView.withMask at *
      rw [List.flatMap_cons,List.flatMap_cons,Proximity.count_append,Proximity.count_append,
        List.length_cons,Nat.mul_succ,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add]
      omega
  have len {T : Type} (h : C → T → V) (ts : List T) :
      (FrameView.withMask cs h ts).length = cs.length * ts.length := by
    simp [FrameView.withMask,List.length_flatMap,List.map_const',List.sum_replicate_nat]
  have scale := Nat.mul_le_mul_left cs.length sum
  rw [Nat.mul_add cs.length] at scale
  rw [len,len]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using scale

abbrev Roots := List Word

structure Choice (s : Schedule) where
  ids : Tag → List Nat
  bounded : ∀ t ∈ s.trees, Merkle.Batch.InRange (s.height t) (ids t)

variable (s : Schedule) (cs : List Coins) (xs : List X) (ys : List Y)
  (commitRows : X → Rows) (view : Roots → X → V) (sim : Roots → Y → V)
  (read : V → Rows) (see : Roots → Observer V A n)
  (pick : Roots → V → s.Choice)

def select (a : s.Choice) : Schedule := {s with ids := a.ids, bounded := a.bounded}

-- Start with the labels, select the sites to disclose, then assign the
-- two independent salt tapes. Recompute the roots on the committed rows.
def adaptive_execution :=
  (FrameView.withMask cs Prod.mk xs).flatMap fun (c,x) =>
    s.independent.map fun hidden =>
      let r := s.roots c.labels c.node
      let t := s.select (pick r (view r x))
      let roots := t.commit c (commitRows x) hidden
      t.actual c (commitRows x) hidden (see roots) (view roots x)

def adaptive_model :=
  (FrameView.withMask cs Prod.mk ys).map fun (c,y) =>
    let roots := s.roots c.labels c.node
    let v := sim roots y
    (s.select (pick roots v)).simulator c (read v) (see roots) v

theorem adaptive_initialized (near : ∀ r, Close k q (xs.map (view r)) (ys.map (sim r)))
    (cover : ∀ r x, x ∈ xs →
      (s.select (pick r (view r x))).Covers (commitRows x) (read (view r x))) :
    Close 1 (k*q + 2^256*n) (s.adaptive_execution cs xs commitRows view see pick)
      (s.adaptive_model cs ys sim read see pick) := by
  let labeled := fun c : Coins => s.roots c.labels c.node
  let showView := fun (c : Coins) x => (c,view (labeled c) x)
  let showSim := fun (c : Coins) y => (c,sim (labeled c) y)
  have prior := mixture cs xs ys showView showSim (k:=k) (q:=q) (by
    intro c
    simpa only [List.map_map,showView,showSim,Function.comp_def] using
      (near (labeled c)).map (c,·))
  let expose := fun p : Coins × X => showView p.1 p.2
  have replace : FrameView.withMask cs showView xs =
      (FrameView.withMask cs Prod.mk xs).map expose := by
    simp [FrameView.withMask,expose,List.map_flatMap,Function.comp_def]
  rw [replace] at prior
  let batch := fun z : Coins × V => s.select (pick (labeled z.1) z.2)
  let release := fun z : Coins × V => (batch z).simulator z.1 (read z.2) (see (labeled z.1)) z.2
  have ref : s.adaptive_model cs ys sim read see pick =
      (FrameView.withMask cs showSim ys).map release := by
    simp [adaptive_model,FrameView.withMask,release,batch,showSim,labeled,List.map_flatMap,
      Function.comp_def]
  rw [ref]
  unfold adaptive_execution
  simp only [commit_eq]
  apply lift expose (fun p u => (batch (expose p)).actual p.1 (commitRows p.2) u
    (see (labeled p.1)) (view (labeled p.1) p.2)) release prior
  intro p hp
  obtain ⟨c,_,mem⟩ := List.mem_flatMap.mp hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  let t := batch (expose (c,x))
  exact t.observe c _ _ (cover (labeled c) x hx) t.independent_fresh _ _

-- Deferred salt allocation has the same law as fixing all the salts
-- before choosing the opened sites. Retain an unused independent copy
-- in the comparison so the two enumerations have equal multiplicities.
open GoldView.Script (groups)

private def pair (ts : List X) (f : X → X → A) :=
  ts.flatMap fun x => ts.map (f x)

private theorem swap (us : List X) (vs : List Y) (f : X → Y → List A) :
    (us.flatMap fun u => vs.flatMap (f u)).Perm
      (vs.flatMap fun v => us.flatMap (fun u => f u v)) := by
  have h := (MaskedView.swap us vs f).flatten
  simpa only [List.flatMap_def,List.flatten_flatten,List.map_map,Function.comp_def] using h

private theorem step (alphabet : List X) (m : Nat) (f : List X → List X → A) :
    (pair (Sampling.draws alphabet (m+1)) f).Perm
      (alphabet.flatMap fun x => alphabet.flatMap fun y =>
        pair (Sampling.draws alphabet m) fun xs ys => f (x::xs) (y::ys)) := by
  simp only [pair,Sampling.draws,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,
    List.map_map,Function.comp_def]
  apply groups
  intro x _
  exact swap (Sampling.draws alphabet m) alphabet
    (fun xs y => (Sampling.draws alphabet m).map fun ys => f (x::xs) (y::ys))

private def splice (takeLeft : Site → Bool) : List Site → List X → List X → List X
  | i::is, x::xs, y::ys => (if takeLeft i then x else y) :: splice takeLeft is xs ys
  | _, _, _ => []

private theorem splice_perm (alphabet : List X) (takeLeft : Site → Bool) (is : List Site)
    (f : List X → A) :
    (pair (Sampling.draws alphabet is.length) fun xs ys => f (splice takeLeft is xs ys)).Perm
      (pair (Sampling.draws alphabet is.length) fun xs _ => f xs) := by
  induction is generalizing f with
  | nil => simp [pair,Sampling.draws,splice]
  | cons i is ih =>
    rw [List.length_cons]
    apply (step _ _ _).trans
    apply List.Perm.trans _ (step _ _ _).symm
    cases h : takeLeft i
    · apply (swap _ _ _).trans
      apply groups
      intro x _
      apply groups
      intro y _
      simpa only [splice,h,if_false,Bool.false_eq_true] using ih (fun xs => f (x::xs))
    · apply groups
      intro x _
      apply groups
      intro y _
      simpa only [splice,h,if_true] using ih (fun xs => f (x::xs))

private theorem splice_read (choose : Site → Bool) (is : List Site)
    (xs ys : List X) (z : X) (i : Site)
    (left : xs.length = is.length) (right : ys.length = is.length) :
    (splice choose is xs ys)[is.idxOf i]?.getD z =
      if choose i then xs[is.idxOf i]?.getD z else ys[is.idxOf i]?.getD z := by
  induction is generalizing xs ys with
  | nil => simp_all [splice]
  | cons j is ih =>
    cases xs <;> cases ys <;> simp at left right
    rename_i x xs y ys
    by_cases eq : j = i
    · subst j; simp [splice]
    · simp only [List.idxOf_cons,beq_eq_false_iff_ne.mpr eq,cond_false,splice,
        List.getElem?_cons_succ,ih xs ys left right]

private theorem drawn {ts : List X} {xs : List X} {m : Nat}
    (mem : xs ∈ Sampling.draws ts m) : xs.length = m := by
  induction m generalizing xs with
  | zero => simp [Sampling.draws] at mem; simp [mem]
  | succ m ih =>
    obtain ⟨_,_,inTail⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,tail,rfl⟩ := List.mem_map.mp inTail
    simp [ih tail]

-- This applies separately for each choice of roots and arithmetic view,
-- before any access to the salt tapes. All rows use their absolute sites.
theorem allocation (f : Salts → A) :
    (s.independent.flatMap fun u =>
      s.independent.map fun v => f (fun i => if s.shown i then u i else v i)).Perm
    (s.independent.flatMap fun u => s.independent.map fun _ => f u) := by
  let choose := fun a => decide (s.shown a)
  let get := fun (l : List Word) (a : Site) => l[s.sites.idxOf a]?.getD 0
  have perm := splice_perm (List.finRange (2^256)) choose s.sites (fun xs => f (get xs))
  simp only [independent,List.flatMap_map,List.map_map,Function.comp_def]
  apply List.Perm.trans _ perm
  apply List.Perm.of_eq
  rw [pair,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro xs hx
  apply List.map_congr_left
  intro ys hy
  apply congrArg f
  funext i
  simp only [get,splice_read choose s.sites xs ys 0 i (drawn hx) (drawn hy),choose,
    decide_eq_true_eq]

variable (background : Key → Word) (node : Parents)

-- In this order every salt is fixed before producing even the first
-- root. The same tape supplies all later leaf and oracle reads.
def prior_execution :=
  s.independent.flatMap fun labels => xs.flatMap fun x =>
    s.independent.flatMap fun salts =>
      let c := Coins.mk salts labels background node
      let roots := s.commit c (commitRows x) salts
      let v := view roots x
      let t := s.select (pick roots v)
      s.independent.map fun _ => t.actual c (commitRows x) salts (see roots) v

theorem prior_perm :
    (s.adaptive_execution (s.draws background node) xs commitRows view see pick).Perm
      (s.prior_execution xs commitRows view see pick background node) := by
  simp only [adaptive_execution,draws,FrameView.withMask,List.flatMap_assoc,List.flatMap_map,
    prior_execution,commit_eq]
  apply (swap _ _ _).trans
  apply groups
  intro labels _
  apply (swap _ _ _).trans
  apply groups
  intro x _
  let roots := s.roots labels node
  let v := view roots x
  let t := s.select (pick roots v)
  let f := fun u => t.actual ⟨u,labels,background,node⟩ (commitRows x) u (see roots) v
  apply List.Perm.trans _ (t.allocation f)
  apply groups
  intro u _
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro a _
  exact t.actual_salt ⟨u,labels,background,node⟩ (commitRows x) a (see roots) v

theorem prior (near : ∀ r, Close k q (xs.map (view r)) (ys.map (sim r)))
    (cover : ∀ r x, x ∈ xs →
      (s.select (pick r (view r x))).Covers (commitRows x) (read (view r x))) :
    Close 1 (k*q + 2^256*n)
      (s.prior_execution xs commitRows view see pick background node)
      (s.adaptive_model (s.draws background node) ys sim read see pick) := by
  have ready := s.adaptive_initialized (s.draws background node) xs ys commitRows
    view sim read see pick near cover
  exact (FrameView.permute ready.symm
    (s.prior_perm xs commitRows view see pick background node)).symm

#print axioms allocation
#print axioms adaptive_initialized
#print axioms prior
end
end No.SaltedBatch.Schedule

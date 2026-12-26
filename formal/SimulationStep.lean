import SimulationTape

/- One disclosure using an ideal label table and one branch's random
   tapes. No enumeration or hidden row map enters the step. Calls to
   the two public FRI builders use their existing specifications. -/
namespace No.SimulationStep
open SimulationTape ProtectedPrefix ProtectedSetup ProtectedPrivacy
open ProtectedWeights (weights streams bytes early)
open SaltedBatch (Word Parents Salts)
open SaltedBatch.Schedule (Roots)
open ProtectedSelection (Protocol)
open LinkedComplete (Field generator)
open NativeProjection (Selection)
open GoldView.Script (groups)
open Encoding (Bytes)
noncomputable section
set_option exponentiation.threshold 520

abbrev trees (P : Record.Plan) := ProtectedBatch.schedule (height P) (gold P)
abbrev Labels := Protocol.Labels

-- Walk at most the five descriptor tags, never a list of all sites.
def offset (depth : SaltedBatch.Tag → Nat) (a : SaltedBatch.Site) :
    List SaltedBatch.Tag → Nat
  | [] => 0
  | t :: ts =>
    if t = a.1 ∧ a.2 < 2^depth t then a.2
    else offset depth a ts + 2^depth t

theorem offset_eq (h : SaltedBatch.Tag → Nat) (a : SaltedBatch.Site)
    (ts : List SaltedBatch.Tag) :
    offset h a ts = (ts.flatMap fun t => (List.range (2^h t)).map (t,·)).idxOf a := by
  rcases a with ⟨s,i⟩
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [offset,List.flatMap_cons,List.idxOf_append]
    have test : (s,i) ∈ (List.range (2^h t)).map (t,·) ↔ t = s ∧ i < 2^h t := by simp; exact and_comm
    simp only [test]
    split
    · rename_i ok
      obtain ⟨rfl,lt⟩ := ok
      symm
      apply (List.findIdx_eq (by simpa using lt)).mpr
      exact ⟨by simp,fun j hj => by simp [Nat.ne_of_lt hj]⟩
    · rw [ih,List.length_map,List.length_range]

-- The same offsets address independent label and opened-salt tapes.
-- Inline the producer so each partial application captures the schedule
-- and array once, before the individual site lookups.
@[macro_inline] def table (P : Record.Plan) (xs : List Word) : Labels :=
  let s := trees P
  let a := xs.toArray
  fun i => a[offset s.height i s.trees]?.getD 0

def words (P : Record.Plan) := Sampling.draws (List.finRange (2^256)) (trees P).sites.length

theorem tables (P : Record.Plan) : (words P).map (table P) = (trees P).independent := by
  unfold table
  simp only [words,List.getElem?_toArray,offset_eq,SaltedBatch.Schedule.independent,
    SaltedBatch.Schedule.sites]

variable {P : Record.Plan} (p : Prefix) (lim : Limits P)
    {sel : Selection} {u : Field sel} (ok : Chosen P sel u)
    (node : Parents) (labels : Labels)

-- Compute each root by a bottom-up reduction of its ideal leaf labels.
-- The second component counts one parent call per internal node.
def reduce (t : SaltedBatch.Tag) (base : Nat) : Nat → Word × Nat
  | 0 => (labels (t,base),0)
  | h+1 =>
    let (x,n) := reduce t base h
    let (y,m) := reduce t (base+2^h) h
    (node t x y,n+m+1)

theorem reduce_eq (t : SaltedBatch.Tag) (base h : Nat) :
    reduce node labels t base h =
      (Merkle.root ⟨fun z => labels (t,z.1),node t⟩
        (Merkle.Batch.segment (fun _ => ((0 : Word), ([] : Bytes))) base h),2^h-1) := by
  induction h generalizing base with
  | zero => rfl
  | succ h ih =>
    simp only [reduce,ih,Merkle.Batch.segment,Merkle.root,Prod.mk.injEq,true_and]
    have pos := Nat.two_pow_pos h
    rw [Nat.pow_succ]
    omega

def reductions (P : Record.Plan) :=
  (trees P).trees.map fun t => reduce node labels t 0 ((trees P).height t)

theorem roots_eq (P : Record.Plan) :
    (reductions node labels P).map Prod.fst = (trees P).roots labels node := by
  rw [reductions,List.map_map]
  simp only [Function.comp_def,reduce_eq]
  rfl

-- Reuse the five prefix roots. Only requested rows consult the arithmetic
-- view. Every missing sibling is a reduction of ideal leaf labels.
def packets (s : SaltedBatch.Schedule) (roots : Roots) (salts : Salts)
    (read : SaltedBatch.Rows) : SaltedBatch.Schedule.View :=
  (s.trees.zip roots).map fun (t,digest) =>
    let ids := Merkle.Batch.ordered (s.ids t)
    let path := Merkle.Batch.route 0 (s.height t) ids
    let payload := ids.flatMap fun i => word (salts (t,i)) ++ read (t,i)
    let hashes := path.flatMap fun (k,i) => word (reduce node labels t (i <<< k) k).1
    some (digest,payload ++ hashes)

private theorem sameRoot (t : SaltedBatch.Tag) (base h : Nat) (v : Nat → Word × Bytes) :
    Merkle.root ⟨fun z => labels (t,z.1),node t⟩ (Merkle.Batch.segment v base h) =
      (reduce node labels t base h).1 := by
  induction h generalizing base with
  | zero => rfl
  | succ h ih =>
    simp only [Merkle.Batch.segment,Merkle.root,reduce,ih]

private theorem paired {I X Y : Type} (ts : List I) (f : I → X) (g : I × X → Y) :
    (ts.zip (ts.map f)).map g = ts.map fun i => g (i,f i) := by
  induction ts <;> simp_all

theorem packets_eq (s : SaltedBatch.Schedule) (salts : Salts)
    (read : SaltedBatch.Rows) (background : SaltedBatch.Key → Word) :
    packets node labels s (s.roots labels node) salts read =
      s.simulate ⟨salts,labels,background,node⟩ read := by
  unfold packets SaltedBatch.Schedule.roots SaltedBatch.Schedule.simulate
  rw [paired]
  apply List.map_congr_left
  intro t ht
  let H : Merkle.Batch.Digests (Word × Bytes) Word := ⟨fun z => labels (t,z.1),node t⟩
  let v := fun i => (salts (t,i),read (t,i))
  let emit := fun pkt : Merkle.Batch.Packet (Word × Bytes) Word =>
    (pkt.commitment,Merkle.Batch.encode (fun (x,row) => word x ++ row) word pkt)
  change some (Merkle.root H (Merkle.Batch.segment (fun _ => (0,[])) 0 (s.height t)),_) =
    (Merkle.Batch.produce H v (s.height t) (s.skip t) (s.ids t)).map emit
  rw [Merkle.Batch.packet _ _ _ _ (s.bounded t ht)]
  simp only [Option.map_some,emit,Merkle.Batch.encode,List.flatMap_map,Merkle.Batch.atNode,
    H,sameRoot]
  rfl

-- The policy's two proof arguments use the geometry lemmas; their
-- values play no role in sampling. In particular, no population of
-- masks or free cells is needed to choose a disclosure.
def observation (roots : Roots) (x : AdaptiveMerkle.Reference (script lim ok)) :=
  let a := script lim ok
  let d := streams p P sel u
  let pick := d.policy a (weights p P sel u) (generator sel (GoldRequest.active P+2049))
    ((layout P).shift sel) (ProtectedDraws.Profile.cert P sel lim.native)
    (ProtectedDraws.Profile.domain (run p lim ok) lim.native)
    (ProtectedDraws.Profile.room (run p lim ok))
  AdaptiveMerkle.simulate a pick (early p P sel u) (d.observer a) roots x

def disclose (roots : Roots) (salts : Salts) (x : AdaptiveMerkle.Reference (script lim ok)) : Option Bytes :=
  let o := observation p lim ok roots x
  let ids := (streams p P sel u).ids roots o
  let batch := (trees P).select (ProtectedBatch.choice (height P) (gold P) ids.1 ids.2)
  let codec := ProtectedBatch.codec sel ((layout P).latePoint sel) (layout P).earlyPoint
  let rows := ScalarView.Script.read codec o
  bytes p P sel u roots o (packets node labels batch roots salts rows)

def one (roots : Roots) (salt : List Word) (t : Tape (script lim ok)) : Option Bytes :=
  disclose p lim ok node labels roots (table P salt) (decode (script lim ok) t)

variable (background : SaltedBatch.Key → Word)

private theorem direct (salt : Salts) (x : AdaptiveMerkle.Reference (script lim ok)) :
    let c := (run p lim ok).c
    let roots := (trees P).roots labels node
    let o := AdaptiveMerkle.simulate c.p c.policy c.early c.ask roots x
    disclose p lim ok node labels roots salt x =
      ((trees P).select (c.openings.pick roots o)).simulator ⟨salt,labels,background,node⟩
        (ScalarView.Script.read c.codec o) (c.see roots) o := by
  dsimp only
  rw [ProtectedPrivacy.simulated p lim ok]
  unfold disclose
  dsimp only
  apply congrArg (bytes p P sel u ((trees P).roots labels node) (observation p lim ok _ x))
  exact packets_eq node labels _ salt _ background

-- The law uses all possibilities only in order to compare finite
-- populations. Its individual output is evaluated by one above.
def branch := (words P).flatMap fun salt =>
  (population (script lim ok)).map (one p lim ok node labels ((trees P).roots labels node) salt)

theorem branch_perm :
    (branch p lim ok node labels).Perm
      ((run p lim ok).c.model labels background node) := by
  let a := script lim ok
  have perm := SimulationTape.exact a
  simp only [branch,ProtectedBranch.Config.model,SaltedBatch.Schedule.branchModel,
    SaltedBatch.Schedule.adaptive_model,SaltedBatch.Schedule.branchCoins,FrameView.withMask]
  rw [← tables]
  simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  apply groups
  intro salt _
  apply List.Perm.trans _ (perm.map _)
  rw [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro t _
  exact direct p lim ok node labels background (table P salt) (decode a t)

-- First consume labels and run the public prefix exactly once. Only a
-- successful field and point selection asks for arithmetic randomness.
inductive Action (P : Record.Plan) where
  | stop
  | draw {sel : Selection} (a : ScalarView.Script P sel Goldilocks.F GoldCubic.E)
      (send : List Word → Tape a → Option Bytes)

def start : Action P :=
  let roots := (reductions node labels P).map Prod.fst
  let bits := roots[0]?.getD 0
  let trace := roots[1]?.getD 0
  let aux := roots[2]?.getD 0
  match field p P bits with
  | none => .stop
  | some sel =>
    match h : outside p P sel bits trace aux with
    | none => .stop
    | some _ =>
      let chosen := accepted p h
      .draw (script lim chosen) (one p lim chosen node labels roots)

def Action.law : Action P → List (Option Bytes)
  | .stop => [none]
  | .draw a send => (words P).flatMap fun salt => (population a).map (send salt)

theorem start_perm :
    (start p lim node labels).law.Perm
      (((protocol p P (scripts p lim)).modelAt background node labels).map release) := by
  unfold start Protocol.modelAt Protocol.path
  rw [roots_eq]
  dsimp only [protocol,trees]
  cases choice : field p P (((ProtectedBatch.schedule (height P) (gold P)).roots labels node)[0]?.getD 0)
  · exact List.Perm.refl _
  rename_i sel
  dsimp only
  split
  · rename_i h
    rw [h]
    exact List.Perm.refl _
  rename_i u h
  simp only [h]
  have yes := accepted p h
  rw [show (scripts p lim).build sel u = some (run p lim yes) by
    simp only [scripts,scriptsWith,dif_pos yes,run]]
  simp only [List.map_map,Function.comp_def,release,List.map_id']
  exact branch_perm p lim yes node labels background

-- Branch sizes depend on the selected field. Reindexing the sampler
-- must preserve each conditional probability, including point failures.
open DependentMixture in
theorem mixture {I J X Y : Type} (is : List I) (index : I → J) (f : I → List X)
    (g : J → List Y) (read : Y → X)
    (eq : ∀ i, (f i).Perm ((g (index i)).map read)) :
    (mix is f).Perm ((mix (is.map index) g).map read) := by
  have lengths (i) : (g (index i)).length = (f i).length := by
    simpa only [List.length_map] using (eq i).length_eq.symm
  have size : width (is.map index) g = width is f := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [width,List.map_cons,List.foldr_cons,lengths] at ih ⊢
      rw [ih]
  simp only [mix,size,List.flatMap_map,List.map_flatMap]
  apply groups
  intro i _
  simp only [pad,lengths,List.map_flatten,List.map_replicate]
  generalize width is f / (f i).length = k
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons]
    exact (eq i).append ih

-- A public one-tape sampler first reads the labels, then requests a
-- suffix in the selected field or immediately returns none.
def prepare (xs : List Word) := start p lim node (table P xs)

-- Symbolic law only. Neither prepare nor its continuation constructs
-- the mixture or computes a common denominator for branch sizes.
def law := DependentMixture.mix (words P) fun xs => (prepare p lim node xs).law

theorem model_perm : (law p lim node).Perm (ProtectedPrivacy.model p lim background node) := by
  unfold law ProtectedPrivacy.model ProtectedSelection.Protocol.model
  rw [← tables]
  exact mixture _ (table P) _ _ release (fun _ => start_perm p lim node _ background)

end
#print axioms offset_eq
#print axioms roots_eq
#print axioms packets_eq
#print axioms branch_perm
#print axioms start_perm
#print axioms model_perm
end No.SimulationStep

import LFProducerBridge
import LFProducerRecoverySound
import LFGroundLinkSound

/- Recover the same LF term at both ends. The bounded grammar
   certifies the proposed syntax only. The record and exact event annotations
   belong to the already selected application program. -/
namespace No.LFProducer
set_option autoImplicit false
open Explicit (Raw)
open LFRelative

variable {source path : String} {ws : List Nat}
variable {p : Preflight source path} {e : Raw} {old : Applications.Target source path}

namespace Direct
open Ground
variable {rs : List Rule} {level : Heights} {g h depth : Nat}
  {before after : Budget}

private theorem first_match {fuel left : Nat} {r : Rule}
    (ok : choose level h rs fuel = some (r,left)) :
    (rs.filter (viable level h)).head? = some r := by
  induction rs generalizing fuel with
  | nil => contradiction
  | cons x xs ih =>
    rw [choose] at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · rename_i yes
      cases ok
      simp [yes]
    · rename_i no
      simpa [List.filter_cons,no] using ih ok

private theorem assembled {build : Nat → Nat → Budget → Option (Raw × Budget)}
    {needs : List Nat} {a : Raw}
    (typed : ∀ {k d b x z}, build k d b = some (x,z) → Ground.Derives rs k h x)
    (ok : arguments build needs depth before a = some (e,after)) :
    ∃ ts, Args rs h needs ts ∧ Eliminators.apps a ts = e := by
  induction needs generalizing depth before a with
  | nil =>
    cases ok
    exact ⟨[],.nil,rfl⟩
  | cons k ks ih =>
    obtain ⟨⟨x,b⟩,head,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ts,children,eq⟩ := ih tail
    exact ⟨x::ts,.cons (typed head) children,eq⟩

theorem tree_ok (ok : tree (Forest.index rs) level h g depth before = some (e,after)) :
    Ground.Derives rs g h e := by
  induction h generalizing g depth before e after with
  | zero => contradiction
  | succ h ih =>
    rw [tree,Forest.lookup] at ok
    obtain ⟨⟨r,work⟩,head,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    have found := (List.mem_filter.mp (List.mem_of_mem_head? (first_match head))).1
    obtain ⟨mem,goal⟩ := List.mem_filter.mp found
    obtain ⟨ts,children,rfl⟩ := assembled (h:=h) (rs:=rs) (fun hit => ih hit) ok
    rw [← of_decide_eq_true goal]
    exact .node mem children

theorem linear_ok {a : Ground.Open.Spec} {s : Source} {frame : Nat}
    (src : Ground.Open.extract s = some a) (rank : Ranks (Open.product a) level)
    (ok : linear a (Open.product a) level (Open.key .one a.goal) frame = some e) :
    ∃ u, s.signature.check s.goal e = some u ∧ Usage.run u [] = some [] := by
  unfold linear at ok
  obtain ⟨ss,forest,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i pick found
  obtain ⟨term,decoded,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  rw [sites] at forest
  have good := Ground.Open.plant_ok forest
  obtain ⟨coh,used⟩ := (Ground.Open.open_valid_iff good).mp (Counts.sound found)
  obtain ⟨_,built,_⟩ := realized good coh
  cases Option.some.inj (decoded.symm.trans (built.decode good))
  obtain ⟨_,paid,perm⟩ := Ground.Open.charged good rank coh built a.cut
  obtain ⟨u,typed,usage⟩ := Ground.Open.replay src paid
  exact ⟨u,typed,usage.mpr (perm.trans used)⟩

-- Count the actual occurrences allocated in the result. The arity
-- charged at a node pays for every application in its spine.
open EventText.CoreReduct
variable {idx : Forest.Index} {r : Rule} {height k room : Nat} {f t : Raw}

private theorem charge {left fuel : Nat} (hit : choose level height rs fuel = some (r,left)) :
    left + r.args.length + 1 ≤ fuel := by
  induction rs generalizing fuel with
  | nil => contradiction
  | cons x xs ih =>
    rw [choose] at hit
    obtain ⟨_,ok,hit⟩ := Option.bind_eq_some_iff.mp hit
    simp [guard] at ok
    split at hit
    · cases hit; omega
    · have := ih hit; omega

def Spent (room : Nat) (before after : Budget) (t : Raw) : Prop :=
  after.work < before.work ∧ after.nodes + (dimensions t).1 = before.nodes ∧ (dimensions t).2 ≤ room

private theorem charged {build : Nat → Nat → Budget → Option (Raw × Budget)} {args : List Nat}
    (bounded : ∀ {k d b x z}, build k d b = some (x,z) → Spent d b z x)
    (initial : (dimensions f).2 ≤ room) (hit : arguments build args room before f = some (t,after)) :
    after.work ≤ before.work ∧ after.nodes + (dimensions t).1 =
      before.nodes + (dimensions f).1 + args.length ∧ (dimensions t).2 ≤ room+args.length := by
  induction args generalizing room before f with
  | nil =>
    cases hit
    exact ⟨Nat.le_refl _,rfl,initial⟩
  | cons k ks ih =>
    obtain ⟨⟨e,mid⟩,first,tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨work,cost,size⟩ := bounded first
    have eq : dimensions (.app f e) = Index.Dimensions.join (dimensions f) (dimensions e) := rfl
    have app : (dimensions (.app f e)).2 ≤ room + 1 := by
      rw [eq,Index.Dimensions.join]
      exact Nat.succ_le_succ (Nat.max_le.mpr ⟨initial,size⟩)
    have := ih app tail
    rw [eq,Index.Dimensions.join] at this
    rw [List.length_cons]
    omega

theorem tree_spent (hit : tree idx level height k room before = some (t,after)) :
    Spent room before after t := by
  induction height generalizing k room before t after with
  | zero => contradiction
  | succ h ih =>
    rw [tree] at hit
    obtain ⟨⟨r,left⟩,choice,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,ok,hit⟩ := Option.bind_eq_some_iff.mp hit
    simp [guard] at ok
    have paid := charge choice
    have small : (dimensions (.atom r.head)).2 ≤ room-r.args.length := by
      change 1 ≤ _
      omega
    have seen := charged (fun hit => ih hit) small hit
    simp only [Rule.needs,List.length_map,show dimensions (.atom r.head) = (1,1) from rfl] at seen
    unfold Spent
    omega

theorem closed_size (hit : closed rs level k = some t) :
    (dimensions t).1 ≤ 32768 ∧ (dimensions t).2 ≤ 256 := by
  unfold closed at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨_,left⟩,run,eq⟩ := Option.bind_eq_some_iff.mp hit
  cases eq
  obtain ⟨_,nodes,depth⟩ := tree_spent run
  exact ⟨Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq nodes),depth⟩
#print axioms tree_spent
#print axioms closed_size
end Direct

theorem candidate_ok (hit : candidate p = some e) :
    ∃ u, p.s.signature.check p.s.goal e = some u ∧ Usage.run u [] = some [] := by
  unfold candidate at hit
  obtain ⟨⟨spec,rs,g⟩,problem,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨level,rank,hit⟩ := Option.bind_eq_some_iff.mp hit
  unfold Ground.problem at problem
  split at problem
  · rename_i src
    cases problem
    dsimp only at hit
    unfold Direct.closed at hit
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨_,_⟩,tree,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact Ground.typed src (Direct.tree_ok tree)
  · obtain ⟨a,src,eq⟩ := Option.bind_eq_some_iff.mp problem
    cases eq
    exact Direct.linear_ok src (Ground.levels_ok rank) hit

theorem candidate_eligible (hit : candidate p = some e) :
    eligible old p := by
  obtain ⟨_,problem,_⟩ := Option.bind_eq_some_iff.mp hit
  unfold Ground.problem at problem
  unfold eligible
  split at problem
  · rename_i yes
    simp [yes]
  · obtain ⟨_,yes,_⟩ := Option.bind_eq_some_iff.mp problem
    simp [yes]

theorem projection (hit : project old p e = some ws) :
    recover old p ws = some e ∧ Record.check old.program.tape ws = true ∧
      ∃ (n : Names old p) (term : Raw) (graph : EventText.Graph), ∃ o,
        names old p = some n ∧ n.forward e = some term ∧
        EventText.sourceGraph old.header term = some graph ∧
        old.program.openGraph graph = some o ∧ o.words = ws ∧
        Record.prepare old.program.tape ws = some o.xs ∧
        Recovery.decode (Record.values o.xs) old.program = some term ∧
        old.program.Reads graph (Record.values o.xs) ∧
        old.program.Annotated graph (Record.values o.xs) ∧
        old.program.Valid (Record.values o.xs) := by
  simp [project,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨n,found,term,typed,graph,generated,o,opened,read,rfl⟩ := hit
  have exactTerm : Recovery.decode (Record.values o.xs) old.program = some term := by
    simp [recoverReady,guard,Option.bind_eq_some_iff] at read
    obtain ⟨raw,decoded,_,back,_,_,_,_,rfl⟩ := read
    cases Option.some.inj ((n.forward_backward back).symm.trans typed)
    exact decoded
  rw [recover_eq found,recoverWith_eq n o.ready o.checked]
  exact ⟨read,o.checked,n,term,graph,o,found,typed,generated,opened,rfl,o.ready,exactTerm,o.origin,
    old.program.annotation opened,old.program.sound o.ready o.checked⟩

-- The first projection keeps its exact assignment. Only a failed
-- projection or a missing proposal permits use of the selected rule.
def Proposed (old : Applications.Target source path) (p : Preflight source path) (e : Raw) :=
  candidate p = some e ∨ (prior old p = none ∧ routed old p = some e)

theorem preserved (hit : prior old p = some ws) : solve old p = some ws := by
  rw [solve,hit]; rfl

theorem solve_iff : solve old p = some ws ↔
    ∃ e, Proposed old p e ∧ project old p e = some ws := by
  constructor
  · intro hit
    cases first : prior old p with
    | some oldWords =>
      cases Option.some.inj ((preserved first).symm.trans hit)
      obtain ⟨e,found,ok⟩ := Option.bind_eq_some_iff.mp first
      exact ⟨e,.inl found,ok⟩
    | none =>
      rw [solve,first] at hit
      obtain ⟨e,found,ok⟩ := Option.bind_eq_some_iff.mp hit
      exact ⟨e,.inr ⟨first,found⟩,ok⟩
  rintro ⟨e,found,hit⟩
  rcases found with candidate | ⟨miss,route⟩
  · exact preserved (Option.bind_eq_some_iff.mpr ⟨_,candidate,hit⟩)
  rw [solve,miss,route]
  exact hit

theorem solved_caller (hit : solve old p = some ws) :
    ∃ e, recover old p ws = some e ∧ Proposed old p e ∧
      ∃ u, p.s.signature.check p.s.goal e = some u ∧ Usage.run u [] = some [] := by
  obtain ⟨term,search,projected⟩ := solve_iff.mp hit
  have found := (projection projected).1
  exact ⟨term,found,search,(recovered_exact found).2⟩

theorem solved_eligible (hit : solve old p = some ws) : eligible old p := by
  obtain ⟨_,search,_⟩ := solve_iff.mp hit
  rcases search with hit|⟨_,hit⟩
  · exact candidate_eligible hit
  unfold eligible
  apply Bool.or_eq_true_iff.mpr
  right
  unfold routed at hit
  split at hit <;> try contradiction
  rename_i s parsed c eq
  rw [eq]
  obtain ⟨r,found,_⟩ := Option.bind_eq_some_iff.mp hit
  exact Option.isSome_iff_exists.mpr ⟨_,found⟩

theorem solve_ok (hit : solve old p = some ws) :
    Record.check old.program.tape ws = true ∧ (recover old p ws).isSome := by
  obtain ⟨e,_,projected⟩ := solve_iff.mp hit
  obtain ⟨same,ok,_⟩ := projection projected
  exact ⟨ok,Option.isSome_iff_exists.mpr ⟨e,same⟩⟩

theorem solved_link (hit : solve old p = some ws) :
    old.checkLink old.text (Compare.words ws ++ "\n") none = some true := by
  have ok := (solve_ok hit).1
  have printed := (GoldValues.printed old.decoded ok).1
  simp [Applications.Target.checkLink,guard,GoldValues.render] at printed ⊢
  simp [printed,ok]

#print axioms candidate_ok
#print axioms projection
#print axioms preserved
#print axioms solve_iff
#print axioms solved_caller
#print axioms solved_eligible
#print axioms solve_ok
#print axioms solved_link

end No.LFProducer

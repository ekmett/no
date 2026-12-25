import ScheduleSource

/- A replay graph contains only the declarations used by the proof and
   its claim. Resolve them independently of their addresses in the full
   frozen graph. Only the latter determines declaration priority. -/
namespace No.Coverage.Schedule.Source.Replay
open Data
open RuleTree (Term)

def locate (d : Checked) (g : Rows) (t : Term) :=
  patternAt g (required d) 0 (Ground.quoteTerm (required d) t)

private theorem applied {ns g i p} {xs : Row}
    (ok : patternAt g ns 0 (xs.foldl P.app p) = some i) :
    ∃ j, patternAt g ns 0 p = some j ∧ Spine g ns 0 j xs i ∧ j ≤ i ∧
      ∀ x ∈ xs, ∃ k, patternAt g ns 0 x = some k ∧ k < i := by
  induction xs generalizing p with
  | nil => exact ⟨i,ok,.nil,Nat.le_refl _,by simp⟩
  | cons x xs ih =>
    rw [List.foldl_cons] at ok
    obtain ⟨j,app,tail,le,rest⟩ := ih ok
    simp [patternAt,Option.bind_eq_some_iff] at app
    obtain ⟨f,fn,k,arg,node⟩ := app
    have edge := app_ok node
    refine ⟨f,fn,.cons (pattern_ok arg) edge tail,
      Nat.le_trans (Nat.le_of_lt edge.1) le,List.forall_mem_cons.mpr ⟨?_,rest⟩⟩
    exact ⟨k,arg,Nat.lt_of_lt_of_le edge.2.1 le⟩

-- In particular, the position of a recursive proof counts the erased
-- arguments before it. Earlier premise proofs also consume positions.
theorem located {d g r args i} (known : r ∈ required d)
    (read : locate d g (.app r args) = some i) :
    (∃ e, named g r = some e ∧ Spine g (required d) 0 e.slot
      (args.map fun a => Ground.quoteTerm (required d) a.2) i) ∧
    ∀ (j : Nat) b t, args[j]? = some (b,t) → ∃ k, locate d g t = some k ∧ k < i := by
  rw [locate,Ground.quoteTerm] at read
  obtain ⟨j,start,spine,_,children⟩ := applied read
  simp [Ground.symbol,patternAt,Ground.address known,guard,Option.bind_eq_some_iff] at start
  obtain ⟨e,entry,rfl⟩ := start
  refine ⟨⟨e,entry,spine⟩,?_⟩
  intro n b t hit
  exact children _ (List.mem_map_of_mem (List.mem_of_getElem? hit))

-- Follow subterms of this particular root. A matching declaration or
-- application elsewhere in a graph does not count as a selected call.
inductive Visit (d : Checked) (g : Rows) (proof : Term) (root : Nat) : Term → Nat → Prop where
  | top : Visit d g proof root proof root
  | premise {name args i k t} {j : Nat} :
      Visit d g proof root (.app name args) i →
      locate d g (.app name args) = some i →
      args[j]? = some (false,t) → locate d g t = some k → k < i →
      Visit d g proof root t k

def active (d : Checked) (g : Rows) :=
  d.group.members.all fun q => q.clauses.all fun r =>
    (named g r.name).all fun e => (clause d r).any fun fs =>
      walk g d.names (.claim q.family r.inputs r.result) 0 e.ty fs

-- The ordinal belongs to the declaring family. The two graph slots
-- can differ even when their complete telescopes agree.
def chosen (d : Checked) (source g : Rows) (proof : Term) (root : Nat) : Fold.Policy :=
  fun q r xs =>
    Fold.First xs q.clauses r ∧
    ∃ (j ordinal : Nat) (fs : List Field) (slot ty : Nat) (e : Entry) (args : RuleTree.Spine) (i : Nat),
    q.clauses[j]? = some r ∧ (order source (ruleNames q))[j]? = some r.name ∧
    (entries source)[ordinal]? = some ⟨r.name,slot,ty⟩ ∧
    clause d r = some fs ∧ ty < slot ∧ source[slot]? = some s!"const {r.name} {ty}" ∧
    Reads source d.names (.claim q.family r.inputs r.result) 0 ty fs ∧
    (∃ sub, xs = request sub r.inputs ∧ args.length = r.slots.length ∧
      ∀ j h, r.slots[j]? = some (.param h) →
        ∃ t, d.parameter q r sub j t ∧ args[j]? = some (h,t)) ∧
    Visit d g proof root (.app r.name args) i ∧ locate d g (.app r.name args) = some i ∧
    named g r.name = some e ∧ Constant g r.name e.slot ∧
    Reads g d.names (.claim q.family r.inputs r.result) 0 e.ty fs ∧
    Spine g (required d) 0 e.slot (args.map fun a => Ground.quoteTerm (required d) a.2) i

theorem ordered_calls {metadata d source g proof root f xs y t}
    (aligned : Aligned metadata source d) (used : active d g)
    (run : Fold.Execution d.group d.parameter Data.ordered f xs y t) {i}
    (visited : Visit d g proof root t i) (read : locate d g t = some i) :
    Fold.Execution d.group d.parameter (chosen d source g proof root) f xs y t := by
  induction run generalizing i with
  | @apply q r s args member owner first len params placed _ ih =>
    have known : r.name ∈ required d :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,member,List.mem_map_of_mem owner⟩)
    obtain ⟨⟨e,entry,spine⟩,child⟩ := located known read
    refine .apply member owner ?_ len params placed ?_
    · obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp owner
      obtain ⟨pos,fs,domains,slot,ty,declared,lt,row,chain⟩ := (aligned.members _ member).rule hit
      obtain ⟨ordinal,original⟩ := List.mem_iff_getElem?.mp
        (List.mem_of_find?_eq_some declared)
      have body := List.all_eq_true.mp (List.all_eq_true.mp used q member) r owner
      rw [entry,domains] at body
      exact ⟨first,j,ordinal,fs,slot,ty,e,args,i,hit,pos,original,domains,lt,row,chain,
        ⟨s,rfl,len,params⟩,visited,read,entry,
        ⟨_,named_ok entry⟩,walked body,spine⟩
    · intro c hc u hit
      obtain ⟨k,found,lt⟩ := child _ _ _ hit
      exact ih c hc u hit (.premise visited read hit found lt) found

-- Only used labels must be present here. Check their actual telescopes,
-- including argument visibility which is absent from application rows.
private def referenced (g : Rows) (ns : List String) (label : String)
    (fields : List Field) (target : Subject) :=
  (named g label).all fun e => walk g ns target 0 e.ty fields

def declarations (d : Checked) (g : Rows) :=
  decide ((labels g).Nodup ∧ ∀ name ∈ labels g, name ∈ required d) &&
    (d.sorts.all fun (k,ps) => (labelAt d k).any fun label =>
      referenced g d.names label (ps.map parameter) .universe) &&
    (d.sig.all fun (k,t) => (labelAt d k).any fun label =>
      referenced g d.names label (t.params.map parameter) (.pattern t.result)) &&
    (d.group.members.all fun q => referenced g d.names q.family (relation d q) .universe) &&
    active d g

def goal (d : Checked) (args : List Term) (y : Term) :=
  Term.app d.group.root (spine d args ++ [(false,y)])

-- The query annotation is supplied by the source checker, separately
-- from the replay DAG. The check row must address the complete goal
-- and the exact proof returned by the ordered interpreter.
def checkGraph (metadata : List String) (frozen plan : String) (words : List String)
    (query graph : String) : Option String := do
  let d ← Source.check metadata frozen plan
  let (xs,args) ← prepare d words
  let w ← Fold.produce (program d) xs
  let answer ← emit d w.value
  let footer :: pattern :: nodes := (← EventText.tableBody "NO-LF-1" graph 1048576).reverse | failure
  let g := nodes.reverse
  guard (pattern = query ∧ query.startsWith "query " ∧ declarations d g)
  let ty ← locate d g (goal d args answer)
  let proof ← locate d g w.proof
  guard (footer = s!"check {ty} {proof}")
  return Fold.proofText d.group.root (spine d args) answer w.proof

private theorem produced {d metadata frozen plan words xs args w answer}
    (linked : Source.check metadata frozen plan = some d)
    (input : prepare d words = some (xs,args))
    (run : Fold.produce (program d) xs = some w)
    (out : emit d w.value = some answer) :
    Source.certificate metadata frozen plan words =
      some (Fold.proofText d.group.root (spine d args) answer w.proof) := by
  rw [Source.certificate,linked,Option.bind_eq_bind,Option.bind_some,issue,Fold.option_ok]
  change (Fold.require (prepare d words) >>= fun a =>
    Fold.printRun (program d) a.1 (spine d a.2)) = .ok _
  rw [Fold.bind_ok]
  exact ⟨(xs,args),Fold.require_ok.mpr input,Fold.print_ok.mpr ⟨w,run,answer,out,rfl⟩⟩

theorem linked {metadata frozen plan words query graph text}
    (ok : checkGraph metadata frozen plan words query graph = some text) :
    ∃ d source g ty root xs args y answer proof,
      Source.check metadata frozen plan = some d ∧ Valid d ∧
      Source.certificate metadata frozen plan words = some text ∧ Printed d words text ∧
      EventText.tableBody "NO-LF-1" frozen 1048576 = some source ∧ Aligned metadata source d ∧
      EventText.tableBody "NO-LF-1" graph 1048576 =
        some (g ++ [query,s!"check {ty} {root}"]) ∧
      declarations d g ∧ prepare d words = some (xs,args) ∧ emit d y = some answer ∧
      Pattern g (required d) 0 (Ground.quoteTerm (required d) (goal d args answer)) ty ∧
      Pattern g (required d) 0 (Ground.quoteTerm (required d) proof) root ∧
      Fold.Execution d.group d.parameter (chosen d source g proof root) d.group.root xs y proof ∧
      text = Fold.proofText d.group.root (spine d args) answer proof := by
  unfold checkGraph at ok
  obtain ⟨d,sourceRead,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨xs,args⟩,input,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨w,run,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨answer,out,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨lines,graphRead,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  case h_2 => cases ok
  next footer pattern nodes layout =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨rfl,_,decls⟩,ty,claim,root,term,rfl,rfl⟩ := ok
    obtain ⟨_,valid,source,read,agree⟩ := Source.checked sourceRead
    have same := produced sourceRead input run out
    have given : arguments d.sig (inputs d) xs := by
      simp [prepare,guard,Option.bind_eq_some_iff] at input
      obtain ⟨_,_,_,typed,_,_,_,rfl,rfl⟩ := input
      exact typed
    have order := (ordered_ground (program:=program d) valid rfl rfl given run).2
    have used := (Bool.and_eq_true_iff.mp decls).2
    have derive := ordered_calls agree used order .top term
    have report := same
    rw [Source.certificate,sourceRead,Option.bind_eq_bind,Option.bind_some] at report
    refine ⟨d,source,nodes.reverse,ty,root,xs,args,w.value,answer,w.proof,
      sourceRead,valid,same,issued valid report,read,agree,?_,decls,input,out,pattern_ok claim,pattern_ok term,derive,rfl⟩
    rw [graphRead,← List.reverse_reverse lines,layout]
    simp

#print axioms ordered_calls
#print axioms linked
end No.Coverage.Schedule.Source.Replay

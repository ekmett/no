import AmbientWorld
import MixedGround

/- Run the ordinary first-matching interpreter under fresh symbols.
   Print object arguments at their original lexical addresses. The same
   clause must be first after reopening, including at recursive calls. -/
namespace No.Coverage.Schedule.Data.Live.Ambient

def program (d : Checked) (ctx : Context) : Fold.Program :=
  ⟨d.group,Source.required d ++ ((List.range ctx.length).map fun i => s!"var {i+1}"),
    object d ∘ reopen d⟩

-- A typed closed object can contain only constructor labels and actual
-- markers for this context. In particular no two such labels collapse.
theorem reclose {d ctx x ty} (typed : Typed (extend d ctx) x ty) :
    act (close d) (reopen d x) = x := by
  let good := fun k => decide (act (close d) (reopen d (.symbol k)) = .symbol k)
  have allowed (k t) (hit : (extend d ctx).lookup k = some t) : good k := by
    rcases split hit with old | ⟨i,a,_,rfl,_⟩
    · simp [good,reopen,known old,act]
    · apply decide_eq_true
      change act (close d) (reopen d (close d i)) = close d i
      rw [local_ref]; rfl
  have safe := (has_append typed [] allowed).2
  have closed := typed.closed
  clear typed
  induction x with
  | var => contradiction
  | symbol => exact of_decide_eq_true safe
  | app f x ih jh =>
    simp only [Closed,vars,List.append_eq_nil_iff] at closed
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp safe
    rw [reopen,act,ih l closed.1,jh r closed.2]

private theorem first {d ctx ps xs r rs} (inp : arguments (extend d ctx) ps xs)
    (hit : Fold.First xs rs r) : Fold.First (xs.map (reopen d)) rs r := by
  obtain ⟨len,fields⟩ := arguments_iff.mp inp
  have original : request (close d) (xs.map (reopen d)) = xs := by
    rw [request,List.map_map]
    refine List.map_congr_left (g:=id) (fun x h => ?_) |>.trans (List.map_id _)
    obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp h
    have lt : j < ps.length := len ▸ (List.getElem?_eq_some_iff.mp pos).choose
    obtain ⟨v,hit,typed⟩ := fields j _ (List.getElem?_eq_getElem lt)
    cases Option.some.inj (pos.symm.trans hit)
    exact reclose typed
  obtain ⟨pre,post,eq,earlier⟩ := hit
  refine ⟨pre,post,eq,?_⟩
  intro a mem u same
  apply earlier a mem (act (close d) ∘ u)
  rw [← same,request,request,List.map_map] at original
  simpa only [request,Function.comp_def,compose] using original

theorem reopen_execution {d ctx f xs y t} (ok : Covered d ctx)
    (proof : Fold.Execution d.group (program d ctx).parameter ordered f xs y t)
    (given : arguments (extend d ctx) (d.family f).params xs) :
    Typed (extend d ctx) y (act (assignment xs) (d.family f).result) ∧
    Fold.Execution d.group (argument d ctx) ordered f (xs.map (reopen d)) (reopen d y) t := by
  induction proof with
  | @apply p r s a member owner order len params placed _ ih =>
    obtain ⟨known,out,children⟩ := inferClause (Q:=fun c =>
      ∀ u, a[c.position]? = some (false,u) →
        Fold.Execution d.group (argument d ctx) ordered c.family
          ((request s c.inputs).map (reopen d)) (reopen d (act s c.result)) u)
      ok.rules (Group.coverage ok.steps member) member owner given (by
        intro c mem input
        obtain ⟨u,hit⟩ := placed c mem
        exact ⟨(ih c mem u hit input).1,fun v pos => (ih c mem v pos input).2⟩)
    have clear := ok.unchanged p member r owner
    simp only [unchanged,Bool.and_eq_true,List.all_eq_true,Option.any_eq_true] at clear
    obtain ⟨⟨⟨lhs,rhs⟩,calls⟩,bindings⟩ := clear
    have next := first given order
    rw [requests lhs] at next
    rw [requests lhs,commute rhs]
    refine ⟨out,.apply member owner next len ?_ placed ?_⟩
    · intro i h hit
      have mem := Fold.parameter hit
      obtain ⟨a,slot,typed⟩ := known i mem
      obtain ⟨b,pos,stable⟩ := bindings i mem
      cases Option.some.inj (slot.symm.trans pos)
      have valid := (recovered ok.valid typed).1
      rw [commute stable s] at valid
      obtain ⟨u,print,atIx⟩ := params i h hit
      exact ⟨u,⟨a,slot,valid,print⟩,atIx⟩
    · intro c mem u hit
      obtain ⟨left,right⟩ := calls _ mem
      have child := children c mem u hit
      rw [requests left,commute right] at child
      exact child

def choose (d : Checked) (ctx : Context) (x : P) :=
  Fold.produce (program d ctx) [act (close d) x]

theorem chosen {d ctx p x w} (ok : covers d ctx) (member : p ∈ d.group.members)
    (root : p.family = d.group.root)
    (given : argumentsAt d.sig (env ctx) (d.family p.family).params [x])
    (run : choose d ctx x = some w) :
    typed d ctx p.family x (reopen d w.value) ∧
    Fold.Execution d.group (argument d ctx) ordered p.family [x] (reopen d w.value) w.proof := by
  have valid := covered ok
  have respects : Fold.Respects (program d ctx) ordered := by
    intro q mem row r args hit
    exact (Fold.selected_first (Data.head_bound (d:=d) mem
      (Group.coverage valid.steps mem)) hit).1
  obtain ⟨input,left⟩ := close_arguments valid member given
  have proof : Fold.Execution d.group (program d ctx).parameter ordered d.group.root
      (request (close d) [x]) w.value w.proof := Fold.producedWith respects run
  rw [← root] at proof
  obtain ⟨answer,exec⟩ := reopen_execution valid proof input
  have priorResult := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (valid.families p member)).1).1
  have obj := (recovered valid.valid answer).1
  rw [commute priorResult,assigned,left] at obj
  rw [left] at exec
  exact ⟨Bool.and_eq_true_iff.mpr ⟨given,obj⟩,exec⟩

#print axioms chosen
#print axioms reopen_execution
#print axioms reclose
end No.Coverage.Schedule.Data.Live.Ambient

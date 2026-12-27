import ChoiceResolvedPair
import ChoiceResolvedGuardSound
import ChoiceCompareSound
import ChoiceViewSound
import ChoiceViewChecksSound
import ChoiceViewEqualitySound

namespace No.ChoiceRelation.Resolved
set_option autoImplicit false
open ChoiceTape (Within)
open Partial (Reduction)

variable {base i : Nat} {rows : List Data} {js full : List Nat}
    {p q : Reduction} {cs : List GuardCheck} {ps : List PairCheck}

private theorem read_prefix {head : List Nat} (before : full.take head.length = head)
    (lt : i < head.length) : full[i]? = head[i]? := by
  have h := congrArg (fun l : List Nat => l[i]?) before
  simpa [List.getElem?_take,lt] using h

private def directAt (base : Nat) (rows : List Data) (i : Nat) :=
  (endpoints base rows).toArray[i]?.getD ⟨i,[]⟩

private theorem direct_lookup (earlier : Earlier base rows) (wc : Within (widths rows) js)
    (before : full.take js.length = js) (lt : i < rows.length)
    (terminal : (rows.map fun r => r.values.all (fun v => decide (v < base))).toArray[i]?.getD false = true) :
    (directAt base rows i).lookup full = (computed base rows js)[i]? := by
  have len : js.length = rows.length := by simpa [widths] using wc.length_eq
  obtain ⟨r,j,v,hit,digit,label⟩ := selected wc lt
  have key := (computes earlier wc).2 i r j v hit digit label
  simp only [List.getElem?_toArray,List.getElem?_map,hit,Option.map_some,Option.getD_some] at terminal
  have small := of_decide_eq_true (List.all_eq_true.mp terminal v (List.mem_of_getElem? label))
  have original := read_prefix before (i:=i) (by omega)
  simp [directAt,endpoints,List.getElem?_zipIdx,hit,Endpoint.lookup,original,digit,label,
    key,result,Resolved.key,small]

private def codedAt (base : Nat) (rows : List Data) (i : Nat) : Endpoint :=
  ⟨rows.length+i,vocabulary base rows⟩

private theorem coded_lookup (earlier : Earlier base rows) (wc : Within (widths rows) js)
    (before : full.take (numbered base rows js).length = numbered base rows js) (lt : i < rows.length) :
    (codedAt base rows i).lookup full = (computed base rows js)[i]? := by
  have len : js.length = rows.length := by simpa [widths] using wc.length_eq
  obtain ⟨bounded,recovered⟩ := encode earlier wc (computes earlier wc)
  have bound : i < (rank base rows (computed base rows js)).length := by
    simpa [bounded.length_eq,slots] using lt
  have digit := List.getElem?_eq_getElem bound
  obtain ⟨k,inList,entry⟩ := lookup bounded digit
  rw [recovered] at entry
  have h := read_prefix before (i:=rows.length+i) (by simp [numbered,len,bound])
  rw [numbered,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,digit] at h
  simp [codedAt,Endpoint.lookup,h,inList,entry]

private theorem labels_iff (t : PairTest) (a b : Option Nat) :
    (∃ x y, a = some x ∧ b = some y ∧ Ordered.numeric x ∧ Ordered.numeric y ∧
      (if decide (t = .lt) then x < y else x ≠ y)) ↔
    (∃ m n, a = some (m+1) ∧ b = some (n+1) ∧ m < 2^256 ∧ n < 2^256 ∧ t.accept m n) := by
  rcases a with _|(_|x) <;> rcases b with _|(_|y) <;> cases t <;>
    simp [Ordered.numeric,PairTest.accept] <;> omega

private theorem observation (atRow : Nat → Endpoint) (fits : pairFits rows ps)
    (len : js.length = rows.length) (before : full.take js.length = js)
    (values : ∀ c ∈ ps, ∀ i, (i = c.guard.x ∨ i = c.guard.y) →
      i < rows.length → (atRow i).lookup full = (computed base rows js)[i]?) :
    (∀ r ∈ ps.map (fun c => c.rule atRow), r.Holds full) ↔
      PairHolds ps js (computed base rows js) := by
  simp only [List.forall_mem_map,PairHolds]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro mem
  obtain ⟨a,b,earlier,_⟩ := of_decide_eq_true (List.all_eq_true.mp fits c mem)
  simp only [PairCheck.rule,Ordered.Rule.Holds,read_prefix before (i:=c.site) (by omega),
    values c mem _ (.inl rfl) (by omega),values c mem _ (.inr rfl) (by omega),labels_iff]

private abbrev Primary (base : Nat) (rows : List Data) (cs : List GuardCheck) (js : List Nat) :=
  Valid base rows js ∧ Holds cs js (computed base rows js)

private structure Stage (base : Nat) (rows : List Data) (cs : List GuardCheck) (ps : List PairCheck)
    (p : Reduction) (rules : List Ordered.Rule) : Prop where
  ordered : Earlier base rows
  unchanged : ∀ js : List Nat, js.length = rows.length → (p.lift js).take rows.length = js
  complete : ∀ js, Primary base rows cs js → ChoiceRelation.Valid p.sizes p.tests (p.lift js)
  exact : ∀ full, ChoiceRelation.Valid p.sizes p.tests full →
    Primary base rows cs (full.take rows.length) ∧ p.lift (full.take rows.length) = full
  endpoints : ∀ js, Valid base rows js →
    ((∀ r ∈ rules, r.Holds (p.lift js)) ↔
      PairHolds ps js (computed base rows js))

private theorem localStage {v : Local.Plan} {rules : List Ordered.Rule}
    {names unary : List Partial.Link} {es : List Local.Equation}
    (valid : sane base rows) (fit : pairFits rows ps)
    (built : Local.build base rows (Local.roots base rows cs ps) = some v)
    (links : Local.splitLinks base rows v.views = some (names,es))
    (checks : Local.guardLinks (widths rows) v.views cs = some unary)
    (placed : Partial.lower (widths rows ++ v.sizes) (v.links ++ names ++ unary) = some p)
    (joined : Local.constrain p es = some q)
    (pairs : Local.pairRules v.views ps = some rules) :
    Stage base rows cs ps (Local.wrap base rows v q) rules := by
  obtain ⟨ss,pre,batch,rfl⟩ := Local.constrained joined
  have ordered := (sane_ok valid).prior
  have ok {js : List Nat} (bounded : Within (widths rows) js) :=
    Local.build_ok built ordered bounded (computes ordered bounded)
  obtain ⟨fits,placedEq⟩ := Partial.lowered placed
  have check {js : List Nat} (bounded : Within (widths rows) js) :
      ((∀ l ∈ v.links ++ names ++ unary,
        l.Agrees (js ++ v.draw js (computed base rows js))) ∧
       (∀ P ∈ es.map Local.Equation.Holds,
         P (p.lift (js ++ v.draw js (computed base rows js))))) ↔ Primary base rows cs js := by
    have proof := ok bounded
    let draw := v.draw js (computed base rows js)
    have done := (proof.exact draw [] (by simp [draw,Local.Plan.draw])).mpr rfl
    rw [List.append_nil] at done
    let tail := Partial.aux (v.links ++ names ++ unary) (js ++ draw)
    have read := proof.reads tail
    rw [List.append_assoc] at read
    have eq := Local.splitLinks_iff links valid bounded (computes ordered bounded) read
    rw [←List.append_assoc] at eq
    have kept : (∀ l ∈ names, l.Agrees (js ++ draw ++ tail)) ↔
        ∀ l ∈ names, l.Agrees (js ++ draw) := by
      apply forall_congr'
      intro l
      apply forall_congr'
      intro mem
      have a := fits l (by simp [mem])
      have bound := bounded.append done.1
      obtain ⟨_,x,_⟩ := Switch.chosen bound a.1
      obtain ⟨_,y,_⟩ := Switch.chosen bound a.2
      simp only [Partial.Link.Agrees,Endpoint.lookup,Switch.older x tail,Switch.older y tail,x,y]
    rw [kept] at eq
    have head := proof.reads []
    rw [List.append_nil] at head
    rw [List.forall_mem_append,List.forall_mem_append,
      Local.guardLinks_iff checks bounded head,List.forall_mem_map,placedEq]
    exact ⟨fun h => ⟨eq.mp ⟨h.1.1.2,h.2⟩,h.1.2⟩,fun h =>
      ⟨⟨⟨done.2,(eq.mpr h.1).1⟩,h.2⟩,(eq.mpr h.1).2⟩⟩
  refine ⟨ordered,?_,?_,?_,?_⟩
  · intro js len
    simp only [placedEq,Local.wrap,Ordered.join,Ordered.finish,Partial.reduce]
    rw [List.append_assoc,List.append_assoc,←len,List.take_left]
  · rintro js ⟨baseOK,unaryOK⟩
    have bounded := baseOK.choose_spec.within
    have extra := ((ok bounded).exact (v.draw js (computed base rows js)) []
      (by simp [Local.Plan.draw])).mpr rfl
    obtain ⟨tests,eqs⟩ := (check bounded).mpr ⟨baseOK,unaryOK⟩
    exact (Ordered.join_complete pre batch
      (Partial.lower_complete placed ⟨bounded.append extra.1,tests⟩).1 eqs).1
  · intro full accepted
    obtain ⟨core,holds,rest⟩ := (Ordered.join_exact pre batch).mp accepted
    obtain ⟨⟨bounded,tested⟩,same⟩ := (Partial.lower_exact placed).mp core
    obtain ⟨js,extra,split,bound,room⟩ := Within.append_iff.mp bounded
    have len : js.length = rows.length := by simpa [widths] using bound.length_eq
    rw [split] at tested same
    have localLinks := (List.forall_mem_append.mp (List.forall_mem_append.mp tested).1).1
    have size : extra.length = v.nodes.size := by simpa [Local.Plan.sizes] using room.length_eq
    have saved := ((ok bound).exact extra [] size).mp ⟨room,by simpa using localLinks⟩
    have keep : full.take rows.length = js := by
      have width : rows.length ≤ (widths rows ++ v.sizes).length := by simp [widths]
      have width' : rows.length ≤ p.sizes.length := by simp [placedEq,Partial.reduce,widths]
      have prefixEq :
          ((full.take p.sizes.length).take (widths rows ++ v.sizes).length).take rows.length =
          full.take rows.length := by rw [List.take_take,Nat.min_eq_left width,
            List.take_take,Nat.min_eq_left width']
      rw [←prefixEq,split,←len,List.take_left]
    rw [keep]
    subst extra
    rw [←same] at holds rest
    exact ⟨(check bound).mp ⟨tested,holds⟩,rest⟩
  · intro js original
    have bound := original.choose_spec.within
    have covers : ∀ c ∈ ps, c.site < (widths rows).length := by
      intro c mem
      simpa [widths] using (of_decide_eq_true (List.all_eq_true.mp fit c mem)).2.2.1
    simp only [placedEq,Local.wrap,Ordered.join,Ordered.finish,Partial.reduce]
    rw [List.append_assoc,List.append_assoc]
    apply Local.pairRules_iff pairs bound covers
    rw [←List.append_assoc]
    exact (ok bound).reads _

variable {room : Reduction → Bool}

private theorem pairRoutes (hit : pairLower base rows cs ps room = some q) :
    (ps = [] ∧ guardedLower base rows cs = some q) ∨
    ∃ p rules, Stage base rows cs ps p rules ∧ Ordered.lower p rules = some q := by
  unfold pairLower at hit
  split at hit
  · exact .inl ⟨List.isEmpty_iff.mp (by assumption),(Option.filter_eq_some_iff.mp hit).1⟩
  simp only [guard,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,_,_,_,_,step,run⟩ := hit
  simp at step
  obtain ⟨valid,unary,fits⟩ := step
  right
  split at run
  · rename_i direct
    obtain ⟨p,prior,done⟩ := Option.bind_eq_some_iff.mp run
    refine ⟨p,_,?_,(Option.filter_eq_some_iff.mp done).1⟩
    have ordered := guardedLower_earlier prior
    refine ⟨ordered,fun _ => guardedLower_prefix prior,
      fun _ ok => (guardedLower_complete prior ok).1,
      fun _ => (guardedLower_exact prior).mp,?_⟩
    rintro js ⟨_,ok⟩
    have len : js.length = rows.length := by simpa [widths] using ok.within.length_eq
    have left := guardedLower_prefix prior len
    rw [←len] at left
    rw [pairRules,if_pos rfl]
    refine observation (directAt base rows) fits len left ?_
    intro c mem i pos lt
    have seen := Bool.and_eq_true_iff.mp (List.all_eq_true.mp direct c mem)
    apply direct_lookup ordered ok.within left lt
    rcases pos with rfl|rfl
    · exact seen.1
    · exact seen.2
  cases attempt : (Local.lower base rows cs ps).filter room with
  | some answer =>
    rw [attempt] at run
    cases run
    have reduced := (Option.filter_eq_some_iff.mp attempt).1
    unfold Local.lower at reduced
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at reduced
    obtain ⟨v,hv,⟨names,es⟩,hn,guards,hg,core,placed,joined,hj,rules,hr,done⟩ := reduced
    exact ⟨_,_,localStage valid fits hv hn hg placed hj hr,done⟩
  | none =>
    rw [attempt] at run
    change (do let p ← guardedCoupled base rows cs;
               (Ordered.lower p (pairRules base rows ps false)).filter room) = some q at run
    obtain ⟨p,prior,done⟩ := Option.bind_eq_some_iff.mp run
    refine ⟨p,_,?_,(Option.filter_eq_some_iff.mp done).1⟩
    have ordered := guardedCoupled_earlier valid unary prior
    refine ⟨ordered,fun _ => guardedCoupled_prefix valid unary prior,
      fun _ ok => (guardedCoupled_complete valid unary prior ok).1,
      fun _ => (guardedCoupled_exact valid unary prior).mp,?_⟩
    rintro js ⟨_,ok⟩
    have len : js.length = rows.length := by simpa [widths] using ok.within.length_eq
    have left := guardedCoupled_prefix valid unary prior len
    rw [←len] at left
    rw [pairRules,if_neg (by decide)]
    exact observation (codedAt base rows) fits len left fun _ _ _ _ lt =>
      coded_lookup ordered ok.within (guardedCoupled_numbered prior js) lt

theorem pairLower_earlier (hit : pairLower base rows cs ps room = some q) :
    Earlier base rows := by
  rcases pairRoutes hit with ⟨_,plain⟩ | ⟨_,_,first,_⟩
  · exact guardedLower_earlier plain
  · exact first.ordered

theorem pairLower_prefix (hit : pairLower base rows cs ps room = some q)
    (len : js.length = rows.length) : (q.lift js).take rows.length = js := by
  rcases pairRoutes hit with ⟨_,plain⟩ | ⟨p,_,first,more⟩
  · exact guardedLower_prefix plain len
  have same := first.unchanged js len
  have room : rows.length ≤ (p.lift js).length := by
    have := congrArg List.length same
    rw [List.length_take] at this
    omega
  rw [Ordered.lower_lift more,Ordered.extend,Ordered.finish,List.take_append_of_le_length room,same]

theorem pairLower_complete (hit : pairLower base rows cs ps room = some q)
    (ok : Valid base rows js ∧ Holds cs js (computed base rows js) ∧
      PairHolds ps js (computed base rows js)) :
    ChoiceRelation.Valid q.sizes q.tests (q.lift js) ∧ (q.lift js).take rows.length = js := by
  have len : js.length = rows.length := by simpa [widths] using ok.1.choose_spec.within.length_eq
  refine ⟨?_,pairLower_prefix hit len⟩
  rcases pairRoutes hit with ⟨_,plain⟩ | ⟨p,_,first,more⟩
  · exact (guardedLower_complete plain ⟨ok.1,ok.2.1⟩).1
  · exact (Ordered.lower_complete more (first.complete js ⟨ok.1,ok.2.1⟩)
      ((first.endpoints js ok.1).mpr ok.2.2)).1

theorem pairLower_exact (hit : pairLower base rows cs ps room = some q) :
    ChoiceRelation.Valid q.sizes q.tests full ↔
      (Valid base rows (full.take rows.length) ∧
       Holds cs (full.take rows.length) (computed base rows (full.take rows.length)) ∧
       PairHolds ps (full.take rows.length) (computed base rows (full.take rows.length))) ∧
       q.lift (full.take rows.length) = full := by
  constructor
  · intro valid
    rcases pairRoutes hit with ⟨rfl,plain⟩ | ⟨p,_,first,more⟩
    · obtain ⟨⟨baseOK,met⟩,same⟩ := (guardedLower_exact plain).mp valid
      exact ⟨⟨baseOK,met,by simp [PairHolds]⟩,same⟩
    obtain ⟨earlier,checks,combined⟩ := (Ordered.lower_exact more).mp valid
    obtain ⟨⟨baseOK,unary⟩,saved⟩ := first.exact _ earlier
    have size : ((full.take p.sizes.length).take rows.length).length = rows.length := by
      simpa [widths] using baseOK.choose_spec.within.length_eq
    have room : rows.length ≤ p.sizes.length := by
      simp only [List.length_take] at size
      omega
    have firstRows : (full.take p.sizes.length).take rows.length = full.take rows.length := by
      rw [List.take_take,Nat.min_eq_left room]
    rw [firstRows] at baseOK unary saved
    rw [← saved] at checks
    exact ⟨⟨baseOK,unary,(first.endpoints _ baseOK).mp checks⟩,
      by rw [Ordered.lower_lift more,saved]; exact combined⟩
  rintro ⟨valid,same⟩
  rw [←same]
  exact (pairLower_complete hit valid).1

#print axioms pairLower_earlier
#print axioms pairLower_prefix
#print axioms pairLower_complete
#print axioms pairLower_exact

end No.ChoiceRelation.Resolved

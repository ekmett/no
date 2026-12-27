import LFSequencePayloadRead

/- Every opened term has the original binding or query position.
   In particular a reference keeps its address independently of the
   numerical value in the referenced cell. -/
namespace No.LFSequencePlan.Payload.Layout
set_option autoImplicit false
open Explicit (Raw)
open LFRelative.Sequence (Schedule Root Query)
open ChoiceRelation.Payload (Assignment Valid Test)
variable {s : Schedule} (p : Layout s) {a : Assignment} {gs ts : List Raw} {i : Nat}

private theorem mapped {α : Type} {f : Nat → Option α} {n : Nat} {xs : List α} :
    (List.range n).mapM f = some xs ↔
      xs.length = n ∧ ∀ i < n, ∃ x, f i = some x ∧ xs[i]? = some x := by
  suffices ∀ b, (List.range' b n).mapM f = some xs ↔
      xs.length = n ∧ ∀ i < n, ∃ x, f (b+i) = some x ∧ xs[i]? = some x by
    simpa [List.range_eq_range'] using this 0
  intro b
  induction n generalizing b xs with
  | zero => simp [eq_comm]
  | succ n ih =>
    cases xs with
    | nil => simp [List.range'_succ,List.mapM_cons,Option.bind_eq_some_iff]
    | cons x xs =>
      simp [List.range'_succ,List.mapM_cons,Option.bind_eq_some_iff]
      constructor
      · rintro ⟨hx,tail⟩
        obtain ⟨len,rest⟩ := (ih (b+1)).mp tail
        refine ⟨len,?_⟩
        rintro (_|i) lt
        · exact ⟨_,hx,rfl⟩
        · simpa [Nat.add_assoc,Nat.add_comm 1] using rest i (by omega)
      · rintro ⟨len,all⟩
        obtain ⟨_,hx,hit⟩ := all 0 (by omega)
        cases hit
        refine ⟨hx,(ih (b+1)).mpr ⟨len,?_⟩⟩
        intro i lt
        simpa [Nat.add_assoc,Nat.add_comm 1] using all (i+1) (by omega)

private theorem opened (got : p.opening a = some (gs,ts)) :
    gs = goals s ∧ ts.length = s.targets.length + s.queries.length ∧
      ∀ i < s.targets.length + s.queries.length, ∃ t,
        body p.start s.targets.length a.values.toArray a.choices.toArray p.queries.toArray i = some t ∧
        ts[i]? = some t := by
  simp [opening,Option.bind_eq_some_iff] at got
  obtain ⟨run,rfl⟩ := got
  exact ⟨rfl,mapped.mp run⟩

theorem opening_size (got : p.opening a = some (gs,ts)) :
    gs.length = s.targets.length + s.queries.length ∧
    ts.length = s.targets.length + s.queries.length := by
  obtain ⟨rfl,size,_⟩ := p.opened got
  exact ⟨by simp [goals],size⟩

theorem opening_binding (got : p.opening a = some (gs,ts)) (hi : i < s.targets.length) :
    gs[i]? = some .nat ∧ ∃ j n, a.choices[i]? = some j ∧ a.values[i]? = some n ∧
      ((j = 0 ∧ ts[i]? = some (.num n)) ∨
        ∃ k, j = k+1 ∧ k < i ∧ ts[i]? = some (.atom (p.start+3+k))) := by
  obtain ⟨rfl,_,all⟩ := p.opened got
  obtain ⟨t,h,atTerm⟩ := all i (by omega)
  refine ⟨by simp [goals,List.getElem?_append_left (by simpa using hi :
    i < (List.replicate s.targets.length Raw.nat).length),hi],?_⟩
  simp [body,hi,Option.bind_eq_some_iff] at h
  obtain ⟨j,choice,n,value,h⟩ := h
  refine ⟨j,n,choice,value,?_⟩
  cases j with
  | zero => cases h; exact .inl ⟨rfl,atTerm⟩
  | succ k =>
    simp [guard,Option.bind_eq_some_iff] at h
    exact .inr ⟨k,rfl,h.1,by simpa [h.2] using atTerm⟩

theorem opening_query (got : p.opening a = some (gs,ts)) {q : Query}
    (hit : s.queries[i]? = some q) :
    gs[s.targets.length+i]? = some q.goal ∧
      ∃ row j t, p.queries[i]? = some row ∧ a.choices[s.targets.length+i]? = some j ∧
        row[j]? = some t ∧ ts[s.targets.length+i]? = some t := by
  obtain ⟨rfl,_,all⟩ := p.opened got
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨t,h,atTerm⟩ := all (s.targets.length+i) (by omega)
  constructor
  · rw [goals,List.getElem?_append_right (by simp)]
    simp [hit]
  simp [body,Option.bind_eq_some_iff,Nat.not_lt.mpr (Nat.le_add_right s.targets.length i)] at h
  obtain ⟨j,choice,row,entry,lookup⟩ := h
  exact ⟨row,j,t,entry,choice,lookup,atTerm⟩

#print axioms opening_binding
#print axioms opening_query

private theorem selected {row : List (List Test)} (valid : Valid p.spec a)
    (hit : p.spec.menus[i]? = some row) :
    ∃ j, a.choices[i]? = some j ∧ j < row.length := by
  obtain ⟨j,lt,y⟩ := ChoiceRelation.Propagation.options valid.2.2.1
    (show (p.spec.menus.map List.length)[i]? = some row.length by simp [hit])
  exact ⟨j,y,List.mem_range.mp lt⟩

private theorem bindingRow (hi : i < s.targets.length) :
    p.spec.menus[i]? = some (arms i) := by
  rw [spec,List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simpa),List.getElem?_map,List.getElem?_range hi]
  rfl

private theorem queryRow {tests : List (List Test)} (hit : p.queryTests[i]? = some tests) :
    p.spec.menus[s.targets.length+i]? = some tests := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  rw [spec,List.getElem?_append_left (by simp [lt]),List.getElem?_append_right (by simp)]
  simpa using hit

private theorem body_exists (valid : Valid p.spec a)
    (hi : i < s.targets.length+s.queries.length) : ∃ t,
      body p.start s.targets.length a.values.toArray a.choices.toArray p.queries.toArray i = some t := by
  by_cases b : i < s.targets.length
  · obtain ⟨j,set,lt⟩ := p.selected valid (p.bindingRow b)
    have len : a.values.length = s.targets.length := valid.1
    have x := List.getElem?_eq_getElem (l:=a.values) (i:=i) (by omega)
    simp [arms] at lt
    cases j with
    | zero => exact ⟨.num a.values[i],by simp [body,b,set,x]⟩
    | succ k => exact ⟨.atom (p.start+3+k),by simp [body,b,set,x,guard,show k < i by omega]⟩
  obtain ⟨k,rfl⟩ : ∃ k, i = s.targets.length+k := ⟨_,(Nat.add_sub_of_le (Nat.le_of_not_lt b)).symm⟩
  have qi := List.getElem?_eq_getElem (l:=s.queries) (i:=k) (by omega)
  obtain ⟨_,_,row,tests,h,ht,get⟩ := p.queries_ok _ _ qi
  obtain ⟨j,set,lt⟩ := p.selected valid (p.queryRow ht)
  obtain ⟨t,atRow,_⟩ := get j _ (List.getElem?_eq_getElem lt)
  exact ⟨t,by simp [body,set,b,h,atRow]⟩

theorem opening_exists (valid : Valid p.spec a) :
    ∃ gs ts, p.opening a = some (gs,ts) := by
  let xs := List.ofFn fun i : Fin (s.targets.length+s.queries.length) => (p.body_exists valid i.isLt).choose
  have hit : (List.range (s.targets.length+s.queries.length)).mapM
      (body p.start s.targets.length a.values.toArray a.choices.toArray p.queries.toArray) = some xs := by
    refine mapped.mpr ⟨by simp [xs],fun i hi => ?_⟩
    exact ⟨_,(p.body_exists valid hi).choose_spec,by simp [xs,hi]⟩
  exact ⟨goals s,xs,by simp [opening,hit]⟩

#print axioms opening_exists

private theorem locate {xs : List Raw} {x : Raw} (nd : xs.Nodup)
    (hit : xs[i]? = some x) : xs.idxOf? x = some i := by
  induction xs generalizing i with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨apart,rest⟩ := List.nodup_cons.mp nd
    cases i with
    | zero =>
      cases hit
      simp [List.idxOf?_cons]
    | succ i =>
      have tail : ys[i]? = some x := hit
      have ne : y ≠ x := fun e => apart (e.symm ▸ List.mem_of_getElem? tail)
      simp [List.idxOf?_cons,ne,ih rest tail]

-- Query arms retain their exact proof identity, including duplicate
-- judgments at distinct declaration addresses. Fixed assertions are
-- singleton menus and cannot encode extra private choices.
private theorem ordinals (valid : Valid p.spec a) (got : p.opening a = some (gs,ts)) :
    (List.range p.spec.menus.length).mapM
      (ordinal p.start s.targets.length s.queries.length ts.toArray p.queries.toArray) =
      some a.choices := by
  refine mapped.mpr ⟨by simpa using valid.2.2.1.length_eq,fun i hi => ?_⟩
  by_cases b : i < s.targets.length
  · obtain ⟨_,j,n,hj,_,literal|alias⟩ := p.opening_binding got b
    · obtain ⟨rfl,h⟩ := literal
      exact ⟨0,by simp [ordinal,b,h],hj⟩
    · obtain ⟨k,rfl,_,h⟩ := alias
      exact ⟨k+1,by simp [ordinal,b,h],hj⟩
  by_cases q : i < s.targets.length + s.queries.length
  · obtain ⟨k,rfl⟩ : ∃ k, i = s.targets.length+k :=
      ⟨_,(Nat.add_sub_of_le (Nat.le_of_not_lt b)).symm⟩
    obtain ⟨_,row,j,t,atRow,choice,h,atTerm⟩ := p.opening_query got
      (List.getElem?_eq_getElem (l:=s.queries) (i:=k) (by omega))
    have chosen := locate (p.queries_nodup row (List.mem_of_getElem? atRow)) h
    exact ⟨j,by simp [ordinal,b,q,atTerm,atRow,chosen],choice⟩
  have here : ∃ t, p.spec.menus[i]? = some [t] := by
    simp only [spec,List.length_append,List.length_map,List.length_range,p.tests_size] at hi
    rw [spec,List.getElem?_append_right (by simp [p.tests_size]; omega)]
    simp only [List.length_append,List.length_map,List.length_range,p.tests_size]
    rw [List.getElem?_map,List.getElem?_eq_getElem (by omega)]
    exact ⟨_,rfl⟩
  obtain ⟨j,hj,lt⟩ := p.selected valid here.choose_spec
  have eq : j = 0 := by simp at lt; exact lt
  subst j
  exact ⟨0,by simp [ordinal,b,q],hj⟩


private theorem collect_append {base : Nat} {xs : List Raw} {vs zs : Array Nat}
    (ok : collect base xs vs = some zs) (ys : List Raw) :
    collect base (xs ++ ys) vs = collect base ys zs := by
  induction xs generalizing vs with
  | nil => cases ok; rfl
  | cons x xs ih =>
    cases x <;> try contradiction
    · simp [collect,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨le,value,read,tail⟩ := ok
      simp [collect,guard,le,read,ih tail]
    · simp [collect,guard,Option.bind_eq_some_iff] at ok
      simp [collect,guard,ok.1,ih ok.2]

-- Induct over the original binding order. At an alias the selected
-- equality gate identifies its payload with an already recovered cell.
private theorem prefix_values (valid : Valid p.spec a) (got : p.opening a = some (gs,ts))
    (hi : i ≤ s.targets.length) :
    collect (p.start+3) (ts.take i) #[] = some (a.values.take i).toArray := by
  induction i with
  | zero => simp [collect]
  | succ i ih =>
    have lt : i < s.targets.length := hi
    have old := ih (by omega)
    obtain ⟨_,j,n,choice,value,form⟩ := p.opening_binding got lt
    rw [List.take_succ,collect_append old,List.take_succ,value]
    rcases form with ⟨_,term⟩|⟨k,rfl,earlier,term⟩
    · have small := valid.2.1 _ (List.mem_of_getElem? value)
      simp [term,collect,guard,small]
    have atArm : (arms i)[k+1]? = some [.eq (.cell i) (.cell k)] := by
      simp [arms,List.getElem?_range earlier]
    have same := valid.2.2.2 i _ _ _ (p.bindingRow lt) choice atArm _ List.mem_cons_self
    have len : a.values.length = s.targets.length := valid.1
    have atK := List.getElem?_eq_getElem (l:=a.values) (i:=k) (by omega)
    simp [Test.Holds,ChoiceRelation.Payload.Arg.eval,value,atK] at same
    simp [term,collect,guard,earlier,atK,same]

theorem index_iff (valid : Valid p.spec a) :
    p.index gs ts = some a ↔ p.opening a = some (gs,ts) := by
  constructor
  · intro hit
    simp [index,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,_,_,ok,rfl⟩ := hit
    exact ok
  · intro got
    have values := p.prefix_values valid got (Nat.le_refl _)
    have len : a.values.length = s.targets.length := valid.1
    rw [List.take_of_length_le (Nat.le_of_eq len)] at values
    simp [index,values,p.ordinals valid got,guard,got]

theorem project_iff (valid : Valid p.spec a) {dag : String} :
    p.project dag = some a ↔ ∃ roots, authenticate s dag = some roots ∧
      p.opening a = some (roots.map Root.actual,roots.map Root.term) := by
  simp [project,Option.bind_eq_some_iff,p.index_iff valid]

#print axioms index_iff
#print axioms project_iff
-- A reference is constrained by its selected equality. Changing only
-- its payload must fail even if the query still has a named proof.
#guard Id.run do
  let some s := LFRelative.Sequence.parse
    "%synth n : nat\n%synth m : nat\ngiven : lt n m\n%query lt n m" | return false
  let some p := layout s | return false
  let some b := ChoiceRelation.Payload.build p.spec [] | return false
  let some q := s.queries.head? | return false
  let gs := [Raw.nat,.nat,q.goal]
  let x := p.start+3
  let some a := p.index gs [.num 8,.atom x,.atom (x+2)] | return false
  return (b.encode a).isSome && (b.encode {a with values := [8,9]}).isNone &&
    (p.index gs [.num 8,.atom (x+1),.atom (x+2)]).isNone

-- The gap at the first endpoint raises every strict successor. The
-- upper bound is exclusive and must still hold after raising it.
#guard Id.run do
  let directAt := fun upper : Nat => do
    let s ← LFRelative.Sequence.parse
      ("%synth x : nat\n%synth y : nat\n%query ne x 0\n%query lt x y\n%query lt y " ++ toString upper)
    let p ← layout s
    let b ← ChoiceRelation.Payload.build p.spec []
    let a ← p.direct
    return Record.check b.plan (← b.encode a)
  return directAt 3 == some true && (directAt 2).isNone

end No.LFSequencePlan.Payload.Layout

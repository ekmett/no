import ChoiceResolvedLower
import ChoiceSwitchSound

/- Every requirement is about the selected position of one source
   row. Literal keys and references to earlier values share this law. -/
namespace No.ChoiceRelation.Resolved
set_option autoImplicit false
open ChoiceTape (Within)
open Partial (Link)

variable {base : Nat} {rows : List Data} {e : Arc} {js vs ks : List Nat}

structure Sound (base : Nat) (rows : List Data) : Prop where
  prior : Earlier base rows
  needs : ∀ (i : Nat) (r : Data), rows[i]? = some r →
    r.needs.length = r.values.length ∧
      ∀ xs ∈ r.needs, ∀ t ∈ xs, t.1 < i ∧ 0 < t.2 ∧ t.2 < base+i

theorem sane_ok (ok : sane base rows) : Sound base rows := by
  simp [sane,List.all_eq_true,List.mk_mem_zipIdx_iff_getElem?] at ok
  exact ⟨⟨ok.1,fun i r h => (ok.2 r i h).1.2⟩,fun i r h =>
    ⟨(ok.2 r i h).1.1,fun xs hx t mem => (ok.2 r i h).2 xs hx t.1 t.2 mem⟩⟩

def Arc.Agrees (e : Arc) (base : Nat) (js ks : List Nat) :=
  js[e.i]? = some e.j → ks[e.x]? = some (result base ks e.x e.v)

structure Arc.Bounded (e : Arc) (base : Nat) (rows : List Data) : Prop where
  row : (widths rows)[e.i]? = some e.n
  target : e.x < rows.length
  key : e.v < base + rows.length

private theorem assigned {e : Arc} (mem : e ∈ assignments rows) :
    ∃ r, rows[e.i]? = some r ∧ e.n = r.values.length ∧
      r.values[e.j]? = some e.v ∧ e.x = e.i := by
  obtain ⟨⟨r,i⟩,hit,more⟩ := List.mem_flatMap.mp mem
  obtain ⟨⟨v,j⟩,atV,rfl⟩ := List.mem_map.mp more
  exact ⟨r,List.mk_mem_zipIdx_iff_getElem?.mp hit,rfl,
    List.mk_mem_zipIdx_iff_getElem?.mp atV,rfl⟩

private theorem asked (mem : e ∈ requests rows) :
    ∃ r xs, rows[e.i]? = some r ∧ e.n = r.values.length ∧
      r.needs[e.j]? = some xs ∧ (e.x,e.v) ∈ xs := by
  obtain ⟨⟨r,i⟩,hit,more⟩ := List.mem_flatMap.mp mem
  obtain ⟨⟨xs,j⟩,atX,tail⟩ := List.mem_flatMap.mp more
  obtain ⟨⟨x,v⟩,a,rfl⟩ := List.mem_map.mp tail
  exact ⟨r,xs,List.mk_mem_zipIdx_iff_getElem?.mp hit,rfl,
    List.mk_mem_zipIdx_iff_getElem?.mp atX,a⟩

theorem bounded (ok : Sound base rows) (mem : e ∈ assignments rows ++ requests rows) :
    e.Bounded base rows := by
  rcases List.mem_append.mp mem with value | need
  · obtain ⟨r,h,n,a,eq⟩ := assigned value
    have lt := (List.getElem?_eq_some_iff.mp h).choose
    have v := ok.prior.2 _ _ h _ (List.mem_of_getElem? a)
    exact ⟨by simp [widths,h,n],by omega,by omega⟩
  obtain ⟨r,xs,h,n,a,has⟩ := asked need
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  have := (ok.needs _ _ h).2 _ (List.mem_of_getElem? a) _ has
  simp only at this
  exact ⟨by simp [widths,h,n],by omega,by omega⟩

theorem realizes_iff (sound : Sound base rows) (ok : Within (widths rows) js)
    (length : ks.length = rows.length) :
    Realizes base rows js ks ↔ ∀ e ∈ assignments rows ++ requests rows, e.Agrees base js ks := by
  rw [List.forall_mem_append]
  constructor
  · intro valid
    constructor
    · intro e mem pick
      obtain ⟨r,h,_,a,eq⟩ := assigned mem
      rw [eq]
      exact valid.values _ _ _ _ h pick a
    · intro e mem pick
      obtain ⟨r,xs,h,_,a,has⟩ := asked mem
      have pos : 0 < e.v := ((sound.needs _ _ h).2 _ (List.mem_of_getElem? a) _ has).2.1
      rw [result,if_neg (Nat.ne_of_gt pos)]
      exact valid.requests _ _ _ _ h pick a _ has
  rintro ⟨left,right⟩
  refine ⟨ok,length,?_,?_⟩
  · intro i r j v h pick a
    exact left ⟨i,r.values.length,j,i,v⟩
      (List.mem_flatMap.mpr ⟨(r,i),List.mk_mem_zipIdx_iff_getElem?.mpr h,
        List.mem_map.mpr ⟨(v,j),List.mk_mem_zipIdx_iff_getElem?.mpr a,rfl⟩⟩) pick
  intro i r j xs h pick a t has
  have pos := ((sound.needs _ _ h).2 _ (List.mem_of_getElem? a) t has).2.1
  have got := right ⟨i,r.values.length,j,t.1,t.2⟩
    (List.mem_flatMap.mpr ⟨(r,i),List.mk_mem_zipIdx_iff_getElem?.mpr h,
      List.mem_flatMap.mpr ⟨(xs,j),List.mk_mem_zipIdx_iff_getElem?.mpr a,
        List.mem_map.mpr ⟨t,has,rfl⟩⟩⟩) pick
  simpa [result,Nat.ne_of_gt pos] using got

private theorem lookup_at (ok : Within (widths rows) js)
    (codes : Within (slots base rows) vs) (i : Nat) :
    Endpoint.lookup ⟨rows.length+i,vocabulary base rows⟩ (js ++ vs) =
      (keys base rows vs)[i]? := by
  have len : js.length = rows.length := by simpa [widths] using ok.length_eq
  unfold Endpoint.lookup
  simp only [←len,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  cases pick : vs[i]? with
  | none => simp [keys,pick]
  | some j =>
    obtain ⟨_,hit,eq⟩ := lookup codes pick
    simp [hit,eq]

private theorem literal_iff (bound : e.Bounded base rows)
    (ok : Within (widths rows) js) (codes : Within (slots base rows) vs)
    (fixed : e.v < base) :
    (e.label base ⟨rows.length+e.x,vocabulary base rows⟩).Agrees (js ++ vs) ↔
    e.Agrees base js (keys base rows vs) := by
  obtain ⟨j,pick,lt⟩ := Switch.chosen ok bound.row
  by_cases active : e.j = j <;>
    simp [Arc.Agrees,Arc.label,Link.Agrees,Switch.older pick vs,pick,List.getElem?_range lt,
      lookup_at ok codes,active,result,key,fixed,eq_comm]

private theorem code_eq (codes : Within (slots base rows) vs) (i j : Nat) :
    vs[i]? = vs[j]? ↔ (keys base rows vs)[i]? = (keys base rows vs)[j]? := by
  constructor
  · intro eq
    simp only [keys,List.getElem?_map,eq]
  · intro eq
    rw [← (decode codes).1]
    simp only [rank,List.getElem?_map,eq]

private theorem rule_iff (sound : Sound base rows) (bound : e.Bounded base rows)
    (ok : Within (widths rows) js) (codes : Within (slots base rows) vs)
    (dynamic : base ≤ e.v) :
    (e.rule base rows.length (vocabulary base rows).length).Agrees (js ++ vs) ↔
    e.Agrees base js (keys base rows vs) := by
  obtain ⟨j,pick,lt⟩ := Switch.chosen ok bound.row
  have len : js.length = rows.length := by simpa [widths] using ok.length_eq
  have off (i : Nat) : (js ++ vs)[rows.length+i]? = vs[i]? := by
    rw [←len,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  have pos := Nat.lt_of_lt_of_le sound.prior.1 dynamic
  have inside : e.v-base < (keys base rows vs).length := by
    have := bound.key
    rw [(decode codes).2]
    omega
  simp [Switch.Rule.Agrees,Arc.rule,Arc.Agrees,Switch.older pick vs,pick,List.getElem?_range lt,
    off,code_eq codes,result,Nat.ne_of_gt pos,key,Nat.not_lt.mpr dynamic,List.getElem?_eq_getElem inside,
    eq_comm]

private theorem value_iff
    (ok : Within (widths rows) js) (codes : Within (slots base rows) vs) :
    (∀ l ∈ valueLinks base rows (vocabulary base rows), l.Agrees (js ++ vs)) ↔
      ∀ e ∈ assignments rows, e.v < base → e.Agrees base js (keys base rows vs) := by
  have one (i : Nat) (r : Data) (hit : rows[i]? = some r) :
      (⟨i,r.values.map (terminal base i),⟨rows.length+i,vocabulary base rows⟩⟩ : Link).Agrees (js ++ vs) ↔
        ∀ v j, r.values[j]? = some v → v < base →
        Arc.Agrees ⟨i,r.values.length,j,i,v⟩ base js (keys base rows vs) := by
    obtain ⟨j,hj,lt⟩ := Switch.chosen ok (i:=i) (n:=r.values.length) (by simp [widths,hit])
    have atJ := List.getElem?_eq_getElem lt
    simp [Arc.Agrees,Link.Agrees,Switch.older hj vs,lookup_at ok codes,hj,atJ]
    constructor
    · intro valid v k hv small eq
      subst k
      rw [hv] at atJ
      cases atJ
      exact valid _ (by simp [terminal,small,result,key])
    · intro valid k hk
      unfold terminal at hk
      split at hk <;> try contradiction
      rename_i small
      cases hk
      simpa only [result,key,if_pos small] using valid _ _ atJ small rfl
  simp only [valueLinks,assignments,List.forall_mem_map,List.forall_mem_flatMap]
  simp [List.mk_mem_zipIdx_iff_getElem?]
  exact forall_congr' fun r => forall_congr' fun i => forall_congr' fun hit => one i r hit

def constraints (base : Nat) (rows : List Data) (full : List Nat) : Prop :=
  let vs := vocabulary base rows
  Switch.Valid (widths rows ++ slots base rows)
    (links base rows vs)
    (copies base rows.length vs.length (assignments rows ++ requests rows)) full

theorem constraints_iff (sound : Sound base rows) (ok : Within (widths rows) js)
    (codes : Within (slots base rows) vs) :
    constraints base rows (js ++ vs) ↔ Realizes base rows js (keys base rows vs) := by
  have shape := ok.append codes
  simp only [constraints,Switch.Valid,Partial.Valid,shape,true_and,links,List.forall_mem_append,
    value_iff ok codes,copies,literals,List.forall_mem_map,List.mem_filter,decide_eq_true_eq,
    and_imp,realizes_iff sound ok (decode codes).2]
  constructor
  · rintro ⟨⟨values,facts⟩,refs⟩
    rw [← List.forall_mem_append] at refs ⊢
    intro e mem
    have bound := bounded sound mem
    by_cases fixed : e.v < base
    · rcases List.mem_append.mp mem with value | ask
      · exact values e value fixed
      exact (literal_iff bound ok codes fixed).mp (facts e ask fixed)
    exact (rule_iff sound bound ok codes (Nat.le_of_not_gt fixed)).mp
      (refs e mem (Nat.le_of_not_gt fixed))
  · intro h
    rw [← List.forall_mem_append] at h
    refine ⟨⟨fun e m _ => h e (List.mem_append_left _ m),?_⟩,?_⟩
    · intro e m fixed
      have mem := List.mem_append_right (assignments rows) m
      exact (literal_iff (bounded sound mem) ok codes fixed).mpr (h _ mem)
    rw [← List.forall_mem_append]
    intro e mem later
    exact (rule_iff sound (bounded sound mem) ok codes later).mpr (h _ mem)

#print axioms realizes_iff
#print axioms constraints_iff
end No.ChoiceRelation.Resolved

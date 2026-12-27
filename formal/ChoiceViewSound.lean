import ChoiceView
import ChoiceRelaySound

namespace No.ChoiceRelation.Resolved.Local
set_option autoImplicit false
open ChoiceTape (Within)

variable {base i j k v : Nat} {rows : List Data} {js ks tail xs : List Nat}
    {p q : Plan} {ins : List Relay.Input} {r : Data} {e : Endpoint}

def Reads (p : Plan) (full ks : List Nat) :=
  ∀ (i : Nat) (e : Endpoint), p.views[i]? = some (some e) → e.lookup full = ks[i]?

structure Good (p : Plan) (js ks : List Nat) : Prop where
  exact : ∀ xs tail : List Nat, xs.length = p.nodes.size →
    ((Within p.sizes xs ∧ ∀ l ∈ p.links, l.Agrees (js ++ xs ++ tail)) ↔ xs = p.draw js ks)
  reads : ∀ tail, Reads p (js ++ p.draw js ks ++ tail) ks

private theorem Good.bind {out : Option Endpoint} (ok : Good p js ks)
    (next : ∀ e : Endpoint, out = some e → ∀ tail : List Nat,
      e.lookup (js ++ p.draw js ks ++ tail) = ks[p.views.size]?) :
    Good (p.bind out) js ks := by
  refine ⟨ok.exact,?_⟩
  intro tail i e slot
  simp only [Plan.bind,Array.getElem?_push] at slot
  split at slot
  · subst i; exact next e (Option.some.inj slot) tail
  exact ok.reads tail i e slot

private theorem before (hit : js[i]? = some j) :
    (js ++ xs ++ tail)[i]? = some j := by
  rwa [List.append_assoc,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]

private theorem input_at {vals : List Nat}
    (made : vals.mapM (p.input base) = some ins)
    (hit : vals[j]? = some v) :
    ∃ t, ins[j]? = some t ∧ p.input base v = some t := by
  induction vals generalizing ins j with
  | nil => contradiction
  | cons a l ih =>
    rw [List.mapM_cons] at made
    obtain ⟨t,first,rest⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨ls,done,more⟩ := Option.bind_eq_some_iff.mp rest
    cases more
    cases j with
    | zero => cases hit; exact ⟨t,rfl,first⟩
    | succ j => exact ih (ins:=ls) (j:=j) done hit

private theorem forwarded (ok : Good p js ks)
    (hit : p.views[v-base]?.join = some e)
    (pos : 0 < base) (prior : v < base + ks.length) (alias : base ≤ v) :
    e.lookup (js ++ p.draw js ks ++ tail) = some (result base ks p.views.size v) := by
  have slot : p.views[v-base]? = some (some e) := by
    cases found : p.views[v-base]? <;> rw [found] at hit
    · contradiction
    exact congrArg some hit
  have present := List.getElem?_eq_getElem (l:=ks) (i:=v-base) (by omega)
  rw [ok.reads _ _ _ slot]
  simp [result,key,present,Nat.not_lt.mpr alias,show v ≠ 0 by omega]

private theorem input_value (ok : Good p js ks) {t : Relay.Input}
    (hit : p.input base v = some t) (pos : 0 < base) (prior : v < base + ks.length) :
    Relay.value t (js ++ p.draw js ks ++ tail) = some (result base ks p.views.size v) := by
  unfold Plan.input at hit
  split at hit
  · rename_i direct
    cases hit
    simp [Relay.value,result,key,direct]
  rename_i alias
  obtain ⟨endpoint,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact forwarded ok found pos prior (Nat.le_of_not_gt alias)

private theorem pair {sizes vs : List Nat} {w z : Nat} (len : vs.length = sizes.length) :
    Within (sizes ++ [w]) (vs ++ [z]) ↔ Within sizes vs ∧ z < w := by
  constructor
  · rw [Within.append_iff]
    rintro ⟨ls,rs,same,l,r⟩
    obtain ⟨rfl,rfl⟩ := List.append_inj same (len.trans l.length_eq.symm)
    cases r
    exact ⟨l,by assumption⟩
  · rintro ⟨l,h⟩
    exact l.append (.cons h .nil)

private theorem at_slot {v : Nat} (n : Nat) (xs js : List Nat)
    (sz : xs.length = n) (tail : List Nat) :
    (js ++ xs ++ (v::tail))[js.length+n]? = some v := by
  rw [List.getElem?_append_right (by simp [sz]),List.length_append,sz,Nat.sub_self]
  rfl

private theorem Good.add (ok : Good p js ks) {t : Relay.Input}
    (site : js[p.views.size]? = some j) (actual : ks[p.views.size]? = some k)
    (hit : ins[j]? = some t)
    (origin : ∀ tail : List Nat, Relay.value t (js ++ p.draw js ks ++ tail) = some k)
    (refs : Nat) : Good (p.add js.length ins (Relay.cells ins) refs) js ks := by
  let cs := Relay.cells ins
  let id := cs.idxOf (j,k)
  let slot := js.length+p.nodes.size
  let next := p.add js.length ins cs refs
  have cell := fun tail => Relay.cell_exact (slot:=slot) hit (origin tail) (before site)
  have known : cs[id]? = some (j,k) := (cell []).1
  have small : id < cs.length := (List.getElem?_eq_some_iff.mp known).choose
  have len : (p.draw js ks).length = p.nodes.size := by simp [Plan.draw]
  have output : next.draw js ks = p.draw js ks ++ [id] := by
    simp [Plan.draw,next,Plan.add,Node.digit,site,actual,id]
  have sizes : next.sizes = p.sizes ++ [cs.length] := by simp [next,Plan.sizes,Plan.add]
  have checks : next.links = p.links ++ Relay.links p.views.size slot ins cs := by
    simp [next,Plan.links,Plan.add,slot]
  change Good next js ks
  constructor
  · intro xs tail count
    have size : xs.length = p.nodes.size+1 := by simpa [next,Plan.add] using count
    rcases List.eq_nil_or_concat xs with empty | ⟨vs,z,eq⟩
    · simp [empty] at size
    rw [List.concat_eq_append] at eq
    subst xs
    have vlen : vs.length = p.nodes.size := by simpa using size
    rw [sizes,checks,output,pair (by simp [vlen,Plan.sizes]),List.forall_mem_append]
    have same : js ++ (vs ++ [z]) ++ tail = js ++ vs ++ (z::tail) := by simp
    rw [same]
    constructor
    · rintro ⟨⟨bounded,lt⟩,accepted,added⟩
      obtain rfl := (ok.exact vs (z::tail) vlen).mp ⟨bounded,accepted⟩
      have h := (cell (z::tail)).2 z (at_slot _ _ _ len _) lt
      rw [show z = id from h.mp added]
    · intro eq
      obtain ⟨rfl,one⟩ := List.append_inj eq (vlen.trans len.symm)
      cases (List.cons.inj one).1
      have ⟨b,c⟩ := (ok.exact _ (id::tail) len).mpr rfl
      exact ⟨⟨b,small⟩,c,((cell (id::tail)).2 id (at_slot _ _ _ len _) small).mpr rfl⟩
  · intro tail i e read
    rw [output]
    simp only [next,Plan.add,Array.getElem?_push] at read
    have same : js ++ (p.draw js ks ++ [id]) ++ tail = js ++ p.draw js ks ++ (id::tail) := by simp
    rw [same]
    split at read
    · subst i
      cases Option.some.inj (Option.some.inj read)
      rw [actual]
      exact Option.bind_eq_some_iff.mpr ⟨id,at_slot _ _ _ len _,by simp [known]⟩
    exact ok.reads _ i e read

variable {live : Std.HashSet Nat}

private theorem checked_step
    (prior : Earlier base rows) (bound : Within (widths rows) js)
    (values : Values base rows js ks) (ok : Good p js ks)
    (atRow : rows[p.views.size]? = some r)
    (hit : step base rows.length live p r = some q) :
    q.views.size = p.views.size + 1 ∧ Good q js ks := by
  obtain ⟨_,digit,entry,eq,slot,pick⟩ := selected bound (List.getElem?_eq_some_iff.mp atRow).choose
  cases Option.some.inj (eq.symm.trans atRow)
  have actual := values.2 _ _ _ _ atRow slot pick
  have small : entry < base + ks.length := by
    rw [values.1]
    exact Nat.lt_trans (prior.2 _ _ atRow _ (List.mem_of_getElem? pick))
      (Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp atRow).choose _)
  have length : js.length = rows.length := by simp [bound.length_eq,widths]
  unfold step at hit
  simp only [pure_bind] at hit
  split at hit
  · cases hit
    exact ⟨by simp [Plan.bind],ok.bind (by simp)⟩
  split at hit
  · rename_i direct
    cases hit
    refine ⟨by simp [Plan.bind],ok.bind ?_⟩
    intro e byName tail
    cases byName
    have earlier := of_decide_eq_true (List.all_eq_true.mp direct _ (List.mem_of_getElem? pick))
    rw [actual]
    exact Option.bind_eq_some_iff.mpr ⟨digit,before slot,by simp [pick,result,key,earlier]⟩
  rename_i mixed
  split at hit
  · rename_i v singleton
    obtain ⟨e,found,done⟩ := Option.bind_eq_some_iff.mp hit
    cases done
    refine ⟨by simp [Plan.bind],ok.bind ?_⟩
    intro alias same tail
    cases same
    have same : entry = v := List.mem_singleton.mp (singleton ▸ List.mem_of_getElem? pick)
    subst v
    have late : base ≤ entry := by simpa [singleton] using mixed
    rw [actual]
    exact forwarded ok found prior.1 small late
  obtain ⟨inputs,made,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  obtain ⟨t,read,chosen⟩ := input_at made pick
  refine ⟨by simp [Plan.add],?_⟩
  rw [← length]
  exact ok.add slot actual read (fun _ => input_value ok chosen prior.1 small) _

private theorem walk (prior : Earlier base rows)
    (bound : Within (widths rows) js) (values : Values base rows js ks)
    (ok : Good p js ks) {remaining : List Data}
    (rest : rows.drop p.views.size = remaining)
    (hit : remaining.foldlM (step base rows.length live) p = some q) : Good q js ks := by
  induction remaining generalizing p with
  | nil => cases hit; exact ok
  | cons r rs ih =>
    rw [List.foldlM_cons] at hit
    obtain ⟨m,first,last⟩ := Option.bind_eq_some_iff.mp hit
    have read : rows[p.views.size]? = some r := by
      have present : (rows.drop p.views.size)[0]? = some r := by rw [rest]; rfl
      rwa [List.getElem?_drop,Nat.add_zero] at present
    obtain ⟨size,next⟩ := checked_step prior bound values ok read first
    apply ih next _ last
    rw [size,← List.drop_drop,rest]
    rfl

theorem build_ok {roots : List Nat} (hit : build base rows roots = some p)
    (prior : Earlier base rows) (bound : Within (widths rows) js)
    (values : Values base rows js ks) : Good p js ks := by
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp hit
  refine walk prior bound values ?_ (by simp) run
  constructor
  · intro xs tail len
    have empty : xs = [] := List.length_eq_zero_iff.mp len
    subst xs
    exact iff_of_true ⟨.nil,by simp [Plan.links]⟩ rfl
  · intro tail i e read
    simp at read

#print axioms build_ok
end No.ChoiceRelation.Resolved.Local

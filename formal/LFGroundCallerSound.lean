import LFGroundCaller
import ChoiceTape

namespace No.LFRelative.Ground
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (apps)
open Select (Pick)
variable {ss : Table} {p : Pick} {i j g fuel : Nat} {a : Arm} {s : Site}
  {rs : List Rule} {level : Heights} {t : Raw} {ts : List Raw}

private theorem pick_ok (hit : decision ss p i = some a) :
    pickAt ss.toArray p.choices.toArray i = some a := by
  obtain ⟨u,k,site,pos,arm⟩ := decision_some.mp hit
  simp [pickAt,site,pos,arm]

private theorem zip_left {kids : List Nat} (hit : (i,t) ∈ kids.zip ts) : i ∈ kids := by
  induction kids generalizing ts with
  | nil => simp at hit
  | cons k ks ih =>
    cases ts with
    | nil => simp at hit
    | cons x xs =>
      rcases List.mem_cons.mp hit with eq|later
      · cases eq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih later)

private theorem map_args {f : Nat → Option Raw} {kids : List Nat}
    (len : kids.length = ts.length)
    (ok : ∀ i t, (i,t) ∈ kids.zip ts → f i = some t) :
    kids.mapM f = some ts := by
  induction kids generalizing ts with
  | nil => cases ts <;> first | rfl | contradiction
  | cons k ks ih =>
    cases ts with
    | nil => contradiction
    | cons x xs =>
      have first := ok k x List.mem_cons_self
      have rest := ih (Nat.succ.inj len) (fun i t mem =>
        ok i t (List.mem_cons_of_mem _ mem))
      simp [first,rest]

private theorem decoded (h : Build ss p i t) (good : Good rs level g ss)
    (enough : ss.length ≤ i + fuel) : assemble ss.toArray p.choices.toArray fuel i = some t := by
  induction h generalizing fuel with
  | @node i a ts chosen arity _ ih =>
    cases fuel with
    | zero =>
      obtain ⟨_,_,hit,_,_⟩ := decision_some.mp chosen
      have := (List.getElem?_eq_some_iff.mp hit).choose
      omega
    | succ n =>
      have args : a.kids.mapM (assemble ss.toArray p.choices.toArray n) = some ts := by
        apply map_args arity
        intro j x mem
        obtain ⟨_,_,later,_⟩ := decision_child good chosen (zip_left mem)
        exact ih j x mem (by omega)
      simp [assemble,pick_ok chosen,args]

theorem Build.decode (h : Build ss p 0 t) (good : Good rs level g ss) :
    Ground.decode ss p = some t := decoded h good (Nat.le_add_left ..)

#print axioms Build.decode

private theorem collect {h : Nat} {kids needs : List Nat}
    (types : kids.mapM (fun j => ss[j]?.map Site.goal) = some needs)
    (each : ∀ j ∈ kids, ∃ s, ss[j]? = some s ∧
      ∃ t, Build ss p j t ∧ Derives rs s.goal h t) :
    ∃ ts, Args rs h needs ts ∧ kids.length = ts.length ∧
      ∀ j x, (j,x) ∈ kids.zip ts → Build ss p j x := by
  induction kids generalizing needs with
  | nil => cases types; exact ⟨[],.nil,rfl,by simp⟩
  | cons j js ih =>
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp each
    obtain ⟨u,pos,t,made,typed⟩ := first
    simp [pos,Option.bind_eq_some_iff] at types
    obtain ⟨ks,next,rfl⟩ := types
    obtain ⟨ts,args,len,rest⟩ := ih next more
    refine ⟨t::ts,.cons typed args,congrArg Nat.succ len,?_⟩
    intro i y hit
    rcases List.mem_cons.mp hit with eq|later
    · cases eq; exact made
    · exact rest i y later

private theorem construct (good : Good rs level g ss) (coh : Coherent ss p)
    (slot : ss[i]? = some s) (active : (decision ss p i).isSome) :
    ∃ term, Build ss p i term ∧ Derives rs s.goal s.height term := by
  generalize height : s.height = n
  induction n generalizing i s
  all_goals
    obtain ⟨a,hit⟩ := Option.isSome_iff_exists.mp active
    have allowed := decision_member slot hit
    obtain ⟨r,mem,head,types⟩ := good.sound slot allowed
    simp only [options,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,viable,height] at mem
  case zero => exact False.elim (Nat.not_lt_zero _ mem.2.2.1)
  case succ h ih =>
    have each (j) (kid : j ∈ a.kids) :
        ∃ u, ss[j]? = some u ∧ ∃ x, Build ss p j x ∧ Derives rs u.goal h x := by
      obtain ⟨u,site,later,parent,size⟩ := good.child slot allowed kid
      have seen := (coh.active j u site (by omega)).mpr ⟨a,by rw [parent]; exact hit,kid⟩
      exact ⟨_,site,ih site seen (Nat.succ.inj (size.trans height))⟩
    obtain ⟨ts,args,len,children⟩ := collect types each
    refine ⟨_,.node hit len children,?_⟩
    rw [head,← mem.2.1]
    exact .node mem.1 args

theorem realized (good : Good rs level g ss) (coh : Coherent ss p) :
    ∃ t, Build ss p 0 t ∧ Derives rs g (height ss) t := by
  obtain ⟨s,atS,goal,height⟩ := good.root
  have yes := construct good coh atS coh.root
  rwa [goal,height] at yes

-- Reachability follows the chosen arm only, never the other arms at
-- the same site. Every nonzero choice must be reached from the root.
private inductive Reaches (ss : Table) (p : Pick) : Nat → Nat → Prop where
  | here {i} : Reaches ss p i i
  | next {i a k j} : decision ss p i = some a → k ∈ a.kids →
      Reaches ss p k j → Reaches ss p i j

private theorem Reaches.trans {k} (prior : Reaches ss p i j) (later : Reaches ss p j k) :
    Reaches ss p i k := by
  induction prior with
  | here => exact later
  | next chosen child _ ih => exact .next chosen child (ih later)

private theorem reached (good : Good rs level g ss) (coh : Coherent ss p)
    (active : (decision ss p i).isSome) : Reaches ss p 0 i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases eq : i = 0
    · subst i; exact .here
    obtain ⟨a,chosen⟩ := Option.isSome_iff_exists.mp active
    obtain ⟨s,_,slot,_,_⟩ := decision_some.mp chosen
    obtain ⟨parent,used,kid⟩ := (coh.active i s slot eq).mp (by simp [chosen])
    obtain ⟨_,_,lt,_⟩ := decision_child good used kid
    exact (ih s.parent lt (by simp [used])).trans (.next used kid .here)

-- Every update either preserves a cell or writes the ordinal from
-- the same pick. All reachable cells receive that ordinal.
private structure Writes (p : Pick) (required : Nat → Prop) (before after : Array Nat) : Prop where
  size : after.size = before.size
  effect : ∀ i : Nat, after[i]? = before[i]? ∨ after[i]? = p.choices[i]?
  done : ∀ i, required i → after[i+1]? = p.choices[i+1]?

private theorem Writes.join {l r e : Nat → Prop} {xs ys zs : Array Nat}
    (one : Writes p l xs ys) (two : Writes p r ys zs)
    (cover : ∀ j, e j → l j ∨ r j) : Writes p e xs zs := by
  refine ⟨two.size.trans one.size,?_,?_⟩
  · intro i
    rcases two.effect i with same|hit
    · rw [same]; exact one.effect i
    · exact .inr hit
  · intro i mem
    rcases cover i mem with early|late
    · exact (two.effect (i+1)).elim (fun eq => eq.trans (one.done i early)) id
    · exact two.done i late

private def Below (ss : Table) (p : Pick) (items : List (Nat × Raw)) (i : Nat) :=
  ∃ j t, (j,t) ∈ items ∧ Reaches ss p j i

private theorem mapped (items : List (Nat × Raw))
    (call : Array Nat → Nat × Raw → Option (Array Nat))
    (able : ∀ j x, (j,x) ∈ items → ∀ xs : Array Nat, xs.size = p.choices.length →
      ∃ ys, call xs (j,x) = some ys ∧ Writes p (Reaches ss p j) xs ys)
    (xs : Array Nat) (size : xs.size = p.choices.length) :
    ∃ ys, items.foldlM call xs = some ys ∧ Writes p (Below ss p items) xs ys := by
  induction items generalizing xs with
  | nil => exact ⟨xs,rfl,rfl,fun _ => .inl rfl,by simp [Below]⟩
  | cons pair tail ih =>
    obtain ⟨j,x⟩ := pair
    obtain ⟨ys,first,early⟩ := able j x List.mem_cons_self xs size
    obtain ⟨zs,rest,late⟩ := ih (fun j x hit => able _ _ (List.mem_cons_of_mem _ hit))
      ys (early.size.trans size)
    refine ⟨zs,by simp [first,rest],early.join late ?_⟩
    rintro i ⟨k,t,hit,path⟩
    rcases List.mem_cons.mp hit with eq|mem
    · cases eq; exact .inl path
    · exact .inr ⟨_,_,mem,path⟩

private theorem peel_app (xs tail : List Raw) (t : Raw) :
    peel (apps t xs) tail = peel t (xs ++ tail) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih (.app t x)

private theorem companion {kids : List Nat} (len : kids.length = ts.length) (hit : i ∈ kids) :
    ∃ t, (i,t) ∈ kids.zip ts := by
  induction kids generalizing ts with
  | nil => simp at hit
  | cons j js ih =>
    cases ts with
    | nil => contradiction
    | cons x xs =>
      rcases List.mem_cons.mp hit with rfl|later
      · exact ⟨x,List.mem_cons_self⟩
      obtain ⟨y,mem⟩ := ih (Nat.succ.inj len) later
      exact ⟨y,List.mem_cons_of_mem _ mem⟩

private theorem write {xs : Array Nat} (size : xs.size = p.choices.length)
    (hit : p.choices[i+1]? = some (j+1)) :
    Writes p (· = i) xs (xs.setIfInBounds (i+1) (j+1)) := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  refine ⟨Array.size_setIfInBounds,?_,?_⟩
  · intro k
    by_cases eq : i+1 = k
    · subst k; right; rw [Array.getElem?_setIfInBounds,if_pos rfl,size,if_pos lt,hit]
    · left; rw [Array.getElem?_setIfInBounds,if_neg eq]
  · rintro k rfl
    rw [Array.getElem?_setIfInBounds,if_pos rfl,size,if_pos lt,hit]

private theorem recorded (h : Build ss p i t) (good : Good rs level g ss)
    (enough : ss.length ≤ i + fuel)
    (xs : Array Nat) (size : xs.size = p.choices.length) :
    ∃ ys, visit ss.toArray fuel xs (i,t) = some ys ∧ Writes p (Reaches ss p i) xs ys := by
  induction h generalizing xs fuel with
  | @node i a ts chosen arity _ ih =>
    obtain ⟨s,j,slot,choice,atArm⟩ := decision_some.mp chosen
    cases fuel with
    | zero =>
      have := (List.getElem?_eq_some_iff.mp slot).choose
      omega
    | succ n =>
      have index : (s.arms.map Arm.head).idxOf? a.head = some j :=
        ChoiceTape.rank (good.unique slot) (by simp [atArm])
      have first := write size choice
      obtain ⟨out,hit,tail⟩ := mapped (p:=p) (ss:=ss) (a.kids.zip ts) (visit ss.toArray n)
        (fun k x mem => by
          obtain ⟨_,_,lt,_⟩ := decision_child good chosen (zip_left mem)
          exact ih k x mem (by omega))
        _ (first.size.trans size)
      refine ⟨out,?_,first.join tail ?_⟩
      · simp [visit,slot,peel_app,peel,index,atArm,arity,guard,hit]
      · intro k path
        cases path with
        | here => exact .inl rfl
        | next same kid sub =>
          cases Option.some.inj (same.symm.trans chosen)
          obtain ⟨x,mem⟩ := companion arity kid
          exact .inr ⟨_,x,mem,sub⟩

private theorem exact_choices {xs : Array Nat} (good : Good rs level g ss) (coh : Coherent ss p)
    (out : Writes p (Reaches ss p 0) (Array.replicate (ss.length+1) 0) xs) :
    xs.toList = p.choices := by
  apply List.ext_getElem?
  intro k
  rw [Array.getElem?_toList]
  rcases out.effect k with same|hit
  · by_cases lt : k < ss.length+1
    · rw [same,Array.getElem?_replicate,if_pos lt]
      cases k with
      | zero => exact coh.first.symm
      | succ i =>
        obtain ⟨j,pos,inside⟩ := coh.legal i _ (List.getElem?_eq_getElem (Nat.lt_of_succ_lt_succ lt))
        cases j with
        | zero => exact pos.symm
        | succ j =>
          have active := (decision_some (ss:=ss) (i:=i) (p:=p)).mpr ⟨_,j,
            List.getElem?_eq_getElem (Nat.lt_of_succ_lt_succ lt),pos,
            List.getElem?_eq_getElem (Nat.lt_of_succ_le inside)⟩
          rw [← out.done i (reached good coh (by simp [active])),same,
            Array.getElem?_replicate,if_pos lt]
    · rw [same,Array.getElem?_replicate,if_neg lt,List.getElem?_eq_none (by rw [coh.size]; omega)]
  · exact hit

theorem Build.encode (h : Build ss p 0 t) (good : Good rs level g ss) (coh : Coherent ss p) :
    Ground.encode ss t = some p := by
  obtain ⟨xs,hit,done⟩ := recorded h good (fuel:=ss.length) (Nat.le_add_left ..)
    (Array.replicate (ss.length+1) 0) (by rw [Array.size_replicate,coh.size])
  simp only [Ground.encode,hit,Option.bind_eq_bind,Option.bind_some,
    exact_choices good coh done]
  rw [← coh.branch]
  rfl

theorem valid (good : Good rs level g ss)
    (ok : Select.Valid ss.length (layout ss) p) :
    ∃ t, decode ss p = some t ∧ encode ss t = some p ∧ Derives rs g (height ss) t := by
  have coh := (valid_iff good).mp ok
  obtain ⟨t,h,typed⟩ := realized good coh
  exact ⟨t,h.decode good,h.encode good coh,typed⟩

-- Two valid records cannot be crossed at the caller boundary.
theorem unique_pick {q : Pick} (good : Good rs level g ss)
    (left : Select.Valid ss.length (layout ss) p)
    (right : Select.Valid ss.length (layout ss) q)
    (one : decode ss p = some t) (two : decode ss q = some t) : p = q := by
  obtain ⟨_,same,pa,_⟩ := valid good left
  obtain ⟨_,other,qa,_⟩ := valid good right
  cases Option.some.inj (same.symm.trans one)
  cases Option.some.inj (other.symm.trans two)
  exact Option.some.inj (pa.symm.trans qa)

-- Swapping same-typed premises changes their two choices independently.
-- The alternative unary clause activates a different site.
#guard Id.run do
  let leaf : Site := ⟨3,1,0,[⟨5,[]⟩,⟨6,[]⟩]⟩
  let table : Table := [⟨4,2,0,[⟨7,[1,2]⟩,⟨8,[3]⟩]⟩,leaf,leaf,leaf]
  let a : Pick := ⟨0,[0,1,1,2,0]⟩
  let b : Pick := ⟨0,[0,1,2,1,0]⟩
  let left := apps (.atom 7) [.atom 5,.atom 6]
  let right := apps (.atom 7) [.atom 6,.atom 5]
  let unary := apps (.atom 8) [.atom 5]
  return decode table a == some left && decode table b == some right &&
    encode table left == some a && encode table right == some b &&
    encode table unary == some ⟨0,[0,2,0,0,1]⟩ &&
    (encode table (.app (.atom 7) (.atom 5))).isNone &&
    (encode table (.app (.app (.atom 7) (.atom 5)) (.atom 7))).isNone

#print axioms unique_pick
#print axioms realized
#print axioms Build.encode
#print axioms valid
end No.LFRelative.Ground

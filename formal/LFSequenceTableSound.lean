import LFSequenceTable
import LFSequenceTemplateSound

/- The selected site includes the written goal, the exact head and the
   term used in each operand. Neither conversion nor an equality label
   can stand in for a match of this pair. -/
namespace No.LFSequencePlan.Template
set_option autoImplicit false
open Explicit (Raw)
open ChoiceRelation

variable {table : Table} {row : List (Raw × Template)} {t u : Template}
  {goal term : Raw} {gs ts : List Raw} {i j : Nat} {js d e : List Nat}
  {ds : List (List Nat)}

theorem valid_at (ok : clearRow row) (hit : row[i]? = some (goal,t)) : t.Valid := by
  simp only [clearRow,Bool.and_eq_true] at ok
  exact valid_iff.mp (List.all_eq_true.mp ok.1.1 _ (List.mem_of_getElem? hit))

private theorem coincide (ok : clearRow row)
    (a : row[i]? = some (goal,t)) (b : row[j]? = some (goal,u))
    (x : t.render d = some term) (y : u.render e = some term) :
    t.args = [] ∨ i = j := by
  simp only [clearRow,Bool.and_eq_true] at ok
  have first := List.all_eq_true.mp ok.2 ((goal,t),i) (List.mem_zipIdx_iff_getElem?.mpr a)
  simp only [Bool.or_eq_true,List.isEmpty_iff] at first
  rcases first with fixed | all
  · exact .inl fixed
  have same := List.all_eq_true.mp all ((goal,u),j) (List.mem_zipIdx_iff_getElem?.mpr b)
  simp at same
  exact .inr (same.resolve_right fun h => disjoint_sound h x y)

private theorem fixed_anchor (empty : t.args = []) (hit : t.render d = some term) :
    t.anchor = some term := by
  have len := (within hit).length_eq
  have : d = [] := by simpa [sizes,empty] using len
  simpa [anchor,empty,this] using hit

theorem distinct (ok : clearRow row)
    (a : row[i]? = some (goal,t)) (b : row[j]? = some (goal,u))
    (x : t.render d = some term) (y : u.render e = some term) : i = j := by
  rcases coincide ok a b x y with l | same
  · rcases coincide ok b a y x with r | same
    · simp only [clearRow,Bool.and_eq_true] at ok
      have nd := (RawDistinct.nodup ok.1.2).1
      apply List.getElem?_inj _ nd
      · simp [a,b,fixed_anchor l x,fixed_anchor r y]
      · rw [List.length_map]
        exact (List.getElem?_eq_some_iff.mp a).choose
    · exact same.symm
  · exact same

private theorem located (ok : clearRow row) (found : position row goal term = some (i,d)) :
    ∃ t, row[i]? = some (goal,t) ∧ t.render d = some term := by
  obtain ⟨l,⟨⟨a,t⟩,j⟩,r,whereAt,value,_⟩ := List.findSome?_eq_some_iff.mp found
  have mem : ((a,t),j) ∈ row.zipIdx := by rw [whereAt]; simp
  have hit := List.mem_zipIdx_iff_getElem?.mp mem
  simp [guard,Option.bind_eq_some_iff] at value
  obtain ⟨rfl,locatedValue,rfl⟩ := value
  exact ⟨t,hit,(locate_iff (valid_at ok hit)).mp locatedValue⟩

theorem position_iff (ok : clearRow row) :
    position row goal term = some (i,d) ↔
      ∃ t, row[i]? = some (goal,t) ∧ t.render d = some term := by
  refine ⟨located ok,?_⟩
  rintro ⟨t,hit,read⟩
  cases result : position row goal term with
  | none =>
    obtain bad := List.findSome?_eq_none_iff.mp result ((goal,t),i)
      (List.mem_zipIdx_iff_getElem?.mpr hit)
    simp [guard,(locate_iff (valid_at ok hit)).mpr read] at bad
  | some pair =>
    obtain ⟨j,e⟩ := pair
    obtain ⟨u,other,rendered⟩ := located ok result
    cases distinct ok hit other read rendered
    cases Option.some.inj (hit.symm.trans other)
    cases unique (valid_at ok hit) read rendered
    rfl

theorem find_iff (ok : clear table) :
    find table gs ts = some (js,ds) ↔ draw table js ds = some (gs,ts) := by
  induction table generalizing js ds gs ts with
  | nil => cases js <;> cases ds <;> cases gs <;> cases ts <;> simp [draw,find]
  | cons row table ih =>
    have ⟨head,tail⟩ : clearRow row = true ∧ clear table = true := Bool.and_eq_true_iff.mp ok
    cases js <;> cases ds <;> cases gs <;> cases ts <;>
      simp [draw,find,Option.bind_eq_some_iff,position_iff head,ih tail]
    grind

theorem draw_valid (opened : draw table js ds = some (gs,ts)) :
    Port.Rows (tableShape table) js ds := by
  induction table generalizing js ds gs ts with
  | nil => cases js <;> cases ds <;> cases opened; trivial
  | cons row table ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      cases ds with
      | nil => contradiction
      | cons d ds =>
        simp [draw,Option.bind_eq_some_iff] at opened
        obtain ⟨g,t,atRow,term,choice,goals,terms,rest,rfl,rfl⟩ := opened
        exact ⟨t.sizes,by simp [atRow],within choice,ih rest⟩

theorem draw_exists (bounded : Port.Rows (tableShape table) js ds) :
    ∃ gs ts, draw table js ds = some (gs,ts) := by
  induction table generalizing js ds with
  | nil =>
    cases js <;> cases ds <;> try contradiction
    exact ⟨[],[],rfl⟩
  | cons row table ih =>
    cases js with
    | nil => cases ds <;> contradiction
    | cons j js =>
      cases ds with
      | nil => contradiction
      | cons d ds =>
        rw [tableShape,List.map_cons,Port.Rows] at bounded
        obtain ⟨ns,hit,legal,more⟩ := bounded
        rw [List.getElem?_map] at hit
        obtain ⟨⟨g,t⟩,get,rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨term,ok⟩ := can_render (t:=t) legal
        obtain ⟨goals,terms,rest⟩ := ih more
        exact ⟨g::goals,term::terms,by rw [draw,get]; simp [ok,rest]⟩

theorem draw_at (opened : draw table js ds = some (gs,ts)) (hit : table[i]? = some row) :
    ∃ j d a t term, js[i]? = some j ∧ ds[i]? = some d ∧
      row[j]? = some (a,t) ∧ t.render d = some term ∧ gs[i]? = some a ∧ ts[i]? = some term := by
  induction table generalizing js ds gs ts i with
  | nil => contradiction
  | cons first table ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      cases ds with
      | nil => contradiction
      | cons d ds =>
        simp [draw,Option.bind_eq_some_iff] at opened
        obtain ⟨g,t,atRow,term,choice,goals,terms,rest,rfl,rfl⟩ := opened
        cases i with
        | zero =>
          cases hit
          exact ⟨j,d,g,t,term,rfl,rfl,atRow,choice,rfl,rfl⟩
        | succ i => exact ih (i:=i) rest hit

theorem draw_unique {ks : List Nat} {es : List (List Nat)}
    (ok : clear table) (a : draw table js ds = some (gs,ts))
    (b : draw table ks es = some (gs,ts)) : js = ks ∧ ds = es :=
  Prod.mk.inj (Option.some.inj (((find_iff ok).mpr a).symm.trans ((find_iff ok).mpr b)))

-- The same proof may be offered at two concrete goals. The goal
-- chooses the site, and all operands must match in order.
#guard Id.run do
  let head := Raw.app (.atom 10) (.atom 4)
  let t : Template := ⟨head,[[.atom 5,.atom 6],[.atom 5,.atom 6]]⟩
  let a := Raw.app (.atom 9) (.atom 4)
  let b := Raw.app (.atom 9) (.atom 5)
  let table := [[(a,t),(b,t)],[(a,fixed (.atom 8))]]
  let terms := [plug head [.atom 6,.atom 5],.atom 8]
  let ds := [[1,0],[]]
  return clear table && draw table [1,0] ds == some ([b,a],terms) &&
    find table [b,a] terms == some ([1,0],ds) &&
    find table [a,a] terms == some ([0,0],ds) &&
    (t.locate (plug (.atom 10) [.atom 5,.atom 6,.atom 5])).isNone &&
    (t.locate (plug head [.atom 6])).isNone && (t.locate (plug head [.atom 6,.atom 5,.atom 5])).isNone &&
    (t.locate (.app (.app head (.atom 6)) (.num 5))).isNone &&
    (t.render [0,2]).isNone && (t.render [0]).isNone

-- Check for common terms even across a different split between fixed
-- and selectable arguments. Different anchors alone do not suffice.
#guard Id.run do
  let g := Raw.atom 9
  let t : Template := ⟨.atom 10,[[.atom 4,.atom 5],[.atom 6,.atom 7]]⟩
  let base := Raw.app (.atom 10) (.atom 5)
  let pair := fun u => clear [[(g,t),(g,u)]]
  return !pair ⟨base,[[.atom 8,.atom 7]]⟩ && pair ⟨base,[[.atom 8,.atom 9]]⟩ &&
    !pair (fixed (.app base (.atom 7))) && pair (fixed base) &&
    !pair ⟨.atom 11,[[.atom 4,.atom 4]]⟩ && !pair ⟨.atom 11,[[]]⟩

-- A literal may follow or separate independent choices. Its value
-- cannot be confused with the address of a global. Compare against
-- a differently factored row sharing a non-anchor term.
#guard Id.run do
  let g := Raw.app (.atom 3) (.num 37)
  let head := Raw.atom 10
  let t : Template := ⟨head,[[.atom 4,.atom 5],[.num 0],[.atom 6,.atom 7],[.num 37]]⟩
  let base := plug head [.atom 5,.num 0]
  let term := plug base [.atom 7,.num 37]
  let table := [[(g,t)]]
  let apart := fun x => clear [[(g,t),(g,⟨base,[[.atom 8,.atom 7],[x]]⟩)]]
  return clear table && draw table [0] [[1,0,1,0]] == some ([g],[term]) &&
    find table [g] [term] == some ([0],[[1,0,1,0]]) &&
    (t.locate (plug base [.atom 7,.atom 37])).isNone &&
    !apart (.num 37) && apart (.atom 37) && apart (.num 38)

-- A large product needs one pass over its positions in either direction.
#guard Id.run do
  let t : Template := ⟨.atom 4,List.replicate 64 [.atom 5,.atom 6]⟩
  let js := (List.range 64).map (· % 2)
  let some raw := t.render js | return false
  return t.locate raw == some js && t.anchor == some (plug (.atom 4) (List.replicate 64 (.atom 5)))

#print axioms draw_unique
#print axioms position_iff
#print axioms find_iff
#print axioms draw_valid
#print axioms draw_exists
#print axioms draw_at
end No.LFSequencePlan.Template

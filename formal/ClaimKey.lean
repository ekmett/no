import LiteralSpine
import PooledClaim

/- Extract the visible answer while the backing integer pool is
   still live. The caller can keep the owned key after the rewind. -/
namespace No.ClaimKey
open SignedText WordPool ClaimBindings LiteralSpine AnswerPhases

def natural (d : Application) (i : Nat) := d.family.sorts[i]?.getD false

theorem family_domains (d : Application) : (List.range d.arity).map (natural d) = d.family.sorts.toList := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < d.arity
  · have lt : i < d.family.sorts.size := inside
    simp [List.getElem?_range inside,natural,lt]
  · have out : d.family.sorts.size ≤ i := Nat.le_of_not_gt inside
    simp [Application.arity,out]

def atSlot (pool : Pool) (d : Application) (ws : Array Word) (i : Nat) :
    Option Head := do
  let w ← ws[i]?
  let x ← WordPool.read pool w false
  return ClaimBindings.head (natural d i) w x

variable {h : Hash} {s : Store} {d : Application} {source : String} {all : Bool}
  {vs : Array Int} {ws : Array Word} {a : Arena} {ofNat family : Nat}

-- The displayed words and declared domains already determine
-- the literal heads. The claim need not satisfy the family body.
theorem typed_field (domains : FamilyDecision.Domains d.family.sorts (d.shown vs))
    (live : History h s) (row : Row s ws (d.shown vs))
    {i} (inside : i < d.arity) :
    ∃ x y, atSlot s.values d ws i = some x ∧ LiteralSpine.read s.values x = some y ∧
      y.Valid ∧ y.isInt = !(natural d i) ∧ y.value = (d.shown vs)[i]?.getD 0 ∧
      ticks x = reductions d .key i vs := by
  have size : d.arity = (d.shown vs).size := domains.size
  have bound : i < ws.size := by rw [row.size,← size];exact inside
  have atI := Array.getElem?_eq_getElem bound
  obtain ⟨x,seen,shown⟩ := row.atWord atI
  have stored : vs[i]? = some x.value := by
    rw [Application.shown,Array.getElem?_extract] at shown
    split at shown
    · simpa using shown
    · contradiction
  have value : x.value = (d.shown vs)[i]?.getD 0 := by simp [shown]
  have lawful : natural d i = true → 0 ≤ x.value := by
    intro isNat
    have n : d.family.sorts[i]? = some true := by
      cases choice : d.family.sorts[i]? <;> simp [natural,choice] at isNat ⊢
      exact isNat
    have ok := domains.natural i n
    simpa [shown] using ok
  have canonical := live.canonical seen
  obtain ⟨y,read,typed,tag,eq⟩ := as_field seen canonical lawful
  refine ⟨ClaimBindings.head (natural d i) ws[i] x,y,by simp [atSlot,atI,seen],?_,
    typed,tag,eq.trans value,?_⟩
  · cases n : natural d i
    · rw [n] at read
      simp only [LiteralSpine.read,ClaimBindings.head]
      split <;> exact read
    · have sign : Arithmetic.negative x = false := by
        by_cases neg : x.tag = .negative
        · have pos := lawful n
          have high := canonical.2 neg
          simp [AnswerKey.Cell.value,neg] at pos;omega
        · simp [Arithmetic.negative,neg]
      rw [n] at read
      simpa [LiteralSpine.read,ClaimBindings.head,payload,sign] using read
  · have view : literalSort d .key i = natural d i := by simp [literalSort,natural]
    rw [reductions,view,stored,Option.getD_some]
    by_cases neg : x.tag = .negative
    · have strict : x.value < 0 := by
        have bound := canonical.2 neg
        simp [AnswerKey.Cell.value,neg,bound]
      cases n : natural d i <;> simp [ClaimBindings.head,Arithmetic.negative,neg,ticks,strict]
    · have nonneg : ¬x.value < 0 := by simp [AnswerKey.Cell.value,neg]
      cases n : natural d i <;> simp [ClaimBindings.head,Arithmetic.negative,neg,ticks,nonneg]

theorem field_ok (parsed : Application.parse source all = some d)
    (valid : d.Realizes vs) (live : History h s) (row : Row s ws (d.shown vs))
    {i} (inside : i < d.arity) :
    ∃ x y, atSlot s.values d ws i = some x ∧ LiteralSpine.read s.values x = some y ∧
      y.Valid ∧ y.isInt = !(natural d i) ∧ y.value = readScalar d vs i ∧
      ticks x = reductions d .key i vs := by
  have domains := PooledClaim.domains (hidden:=d.hidden vs) parsed valid.2.2.1.1.symm
    (by rw [Application.rejoin];exact valid.2.1)
  obtain ⟨x,y,found,term,ok,tag,number,cost⟩ := typed_field domains live row inside
  refine ⟨x,y,found,term,ok,tag,?_,cost⟩
  have lt : i < (d.shown vs).size := valid.2.2.1.1 ▸ inside
  rw [number,Application.shown,Array.getElem?_extract,if_pos
    (by simp [Application.shown] at lt;omega),Nat.zero_add,scalar_value parsed valid inside]
  rfl

private theorem gathered (parsed : Application.parse source all = some d)
    (valid : d.Realizes vs) (live : History h s) (row : Row s ws (d.shown vs))
    {is : List Nat} (inside : ∀ i ∈ is, i < d.arity) :
    ∃ xs cells, is.mapM (atSlot s.values d ws) = some xs ∧
      xs.mapM (LiteralSpine.read s.values) = some cells ∧ AnswerKey.Valid cells ∧
      cells.map AnswerKey.Cell.isInt = is.map (fun i => !natural d i) ∧
      cells.map AnswerKey.Cell.value = is.map (readScalar d vs) ∧
      cost xs = (is.map (fun i => reductions d .key i vs)).sum := by
  induction is with
  | nil => exact ⟨[],[],rfl,rfl,by simp [AnswerKey.Valid],rfl,rfl,rfl⟩
  | cons i is ih =>
    obtain ⟨low,high⟩ := List.forall_mem_cons.mp inside
    obtain ⟨x,c,atI,read,ok,tag,value,charge⟩ := field_ok parsed valid live row low
    obtain ⟨xs,cs,index,got,good,sorts,values,spent⟩ := ih high
    refine ⟨x::xs,c::cs,by simp [List.mapM_cons,atI,index],by simp [List.mapM_cons,read,got],
      List.forall_mem_cons.mpr ⟨ok,good⟩,by simp [tag,sorts],by simp [value,values],?_⟩
    simpa [cost,charge] using congrArg (ticks x + ·) spent

def collect (a : Arena) (ofNat family : Nat) (pool : Pool) (d : Application)
    (ws : Array Word) (fuel : Nat) : Option (Arena × Nat × List AnswerKey.Part) := do
  let xs ← (List.range d.arity).reverse.mapM (atSlot pool d ws)
  let (start,root) := build a ofNat family xs
  let (b,head,left,parts) ← visit pool ofNat start.size start root fuel
  guard (head = family)
  return (b,left,parts.reverse)

private theorem extended (a : Arena) (xs : List Head) : Extends a (xs.foldl next a) := by
  induction xs generalizing a with
  | nil => exact .refl _
  | cons x xs ih => exact (extends_next a x).trans (ih _)

theorem collect_ok (parsed : Application.parse source all = some d)
    (valid : d.Realizes vs) (live : History h s) (row : Row s ws (d.shown vs))
    (registered : a[ofNat]? = some .widening) (declared : a[family]? = some (.family d.family.name))
    (shape : Shape) :
    let count := (ReplayTrace.trace (sites shape) (keyCode d) vs).length
    ∃ cells b, Extends a b ∧
      AnswerKey.Typed (d.family.sorts.toList.map (!·)) cells ∧
      cells.map AnswerKey.Cell.value = (d.shown vs).toList ∧
      ∀ fuel, collect a ofNat family s.values d ws fuel =
        if count ≤ fuel then some (b,fuel-count,AnswerKey.encode cells) else none := by
  let is := (List.range d.arity).reverse
  have bounds : ∀ i ∈ is, i < d.arity := by simp [is]
  obtain ⟨xs,cs,index,read,ok,tags,values,costs⟩ := gathered parsed valid live row bounds
  have counts : cost xs = (ReplayTrace.trace (sites shape) (keyCode d) vs).length := by
    rw [costs,key_trace]
    simp [List.length_flatMap,is]
  have formed := built declared ofNat xs
  cases code : build a ofNat family xs with
  | mk start root =>
    rw [code] at formed
    obtain ⟨old,spine,limit⟩ := formed
    refine ⟨cs.reverse,_,old.trans (extended start xs),⟨?_,?_⟩,?_,?_⟩
    · exact fun c m => ok c (List.mem_reverse.mp m)
    · rw [List.map_reverse,tags,← List.map_reverse]
      simp only [is,List.reverse_reverse]
      rw [← family_domains,List.map_map]
      rfl
    · rw [List.map_reverse,values]
      exact key_value parsed valid
    · intro fuel
      have result := visited (old.kept registered) spine limit read fuel
      rw [counts] at result
      rw [collect,index]
      simp only [bind,Option.bind,pure,code,result]
      by_cases enough : (ReplayTrace.trace (sites shape) (keyCode d) vs).length ≤ fuel <;>
        simp [enough,guard,AnswerKey.encode]

-- Prefix costs are supplied by the compiled phase model. The input
-- allowance and the later key allowance are distinct residuals of
-- the same whole-trial limit.
def beforeInput (shape : Shape) (p : Program) (vs : Array Int) :=
  (ReplayTrace.trace (sites shape) p.before vs).length

def keyCost (shape : Shape) (d : Application) (vs : Array Int) :=
  (ReplayTrace.trace (sites shape) (keyCode d) vs).length

private theorem phase_bounds {shape p} (compiled : compile d shape = some p)
    (vs labels) :
    beforeInput shape p vs + List.length labels + keyCost shape d vs ≤
      (ComputedReplay.ticks shape p vs labels).length := by
  simp [compile,Option.bind_eq_some_iff] at compiled
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := compiled
  simp [beforeInput,keyCost,ComputedReplay.ticks,trace_append]
  omega

def publish (h : Hash) (s : Store) (a : Arena) (ofNat family : Nat)
    (d : Application) (text : String) (inputFuel keyFuel : Nat) :
    Option (Store × Option (List AnswerKey.Part)) := do
  let (u,visible,ok) ← PooledClaim.process h s d (reader a ofNat) text inputFuel
  let owned := if ok then
      (collect a ofNat family u.values d visible.toArray keyFuel).bind fun (_,left,key) =>
        if left = 0 then none else some key
    else none
  return (u.rewind h s.values.size,owned)

private theorem publish_key {fuel limit prior size : Nat} {key : List AnswerKey.Part}
    (enough : size ≤ limit) (budget : fuel = prior - (limit-size)) (b : Arena) :
    ((if size ≤ fuel then some (b,fuel-size,key) else none).bind fun (_,left,parts) =>
        if left = 0 then none else some parts) =
      if limit < prior then some key else none := by
  by_cases full : limit < prior
  · simp [full,show size ≤ fuel by omega,show fuel-size ≠ 0 by omega]
  by_cases read : size ≤ fuel
  · simp [full,read,show fuel-size = 0 by omega]
  · simp [full,read]

theorem published {text shown hidden labels shape p}
    (parsed : Application.parse source all = some d)
    (decoded : InputCharge.decode d text = some (shown,hidden,labels))
    (live : History h s) (cache : Numeral.Cached s)
    (room : PooledClaim.Capacity s.values.size d)
    (registered : a[ofNat]? = some .widening) (declared : a[family]? = some (.family d.family.name))
    (compiled : compile d shape = some p) (limit : Nat) :
    let vs := shown ++ hidden
    let total := (ComputedReplay.ticks shape p vs labels).length
    let inputFuel := limit - beforeInput shape p vs
    let keyFuel := limit - (total - keyCost shape d vs)
    ∃ owned, publish h s a ofNat family d text inputFuel keyFuel = some (s,owned) ∧
      match (ComputedReplay.read d shape limit text).result with
      | none => owned = none
      | some (values,used) => used = total ∧ ∃ cells,
          AnswerKey.Typed (d.family.sorts.toList.map (!·)) cells ∧
          cells.map AnswerKey.Cell.value = values ∧ owned = some (AnswerKey.encode cells) := by
  let vs := shown ++ hidden
  let total := (ComputedReplay.ticks shape p vs labels).length
  let inputFuel := limit - beforeInput shape p vs
  let keyFuel := limit - (total - keyCost shape d vs)
  have report := PooledClaim.read_eq parsed decoded live cache room (faithful registered)
    compiled limit
  rw [PooledClaim.trial_eq parsed decoded live cache room (faithful registered)] at report
  simp only [decide_eq_true (Nat.le_refl _),Bool.true_and,Option.any_some] at report
  obtain ⟨u,words,ran,ready,row,rewind⟩ :=
    PooledClaim.processed parsed decoded live cache room (faithful registered) inputFuel
  dsimp only
  rw [publish,ran,report]
  cases ok : ComputedReplay.accepts d (shown ++ hidden) with
  | false => exact ⟨none,by simp [rewind],rfl⟩
  | true =>
    have valid : d.Realizes vs := (ComputedReplay.accepts_iff ..).mp ok
    have width : shown.size = d.arity := by
      rw [InputCharge.decode] at decoded
      obtain ⟨⟨xs,body⟩,read,rest⟩ := Option.bind_eq_some_iff.mp decoded
      obtain ⟨⟨ys,tail⟩,opened,eq⟩ := Option.map_eq_some_iff.mp read
      cases eq
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      simpa using InputCharge.openWords_size opened
    have head : d.shown vs = shown := by simp [vs,Application.shown,← width]
    have actual : Row u words.toArray (d.shown vs) := by rwa [head]
    obtain ⟨cells,b,_,typed,values,get⟩ := collect_ok parsed valid ready actual
      registered declared shape
    have budgetBound := phase_bounds compiled vs labels
    change beforeInput shape p vs + labels.length + keyCost shape d vs ≤ total at budgetBound
    have grant := publish_key (key:=AnswerKey.encode cells) (limit:=total)
      (size:=keyCost shape d vs) (prior:=limit) (by omega) (rfl : keyFuel = _) b
    by_cases paid : labels.length ≤ inputFuel
    · refine ⟨if total < limit then some (AnswerKey.encode cells) else none,?_,?_⟩
      · simp only [paid,decide_true,Bool.and_true,if_true,bind,Option.bind,pure,rewind]
        rw [get]
        exact congrArg (fun k => some (s,k)) grant
      · by_cases full : total < limit
        · rw [if_pos full,ReplayTrace.meter,if_pos full]
          exact ⟨rfl,cells,typed,values.trans (congrArg Array.toList head),rfl⟩
        · rw [if_neg full,ReplayTrace.meter,if_neg full];rfl
    · have short : ¬total < limit := by unfold inputFuel at paid;omega
      exact ⟨none,by simp [paid,rewind],by rw [ReplayTrace.meter,if_neg short];rfl⟩

#print axioms typed_field
#print axioms collect_ok
#print axioms published
end No.ClaimKey

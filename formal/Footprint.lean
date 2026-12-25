import Postfix

/- A mask is the characteristic function of the set of linear resources
   used by a stack entry. Abstraction over the packed bit representation
   lets the statements apply to any number of slots. -/
namespace No.Footprint
open No.Usage

def zero : Counts := fun _ => 0
def singleton (i : Nat) : Counts := fun j => if j=i then 1 else 0
def disjoint (x y : Counts) := ∀ i, x i = 0 ∨ y i = 0
def merge (x y : Counts) : Counts := fun i => x i + y i
def lower (x : Counts) : Counts := fun i => x (i+1)

inductive Uses : Flow → Counts → Prop where
  | skip : Uses .skip zero
  | read : Uses (.read i) (singleton i)
  | seq : Uses a x → Uses b y → disjoint x y → Uses (.seq a b) (merge x y)
  | alt : Uses a x → Uses b x → Uses (.alt a b) x
  | many : Uses b zero → Uses (.many b) zero
  | erased : Uses (.erased b) zero
  | bind : Uses b x → x 0 = 1 → Uses (.bind b) (lower x)

theorem Uses.path {a x} (u : Uses a x) : Path a x := by
  induction u with
  | skip => exact .skip
  | read => exact .read
  | seq _ _ _ p q => exact .seq p q
  | alt _ _ p _ => exact .left p
  | many => exact .stop
  | erased => exact .erased
  | bind _ _ p => exact .bind p

theorem Uses.bit {a x} (u : Uses a x) : ∀ i, x i ≤ 1 := by
  induction u with
  | seq _ _ split p q =>
    intro i
    have := split i
    have := p i
    have := q i
    unfold merge
    omega
  | alt _ _ p _ => exact p
  | bind _ _ p => exact fun i => p (i+1)
  | read => intro i; unfold singleton; split <;> decide
  | _ => intro i; exact Nat.zero_le _

def fits (r : Env) (x : Counts) := ∀ i, x i ≤ units r i

private theorem same {s t : Env} (len : s.length = t.length)
    (bits : ∀ i, units s i = units t i) : s = t := by
  apply List.ext_getElem len
  intro i hs ht
  have eq := bits i
  simp only [units,List.getElem?_eq_getElem hs,List.getElem?_eq_getElem ht] at eq
  cases a : s[i] <;> cases b : t[i] <;> simp_all

private theorem vanish {s : Env} {x : Counts} (ok : fits s x)
    (empty : s = []) : x = zero := by
  subst s
  funext i
  have := ok i
  simpa [units,zero] using this

theorem runs {a x} (u : Uses a x) {r : Env} (available : fits r x) :
    ∃ s, run a r = some s ∧ s.length = r.length := by
  induction u generalizing r with
  | skip | erased => exact ⟨r,rfl,rfl⟩
  | @read i =>
    have hit : r[i]? = some true := by
      have := available i
      simp [singleton, units] at this
      split at this <;> first | assumption | omega
    exact ⟨r.set i false,by simp [run,hit],List.length_set⟩
  | @seq a x b y ux uy _ l h =>
    obtain ⟨s,left,ls⟩ := l (r:=r) (by
      intro i
      exact Nat.le_trans (Nat.le_add_right _ _) (available i))
    have remaining : fits s y := by
      intro i
      have before := available i
      have consumed := balance left ux.path i
      unfold merge at before
      omega
    obtain ⟨t,right,lt⟩ := h remaining
    exact ⟨t,by simp [run,left,right],lt.trans ls⟩
  | alt ux uy l h =>
    obtain ⟨s,left,ls⟩ := l available
    obtain ⟨t,right,lt⟩ := h available
    have eq := same (ls.trans lt.symm) (fun i =>
      Nat.add_left_cancel ((balance left ux.path i).trans (balance right uy.path i).symm))
    subst t
    exact ⟨s,by simp [run,left,right],ls⟩
  | many _ ih =>
    obtain ⟨s,h,len⟩ := ih (r:=[]) (fun _ => Nat.zero_le _)
    have : s = [] := List.length_eq_zero_iff.mp len
    subst s
    exact ⟨r,by simp [run,h],rfl⟩
  | bind body used ih =>
    obtain ⟨s,h,len⟩ := ih (r:=true::r) (by
      intro i
      cases i with
      | zero => simp [used,units]
      | succ i => exact available i)
    cases s with
    | nil => simp at len
    | cons bit s =>
      have eq := balance h body.path 0
      cases bit
      · exact ⟨s,by simp [run,h],by simpa using len⟩
      · simp [used,units] at eq

/-- Two flows using precisely the same slots leave the same residual,
    including slots that were already spent when execution started. -/
theorem Uses.replay {f g x r s} (uf : Uses f x) (ug : Uses g x)
    (ok : run f r = some s) : run g r = some s := by
  have available : fits r x := fun i => by have := balance ok uf.path i; omega
  obtain ⟨t,first,len⟩ := runs uf available
  obtain rfl := Option.some.inj (first.symm.trans ok)
  obtain ⟨u,second,len'⟩ := runs ug available
  have eq : u = t := same (len'.trans len.symm) (fun i =>
    Nat.add_left_cancel ((balance second ug.path i).trans (balance first uf.path i).symm))
  rwa [eq] at second

theorem Uses.run_eq {f g x} (uf : Uses f x) (ug : Uses g x) : run f = run g := by
  funext r
  cases ok : run f r with
  | some s => exact (uf.replay ug ok).symm
  | none =>
    cases ok' : run g r with
    | none => rfl
    | some s => exact ok.symm.trans (ug.replay uf ok')

theorem extract {a r s} (ok : run a r = some s) :
    ∃ x, Uses a x ∧ fits r x := by
  have introMask {f y} {before after : Env} (h : run f before = some after) (u : Uses f y) :
      fits before y := by
    intro i
    have := balance h u.path i
    omega
  suffices mask : ∃ x, Uses a x by
    obtain ⟨x,h⟩ := mask
    exact ⟨x,h,introMask ok h⟩
  induction a generalizing r s with
  | skip => exact ⟨_,.skip⟩
  | blocked => contradiction
  | read => exact ⟨_,.read⟩
  | erased => exact ⟨_,.erased⟩
  | seq a b l h =>
    obtain ⟨t,left,right⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨x,hx⟩ := l left
    obtain ⟨y,hy⟩ := h right
    refine ⟨_,.seq hx hy ?_⟩
    intro i
    have first := balance left hx.path i
    have last := balance right hy.path i
    have bound : units r i ≤ 1 := by unfold units; split <;> decide
    omega
  | alt a b l h =>
    obtain ⟨t,left,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,right,last⟩ := Option.bind_eq_some_iff.mp next
    simp at last
    obtain ⟨rfl,rfl⟩ := last
    obtain ⟨x,hx⟩ := l left
    obtain ⟨y,hy⟩ := h right
    have eq : x = y := by
      funext i
      exact Nat.add_right_cancel ((balance left hx.path i).trans (balance right hy.path i).symm)
    subst y
    exact ⟨_,.alt hx hy⟩
  | many a h =>
    simp [run] at ok
    obtain ⟨x,hx⟩ := h ok.1
    have eq := vanish (introMask ok.1 hx) rfl
    subst x
    exact ⟨_,.many hx⟩
  | bind a h =>
    obtain ⟨t,body,last⟩ := Option.bind_eq_some_iff.mp ok
    cases t with
    | nil => contradiction
    | cons flag t =>
      cases flag with
      | true => contradiction
      | false =>
        obtain ⟨x,hx⟩ := h body
        have all := balance body hx.path 0
        exact ⟨_,.bind hx (by simpa [units] using all)⟩

theorem equivalent (a : Flow) (r : Env) :
    (∃ s, run a r = some s) ↔ ∃ x, Uses a x ∧ fits r x := by
  constructor
  · rintro ⟨s,h⟩
    exact extract h
  · rintro ⟨x,h,fit⟩
    obtain ⟨s,ok,_⟩ := runs h fit
    exact ⟨s,ok⟩

def full (n : Nat) := units (List.replicate n true)

theorem exhausts (n : Nat) (a : Flow) :
    run a (List.replicate n true) = some (List.replicate n false) ↔ Uses a (full n) := by
  constructor
  · intro ok
    obtain ⟨x,hx,_⟩ := extract ok
    have eq : x = full n := by
      funext i
      have zeroAt : units (List.replicate n false) i = 0 := by
        by_cases inside : i < n <;> simp [units,inside]
      have value := balance ok hx.path i
      rw [zeroAt,Nat.add_zero] at value
      exact value
    exact eq ▸ hx
  · intro used
    obtain ⟨s,h,len⟩ := runs used (r:=List.replicate n true) (fun _ => Nat.le_refl _)
    have eq : s = List.replicate n false := by
      apply same (by simpa using len)
      intro i
      have value := balance h used.path i
      unfold full at value
      have zeroAt : units (List.replicate n false) i = 0 := by
        by_cases inside : i < n <;> simp [units,inside]
      omega
    rwa [eq] at h

open No.Postfix

theorem stack_iff {sig : Signature} {code : List Op} {c : Cell sig.context}
    (built : build sig code = some c) :
    accept sig code = true ↔
      c.ty = sig.goal ∧ sig.grades.length = sig.context.length ∧
      Uses (Quantitative.flow sig.grades c.ty c.e) (full (slots sig)) := by
  simp only [accept,built,Bool.and_eq_true,decide_eq_true_eq,exhausts,and_assoc]

#print axioms exhausts
#print axioms stack_iff
#print axioms equivalent
#print axioms runs
#print axioms Uses.run_eq
#print axioms extract
end No.Footprint

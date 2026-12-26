import Applications
import LFRelativePlan
import LFRelativeEta
import LFRelative
import RawBounds

/- Recover the exact caller from a graph checked against the public
   source. The branch table is supplied by the source compiler. No
   term reduction or choice of a different inhabitant occurs here. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open EventText (closeLams strip)
open Eliminators (spine apps)
open Select (Pick selected)

-- The hash sets retain their full keys. Collisions do not identify
-- different LF terms, even when they differ only at an erased argument.
deriving instance Hashable for Explicit.Raw

private def fresh {α : Type} [BEq α] [Hashable α] : List α → Std.HashSet α → Bool
  | [],_ => true
  | x::xs,seen =>
    let next := seen.containsThenInsert x
    !next.1 && fresh xs next.2

private theorem nodup {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {xs : List α} {seen : Std.HashSet α} (ok : fresh xs seen) :
    xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [fresh,Std.HashSet.containsThenInsert_fst,Std.HashSet.containsThenInsert_snd,
      Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨distinct,rest⟩ := ih ok.2
    simp only [Std.HashSet.mem_insert,beq_iff_eq,not_or] at rest
    have new : x ∉ seen := fun h => by
      rw [Std.HashSet.contains_iff_mem.mpr h] at ok
      cases ok.1
    exact ⟨List.nodup_cons.mpr ⟨fun h => (rest x h).1 rfl,distinct⟩,
      List.forall_mem_cons.mpr ⟨new,fun y hit => (rest y hit).2⟩⟩

-- A column can discriminate branches when every row is fixed, or
-- contains a lexical reference and precisely its expansion. Only
-- spellings paired in this column are associated. In particular, two
-- distinct singleton terms stay distinct without a registered pair.
private abbrev Pairs := Std.HashMap Raw Raw
private abbrev Column := Option Pairs
private abbrev Masks := Std.HashMap (Nat × Nat) (List Column)

private def includeRow : Column → List Operand → Column
  | some m,[_] => some m
  | some m,[⟨h,[]⟩,⟨t,[]⟩] =>
    let n := Eta.lambdas t
    if Eta.lexical h && n > 0 && t == Eta.expand n h then some (m.insert t h)
    else none
  | _,_ => none

private def masks (bs : List Branch) : Masks :=
  bs.foldl (fun seen b =>
    let key := (b.head,b.ports.length)
    seen.alter key fun previous =>
      let prior := previous.getD (List.replicate key.2 (some ∅))
      some (List.zipWith includeRow prior b.ports)) ∅

private def representative (m : Pairs) (t : Raw) := if m.isEmpty then t else m.getD t t

-- Check that the map actually gives one common key for this row.
-- Argument lookup below continues to compare the original Raw terms.
private def identify (m : Pairs) : List Operand → Option Raw
  | [] => none
  | x::xs => do
    let key := representative m x.term
    guard (xs.all fun y => representative m y.term == key)
    return key

private def fixed : List Column → List (List Operand) → Option (List Raw)
  | [],[] => some []
  | some m::ms,x::xs => return (← identify m x) :: (← fixed ms xs)
  | none::ms,_::xs => fixed ms xs
  | _,_ => none

private def mask (m : Masks) (b : Branch) := m.getD (b.head,b.ports.length) []
private def tag (m : Masks) (b : Branch) := (b.head,b.ports.length,fixed (mask m b) b.ports)

private def different : List Operand → Bool
  | [] | [_] => true
  | row => fresh (row.map Operand.term) ∅

private theorem different_ok {row : List Operand} (ok : different row) :
    (row.map Operand.term).Nodup := by
  unfold different at ok
  split at ok
  · simp
  · simp
  · exact (nodup ok).1

private def distinct (m : Masks) (b : Branch) :=
  (fixed (mask m b) b.ports).isSome &&
    b.ports.all different

def unique (bs : List Branch) : Bool :=
  let m := masks bs
  bs.all (distinct m) && fresh (bs.map (tag m)) ∅

private def positions : List (List Operand) → List Raw → Option (List Nat)
  | [],[] => some []
  | row::rows,t::ts => return (← row.findIdx? (fun x => x.term == t)) :: (← positions rows ts)
  | _,_ => none

private def findBranch (head : Nat) (args : List Raw) : List Branch → Nat → Option Pick
  | [],_ => none
  | b::bs,i =>
    if head = b.head then
      match positions b.ports args with
      | some js => some ⟨i,js⟩
      | none => findBranch head args bs (i+1)
    else findBranch head args bs (i+1)

def invert (s : Source) (bs : List Branch) (t : Raw) : Option Pick := do
  let (.atom head,args) := spine (← strip s.arity t) | failure
  findBranch head args bs 0

variable {s : Source} {bs : List Branch} {term : Raw} {p : Pick}
    {row : List Operand} {x : Operand} {i : Nat}

private theorem exactIndex (ok : (row.map Operand.term).Nodup) (hit : row[i]? = some x) :
    row.findIdx? (fun y => y.term == x.term) = some i := by
  induction row generalizing i with
  | nil => simp at hit
  | cons y row ih =>
    simp only [List.map_cons,List.nodup_cons] at ok
    rw [List.findIdx?_cons]
    cases i with
    | zero => cases hit; simp
    | succ i =>
      have absent : y.term ≠ x.term := fun eq =>
        ok.1 (eq.symm ▸ List.mem_map_of_mem (f := Operand.term) (List.mem_of_getElem? hit))
      rw [if_neg (by simpa using absent),ih ok.2 hit]
      rfl

private theorem restores {rows : List (List Operand)} {js : List Nat} {xs : List Operand}
    (ok : ∀ row ∈ rows, (row.map Operand.term).Nodup)
    (hit : selected rows js = some xs) :
    positions rows (xs.map Operand.term) = some js := by
  induction rows generalizing js xs with
  | nil =>
    cases js <;> cases hit
    rfl
  | cons row rows ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      simp [selected,Option.bind_eq_some_iff] at hit
      obtain ⟨_,entry,_,later,rfl⟩ := hit
      obtain ⟨first,tail⟩ := List.forall_mem_cons.mp ok
      simp [positions,exactIndex first entry,ih tail later]

private def samples : List Column → List Raw → List Raw
  | some m::ms,x::xs => representative m x :: samples ms xs
  | none::ms,_::xs => samples ms xs
  | _,_ => []

private theorem sameKey {m : Pairs} {key : Raw} (one : identify m row = some key)
    (atX : row.findIdx? (fun y => y.term == term) = some i) :
    key = representative m term := by
  obtain ⟨bound,hit,_⟩ := List.findIdx?_eq_some_iff_getElem.mp atX
  have occurs : ∃ x ∈ row, x.term = term := ⟨_,List.getElem_mem bound,eq_of_beq hit⟩
  obtain ⟨x,mem,rfl⟩ := occurs
  cases row with
  | nil => contradiction
  | cons y ys =>
    simp [identify,guard,Option.bind_eq_some_iff,List.all_eq_true] at one
    rcases List.mem_cons.mp mem with rfl | rest
    · exact one.2.symm
    · exact one.2.symm.trans (one.1 x rest).symm

private theorem agreement {ps : List (List Operand)} {xs : List Raw} {m : List Column}
    {js : List Nat} (active : (fixed m ps).isSome)
    (fit : positions ps xs = some js) :
    ps.length = xs.length ∧ fixed m ps = some (samples m xs) := by
  induction xs generalizing ps js m with
  | nil => cases ps <;> cases m <;> simp_all [fixed,positions,samples]
  | cons x xs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      simp [positions,Option.bind_eq_some_iff] at fit
      obtain ⟨_,atX,_,rest,rfl⟩ := fit
      cases m with
      | nil => contradiction
      | cons b m =>
        cases b with
        | none =>
          obtain ⟨len,eq⟩ := ih (m:=m) active rest
          exact ⟨by simp [len],eq⟩
        | some table =>
          simp [fixed,Option.isSome_iff_exists,Option.bind_eq_some_iff] at active
          obtain ⟨_,_,key,_,valid,_⟩ := active
          obtain ⟨len,eq⟩ := ih (Option.isSome_iff_exists.mpr ⟨_,valid⟩) rest
          simp [fixed,samples,key,eq,sameKey key atX,len]

private theorem matching {a b : Branch} {m : Masks} {ts : List Raw} {js ks : List Nat}
    (ha : distinct m a) (hb : distinct m b) (same : b.head = a.head)
    (left : positions a.ports ts = some js) (right : positions b.ports ts = some ks) :
    tag m a = tag m b := by
  obtain ⟨al,ax⟩ := agreement (Bool.and_eq_true_iff.mp ha).1 left
  obtain ⟨bl,bx⟩ := agreement (Bool.and_eq_true_iff.mp hb).1 right
  rw [tag,tag,ax,bx]
  simp only [mask,al,bl,same]

private theorem indexBranch {b : Branch} {ts : List Raw} {js : List Nat}
    {m : Masks} (ok : ∀ b ∈ bs, distinct m b)
    (apart : bs.Pairwise fun x y => tag m x ≠ tag m y)
    (atB : bs[i]? = some b) (picked : positions b.ports ts = some js) (offset : Nat) :
    findBranch b.head ts bs offset = some ⟨offset+i,js⟩ := by
  induction bs generalizing i offset with
  | nil => contradiction
  | cons a bs ih =>
    obtain ⟨first,more⟩ := List.pairwise_cons.mp apart
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp ok
    cases i with
    | zero =>
      cases atB
      simp [findBranch,picked]
    | succ i =>
      have tail : bs[i]? = some b := atB
      have next := ih rest more tail (offset+1)
      rw [show offset+1+i = offset+(i+1) by omega] at next
      rw [findBranch]
      split
      · rename_i eq
        cases found : positions a.ports ts with
        | none => exact next
        | some ys =>
          have seen := List.mem_of_getElem? tail
          exact False.elim (first b seen (matching here (rest _ seen) eq found picked))
      · exact next

private theorem strip_lambdas (n : Nat) (t : Raw) :
    strip n (closeLams n t) = some t := by
  induction n <;> simp_all [strip,closeLams]

theorem inverse (ok : unique bs = true) (hit : instantiatePick s bs p = some term) :
    invert s bs term = some p := by
  simp [instantiatePick,Option.bind_eq_some_iff] at hit
  obtain ⟨b,atB,xs,pick,rfl⟩ := hit
  obtain ⟨first,apart⟩ := Bool.and_eq_true_iff.mp ok
  have valid := List.all_eq_true.mp first
  have rows := (Bool.and_eq_true_iff.mp (valid b (List.mem_of_getElem? atB))).2
  have choices := restores (fun y hy => different_ok (List.all_eq_true.mp rows y hy)) pick
  have restored := indexBranch valid (List.pairwise_map.mp (nodup apart).1) atB choices 0
  simpa [invert,strip_lambdas,Eliminators.spine_apps,spine] using restored

theorem samePick {q : Pick} (ok : unique bs = true)
    (a : instantiatePick s bs p = some term) (b : instantiatePick s bs q = some term) :
    p = q :=
  Option.some.inj ((inverse ok a).symm.trans (inverse ok b))

#print axioms inverse
#print axioms samePick

-- Records carry no binder spellings inside term arguments. Both
-- inverse encoders must see the authenticated tags before reading Raw.
def plainGraph (s : Source) (dag : String) (left : Nat) : Option EventText.Subject.Graph := do
  let (g,_) ← (checkGraph s dag left).toOption
  guard (g.termBinders = [])
  return g

theorem plainGraph_iff {src dag : String} {left : Nat} {g : EventText.Subject.Graph}
    (parsed : parse src = some s) (ready : sourceMeter s = .ok left) :
    plainGraph s dag left = some g ↔
      verify src dag = true ∧ read s dag = some g ∧ g.termBinders = [] := by
  rw [verify_iff parsed ready]
  cases result : checkGraph s dag left with
  | error => simp [plainGraph,result,Except.toOption]
  | ok pair =>
    obtain ⟨actual,rest⟩ := pair
    simp [plainGraph,result,Except.toOption,guard,Option.bind_eq_some_iff,checkGraph_read result]
    grind

def project (dag : String) (s : Source) (bs : List Branch) (left : Nat) : Option Pick := do
  let g ← plainGraph s dag left
  let p ← invert s bs g.term
  guard (instantiatePick s bs p = some g.term)
  return p

theorem project_iff {src dag : String} {left : Nat}
    (parsed : parse src = some s) (uniq : unique bs = true) (ready : sourceMeter s = .ok left) :
    project dag s bs left = some p ↔ verify src dag = true ∧
      ∃ g, read s dag = some g ∧ g.termBinders = [] ∧ instantiatePick s bs p = some g.term := by
  simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff,plainGraph_iff parsed ready]
  constructor
  · rintro ⟨g,⟨yes,hit,tags⟩,_,_,_,chosen,eq⟩
    cases eq
    exact ⟨yes,g,hit,tags,by simpa [guard] using chosen⟩
  · rintro ⟨yes,g,hit,tags,chosen⟩
    exact ⟨g,⟨yes,hit,tags⟩,p,inverse uniq chosen,(),by simp [guard,chosen],rfl⟩

#print axioms plainGraph_iff
#print axioms project_iff

-- Two different erased terms can have the same empty footprint.
-- A different binder, omitted operand or repeated term still fails.
#guard Id.run do
  let s : Source := ⟨[],"go",.pi .one .nat intTy,["arrow"]⟩
  let row : List Operand := [⟨.nat,[]⟩,⟨intTy,[]⟩]
  let branch := fun t => Branch.mk 5 [[⟨t,[]⟩],row,[⟨.var 0,[0]⟩]]
  let bs := [branch (.lam (.var 0)),branch (.lam (.atom 7))]
  let caller := fun x => Raw.lam (apps (.atom 5) [.lam (.atom 7),x,.var 0])
  return unique bs && !unique (bs ++ bs) && !unique [⟨5,[row ++ row]⟩] &&
    invert s bs (caller .nat) == some ⟨1,[0,0,0]⟩ &&
    invert s bs (caller intTy) == some ⟨1,[0,1,0]⟩ &&
    (invert s bs (.lam (caller .nat))).isNone &&
    (invert s bs (.lam (apps (.atom 5) [.lam (.atom 7),.var 0]))).isNone

-- The branch key must distinguish two references while the inverse
-- still distinguishes the two spellings of each erased operand.
#guard Id.run do
  let s : Source := ⟨[],"go",.pi .zero .universe intTy,["pi"]⟩
  let branch := fun xs : List Raw => Branch.mk 5 [xs.map (⟨·,[]⟩)]
  let pair := fun x => branch [x,Eta.expand 2 x]
  let h := Raw.atom 7
  let x := Raw.var 0
  let t := Eta.expand 2 x
  let call := fun u => Raw.lam (.app (.atom 5) u)
  let bs := [pair h,pair x,branch [.lam (.atom 9)]]
  return unique bs && unique [branch [x],branch [t]] &&
    !unique [pair x,branch [x]] && !unique [branch [t],pair x] &&
    !unique [pair h,branch [x,Eta.expand 2 h]] &&
    invert s bs (call x) == some ⟨1,[0]⟩ &&
    invert s bs (call t) == some ⟨1,[1]⟩ &&
    invert s bs (call (Eta.expand 2 h)) == some ⟨0,[1]⟩ &&
    (invert s bs (call (Eta.expand 1 x))).isNone

end No.LFRelative

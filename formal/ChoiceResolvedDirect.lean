import ChoiceResolvedKeys
import RawSpine

/- When requested names and their target rows are opaque, share one
   endpoint per row pair. Keep every ordinal, including duplicate labels. -/
namespace No.ChoiceRelation.Resolved
set_option autoImplicit false
open Partial (Link)
open ChoiceTape (Within)

def axes (r : Data) :=
  (r.needs.flatMap fun xs => xs.map Prod.fst).eraseDups

def link (rs : Array Data) (r : Data) (i x : Nat) : Link :=
  ⟨i,r.needs.map (·.lookup x),⟨x,((rs[x]?).map Data.values).getD []⟩⟩

def grouped (rows : List Data) :=
  let rs := rows.toArray
  rows.zipIdx.flatMap fun (r,i) => (axes r).map (link rs r i)

-- Grouping by target is exact when every occurrence in a given
-- choice names the same fixed key for that target.
def fixedRequest (base : Nat) (xs : Requests) (x v : Nat) :=
  decide (v < base) && xs.lookup x == some v

private def plain (base : Nat) (rows : List Data) :=
  let targets := (rows.map fun r => r.values.all (fun v => decide (v < base))).toArray
  rows.all fun r => r.needs.all fun xs => xs.all fun (x,v) =>
    fixedRequest base xs x v && targets[x]?.getD false

-- The caller already checks row lengths and earlier addresses. Charge
-- repeated lookups within each alternative, grouping and label scans,
-- then count all endpoint occurrences before emitting any link.
def groupingWork (rows : List Data) :=
  let count := rows.length
  rows.foldl (fun n r =>
    let sizes := r.needs.map List.length
    let refs := sizes.sum
    n + (sizes.map fun k => k*k).sum + 2*refs*min count refs) 0

private def references (rows : List Data) :=
  let sizes := (widths rows).toArray
  rows.foldl (fun n r =>
    let width := r.values.length
    (axes r).foldl (fun total x => total + width + sizes[x]?.getD 0) n) 0

def directLinks (base : Nat) (rows : List Data) : Option (List Link) := do
  guard (groupingWork rows ≤ Eliminators.Signature.revealLimit)
  guard (plain base rows)
  guard (references rows ≤ 3 * 16384)
  return grouped rows

variable {base i x v : Nat} {rows : List Data} {js ks : List Nat} {r : Data} {xs : Requests}

private theorem shape (valid : sane base rows) (row : rows[i]? = some r) :
    r.needs.length = r.values.length ∧
      ∀ ys ∈ r.needs, ∀ p ∈ ys, p.1 < i ∧ 0 < p.2 ∧ p.2 < base+i := by
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 (r,i)
    (List.mem_zipIdx_iff_getElem?.mpr row)
  simp [List.all_eq_true] at hit
  exact ⟨hit.1.1,fun ys h p => hit.2 ys h p.1 p.2⟩

private theorem endpoint (cert : plain base rows) (valid : sane base rows)
    (ok : Within (widths rows) js) (values : Values base rows js ks)
    (row : rows[i]? = some r) (needs : xs ∈ r.needs) (ask : (x,v) ∈ xs) :
    xs.lookup x = some v ∧
    ((link rows.toArray r i x).right.lookup js = some v ↔ ks[x]? = some (key base ks v)) := by
  obtain ⟨lt,pos,_⟩ := (shape valid row).2 xs needs (x,v) ask
  have direct := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert r
    (List.mem_of_getElem? row)) xs needs) (x,v) ask
  simp only [fixedRequest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.getElem?_toArray,
    List.getElem?_map] at direct
  obtain ⟨⟨lower,seen⟩,simple⟩ := direct
  refine ⟨seen,?_⟩
  obtain ⟨target,j,w,atTarget,choice,read⟩ :=
    selected ok (Nat.lt_trans lt (List.getElem?_eq_some_iff.mp row).choose)
  rw [atTarget] at simple
  have small : w < base :=
    of_decide_eq_true (List.all_eq_true.mp simple w (List.mem_of_getElem? read))
  rw [values.2 x target j w atTarget choice read]
  simp [link,Endpoint.lookup,atTarget,choice,read,result,key,small,lower]
  split <;> omega

theorem direct_iff {links : List Link} (hit : directLinks base rows = some links)
    (earlier : Earlier base rows) (valid : sane base rows) :
    Partial.Valid (widths rows) links js ↔ Valid base rows js := by
  simp [directLinks,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,cert,_,rfl⟩ := hit
  constructor
  · rintro ⟨ok,agrees⟩
    have made := computes earlier ok
    refine ⟨_,ok,made.1,made.2,?_⟩
    rintro i r j xs row digit read ⟨x,v⟩ ask
    obtain ⟨effective,matchKey⟩ := endpoint cert valid ok made row (List.mem_of_getElem? read) ask
    have found : x ∈ axes r := Permutation.mem_eraseDups.mpr <|
      List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? read,List.mem_map.mpr ⟨_,ask,rfl⟩⟩
    obtain ⟨j',a,pos,label,next⟩ := agrees (link rows.toArray r i x) (List.mem_flatMap.mpr
      ⟨(r,i),List.mem_zipIdx_iff_getElem?.mpr row,List.mem_map.mpr ⟨x,found,rfl⟩⟩)
    cases Option.some.inj (digit.symm.trans pos)
    simp [link,read,effective] at label
    exact matchKey.mp (next v label.symm)
  · rintro ⟨ks,real⟩
    refine ⟨real.within,?_⟩
    intro l mem
    obtain ⟨⟨r,i⟩,row,source⟩ := List.mem_flatMap.mp mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp source
    have atRow : rows[i]? = some r := List.mem_zipIdx_iff_getElem?.mp row
    obtain ⟨r',j,v,again,digit,read⟩ :=
      selected real.within (List.getElem?_eq_some_iff.mp atRow).choose
    cases Option.some.inj (atRow.symm.trans again)
    have bound : j < r.needs.length := by
      rw [(shape valid atRow).1]
      exact (List.getElem?_eq_some_iff.mp read).choose
    have needs := List.getElem?_eq_getElem bound
    refine ⟨j,r.needs[j].lookup x,digit,by simp [link,needs],?_⟩
    intro k effective
    obtain ⟨a,b,h,_⟩ := List.lookup_eq_some_iff.mp effective
    have ask : (x,k) ∈ r.needs[j] := by rw [h]; simp
    apply (endpoint cert valid real.within ⟨real.length,real.values⟩ atRow
      (List.mem_of_getElem? needs) ask).2.mpr
    exact real.requests i r j _ atRow digit needs _ ask

#print axioms directLinks
#print axioms direct_iff
end No.ChoiceRelation.Resolved

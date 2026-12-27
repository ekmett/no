import LFSequenceRowsSound

/- A whole numeral must come from a strictly earlier declaration.
   An operand may also use its own written goal, never a later one. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative (Entry InScope arrayPrefix)
open Explicit (Raw)
open LFRelative.Sequence (Schedule)

namespace Numerals

inductive Tree : Raw → Prop where
  | name (i : Nat) : Tree (.atom (i+3))
  | literal {n : Nat} : n < 2^256 → Tree (.num n)
  | app {f x : Raw} : Tree f → Tree x → Tree (.app f x)

inductive Occurs (n : Nat) : Raw → Prop where
  | here : Occurs n (.num n)
  | left {f x : Raw} : Occurs n f → Occurs n (.app f x)
  | right {f x : Raw} : Occurs n x → Occurs n (.app f x)
  | domain {q a b} : Occurs n a → Occurs n (.pi q a b)
  | codomain {q a b} : Occurs n b → Occurs n (.pi q a b)

def Observed (t : Raw) (n : Nat) :=
  (∃ f x, t = .app f x) ∧ Tree t ∧ Occurs n t

private theorem scanned {t : Raw} {acc ns : List Nat} (hit : operands t acc = some ns) :
    Tree t ∧ ∀ n ∈ ns, Occurs n t ∨ n ∈ acc := by
  induction t,acc using operands.induct generalizing ns with
  | case1 i => cases hit; exact ⟨.name i,fun _ h => .inr h⟩
  | case2 n tail bound =>
    simp [operands,bound] at hit
    subst ns
    refine ⟨.literal bound,?_⟩
    intro k h
    rcases List.mem_cons.mp h with rfl|mem
    · exact .inl .here
    exact .inr mem
  | case3 _ _ big => simp [operands,big] at hit
  | case4 f x tail right left =>
    rw [operands] at hit
    obtain ⟨xs,hx,hf⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨a,first⟩ := left xs hf
    obtain ⟨b,last⟩ := right hx
    refine ⟨.app a b,?_⟩
    intro n h
    rcases first n h with seen|rest
    · exact .inl (.left seen)
    exact (last n rest).imp_left Occurs.right
  | case5 _ _ a b c => rw [operands.eq_4 _ _ a b c] at hit; contradiction

theorem source {ds : Array Entry} {n j : Nat} (h : (n,j) ∈ facts ds) :
    ∃ d, ds[j]? = some d ∧ Observed d.ty n := by
  obtain ⟨⟨d,i⟩,row,mem⟩ := List.mem_flatMap.mp h
  dsimp only at mem
  split at mem <;> try contradiction
  rename_i f x eq
  cases seen : operands d.ty [] with
  | none => simp [seen] at mem
  | some ns =>
    obtain ⟨tree,occ⟩ := scanned seen
    simp [seen] at mem
    obtain ⟨_,present,rfl,rfl⟩ := mem
    exact ⟨d,by simpa using List.mem_zipIdx_iff_getElem?.mp row,
      ⟨_,_,eq⟩,tree,(occ _ present).resolve_right (by simp)⟩

private theorem indexed {entries : List (Nat × Nat)} {m : Std.HashMap Nat Nat} {n j : Nat}
    (h : (index entries m)[n]? = some j) : (n,j) ∈ entries ∨ m[n]? = some j := by
  unfold index at h
  induction entries generalizing m with
  | nil => exact .inr h
  | cons p es ih =>
    rcases ih h with rest|inserted
    · exact .inl (List.mem_cons_of_mem _ rest)
    rw [Std.HashMap.getElem?_insertIfNew] at inserted
    split at inserted
    · rename_i fresh
      exact .inl (List.mem_cons.mpr (.inl (Prod.ext (beq_iff_eq.mp fresh.1).symm
        (Option.some.inj inserted).symm)))
    exact .inr inserted

variable {s : Schedule} {i n : Nat}

theorem Occurs.accepted {t : Raw} (occ : Occurs n t) {test : Nat → Bool}
    (ok : everyLiteral test t) : test n := by
  induction occ with
  | here => exact ok
  | left _ ih | domain _ ih => exact ih (Bool.and_eq_true_iff.mp ok).1
  | right _ ih | codomain _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2

private theorem scannedGoal {t : Raw} {tail : List Nat} (mem : n ∈ scanGoal t tail) :
    Occurs n t ∨ n ∈ tail := by
  induction t generalizing tail with
  | num v =>
    rw [scanGoal] at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl|rest
      · exact .inl .here
      exact .inr rest
    exact .inr mem
  | app f x hf hx =>
    rcases hf mem with atHead|rest
    · exact .inl (.left atHead)
    exact (hx rest).imp_left Occurs.right
  | pi q a b ha hb =>
    rcases ha mem with atDomain|rest
    · exact .inl (.domain atDomain)
    exact (hb rest).imp_left Occurs.codomain
  | _ => exact .inr mem

def Earlier (s : Schedule) (stop n : Nat) :=
  ∃ j d, j < stop ∧ s.decls[j]? = some d ∧ InScope j d.ty ∧
    (∃ k, (arrayPrefix s.decls.toArray j).formed d.ty = some k) ∧ Observed d.ty n

def Written (s : Schedule) (start i n : Nat) :=
  ∃ g, siteAt s.decls.toArray s.queries.toArray start s.targets.length i = some g ∧
    Occurs n g.ty

def SourceAt (s : Schedule) (start i n : Nat) :=
  n < 2^256 ∧ (Earlier s (if i < s.targets.length then start+i else s.decls.length) n ∨
    Written s start i n)
end Numerals

open Numerals (Earlier Written SourceAt Occurs everyLiteral)
variable {s : Schedule} {i n : Nat} {row : Row} {c : Candidate}

private theorem Problem.checked_literal (p : Problem s)
    (atRow : p.rows[i]? = some row) (mem : c ∈ row)
    {term : Raw} (render : ∀ test, everyLiteral test term = everyLiteral test c.term)
    (occ : Occurs n term) :
    SourceAt s p.start i n ∧
      (Numerals.wholeLiteral c.term → i < s.targets.length ∧ Earlier s (p.start+i) n) := by
  have observed := List.all_eq_true.mp (List.all_eq_true.mp p.observed (row,i)
    (List.mem_zipIdx_iff_getElem?.mpr atRow)) c mem
  obtain ⟨bounded,read⟩ := Bool.and_eq_true_iff.mp observed
  rw [←render] at read
  have test := occ.accepted read
  simp only [Numerals.available,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    Option.any_eq_true,List.contains_iff,List.size_toArray] at test
  obtain ⟨small,found⟩ := test
  rcases found with found | written
  · obtain ⟨j,hit,lt⟩ := found
    split at hit
    · have seen := (Numerals.indexed hit).resolve_right (by simp)
      obtain ⟨d,slot,occ⟩ := Numerals.source seen
      rw [List.getElem?_toArray] at slot
      obtain ⟨_,formed⟩ := Option.isSome_iff_exists.mp p.formed
      have checked := LFRelative.all_formed formed slot
      rw [Nat.zero_add] at checked
      refine ⟨⟨small,.inl ⟨j,d,lt,slot,checked.1,checked.2,occ⟩⟩,?_⟩
      intro whole
      have bound : i < s.targets.length := by simpa [whole] using bounded
      rw [if_pos bound] at lt
      exact ⟨bound,j,d,lt,slot,checked.1,checked.2,occ⟩
    · simp at hit
  · split at written
    · contradiction
    rename_i app
    split at written <;> try contradiction
    cases hit : siteAt s.decls.toArray s.queries.toArray p.start s.targets.length i with
    | none => simp [hit] at written
    | some g =>
      simp [hit] at written
      have present := (Numerals.scannedGoal (tail:=[]) (t:=g.ty) written).resolve_right (by simp)
      exact ⟨⟨small,.inr ⟨g,hit,present⟩⟩,fun h => False.elim (app h)⟩

theorem Problem.operand_source (p : Problem s)
    (atRow : p.rows[i]? = some row) (mem : c ∈ row)
    {term : Raw} (render : ∀ test, everyLiteral test term = everyLiteral test c.term)
    (occ : Occurs n term) : SourceAt s p.start i n :=
  (p.checked_literal atRow mem render occ).1

theorem Problem.prior_num (p : Problem s)
    (atRow : p.rows[i]? = some row) (mem : c ∈ row) (eq : c.term = .num n) :
    i < s.targets.length ∧ Earlier s (p.start+i) n :=
  (p.checked_literal atRow mem (term:=.num n) (by rw [eq]; exact fun _ => rfl) .here).2
    (by rw [eq]; rfl)

#print axioms Numerals.source
#print axioms Problem.operand_source
#print axioms Problem.prior_num
end No.LFSequencePlan

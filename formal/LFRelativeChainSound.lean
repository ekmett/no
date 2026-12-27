import LFRelativeChain
import LFRelativeRootsSound
import LFRelativeSound

/- A single derivation runs through the file in lexical order. The
   declaration and body tables are extended together only after the
   corresponding formation and typing obligations have been met. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Usage (Flow)
open Explicit (Raw)
open EventText.Subject.Replay (Has)

structure BoundTerm (rows : Array Entry) (past : History)
    (d : Entry) (r : Root) (u : Flow) : Prop where
  position : r.ordinal = past.size
  target : InScope past.size d.ty
  formed : (scope rows past).formed d.ty = some .object
  localRefs : InScope past.size r.term
  derived : Derives (scope rows past) r.term d.ty u

inductive Readings (rows : Array Entry) :
    History → List Entry → List Root → List Flow → Prop where
  | done {past} : Readings rows past [] [] []
  | decl {past : History} {d : Entry} {ds roots us sortClass} :
      InScope past.size d.ty → (scope rows past).formed d.ty = some sortClass →
      Readings rows (past.push none) ds roots us →
      Readings rows past (d::ds) roots us
  | bind {past : History} {d ds r roots u us} : BoundTerm rows past d r u →
      Readings rows (past.push (some r.term)) ds roots us →
      Readings rows past (d::ds) (r::roots) (u::us)

variable {s : Schedule} {roots : List Root} {past : History} {us rev : List Flow}
    {rows : Array Entry} {ds : List Entry} {fuel left : Nat}

private theorem checked (hit : loop rows ds roots past rev fuel = .ok (us,left)) :
    left ≤ fuel ∧ ∃ rest, us = rev.reverse ++ rest ∧ Readings rows past ds roots rest := by
  induction ds generalizing roots past fuel rev with
  | nil =>
    cases roots <;> cases hit
    exact ⟨Nat.le_refl _,[],by simp,.done⟩
  | cons d ds ih =>
    simp only [loop,bind,Except.bind,pure,Except.pure,throw] at hit
    split at hit <;> try contradiction
    rename_i inc
    split at hit <;> try contradiction
    rename_i ty n got
    obtain ⟨formation,lower⟩ := formedAt_ok got
    have next (done : loop rows ds roots (past.push none) rev n = .ok (us,left)) :
        left ≤ fuel ∧ ∃ rest, us = rev.reverse ++ rest ∧
          Readings rows past (d::ds) roots rest := by
      obtain ⟨le,rest,same,tail⟩ := ih done
      exact ⟨Nat.le_trans le (Nat.le_of_lt lower),_,same,.decl (inScope_iff.mp inc) formation tail⟩
    cases roots with
    | nil => exact next hit
    | cons r rs =>
      dsimp only at hit
      split at hit
      · rename_i atSlot
        split at hit <;> try contradiction
        rename_i sortClass
        split at hit <;> try contradiction
        rename_i inside
        split at hit <;> try contradiction
        rename_i u remaining check
        obtain ⟨typed,decrease⟩ := checkAt_ok check
        obtain ⟨le,rest,same,tail⟩ := ih hit
        exact ⟨by omega,u::rest,by simpa using same,.bind
          ⟨atSlot,inScope_iff.mp inc,by simpa [sortClass] using formation,
            inScope_iff.mp inside,LFRelative.derive typed⟩ tail⟩
      · exact next hit

theorem derive_ok (ok : derive s roots = .ok (us,left)) :
    left ≤ allowance ∧ Readings s.decls.toArray #[] s.decls roots us := by
  obtain ⟨le,tail,rfl,h⟩ := checked ok
  exact ⟨le,h⟩

-- The complete history, including gaps at opaque declarations.
def Installed (past : History) (before : List Root) :=
  ∀ i t, past[i]?.join = some t ↔
    ∃ r ∈ before, r.ordinal = i ∧ r.term = t

variable {before : List Root}

theorem Installed.opaqueEntry (h : Installed past before) :
    Installed (past.push none) before := by
  intro i t
  rw [Array.getElem?_push,←h]
  split
  · subst i; simp
  · rfl

theorem Installed.definition {r : Root} (h : Installed past before) (key : r.ordinal = past.size) :
    Installed (past.push (some r.term)) (before ++ [r]) := by
  intro i t
  have prior := h i t
  rw [Array.getElem?_push]
  by_cases eq : i = past.size
  · subst i; simp at prior ⊢; grind
  · simp [eq,prior]; grind

theorem Readings.previous (h : Readings rows past ds roots us)
    (rest : rows.toList.drop past.size = ds) (history : Installed past before)
    {r : Root} (mem : r ∈ roots) :
    ∃ earlier later st d u, before ++ roots = earlier ++ r::later ∧
      rows[r.ordinal]? = some d ∧ Installed st earlier ∧ u ∈ us ∧ BoundTerm rows st d r u := by
  induction h generalizing before with
  | done => contradiction
  | decl _ _ _ ih =>
    exact ih (by rw [Array.size_push,←List.drop_drop,rest]; rfl) history.opaqueEntry mem
  | @bind past d ds x xs u us bound _ ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst r
      refine ⟨before,xs,past,d,u,rfl,?_,history,List.mem_cons_self,bound⟩
      have first := congrArg (fun ys => ys[0]?) rest
      simpa [bound.position,List.getElem?_drop] using first
    obtain ⟨pre,after,st,d',v,eq,slot,installed,present,valid⟩ :=
      ih (by rw [Array.size_push,←List.drop_drop,rest]; rfl)
        (history.definition bound.position) later
    exact ⟨pre,after,st,d',v,by simpa using eq,slot,installed,List.mem_cons_of_mem _ present,valid⟩

#print axioms derive_ok
#print axioms Readings.previous

variable {src dag : String}

structure Certificate (src dag : String) (s : Schedule)
    (roots : List Root) (us : List Flow) : Prop where
  parsed : Parsed src s
  graph : read s dag = some roots
  origin : Authenticated s dag roots
  checked : Readings s.decls.toArray #[] s.decls roots us
  uses : ∀ u ∈ us, Usage.run u [] = some []

-- An interpretation for a particular original binding under exactly
-- the preceding transparent definitions. Every earlier body is the
-- term at a submitted root, never an arbitrary inhabitant of its type.
theorem Certificate.binding (cert : Certificate src dag s roots us) {r : Root} (mem : r ∈ roots) :
    ∃ before later past, ∃ σ : Eliminators.Signature, ∃ d u, σ = scope s.decls.toArray past ∧
      past.size = r.ordinal ∧ roots = before ++ r::later ∧
      s.decls[r.ordinal]? = some d ∧
      (∀ i, σ.globals (i+3) = if i < r.ordinal then s.decls[i]?.map Entry.ty else none) ∧
      (∀ i t, σ.env.body (i+3) = some t ↔ ∃ x ∈ before, x.ordinal = i ∧ x.term = t) ∧
      σ.formed d.ty = some .object ∧ Has σ r.term d.ty u ∧ Usage.run u [] = some [] := by
  obtain ⟨earlier,later,past,d,u,order,slot,installed,present,proof⟩ :=
    cert.checked.previous (before:=[]) (by simp) (by simp [Installed]) mem
  refine ⟨earlier,later,past,scope s.decls.toArray past,d,u,rfl,proof.position.symm,order,by simpa using slot,?_,
    fun i t => installed i t,proof.formed,proof.derived.has,cert.uses _ present⟩
  intro i
  rw [proof.position,(scope_at ..).1, List.getElem?_toArray]

theorem accepted (ok : assess src dag = .ok left) :
    left ≤ allowance ∧ ∃ s roots us, Certificate src dag s roots us := by
  simp only [assess,bind,Except.bind,pure,Except.pure,throw] at ok
  split at ok <;> try contradiction
  rename_i s parsed
  split at ok <;> try contradiction
  rename_i rs found
  split at ok <;> try contradiction
  rename_i result hit
  obtain ⟨flows,endAt⟩ := result
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i paidAll
  cases ok
  obtain ⟨le,checked⟩ := derive_ok hit
  exact ⟨le,s,rs,flows,parse_iff.mp parsed,found,authenticated found,checked,by
    simpa [paid,List.all_eq_true] using paidAll⟩

#print axioms Certificate.binding
#print axioms accepted

def Evidence (src dag : String) :=
  (∃ s g u, LFRelative.Certificate src dag s g u) ∨
    (LFRelative.parse src = none ∧ ∃ s rs us, Certificate src dag s rs us)

theorem source_sound (ok : checkSource src dag = .ok left) : Evidence src dag := by
  cases parsed : LFRelative.parse src with
  | none =>
    rw [checkSource,parsed] at ok
    exact .inr ⟨parsed,(accepted ok).2⟩
  | some h =>
    rw [single parsed] at ok
    exact .inl (LFRelative.sound_left ok)

theorem file_sound {path raw : String} (ok : file path raw dag = .ok left) :
    ∃ code, Literate.source path raw = .ok code ∧ raw.utf8ByteSize = code.utf8ByteSize ∧
      Evidence code dag := by
  unfold file at ok
  cases h : Literate.source path raw with
  | error => rw [h] at ok; contradiction
  | ok code =>
    rw [h] at ok
    change (checkSource code dag).mapError Failure.message = .ok left at ok
    cases done : checkSource code dag with
    | error => rw [done] at ok; contradiction
    | ok n =>
      have valid : Evidence code dag := source_sound (src:=code) (dag:=dag) (left:=n) done
      refine ⟨code,rfl,?_,valid⟩
      exact (Literate.source_size h).symm

#print axioms source_sound
#print axioms file_sound
end No.LFRelative.Sequence

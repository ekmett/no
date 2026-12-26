import RefinedProofSound
import RefinedReadbackText

/- Recover calls from the lexer stream for one fixed source. Its goal
   and observation tree are fixed. The proof distinguishes the bare
   and lambda forms even for a single call. -/
namespace No.RefinedReadback
set_option autoImplicit false
open LFReference (Valid tokens)
open ModuleApplications (Target RefinedProgram)
open EventText.ModuleSnapshot (Snapshot)

-- A qualified token starts with two colons after its owner. Neither
-- a call argument nor the end of a name can supply those colons.
private theorem name_eq {m n : String} {xs ys : List String}
    (left : Valid m) (right : Valid n)
    (x : xs.head? ≠ some ":") (y : ys.head? ≠ some ":")
    (eq : tokens m ++ xs = tokens n ++ ys) : m = n ∧ xs = ys := by
  rcases left with a | ⟨p,t,rfl,a,b⟩ <;> rcases right with c | ⟨q,u,rfl,c,d⟩
  · simpa [tokens,LFReference.single a,LFReference.single c] using eq
  · simp [tokens,LFReference.single a,LFReference.split c d] at eq
    exact False.elim (x (by rw [eq.2]; rfl))
  · simp [tokens,LFReference.split a b,LFReference.single c] at eq
    exact False.elim (y (by rw [← eq.2]; rfl))
  · simp [tokens,LFReference.split a b,LFReference.split c d] at eq
    rw [eq.1,eq.2.1]
    exact ⟨rfl,eq.2.2⟩

private def argument (xs : List String) :=
  if xs.isEmpty then ["X"] else ["("] ++ Script.chainTokens xs ++ [")"]

private theorem after_name (xs : List String) : (argument xs).head? ≠ some ":" := by
  cases xs <;> simp [argument]

private theorem step (m : String) (xs : List String) :
    Script.chainTokens (m :: xs) = tokens m ++ argument xs := by
  cases xs <;> simp [Script.chainTokens,argument]

private theorem chain_eq {xs ys : List String}
    (left : ∀ m ∈ xs, Valid m) (right : ∀ n ∈ ys, Valid n)
    (used : xs ≠ []) (other : ys ≠ [])
    (eq : Script.chainTokens xs = Script.chainTokens ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons m xs ih =>
    cases ys with
    | nil => contradiction
    | cons n ys =>
      obtain ⟨a,rest⟩ := List.forall_mem_cons.mp left
      obtain ⟨b,more⟩ := List.forall_mem_cons.mp right
      rw [step,step] at eq
      obtain ⟨rfl,tail⟩ := name_eq a b (after_name xs) (after_name ys) eq
      cases xs <;> cases ys <;> simp [argument] at tail ⊢
      exact List.cons.inj (ih rest more (by simp) (by simp) tail)

private theorem no_lambda {n : String} (ok : Valid n) (xs : List String) :
    tokens n ≠ "X" :: "=>" :: xs := by
  rcases ok with localName | ⟨_,_,rfl,owner,item⟩
  · simp [tokens,LFReference.single localName]
  · simp [tokens,LFReference.split owner item]

private theorem payload_eq {s t : Script} (left : ∀ m ∈ s.calls, Valid m)
    (right : ∀ n ∈ t.calls, Valid n)
    (used : s.calls ≠ [] ∧ (s.bare = true → s.calls.length = 1))
    (other : t.calls ≠ [] ∧ (t.bare = true → t.calls.length = 1))
    (eq : s.payloadTokens = t.payloadTokens) : s.bare = t.bare ∧ s.calls = t.calls := by
  cases l : s.bare <;> cases r : t.bare
  · simp [Script.payloadTokens,l,r] at eq
    have same := chain_eq (xs:=s.calls.reverse) (ys:=t.calls.reverse)
      (fun x h => left x (List.mem_reverse.mp h)) (fun y h => right y (List.mem_reverse.mp h))
      (by simpa using used.1) (by simpa using other.1) eq
    exact ⟨rfl,by simpa using same⟩
  · obtain ⟨n,nt⟩ := List.length_eq_one_iff.mp (other.2 r)
    rw [Script.payloadTokens,l,Script.payloadTokens,r,nt] at eq
    exact False.elim (no_lambda (right n (by simp [nt])) _ eq.symm)
  · obtain ⟨m,ms⟩ := List.length_eq_one_iff.mp (used.2 l)
    rw [Script.payloadTokens,l,ms,Script.payloadTokens,r] at eq
    exact False.elim (no_lambda (left m (by simp [ms])) _ eq)
  · obtain ⟨m,ms⟩ := List.length_eq_one_iff.mp (used.2 l)
    obtain ⟨n,nt⟩ := List.length_eq_one_iff.mp (other.2 r)
    rw [Script.payloadTokens,l,ms,Script.payloadTokens,r,nt] at eq
    have same := name_eq (xs:=[]) (ys:=[]) (left m (by simp [ms])) (right n (by simp [nt]))
      (by simp) (by simp) (by simpa using eq)
    exact ⟨rfl,by rw [ms,nt,same.1]⟩

variable {snap : Snapshot} {t : Target snap} {r : RefinedProgram snap t.src}
    {xs ys words other : List Nat} {bare form : Bool} {s u : Script}

theorem Semantics.tokens_unique (p : Semantics t r xs bare words s)
    (q : Semantics t r ys form other u) (eq : s.tokens = u.tokens) : s = u := by
  have head := p.matched.goal.trans q.matched.goal.symm
  have obs := p.matched.samples.trans q.matched.samples.symm
  rw [Script.tokens,Script.tokens,head,obs] at eq
  have payload := List.append_cancel_left (List.append_cancel_right (List.append_cancel_right eq))
  obtain ⟨kind,names⟩ := payload_eq p.valid q.valid p.form q.form payload
  cases s
  cases u
  exact Script.mk.injEq .. |>.mpr ⟨head,names,kind,obs⟩

theorem Semantics.text_unique (p : Semantics t r xs bare words s)
    (q : Semantics t r ys form other u) (eq : s.text = u.text) :
    s = u ∧ xs = ys ∧ bare = form ∧ words = other := by
  have same : s.tokens = u.tokens := by
    rw [← s.scanned (by rw [p.matched.goal]; exact goal r.parsed) p.valid,
      ← u.scanned (by rw [q.matched.goal]; exact goal r.parsed) q.valid,eq]
  obtain rfl := p.tokens_unique q same
  exact ⟨rfl,p.unique q⟩

theorem render_unique {front : t.front = .refined r} {text : String}
    (left : render t r front words = some text)
    (right : render t r front other = some text) : words = other := by
  obtain ⟨_,_,_,p,e,_⟩ := rendered left
  obtain ⟨_,_,_,q,f,_⟩ := rendered right
  exact (p.text_unique q (e.trans f.symm)).2.2.2

#print axioms Semantics.tokens_unique
#print axioms Semantics.text_unique
#print axioms render_unique

end No.RefinedReadback

namespace No.RefinedProof
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target target)
set_option autoImplicit false

-- This is the converse to same_record on successful output. One
-- caller has one assignment, even when the two openings differ.
theorem printed_iff {snap : Snapshot} {t : Target snap} {left right text : String}
    (built : target snap = some t) (ok : fromRecord snap left = .ok text) :
    fromRecord snap right = .ok text ↔
      Boundary.record t.tape right = Boundary.record t.tape left := by
  constructor
  · intro printed
    obtain ⟨_,selected,_,_,_,_,_,read,exact,matched,eq⟩ := record_exact.mp ok
    cases Option.some.inj (selected.symm.trans built)
    obtain ⟨_,other,output⟩ := (fromRecord_iff selected exact.front).mp printed
    have same := RefinedReadback.render_unique output
      (RefinedReadback.render_iff.mpr ⟨_,_,_,exact,matched,eq⟩)
    rw [other,read,same]
  · intro same
    exact (same_record built same).trans ok

#print axioms printed_iff
end No.RefinedProof

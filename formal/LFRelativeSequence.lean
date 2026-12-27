import LFRelativeSource

/- Declarations and binding goals share one list of source slots.
   A synthesized name becomes visible only after its own statement. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false

structure Schedule where
  decls : List Entry
  targets : List Nat

-- A goal and an assumption have identical type syntax. Keep the
-- distinction in the schedule using the original header positions.
private def steps : Nat → Context → List Nat → List String → Option Schedule
  | _,c,ids,[] => do
    guard (2 ≤ ids.length ∧ ids.head? = some (c.decls.size - 1))
    return ⟨c.decls.toList,ids.reverse⟩
  | n+1,c,ids,"%synth"::name::":"::fields => do
    let (t,rest) ← c.row name fields true
    steps n (c.add name t) (c.decls.size::ids) rest
  | n+1,c,ids,name::":"::fields => do
    let (t,rest) ← c.row name fields true
    steps n (c.add name t) ids rest
  | _,_,_,_ => failure

def parse (src : String) : Option Schedule := do
  guard (src.utf8ByteSize ≤ 262144)
  steps 4097 {} [] (LFSyntax.tokens src)

inductive Ordered : Nat → Context → List Nat → List String → Schedule → Prop where
  | done {n} {c : Context} {ids : List Nat} (many : 2 ≤ ids.length)
      (last : ids.head? = some (c.decls.size - 1)) :
      Ordered n c ids [] ⟨c.decls.toList,ids.reverse⟩
  | goal {n c ids name body t tail s} (w : Written c name body t true)
      (next : Ordered n (c.add name t) (c.decls.size::ids) tail s) :
      Ordered (n+1) c ids ("%synth"::name::":"::(body ++ ";"::tail)) s
  | decl {n c ids name body t tail s} (w : Written c name body t true)
      (next : Ordered n (c.add name t) ids tail s) :
      Ordered (n+1) c ids (name::":"::(body ++ ";"::tail)) s

structure Parsed (src : String) (s : Schedule) : Prop where
  bounded : src.utf8ByteSize ≤ 262144
  rows : Ordered 4097 {} [] (LFSyntax.tokens src) s

variable {n : Nat} {c : Context} {ids : List Nat} {tokens : List String} {s : Schedule}

private theorem ordered_iff : steps n c ids tokens = some s ↔ Ordered n c ids tokens s := by
  constructor
  · intro ok
    induction n,c,ids,tokens using steps.induct with
    | case1 _ _ _ =>
      simp [steps,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨⟨many,last⟩,rfl⟩ := ok
      exact .done many last
    | case2 _ _ _ _ _ ih =>
      rw [steps.eq_2] at ok
      obtain ⟨⟨t,rest⟩,got,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,rfl,w⟩ := row_iff.mp got
      exact .goal w (ih _ _ more)
    | case3 _ _ _ _ _ no ih =>
      rw [steps.eq_3 _ _ _ _ _ no] at ok
      obtain ⟨⟨t,rest⟩,got,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,rfl,w⟩ := row_iff.mp got
      exact .decl w (ih _ _ more)
    | case4 _ _ _ _ nonempty no1 no2 =>
      rw [steps.eq_4 _ _ _ _ nonempty no1 no2] at ok; contradiction
  · intro h
    induction h with
    | done many last => simp [steps,many,last,guard]
    | goal w _ ih => rw [steps.eq_2,row_iff.mpr ⟨_,rfl,w⟩]; exact ih
    | decl w _ ih =>
      have legal := w.legal
      rw [steps.eq_3 _ _ _ _ _ (by rintro _ rfl _; contradiction),row_iff.mpr ⟨_,rfl,w⟩]
      exact ih

theorem parse_iff {src} : parse src = some s ↔ Parsed src s := by
  simp [parse,guard,Option.bind_eq_some_iff,ordered_iff]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.bounded,h.rows⟩⟩

#print axioms parse_iff
end No.LFRelative.Sequence

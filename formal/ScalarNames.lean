import LFSyntax

/- Scalar arguments retain their source coordinates, even when a later
   binder hides a name. Only the nearest binder supplies a reference. -/
namespace No.LFSyntax

abbrev Slots := Std.HashMap String Nat

private def install (slots : Slots) (i : Nat) : List String → Slots
  | [] => slots
  | x::xs => install (slots.insert x i) (i+1) xs

def positions := install {} 0

private theorem fresh {x : String} {xs} (h : x ∉ xs) (s : Slots) (i) :
    (install s i xs)[x]? = s[x]? := by
  induction xs generalizing s i with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons,not_or] at h
    rw [install,ih h.2]
    simp [Std.HashMap.getElem?_insert, Ne.symm h.1]

theorem nearest (before after : List String) (x) (last : x ∉ after) :
    (positions (before ++ x::after))[x]? = some before.length := by
  suffices ∀ s i, (install s i (before ++ x::after))[x]? = some (i+before.length) by
    simpa [positions] using this {} 0
  induction before with
  | nil =>
    intro s i
    rw [List.nil_append,install,fresh last]
    simp
  | cons y ys ih =>
    intro s i
    rw [List.cons_append,install,ih,List.length_cons]
    congr 1
    omega

#print axioms nearest

-- Only the one-family scalar readers ask for a body. A virtual
-- declaration boundary alone never turns a constant into a definition.
private def arguments (arity : Nat) (lhs : Bool) (xs : List String) :
    Option (List String × List String) := do
  let vars := xs.take arity
  guard (vars.length = arity ∧ vars.all identifier ∧ (lhs = true → vars.Nodup))
  let sep :: rest := xs.drop arity | failure
  guard (sep = if lhs then "=" else "=>")
  return (vars,rest)

def familyBody (name : String) (arity : Nat) (input : List String) :
    Option (List String × List String) :=
  match input with
  | "=" :: xs => arguments arity false xs
  | ";" :: other :: xs => do
    guard (other = name)
    match xs with
    | "=" :: rest => arguments arity false rest
    | _ => arguments arity true xs
  | _ => none

private theorem arguments_exact {n lhs xs vars body}
    (ok : arguments n lhs xs = some (vars,body)) :
    vars.length = n ∧ vars.all identifier ∧ (lhs = true → vars.Nodup) ∧
    xs = vars ++ ((if lhs then "=" else "=>") :: body) := by
  obtain ⟨_,check,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at check
  split at check <;> try contradiction
  rename_i validated
  split at ok <;> try contradiction
  rename_i sep rest drop
  obtain ⟨_,same,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard] at same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
  exact ⟨validated.1,validated.2.1,validated.2.2,by
    rw [← same,← drop,List.take_append_drop]⟩

theorem familyBody_exact {name n xs vars body}
    (ok : familyBody name n xs = some (vars,body)) :
    vars.length = n ∧ vars.all identifier ∧
    (xs = "=" :: vars ++ "=>" :: body ∨
     xs = ";" :: name :: "=" :: vars ++ "=>" :: body ∨
     xs = ";" :: name :: vars ++ "=" :: body ∧ vars.Nodup) := by
  unfold familyBody at ok
  split at ok <;> try contradiction
  · obtain ⟨size,ids,_,rfl⟩ := arguments_exact ok
    exact ⟨size,ids,.inl rfl⟩
  obtain ⟨_,head,tail⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard] at head
  subst_vars
  split at tail
  · obtain ⟨size,ids,_,rfl⟩ := arguments_exact tail
    exact ⟨size,ids,.inr (.inl rfl)⟩
  · obtain ⟨size,ids,unique,eq⟩ := arguments_exact tail
    exact ⟨size,ids,.inr (.inr ⟨by rw [eq]; rfl,unique rfl⟩)⟩

theorem familyBody_suffix {name n xs vars body}
    (ok : familyBody name n xs = some (vars,body)) : body <:+ xs := by
  rcases (familyBody_exact ok).2.2 with rfl | rfl | ⟨rfl,_⟩
  · exact ⟨"=" :: vars ++ ["=>"],by simp [List.append_assoc]⟩
  · exact ⟨";" :: name :: "=" :: vars ++ ["=>"],by simp [List.append_assoc]⟩
  · exact ⟨";" :: name :: vars ++ ["="],by simp [List.append_assoc]⟩

#print axioms familyBody_exact
#print axioms familyBody_suffix
end No.LFSyntax

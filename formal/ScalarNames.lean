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

-- Only an explicit RHS binder group admits the optional marker.
private def lambdaArguments (arity : Nat) (xs : List String) :=
  (lambdaBody xs).bind (arguments arity false)

def familyBody (name : String) (arity : Nat) (input : List String) :
    Option (List String × List String) :=
  match input with
  | "=" :: xs => lambdaArguments arity xs
  | ";" :: other :: xs => do
    guard (other = name)
    match xs with
    | "=" :: rest => lambdaArguments arity rest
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

private theorem lambdaArguments_exact {n xs vars body}
    (ok : lambdaArguments n xs = some (vars,body)) :
    vars.length = n ∧ vars.all identifier ∧
    ∃ marker, (marker = [] ∨ marker = ["λ"] ∧ 0 < n) ∧
      xs = marker ++ vars ++ "=>" :: body := by
  obtain ⟨ts,read,hit⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨size,ids,_,rfl⟩ := arguments_exact hit
  refine ⟨size,ids,?_⟩
  rcases lambdaBody_eq read with rfl | rfl
  · exact ⟨[],.inl rfl,rfl⟩
  · refine ⟨["λ"],.inr ⟨rfl,?_⟩,rfl⟩
    rw [← size]
    cases vars with
    | nil => cases body <;> cases read
    | cons => simp

theorem familyBody_exact {name n xs vars body}
    (ok : familyBody name n xs = some (vars,body)) :
    vars.length = n ∧ vars.all identifier ∧
    ((∃ marker, (marker = [] ∨ marker = ["λ"] ∧ 0 < n) ∧
       (xs = "=" :: marker ++ vars ++ "=>" :: body ∨
        xs = ";" :: name :: "=" :: marker ++ vars ++ "=>" :: body)) ∨
     xs = ";" :: name :: vars ++ "=" :: body ∧ vars.Nodup) := by
  unfold familyBody at ok
  split at ok <;> try contradiction
  · obtain ⟨size,ids,m,mark,rfl⟩ := lambdaArguments_exact ok
    exact ⟨size,ids,.inl ⟨m,mark,.inl rfl⟩⟩
  obtain ⟨_,head,tail⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard] at head
  subst_vars
  split at tail
  · obtain ⟨size,ids,m,mark,rfl⟩ := lambdaArguments_exact tail
    exact ⟨size,ids,.inl ⟨m,mark,.inr rfl⟩⟩
  · obtain ⟨size,ids,unique,eq⟩ := arguments_exact tail
    exact ⟨size,ids,.inr ⟨by rw [eq]; rfl,unique rfl⟩⟩

theorem familyBody_suffix {name n xs vars body}
    (ok : familyBody name n xs = some (vars,body)) : body <:+ xs := by
  rcases (familyBody_exact ok).2.2 with ⟨m,_,rfl | rfl⟩ | ⟨rfl,_⟩
  · exact ⟨"=" :: m ++ vars ++ ["=>"],by simp [List.append_assoc]⟩
  · exact ⟨";" :: name :: "=" :: m ++ vars ++ ["=>"],by simp [List.append_assoc]⟩
  · exact ⟨";" :: name :: vars ++ ["="],by simp [List.append_assoc]⟩

-- Both forms of RHS can shadow, while equation parameters must
-- still be distinct and cannot begin with a lambda marker.
#guard Id.run do
  let rhs := ["x","x","=>","x"]
  let want := some (["x","x"],["x"])
  for head in [["="],[";","f","="]] do
    unless familyBody "f" 2 (head ++ rhs) == want &&
      familyBody "f" 2 (head ++ "λ" :: rhs) == want do return false
  return (familyBody "f" 2 [";","f","λ","x","y","=","x"]).isNone &&
    (familyBody "f" 2 [";","f","x","x","=","x"]).isNone &&
    (familyBody "f" 0 ["=","λ","=>","x"]).isNone &&
    (familyBody "f" 1 ["=","λ","λ","x","=>","x"]).isNone &&
    (familyBody "f" 1 ["=","λ","x","=>"]).isNone

#print axioms familyBody_exact
#print axioms familyBody_suffix
end No.LFSyntax

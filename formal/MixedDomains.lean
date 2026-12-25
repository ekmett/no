import MixedInput

/- A sort application is saturated at its own telescope. Constructor
   fields and sort parameters share the same local level convention. -/
namespace No.Coverage.Schedule.Data

private def checkSort (sorts : List (Nat × List Parameter)) (sig : Signature)
    (env : Env) : P → Row → Bool
  | .var _, _ => false
  | .symbol k, xs => (sorts.lookup k).any fun ps => argumentsAt sig env ps xs
  | .app f x, xs => checkSort sorts sig env f (x :: xs)

def domain (sorts : List (Nat × List Parameter)) (sig : Signature) (env : Env) (ty : P) :=
  checkSort sorts sig env ty []

private def context (ps : List Parameter) : Env := fun i => ps[i]?.map Parameter.domain

private def parameters (sorts : List (Nat × List Parameter)) (sig : Signature)
    (ps : List Parameter) :=
  ps.zipIdx.all fun (b,i) =>
    inScope i b.domain && domain sorts sig (context ps) b.domain

def wellFormed (sorts : List (Nat × List Parameter)) (sig : Signature) (t : Telescope) :=
  parameters sorts sig t.params && inScope t.params.length t.result &&
    domain sorts sig (context t.params) t.result

-- The two kinds of declarations partition the symbol table. Even
-- unused declarations retain their identity and must be well formed.
def registry (names : List String) (sorts : List (Nat × List Parameter)) (sig : Signature) :=
  let keys := sorts.map Prod.fst ++ sig.map Prod.fst
  decide (keys.Perm ((List.range names.length).map (2 * ·))) &&
    (sorts.all fun e => parameters sorts sig e.2) &&
    sig.all fun e => wellFormed sorts sig e.2

theorem labels {names sorts sig} (ok : registry names sorts sig = true) :
    ∀ k t, sig.lookup k = some t → k % 2 = 0 ∧ ∃ n, names[k/2]? = some n := by
  intro k t found
  have decl : (k,t) ∈ sig := by
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
    simp [eq]
  have keys := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have hit := keys.mem_iff.mp (List.mem_append_right _ (List.mem_map_of_mem decl))
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp hit
  change 2 * i = k at eq
  have bound := List.mem_range.mp hi
  exact ⟨by omega,_,List.getElem?_eq_getElem (by omega)⟩

#print axioms labels
end No.Coverage.Schedule.Data

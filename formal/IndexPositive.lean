import IndexEvents

/- Direct positivity in the proposition-valued indexed model. A fresh
   family can occur in a constructor premise only at the outer head.
   Even an earlier family is arbitrary in its type arguments, so a
   recursive occurrence in such an argument would not be harmless. -/
namespace No.IndexPositive
open Eliminators EventText Index IndexEvents
open Explicit (Raw)
open Kernel (Grade)

mutual
  def Free (k : Nat) : Ty → Prop
    | .base a => a = .nat ∨ ∃ i, a = .atom i ∧ 3*i ≠ k
    | .family j xs => 3*j+1 ≠ k ∧ FreeArgs k xs
    | .pi _ b | .allTy b | .allMotive _ b | .neg b => Free k b
    | .arr _ a b | .both a b => Free k a ∧ Free k b
    | _ => True
  def FreeArgs (k : Nat) : Args → Prop
    | .nil => True
    | .nat _ xs => FreeArgs k xs
    | .ty a xs => Free k a ∧ FreeArgs k xs
end

-- The mixed raw signature uses disjoint keys for atoms, families and objects.
-- Keep the argument telescope empty for a nullary data declaration,
-- whose mixed reader representation is a base atom.
inductive At (k : Nat) : Ty → Args → Prop where
  | atom {i} : 3*i = k → At k (.base (.atom i)) .nil
  | family {i xs} : 3*i+1 = k → At k (.family i xs) xs

variable {k : Nat} {ks : Roles} {f : Form} {xs : Args} {a : Ty}

private theorem free_read (hit : resolve ks f xs = some a) (n : Nat)
    (absent : Ref.global k ∉ refs n f.dataRaw) (tail : FreeArgs k xs) : Free k a := by
  induction f generalizing n ks xs a with
  | head p =>
    cases hit
    exact ⟨fun eq => absent (by simp [Form.dataRaw,refs,eq]),tail⟩
  | natArg f x ih =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    exact ih rest n (fun h => absent (List.mem_append_left _ h)) tail
  | tyArg f x ih arg =>
    obtain ⟨_,read,rest⟩ := Option.bind_eq_some_iff.mp hit
    exact ih rest n (fun h => absent (List.mem_append_left _ h))
      ⟨arg read n (fun h => absent (List.mem_append_right _ h)) trivial,tail⟩
  | atom i =>
    cases xs <;> simp [resolve] at hit
    subst a
    cases i with
    | zero => exact .inl rfl
    | succ j =>
      exact .inr ⟨j+1,rfl,fun eq => absent (by simp [Form.dataRaw,refs,eq])⟩
  | bound =>
    cases xs <;> simp [resolve,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,rfl⟩ := hit
    trivial
  | motive =>
    cases xs <;> simp [resolve,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,_,rfl⟩ := hit
    trivial
  | all _ _ ih | allMotive _ _ _ ih | implicitNat _ ih =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at hit
    obtain ⟨_,read,rfl⟩ := hit
    rw [Free]
    exact ih read (n+1) (fun h => absent (List.mem_append_right _ h)) trivial
  | arr _ _ dom _ lhs rhs =>
    cases xs with
    | nil =>
      by_cases eq : dom = .atom 0
      · simp [resolve,eq,Option.bind_eq_some_iff] at hit
        obtain ⟨_,read,rfl⟩ := hit
        rw [Free]
        exact rhs read (n+1) (fun h => absent (List.mem_append_right _ h)) trivial
      · simp [resolve,guard,Option.bind_eq_some_iff] at hit
        obtain ⟨_,_,arg,_,read,rfl⟩ := hit
        exact ⟨lhs arg n (fun h => absent (List.mem_append_left _ h)) trivial,
          rhs read (n+1) (fun h => absent (List.mem_append_right _ h)) trivial⟩
    | _ => simp [resolve] at hit
  | both _ _ lhs rhs =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at hit
    obtain ⟨_,l,_,r,rfl⟩ := hit
    exact ⟨lhs l n (fun h => absent (List.mem_append_left _ h)) trivial,
      rhs r n (fun h => absent (List.mem_append_right _ h)) trivial⟩
  | neg _ ih =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at hit
    obtain ⟨_,read,rfl⟩ := hit
    rw [Free]
    exact ih read n absent trivial

private def Direct (k : Nat) (x : Raw) :=
  (spine x).1 = .atom k ∧ ∀ z ∈ (spine x).2, Ref.global k ∉ refs 0 z

theorem head_at (key : f.dataRaw = .atom k) (hit : resolve ks f xs = some a) :
    At k a xs := by
  cases f with
  | head p => cases hit; exact .family (Raw.atom.inj key)
  | atom i =>
    cases xs <;> simp [resolve] at hit
    subst a
    cases i with
    | zero => contradiction
    | succ => exact .atom (Raw.atom.inj key)
  | motive i ys =>
    have eq := congrArg (fun x => (spine x).1) key
    simp [Form.dataRaw,spine_apps,spine] at eq
  | _ => contradiction

private theorem direct_read (hit : resolve ks f xs = some a)
    (head : Direct k f.dataRaw) (tail : FreeArgs k xs) :
    ∃ ys, At k a ys ∧ FreeArgs k ys := by
  induction f generalizing xs a with
  | head p => exact ⟨_,head_at (f:=.head p) head.1 hit,tail⟩
  | atom j =>
    cases j with
    | zero => exact False.elim (by simp [Direct,Form.dataRaw,spine] at head)
    | succ j => exact ⟨_,head_at (f:=.atom (j+1)) head.1 hit,tail⟩
  | natArg f x ih =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    exact ih rest ⟨head.1,fun z mem => head.2 z (List.mem_append_left _ mem)⟩ tail
  | tyArg f x ih _ =>
    obtain ⟨_,read,rest⟩ := Option.bind_eq_some_iff.mp hit
    exact ih rest ⟨head.1,fun z mem => head.2 z (List.mem_append_left _ mem)⟩
      ⟨free_read read 0 (head.2 x.dataRaw (List.mem_append_right _ (by simp))) trivial,tail⟩
  | motive => simp [Direct,Form.dataRaw,spine_apps,spine] at head
  | _ => simp [Direct,Form.dataRaw,spine] at head

private def Good (k : Nat) (t : Raw) :=
  Direct k (telescope t).2 ∧ ∀ b ∈ (telescope t).1,
    Ref.global k ∉ refs 0 b.2 ∨ Direct k b.2

private theorem direct_of_saturated {n d t} (ok : Saturated k n d t) : Direct k t := by
  obtain ⟨xs,rfl,_,clear⟩ := ok
  simp only [Direct,spine_apps,spine,List.nil_append]
  exact ⟨trivial,fun x mem => (clear x mem).1⟩

private theorem of_ctor {n t} (ok : ctorOK k n t = true) : Good k t := by
  obtain ⟨result,fields⟩ := direct_only ok
  refine ⟨direct_of_saturated result,?_⟩
  intro b hb
  rw [← List.zipIdx_map_fst 0 (telescope t).1] at hb
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp hb
  exact (fields row mem).imp And.left direct_of_saturated

private theorem Good.rest {q a b} (ok : Good k (.pi q a b)) : Good k b :=
  ⟨ok.1,fun y mem => ok.2 y (List.mem_cons_of_mem _ mem)⟩

-- A semantic premise may depend on a recursive fiber only directly.
-- The arity is that of the declared product, before specialization.
inductive Positive (k : Nat) : Nat → Ty → Prop where
  | result {t ys} : At k t ys → FreeArgs k ys → Positive k 0 t
  | ty : Positive k n b → Positive k (n+1) (.allTy b)
  | motive : Positive k n b → Positive k (n+1) (.allMotive arity b)
  | nat : Positive k n b → Positive k (n+1) (.pi q b)
  | field {dom} : (Free k dom ∨ ∃ ys, At k dom ys ∧ FreeArgs k ys) →
      Positive k n b → Positive k (n+1) (.arr q dom b)

private theorem resolve_positive (ok : Good k f.dataRaw) (hit : resolve ks f .nil = some a) :
    Positive k (telescope f.dataRaw).1.length a := by
  induction f generalizing ks a with
  | all _ _ ih | allMotive _ _ _ ih | implicitNat _ ih =>
    simp [resolve,Option.bind_eq_some_iff] at hit
    obtain ⟨_,read,rfl⟩ := hit
    first
    | exact .ty (ih ok.rest read)
    | exact .motive (ih ok.rest read)
    | exact .nat (ih ok.rest read)
  | arr _ _ dom _ _ ih =>
    by_cases eq : dom = .atom 0
    · simp [resolve,eq,Option.bind_eq_some_iff] at hit
      obtain ⟨_,read,rfl⟩ := hit
      exact .nat (ih ok.rest read)
    · simp [resolve,guard,Option.bind_eq_some_iff] at hit
      obtain ⟨_,_,arg,_,read,rfl⟩ := hit
      refine .field ?_ (ih ok.rest read)
      have poss := ok.2 _ (List.mem_cons_self)
      exact poss.imp (fun absent => free_read arg 0 absent trivial)
        (fun direct => direct_read arg direct trivial)
  | atom i =>
    cases i <;> obtain ⟨_,whereAt,tail⟩ := direct_read hit ok.1 trivial <;> exact .result whereAt tail
  | motive i xs =>
    have bad := ok.1.1
    simp [Form.dataRaw,telescope_apps (h:=Raw.var i) rfl,spine_apps,spine] at bad
  | _ =>
    obtain ⟨_,whereAt,tail⟩ := direct_read hit ok.1 trivial
    exact .result whereAt tail

variable {d old : DataBlock} {i : Nat} {name : String}

theorem positive (slot : d.ctors[i]? = some (name,f))
    (read : readTy [] f = some a) : Positive d.family.id (telescope f.dataRaw).1.length a := by
  simp [readTy,guard,Option.bind_eq_some_iff] at read
  exact resolve_positive (of_ctor (d.constructorAt slot).2) read.2.1

-- Directed computation preserves the constructor criterion. Whenever
-- the resulting form resolves, its semantic premises remain positive.
theorem positive_forward {os earlier later f'}
    (hist : History os (earlier ++ d::later))
    (slot : d.ctors[i]? = some (name,f))
    (red : Forward (prior earlier d) f.dataRaw f'.dataRaw)
    (read : readTy [] f' = some a) :
    Positive d.family.id (telescope f'.dataRaw).1.length a := by
  have ok := (hist.forward slot .refl red).2.2.1
  simp [readTy,guard,Option.bind_eq_some_iff] at read
  exact resolve_positive (of_ctor ok) read.2.1

-- An earlier constructor may refer to many other families. Ordering
-- excludes precisely the newly installed key, even in nested arguments.
theorem prior_free {os earlier later} (hist : History os (earlier ++ d::later))
    (mem : old ∈ earlier) (slot : old.ctors[i]? = some (name,f))
    (read : readTy [] f = some a) : Free d.family.id a := by
  obtain ⟨lt,all⟩ := hist.ordered.eliminator (hist.prior_case mem)
  have e := (all _ (List.mem_of_getElem? (old.constructorAt slot).1)).1.fresh lt
  simp [readTy,guard,Option.bind_eq_some_iff] at read
  exact free_read read.2.1 0 e trivial

theorem distinct {os earlier later} (hist : History os (earlier ++ d::later)) (mem : old ∈ earlier) :
    old.family.id ≠ d.family.id := by
  intro same
  have neq := ((List.pairwise_append.mp hist.order).2.2 old mem d (by simp)).2
  exact neq (same ▸ List.mem_cons_self)

#print axioms positive
#print axioms positive_forward
#print axioms prior_free
#print axioms distinct
end No.IndexPositive

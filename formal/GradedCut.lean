import GradedSubstitution

/- Commuting a cut across a sequence of projections and applications,
   then into both arms of an open case. These are typing and usage laws.
   They do not extend Core.Reduce or specify an evaluation order. -/
namespace No.Quantitative
open No.Core No.Core.Ty No.Usage No.Footprint
open No.Kernel (Grade)

def Spends (Γ : Ctx) (gs : List Grade) (t : Term) (a : Ty) (x : Counts) :=
  ∃ f, Tracked Γ gs t a f ∧ Uses f x

theorem Spends.certificates {Γ gs t u a x}
    (p : Spends Γ gs t a x) (q : Spends Γ gs u a x) :
    ∃ e d, erase e = t ∧ erase d = u ∧ check Γ a e = true ∧ check Γ a d = true ∧
      verify Γ gs a e = verify Γ gs a d := by
  obtain ⟨_,l,lp⟩ := p
  obtain ⟨_,r,rp⟩ := q
  obtain ⟨e,left,le,rfl⟩ := tracked_iff.mp l
  obtain ⟨d,right,re,rfl⟩ := tracked_iff.mp r
  exact ⟨e,d,left,right,le,re,by funext s; simp [verify,le,re,lp.run_eq rp]⟩

-- Forward and backward actions of an elimination use the same extra
-- resources. The action can close over open arguments.
structure Elimination (Γ : Ctx) (gs : List Grade) (a b : Ty)
    (forward backward : Term → Term) (w : Counts) : Prop where
  proof : ∀ {t x}, Spends Γ gs t a x → disjoint x w → Spends Γ gs (forward t) b (merge x w)
  refute : ∀ {n y}, Spends Γ gs n (neg b) y → disjoint w y →
    Spends Γ gs (backward n) (neg a) (merge w y)

private theorem assoc (x y z : Counts) : merge (merge x y) z = merge x (merge y z) :=
  funext fun _ => Nat.add_assoc _ _ _

variable {Γ : Ctx} {gs : List Grade} {a b c d : Ty} {x y z w : Counts}
  {f g p q : Term → Term}

theorem Elimination.identity : Elimination Γ gs a a id id zero := by
  constructor
  · intro t v h _
    simpa only [id_eq,show merge v zero = v from funext fun _ => Nat.add_zero _] using h
  · intro n v h _
    simpa only [id_eq,show merge zero v = v from funext fun _ => Nat.zero_add _] using h

theorem Elimination.project (l : Bool) :
    Elimination Γ gs (both a b) (if l then a else b) (.proj l) (.inj l) zero := by
  constructor
  · rintro t v ⟨_,h,u⟩ _
    rw [show merge v zero = v from funext fun _ => Nat.add_zero _]
    cases l
    · exact ⟨_,.snd h,u⟩
    · exact ⟨_,.fst h,u⟩
  · rintro n v ⟨_,h,u⟩ _
    rw [show merge zero v = v from funext fun _ => Nat.zero_add _]
    have eq : Conv (either (neg a) (neg b)) (neg (both a b)) :=
      .negCong (.bothCong .invol .invol)
    cases l
    · exact ⟨_,.conv (.inr h) eq,u⟩
    · exact ⟨_,.conv (.inl h) eq,u⟩

theorem Elimination.apply {t u grade}
    (h : Tracked Γ gs t a u) (used : Uses (arg grade u) w) :
    Elimination Γ gs (arr a b grade) b (fun k => .app k t) (.counter t) w := by
  constructor
  · rintro s v ⟨_,k,m⟩ sep
    exact ⟨_,.app k h,.seq m used sep⟩
  · rintro n v ⟨_,k,m⟩ sep
    exact ⟨_,.counter h k,.seq used m sep⟩

theorem Elimination.compose (i : Elimination Γ gs a b f g x)
    (j : Elimination Γ gs b c p q y) (sep : disjoint x y) :
    Elimination Γ gs a c (p ∘ f) (g ∘ q) (merge x y) := by
  constructor
  · intro t v h ok
    rw [← assoc]
    refine j.proof (i.proof h ?_) ?_
    all_goals intro k; have := sep k; have := ok k; unfold merge at *; omega
  · intro n v h ok
    rw [assoc]
    refine i.refute (j.refute h ?_) ?_
    all_goals intro k; have := sep k; have := ok k; unfold merge at *; omega

def directed (reverse : Bool) (t n : Term) : Term :=
  if reverse then .cut n t else .cut t n

private theorem direct (reverse : Bool) {t n} (h : Spends Γ gs t a x)
    (k : Spends Γ gs n (neg a) y) (sep : disjoint x y) :
    Spends Γ gs (directed reverse t n) void (merge x y) := by
  obtain ⟨_,proof,u⟩ := h
  obtain ⟨_,refute,v⟩ := k
  cases reverse with
  | false => exact ⟨_,.cut proof refute,.seq u v sep⟩
  | true =>
    rw [show merge x y = merge y x from funext fun _ => Nat.add_comm _ _]
    exact ⟨_,.cut refute (proof.conv (.sym .invol)),.seq v u (fun i => (sep i).symm)⟩

theorem Elimination.cut (e : Elimination Γ gs a b f g w) (reverse : Bool) {t n}
    (h : Spends Γ gs t a x) (k : Spends Γ gs n (neg b) y)
    (bound : ∀ i, x i + w i + y i ≤ 1) :
    Spends Γ gs (directed reverse (f t) n) void (merge (merge x w) y) ∧
    Spends Γ gs (directed reverse t (g n)) void (merge (merge x w) y) := by
  constructor
  · refine direct reverse (e.proof h ?_) k ?_
    · intro i; have := bound i; omega
    · intro i; have := bound i; unfold merge; omega
  · rw [assoc]
    refine direct reverse h (e.refute k ?_) ?_
    · intro i; have := bound i; omega
    · intro i; have := bound i; unfold merge; omega

def cutArm (reverse : Bool) (l n : Term) : Term :=
  .lam (directed reverse (.app (shift l) (.var 0)) (shift n))

private theorem arm (reverse : Bool) {l n}
    (h : Spends Γ gs l (arr a b) x) (k : Spends Γ gs n (neg b) y)
    (sep : disjoint x y) : Spends Γ gs (cutArm reverse l n) (arr a void) (merge x y) := by
  obtain ⟨_,proof,u⟩ := h
  obtain ⟨_,refute,v⟩ := k
  obtain ⟨_,p,m⟩ := proof.weaken_linear u a
  obtain ⟨_,q,w⟩ := refute.weaken_linear v a
  have left : Spends (a::Γ) (.one::gs) (.app (shift l) (.var 0)) b (cons 1 x) := by
    have eq : cons 1 x = merge (cons 0 x) (Footprint.singleton 0) := by
      funext i; cases i <;> simp [cons,merge,Footprint.singleton]
    rw [eq]
    exact ⟨_,.app p (.var rfl),.seq m .read (by
      intro i; cases i <;> simp [cons,Footprint.singleton])⟩
  have right : Spends (a::Γ) (.one::gs) (shift n) (neg b) (cons 0 y) := ⟨_,q,w⟩
  obtain ⟨_,d,used⟩ := direct reverse left right (by
    intro i; cases i with
    | zero => exact .inr rfl
    | succ i => exact sep i)
  exact ⟨_,.lam d,.bind used rfl⟩

/-- The open challenge includes every argument in the elimination
    sequence. Both arms close over it, with just one charge per path. -/
theorem Elimination.cut_cases (e : Elimination Γ gs c d f g w) (reverse : Bool)
    {s l r n} (scrut : Spends Γ gs s (either a b) x)
    (left : Spends Γ gs l (arr a c) y) (right : Spends Γ gs r (arr b c) y)
    (k : Spends Γ gs n (neg d) z) (bound : ∀ i, x i + y i + w i + z i ≤ 1) :
    let used := merge (merge (merge x y) w) z
    Spends Γ gs (directed reverse (f (.cases s l r)) n) void used ∧
    Spends Γ gs (directed reverse (.cases s l r) (g n)) void used ∧
    Spends Γ gs (.cases s (cutArm reverse l (g n)) (cutArm reverse r (g n))) void used := by
  have casesProof : Spends Γ gs (.cases s l r) c (merge x y) := by
    obtain ⟨_,s',u⟩ := scrut
    obtain ⟨_,l',v⟩ := left
    obtain ⟨_,r',m⟩ := right
    exact ⟨_,.cases s' l' r',.seq u (.alt v m) (fun i => by have := bound i; omega)⟩
  obtain ⟨first,second⟩ := e.cut reverse casesProof k bound
  refine ⟨first,second,?_⟩
  have challenge := e.refute k (fun i => by have := bound i; omega)
  have sep : disjoint y (merge w z) := fun i => by have := bound i; unfold merge; omega
  obtain ⟨_,l',v⟩ := arm reverse left challenge sep
  obtain ⟨_,r',m⟩ := arm reverse right challenge sep
  obtain ⟨_,s',u⟩ := scrut
  rw [assoc,assoc]
  exact ⟨_,.cases s' l' r',.seq u (.alt v m) (fun i => by have := bound i; unfold merge; omega)⟩

-- The challenge reads a natural at index 3. Index 2 has the same type
-- but is already spent. Omitting the shift is invisible to type checking.
private def offer := both (arr nat nat) nat
private def context := [either nat nat, arr nat offer, nat, nat, neg nat]
private def grades : List Grade := [.one,.one,.one,.one,.one]
private def source : Evidence := .cut nat
  (.app .one nat (.fst nat (.cases nat nat (.var 0) (.var 1) (.var 1))) (.var 3)) (.var 4)
private def target (index : Nat) : Evidence :=
  let handler := Evidence.lam (.cut offer (.app .one nat (.var 2) (.var 0))
    (.convert (either (neg (arr nat nat)) (neg nat)) (.inl (.counter (.var index) (.var 5)))))
  .cases nat nat (.var 0) handler handler

example (reverse : Bool) :
    let lhs := directed reverse (.app (.proj true (.cases (.var 0) (.var 1) (.var 1))) (.var 3))
      (.var 4)
    let branch := cutArm reverse (.var 1) (.inj true (.counter (.var 3) (.var 4)))
    ∃ e d, erase e = lhs ∧ erase d = .cases (.var 0) branch branch ∧
      check context void e = true ∧ check context void d = true ∧
      verify context grades void e = verify context grades void d := by
  have u : Tracked context grades (.var 3) nat (.read 3) := .var rfl
  have app := Elimination.apply (grade:=.one) (b:=nat) u .read
  have projection := Elimination.project (Γ:=context) (gs:=grades) (a:=arr nat nat) (b:=nat) true
  have path := projection.compose app (fun _ => .inl rfl)
  have scrut : Spends context grades (.var 0) (either nat nat) (Footprint.singleton 0) :=
    ⟨_,.var rfl,.read⟩
  have handler : Spends context grades (.var 1) (arr nat offer) (Footprint.singleton 1) :=
    ⟨_,.var rfl,.read⟩
  have refute : Spends context grades (.var 4) (neg nat) (Footprint.singleton 4) :=
    ⟨_,.var rfl,.read⟩
  obtain ⟨old,_,new⟩ := path.cut_cases reverse scrut handler handler refute (by
    intro i
    simp [merge,Footprint.zero,Footprint.singleton]
    grind)
  exact old.certificates new

example : verify context grades void source [true,true,false,true,true] =
    some [false,false,false,false,false] := by decide
example : verify context grades void (target 4) [true,true,false,true,true] =
    some [false,false,false,false,false] := by decide
example : check context void (target 3) = true ∧
    verify context grades void (target 3) [true,true,false,true,true] = none := by decide

#print axioms Spends.certificates
#print axioms Elimination.project
#print axioms Elimination.apply
#print axioms Elimination.compose
#print axioms Elimination.cut
#print axioms Elimination.cut_cases
end No.Quantitative

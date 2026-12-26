import RoutingProposal

/- A linear read uses a de Bruijn level in the remaining environment.
   Project that list at one type key. Consumption drops exactly the
   requested prefix at each key, even under a shadowing binder. -/
namespace No.Routing.Proposal
set_option autoImplicit false
open Core

abbrev Counts := Nat → Nat
def one (k : Nat) : Counts := fun j => if j = k then 1 else 0

def atKey (env : Tokens) (k : Nat) := env.filter (·.1 == k)
def Enough (env : Tokens) (d : Counts) := ∀ k, d k ≤ (atKey env k).length
def Before (env : Tokens) (depth : Nat) := ∀ t ∈ env, t.2 < depth

structure Takes (d : Counts) (env rest : Tokens) : Prop where
  sub : rest.Sublist env
  left : ∀ k, atKey rest k = (atKey env k).drop (d k)

variable {env mid rest : Tokens} {depth k j : Nat} {d x y : Counts} {p : Pick}

private theorem Takes.none (env : Tokens) : Takes (fun _ => 0) env env :=
  ⟨List.Sublist.refl _,by simp⟩

theorem Takes.live (h : Takes d env rest) (valid : Before env depth) : Before rest depth :=
  fun _ mem => valid _ (h.sub.subset mem)

theorem Takes.thenUse (h : Takes x env mid) (g : Takes y mid rest) :
    Takes (fun k => x k + y k) env rest := by
  refine ⟨g.sub.trans h.sub,fun k => ?_⟩
  rw [g.left,h.left,List.drop_drop]

private theorem read_one {t : Nat × Nat} (found : env.find? (·.1 == k) = some t) :
    Takes (one k) env (env.erase t) := by
  obtain ⟨key,front,back,rfl,absent⟩ := List.find?_eq_some_iff_append.mp found
  simp only [Bool.not_eq_true',beq_iff_eq] at absent key
  have no : t ∉ front := fun h => by have := absent t h; simp [key] at this
  have empty : atKey front k = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a h
    simp [absent _ h]
  refine ⟨List.erase_sublist,fun i => ?_⟩
  rw [List.erase_append_right _ no,List.erase_cons_head]
  by_cases eq : i = k
  · subst i; unfold atKey at empty; simp only [atKey,List.filter_append,empty,List.nil_append]; simp [key,one]
  · simp [atKey,one,key,eq,Ne.symm eq]

private theorem Takes.outer (valid : Before env depth)
    (h : Takes (fun j => d j + one k j) ((k,depth)::env) rest) :
    Takes d env rest := by
  have kept (i) : atKey rest i = (atKey env i).drop (d i) := by
    rw [h.left]
    by_cases eq : i = k
    · subst i; simp [atKey,one]
    · simp [atKey,one,eq,Ne.symm eq]
  refine ⟨?_,kept⟩
  rcases List.sublist_cons_iff.mp h.sub with yes|⟨tail,rfl,_⟩
  · exact yes
  have mem : (k,depth) ∈ atKey ((k,depth)::tail) k := by simp [atKey]
  rw [kept] at mem
  have earlier : (k,depth) ∈ env := (List.mem_filter.mp (List.mem_of_mem_drop mem)).1
  exact (Nat.lt_irrefl _ (valid _ earlier)).elim

theorem Takes.unique (a : Takes d env mid) (b : Takes d env rest) (nd : env.Nodup) :
    mid = rest := by
  have same : ∀ x, x ∈ mid ↔ x ∈ rest := by
    intro x
    have eq := (a.left x.1).trans (b.left x.1).symm
    simpa [atKey] using (show x ∈ atKey mid x.1 ↔ x ∈ atKey rest x.1 by rw [eq])
  have l := a.sub
  have r := b.sub
  clear a b
  induction env generalizing mid rest with
  | nil => cases l; cases r; rfl
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.sublist_cons_iff.mp l with lm|⟨m,rfl,lm⟩ <;>
      rcases List.sublist_cons_iff.mp r with lr|⟨n,rfl,lr⟩
    · exact ih tail same lm lr
    · exact (fresh (lm.subset ((same x).mpr List.mem_cons_self))).elim
    · exact (fresh (lr.subset ((same x).mp List.mem_cons_self))).elim
    · apply congrArg (x :: ·)
      refine ih tail (fun y => ?_) lm lr
      by_cases eq : y = x
      · subst y
        exact iff_of_false (fun h => fresh (lm.subset h)) (fun h => fresh (lr.subset h))
      simpa [eq] using same y

inductive Needs : Pick → Counts → Prop where
  | unrestricted (j) : Needs (.unrestricted j) (fun _ => 0)
  | linear (k) : Needs (.linear k) (one k)
  | many {d b} : Needs b d → Needs (.lam none b) d
  | bind {d b k} : Needs b (fun j => d j + one k j) → Needs (.lam (some k) b) d
  | app {a q f t x y} : Needs f x → Needs t y → (q = false → ∀ k, y k = 0) →
      Needs (.app q a f t) (fun k => x k + y k)

  | pair {x y d} : Needs x d → Needs y d → Needs (.pair x y) d
  | fst {b p d} : Needs p d → Needs (.fst b p) d
  | snd {a p d} : Needs p d → Needs (.snd a p) d

def cost (depth : Nat) : Pick → Nat
  | .unrestricted _ => 1
  | .linear _ => depth + 1
  | .lam _ b => cost (depth+1) b + (depth+1)
  | .app _ _ f t => 1 + cost depth f + cost depth t

  | .pair l r => 1 + cost depth l + cost depth r + (depth+1)
  | .fst _ p | .snd _ p => 1 + cost depth p

private theorem spend_ok (n more : Nat) :
    (spend n).run (n + more) = some ((),more) := by
  simp [spend,guard]

private theorem guard_ok (safe : Before rest depth) :
    (!rest.any (·.2 == depth)) = true := by
  simp only [Bool.not_eq_true',List.any_eq_false]
  intro t h
  exact fun eq => Nat.ne_of_lt (safe _ h) (beq_iff_eq.mp eq)

private theorem present (enough : Enough env (one k)) :
    ∃ t, env.find? (·.1 == k) = some t := by
  cases found : env.find? (·.1 == k) with
  | some t => exact ⟨t,rfl⟩
  | none =>
    have absent : atKey env k = [] :=
      List.filter_eq_nil_iff.mpr (List.find?_eq_none.mp found)
    have := enough k
    simp [one,absent] at this

theorem Takes.unchanged (h : Takes d env rest) (zero : ∀ k, d k = 0) : rest = env := by
  obtain ⟨sub,left⟩ := h
  simp only [zero,List.drop_zero] at left
  induction sub with
  | slnil => rfl
  | @cons l r x sub ih =>
    have le := (sub.filter (fun a => a.1 == x.1)).length_le
    have eq := congrArg List.length (left x.1)
    simp [atKey] at eq
    omega
  | cons₂ x sub ih =>
    apply congrArg (x :: ·)
    apply ih
    intro j
    specialize left j
    by_cases e : x.1 = j <;> simpa [atKey,e] using left

-- Record the concrete edges traversed by fill. A reusable operand must
-- return exactly the tokens left by its function, even under shadowing.
inductive Assigned : Nat → Tokens → Pick → Evidence → Tokens → Prop where
  | unrestricted {d env i} : Assigned d env (.unrestricted i) (.var i) env
  | linear {d env k x} : env.find? (·.1 == k) = some x →
      Assigned d env (.linear k) (.var (d-1-x.2)) (env.erase x)
  | many {d env b e rest} : Assigned (d+1) env b e rest →
      Assigned d env (.lam none b) (.lam e) rest
  | bind {d env k b e rest} : Assigned (d+1) ((k,d)::env) b e rest → Before rest d →
      Assigned d env (.lam (some k) b) (.lam e) rest
  | app {d env mid rest q a f t l r} : Assigned d env f l mid → mid.Sublist env →
      Assigned d mid t r rest → (q = false → rest = mid) →
      Assigned d env (.app q a f t) (.app (grade q) a l r) rest

  | pair {d env l r x y rest} : Assigned d env l x rest → Assigned d env r y rest →
      Assigned d env (.pair l r) (.pair x y) rest
  | fst {d env b p x rest} : Assigned d env p x rest → Assigned d env (.fst b p) (.fst b x) rest
  | snd {d env a p x rest} : Assigned d env p x rest → Assigned d env (.snd a p) (.snd a x) rest

-- A successful allocation needs no extra fuel beyond the exact price
-- of the retained tree. A different tree can have a different price.
theorem Needs.allocate (h : Needs p d) (valid : Before env depth)
    (nd : env.Nodup) (room : Enough env d) :
    ∃ e rest, Takes d env rest ∧ Assigned depth env p e rest ∧ ∀ extra, (fill depth env p).run (cost depth p + extra) =
      some ((e,rest),extra) := by
  induction h generalizing depth env with
  | unrestricted i =>
    refine ⟨.var i,env,Takes.none _,.unrestricted,fun extra => ?_⟩
    rw [cost,fill,StateT.run_bind,spend_ok]
    rfl
  | linear k =>
    obtain ⟨t,found⟩ := present room
    refine ⟨.var (depth-1-t.2),_,read_one found,.linear found,fun extra => ?_⟩
    simp only [cost,fill,StateT.run_bind,spend_ok,Option.bind_eq_bind,Option.bind_some,found]
    rfl
  | @many d b _ ih =>
    obtain ⟨e,rest,left,body,ok⟩ := ih (depth:=depth+1)
      (fun t h => Nat.lt_succ_of_lt (valid t h)) nd room
    refine ⟨.lam e,rest,left,.many body,fun extra => ?_⟩
    have safe := guard_ok (left.live valid)
    simp only [cost,fill,StateT.run_bind,Nat.add_assoc (cost (depth+1) b),ok,spend_ok,
      Option.bind_eq_bind,Option.bind_some,guard,safe,if_true]
    rfl
  | @bind d b k _ ih =>
    have valid' : Before ((k,depth)::env) (depth+1) := by
      intro t h; rcases List.mem_cons.mp h with rfl|mem
      · exact Nat.lt_succ_self _
      exact Nat.lt_succ_of_lt (valid t mem)
    have room' : Enough ((k,depth)::env) (fun j => d j + one k j) := by
      intro j
      by_cases eq : j = k
      · subst j; simpa [one,atKey] using room k
      simpa [one,atKey,eq,Ne.symm eq] using room j
    obtain ⟨e,rest,left,body,ok⟩ := ih valid'
      (List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (valid _ h),nd⟩) room'
    have out := left.outer valid
    refine ⟨.lam e,rest,out,.bind body (out.live valid),fun extra => ?_⟩
    have safe := guard_ok (out.live valid)
    simp only [cost,fill,StateT.run_bind,Nat.add_assoc (cost (depth+1) b),ok,spend_ok,
      Option.bind_eq_bind,Option.bind_some,guard,safe,if_true]
    rfl
  | @app a q f t x y _ _ zero fn arg =>
    obtain ⟨l,mid,hf,fnOk,first⟩ := fn valid nd (fun j => Nat.le_trans (Nat.le_add_right ..) (room j))
    have enough : Enough mid y := by
      intro j
      rw [hf.left,List.length_drop]
      have : x j + y j ≤ _ := room j
      omega
    obtain ⟨r,rest,hx,argOk,second⟩ := arg (hf.live valid) (nd.sublist hf.sub) enough
    refine ⟨.app (grade q) a l r,rest,hf.thenUse hx,
      .app fnOk hf.sub argOk (fun eq => hx.unchanged (zero eq)),fun extra => ?_⟩
    simp only [cost,fill,StateT.run_bind,Nat.add_assoc,spend_ok,first,second,
      Option.bind_eq_bind,Option.bind_some]
    rfl


  | @pair x y d _ _ l r =>
    obtain ⟨a,rest,h,u,first⟩ := l valid nd room
    obtain ⟨b,_,g,v,second⟩ := r valid nd room
    cases h.unique g nd
    refine ⟨.pair a b,rest,h,.pair u v,fun extra => ?_⟩
    simp only [cost,fill,StateT.run_bind,Nat.add_assoc,spend_ok,first,second,
      Option.bind_eq_bind,Option.bind_some,guard,if_true]
    rw [← Nat.add_assoc,spend_ok]
    rfl
  | @fst a p d _ ih =>
    obtain ⟨e,rest,h,u,run⟩ := ih valid nd room
    refine ⟨.fst a e,rest,h,.fst u,fun extra => ?_⟩
    simp only [cost,fill,StateT.run_bind,Nat.add_assoc,spend_ok,run,Option.bind_eq_bind,Option.bind_some]
    rfl
  | @snd a p d _ ih =>
    obtain ⟨e,rest,h,u,run⟩ := ih valid nd room
    refine ⟨.snd a e,rest,h,.snd u,fun extra => ?_⟩
    simp only [cost,fill,StateT.run_bind,Nat.add_assoc,spend_ok,run,Option.bind_eq_bind,Option.bind_some]
    rfl

#print axioms Needs.allocate
#print axioms Takes.unique
#print axioms Takes.unchanged
end No.Routing.Proposal

import RawBounds
import LFRelativePlan

/- A family reference can share a port with its fully abstracted
   form only where every use consumes all the binders.
   Both terms remain explicit in the public source table. -/
namespace No.LFRelative.Eta
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (apps variables Ref refs lift instantiate aliases contract)
open EventText (closeLams)

def lexical : Raw → Bool
  | .var _ | .atom (_+3) => true
  | _ => false

def expand (n : Nat) (h : Raw) :=
  closeLams n (apps (lift n 0 h) (variables n 0))

def lambdas : Raw → Nat
  | .lam t => lambdas t + 1
  | _ => 0

theorem lambdas_expand {h : Raw} (lex : lexical h) (n : Nat) :
    lambdas (expand n h) = n := by
  have closed (a : Raw) (k : Nat) : lambdas (closeLams k a) = lambdas a + k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [closeLams,lambdas,ih,Nat.add_assoc]
  have spine (a : Raw) (xs : List Raw) (zero : lambdas a = 0) : lambdas (apps a xs) = 0 := by
    induction xs generalizing a with
    | nil => exact zero
    | cons x xs ih => exact ih (.app a x) rfl
  have lexicalHead : lambdas (lift n 0 h) = 0 := by
    cases h <;> first | rfl | contradiction
  rw [expand,closed,spine _ _ lexicalHead,Nat.zero_add]

#print axioms lambdas_expand

open EventText.CoreReduct (dimensions extent)

-- The compiler checks both limits before allocating the expansion.
theorem expand_dimensions {h : Raw} (lex : lexical h) (n : Nat) :
    dimensions (expand n h) = (3*n+1,2*n+1) := by
  have outer (k d : Nat) (t : Raw) :
      extent [] d (closeLams k t) =
        ((extent [] (d+k) t).1 + k,(extent [] (d+k) t).2 + k) := by
    induction k generalizing d with
    | zero => rfl
    | succ k ih =>
      rw [closeLams,extent,ih,show d+1+k = d+(k+1) by omega]
      simp [Index.Dimensions.next,Nat.add_assoc]
  have inner (xs : List Nat) (t : Raw) (p : 0 < (extent [] n t).2) :
      extent [] n (apps t (xs.map Raw.var)) =
        ((extent [] n t).1 + 2*xs.length,(extent [] n t).2 + xs.length) := by
    induction xs generalizing t with
    | nil => simp [apps]
    | cons i xs ih =>
      change extent [] n (apps (.app t (.var i)) (xs.map Raw.var)) = _
      have v : extent [] n (.var i) = (1,1) := by simp [extent]
      rw [ih _ (by rw [extent, v]; exact Nat.succ_pos _),extent,v]
      simp [Index.Dimensions.join,Nat.max_eq_left p]
      omega
  have leaf : extent [] n (lift n 0 h) = (1,1) := by
    cases h <;> first | contradiction | simp [extent,lift]
  rw [dimensions,expand,outer,Nat.zero_add]
  simp only [variables,Nat.add_zero]
  rw [inner _ _ (by rw [leaf]; decide),leaf,List.length_reverse,List.length_range]
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

#print axioms expand_dimensions

-- Count only applications on the current left spine. In particular,
-- aliases does not recurse into a lambda, so a use there is opaque.
def scan (i n pending : Nat) : Raw → Bool
  | .var j => decide (i = j → n ≤ pending)
  | .app f x => scan i n (pending+1) f && scan i n 0 x
  | .pi _ a b => scan i n 0 a && scan (i+1) n 0 b
  | .atom _ | .nat | .universe | .num _ => true
  | _ => false

def covered (i n : Nat) (body : Raw) := scan i n 0 body

def Related (body : Raw) (base actual : List Raw) :=
  ∀ i, Ref.bound i ∈ refs 0 body →
    Eliminators.read base i = Eliminators.read actual i ∨
      ∃ n, lexical (Eliminators.read base i) ∧
        Eliminators.read actual i = expand n (Eliminators.read base i) ∧ covered i n body

variable {q : Kernel.Grade} {a b x y : Raw} {base actual : List Raw}

theorem Related.domain (prior : Related (.pi q a b) base actual) :
    Related a base actual := by
  intro i hit
  rcases prior i (List.mem_append_left _ hit) with same|⟨n,head,eq,uses⟩
  · exact .inl same
  exact .inr ⟨n,head,eq,(Bool.and_eq_true_iff.mp uses).1⟩

theorem Related.push (prior : Related (.pi q a b) base actual)
    (next : Ref.bound 0 ∈ refs 0 b →
      x = y ∨ ∃ n, lexical x ∧ y = expand n x ∧ covered 0 n b) :
    Related b (x::base) (y::actual) := by
  intro i hit
  cases i with
  | zero => exact next hit
  | succ i =>
    have later := (Eliminators.refs_step 0 i b).mpr hit
    rcases prior i (List.mem_append_right _ later) with same|⟨n,head,eq,uses⟩
    · left; simpa [Eliminators.read] using same
    right
    have allow : covered (i+1) n b := (Bool.and_eq_true_iff.mp uses).2
    exact ⟨n,by simpa [Eliminators.read] using head,
      by simpa [Eliminators.read] using eq,allow⟩

#print axioms expand
#print axioms scan
#print axioms covered
#print axioms Related.domain
#print axioms Related.push

private theorem under (n d : Nat) (t : Raw) :
    instantiate [x] d (closeLams n t) = closeLams n (instantiate [x] (d+n) t) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [closeLams,instantiate,ih,closeLams]
    simp [Nat.add_assoc,Nat.add_comm 1]

-- Every supplied argument removes one lambda. The body is opened by
-- their reverse stack, even if the arguments themselves are open.
private theorem apply_lams (xs : List Raw) (t : Raw) :
    xs.foldl contract (closeLams xs.length t) = instantiate xs.reverse 0 t := by
  induction xs generalizing t with
  | nil => exact Eliminators.serial_parallel [] t
  | cons x xs ih =>
    rw [List.length_cons,List.foldl_cons,closeLams,contract,under,ih,List.reverse_cons,
      ← Eliminators.instantiate_last,List.length_reverse]

theorem apply_expand (xs : List Raw) (t : Raw) :
    xs.foldl contract (expand xs.length t) = apps t xs := by
  rw [expand,apply_lams,Eliminators.instantiate_apps]
  have head := Eliminators.cancel_lift xs.reverse [] 0 t
  rw [List.append_nil,List.length_reverse,← Eliminators.serial_parallel [],Eliminators.serial] at head
  have args := Eliminators.instantiate_variables xs [] []
  rw [List.nil_append,List.append_nil,List.length_nil] at args
  rw [head,args]

private theorem lift_close (d k n : Nat) (t : Raw) :
    lift d k (closeLams n t) = closeLams n (lift d (k+n) t) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [closeLams,lift,ih,closeLams]
    simp [Nat.add_assoc,Nat.add_comm 1]

private theorem lift_apps (d k : Nat) (t : Raw) (xs : List Raw) :
    lift d k (apps t xs) = apps (lift d k t) (xs.map (lift d k)) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih (.app t x)

theorem lift_expand (d n : Nat) (t : Raw) :
    lift d 0 (expand n t) = expand n (lift d 0 t) := by
  rw [expand,expand,lift_close,lift_apps]
  have vars : (variables n 0).map (lift d (0+n)) = variables n 0 := by
    conv => rhs; rw [← List.map_id (variables n 0)]
    apply List.map_congr_left
    intro x mem
    exact Eliminators.lift_fixed ((Eliminators.scoped_variables (by omega : n+0 ≤ 0+n) _ mem).no_bound)
  rw [vars,Eliminators.lift_comp t d n 0 n (Nat.le_refl _),Nat.add_comm n d]
  have inner := Eliminators.lift_comp t n d 0 0 (Nat.zero_le _)
  rw [show 0+0=0 from rfl] at inner
  rw [inner]

#print axioms apply_expand
#print axioms lift_expand

private theorem neutral (h : Raw) (xs : List Raw) (head : ∀ b, h ≠ .lam b) :
    xs.foldl contract h = apps h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons a xs ih =>
    have eq : contract h a = .app h a := by cases h <;> simp_all [contract]
    rw [List.foldl_cons,eq]
    exact ih (.app h a) (by simp)

private theorem saturated (h : Raw) (lex : lexical h) (d n : Nat) (args : List Raw)
    (enough : n ≤ args.length) :
    args.foldl contract (aliases primitive 1 (lift d 0 h)) =
      args.foldl contract (aliases primitive 1 (lift d 0 (expand n h))) := by
  have shape : (∃ i, h = .var i) ∨ (∃ i, h = .atom (i+3)) := by
    cases h <;> simp [lexical] at lex ⊢
    rename_i i
    match i with
    | 0 | 1 | 2 => contradiction
    | i+3 => exact ⟨_,rfl⟩
  have head : aliases primitive 1 (lift d 0 h) = lift d 0 h := by
    rcases shape with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [lift,aliases,Eliminators.expose,Eliminators.spine,primitive]
  have rigid : ∀ b, lift d 0 h ≠ .lam b := by
    rcases shape with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [lift]
  rw [lift_expand,head]
  cases n with
  | zero => simp [expand,variables,apps,closeLams,head]
  | succ n =>
    rw [show aliases primitive 1 (expand (n+1) (lift d 0 h)) = expand (n+1) (lift d 0 h) from rfl]
    have eq := apply_expand (args.take (n+1)) (lift d 0 h)
    rw [List.length_take_of_le enough] at eq
    generalize split : args.take (n+1) = front at eq
    have all := List.take_append_drop (n+1) args
    rw [split] at all
    rw [← all,List.foldl_append,List.foldl_append,eq,neutral _ _ rigid]

-- Substitutions agree literally off the permitted family positions.
-- For an application the argument is compared at zero pending calls,
-- and the common normalized argument extends the head's spine.
private theorem traverse (t : Raw) (d : Nat) (args : List Raw)
    (rel : ∀ i, Ref.bound i ∈ refs d t →
      Eliminators.read base i = Eliminators.read actual i ∨
        ∃ n, lexical (Eliminators.read base i) ∧
          Eliminators.read actual i = expand n (Eliminators.read base i) ∧
          scan (i+d) n args.length t) :
    args.foldl contract (aliases primitive 1 (instantiate base d t)) =
      args.foldl contract (aliases primitive 1 (instantiate actual d t)) := by
  induction t generalizing d args with
  | var j =>
    by_cases localVar : j < d
    · simp [instantiate,localVar]
    rw [instantiate,instantiate,if_neg localVar,if_neg localVar]
    rcases rel (j-d) (by simp [refs,localVar]) with same|⟨n,head,same,ok⟩
    · rw [same]
    rw [same]
    apply saturated _ head
    rw [scan,decide_eq_true_eq] at ok
    exact ok (by omega)
  | app f x hf hx =>
    have arg := hx d [] (by
      intro i mem
      rcases rel i (List.mem_append_right _ mem) with same|⟨n,head,same,ok⟩
      · exact .inl same
      exact .inr ⟨n,head,same,(Bool.and_eq_true_iff.mp ok).2⟩)
    simp only [List.foldl_nil] at arg
    rw [instantiate,instantiate,aliases,aliases,arg]
    apply hf d (aliases primitive 1 (instantiate actual d x)::args)
    intro i mem
    rcases rel i (List.mem_append_left _ mem) with same|⟨n,head,same,ok⟩
    · exact .inl same
    exact .inr ⟨n,head,same,(Bool.and_eq_true_iff.mp ok).1⟩
  | pi q a b ha hb =>
    have dom := ha d [] (by
      intro i mem
      rcases rel i (List.mem_append_left _ mem) with same|⟨n,head,same,ok⟩
      · exact .inl same
      exact .inr ⟨n,head,same,(Bool.and_eq_true_iff.mp ok).1⟩)
    have cod := hb (d+1) [] (by
      intro i mem
      rcases rel i (List.mem_append_right _ mem) with same|⟨n,head,same,ok⟩
      · exact .inl same
      exact .inr ⟨n,head,same,(Bool.and_eq_true_iff.mp ok).2⟩)
    simp only [List.foldl_nil] at dom cod
    rw [instantiate,instantiate,aliases,aliases,dom,cod]
  | «universe» | atom | nat | num | lt | ne | add | mul | decide => rfl
  | _ =>
    congr 2
    apply Eliminators.agree
    intro i mem
    rcases rel i mem with same|⟨_,_,_,bad⟩
    · exact same
    contradiction

theorem Related.aliases {t : Raw} (rel : Related t base actual) :
    aliases primitive 1 (instantiate base 0 t) = aliases primitive 1 (instantiate actual 0 t) :=
  traverse t 0 [] rel

#print axioms Related.aliases


-- A port unused by the suffix may take an arbitrary checked operand.
-- Crossing it during simultaneous substitution leaves exactly one lift.
theorem independent (free : Ref.bound 0 ∉ refs 0 b) (args : List Raw) (x : Raw) :
    instantiate args 1 b = lift 1 0 (instantiate (x::args) 0 b) := by
  suffices ∀ d, Ref.bound 0 ∉ refs d b →
      instantiate args (d+1) b = lift 1 d (instantiate (x::args) d b) from this 0 free
  clear free
  intro d absent
  induction b generalizing d with
  | var i =>
    by_cases low : i < d
    · simp [instantiate,low,show i < d+1 by omega,lift]
    obtain ⟨j,rfl⟩ : ∃ j, i = j+d+1 := by
      simp [refs,low] at absent
      exact ⟨i-d-1,by omega⟩
    have shifted (t : Raw) : lift 1 d (lift d 0 t) = lift (d+1) 0 t := by
      simpa using Eliminators.lift_comp t 1 d 0 d (Nat.le_refl _)
    simp [instantiate,show ¬j+d+1 < d+1 by omega,show ¬j+d+1 < d by omega,
      show j+d+1-d=j+1 by omega,Eliminators.read,shifted]
  | _ => simp_all [refs,instantiate,lift]

#print axioms independent

-- The two added binders are consumed in declaration order. The head
-- is the same ambient local, moved under both lambdas.
#guard Id.run do
  let a := Raw.pi .many .nat (.pi .many .nat .universe)
  let σ : Eliminators.Signature := ⟨primitive,fun _ => none,[(.zero,a)],1⟩
  let f := Raw.var 0
  let full := expand 2 f
  let swapped := Raw.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1)))
  let use := fun head => Raw.app (.app head (.num 4)) (.num 7)
  let below := Raw.pi .zero .nat (.app (.app (.var 1) (.var 0)) (.num 2))
  return full == .lam (.lam (.app (.app (.var 2) (.var 1)) (.var 0))) &&
    (σ.check a f).isSome && (σ.check a full).isSome &&
    decide (σ.agrees (use f) (use full)) && !decide (σ.agrees (use f) (use swapped)) &&
    covered 0 2 below &&
    decide (σ.agrees (instantiate [f] 0 below) (instantiate [full] 0 below)) &&
    !covered 0 2 (.app f (.num 4)) && !covered 0 2 (.app (.atom 3) f) &&
    !covered 0 2 (.lam (use (.var 1))) && !lexical voidTy

end No.LFRelative.Eta

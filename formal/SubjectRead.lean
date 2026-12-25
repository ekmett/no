import SubjectMethods
import InductionArm

/- Read a closed subject directly from a constructor application.
   Natural fields use the bounded arithmetic reader. A child must
   have the family and address expected at that point in the spine.
   Other field types require a separate interpretation. -/
namespace No.IndexPositive.Subject
open EventText Index IndexEvents
open Explicit (Raw)
open Eliminators (apps spine)

private def numeral (x : Ix) : Option Nat := do
  guard (IndexEvents.arithmetic x).isSome
  ground x

def natural (t : Raw) : Option Nat := (parseIndex t).bind numeral

private def values (ρ : Env) : Args → Option (List Nat)
  | .nil => some []
  | .nat x xs => return (← numeral (replace (Ix.lit ∘ ρ) x)) :: (← values ρ xs)
  | .ty .. => none

private def location (k : Nat) (ρ : Env) (a : Ty) :=
  (direct k a).bind (values ρ)

private abbrev Reader := Raw → Option (List Nat × Subject)

private def fields (child : Reader) (k : Nat) : Env → Ty → List Raw → Option (List Nat × Fields)
  | ρ,a,[] => return (← location k ρ a,[])
  | ρ,.pi q b,x::xs => do
    let n ← natural x
    let (result,tail) ← fields child k (Core.cons n ρ) b xs
    return (result,.natural q n :: tail)
  | ρ,.arr q a b,x::xs => do
    let js ← location k ρ a
    let (ns,value) ← child x
    guard (js = ns)
    let (result,tail) ← fields child k ρ b xs
    return (result,.child q (address ns) value :: tail)
  | _,_,_ => none
termination_by structural _ _ xs => xs

private def readAt (d : DataBlock) : Nat → Reader
  | 0,_ => none
  | n+1,t => do
    let (.atom key,args) := spine t | failure
    let j := key/3-d.first
    guard (key = objectKey (d.first+j))
    let (_,f) ← d.ctors[j]?
    let a ← readTy [] f
    let (ns,fs) ← fields (readAt d n) d.family.id (fun _ => 0) a args
    return (ns,.node d.family.id (d.first+j) fs)

def read (d : DataBlock) := readAt d 256

variable {d : DataBlock} {k : Nat} {ρ : Env} {a : Ty} {ns : List Nat}
  {fs : Fields} {xs : List Raw} {t : Raw} {v : Subject}

private theorem ground_normal {x : Ix} {n : Nat} (hit : ground x = some n) :
    x.normal = .lit n := by
  induction x generalizing n with
  | var => contradiction
  | lit => cases hit; rfl
  | add _ _ ih ik | mul _ _ ih ik =>
    simp [ground,Option.bind_eq_some_iff] at hit
    obtain ⟨_,l,_,r,rfl⟩ := hit
    simp [Ix.normal,ih l,ik r]

theorem natural_normal {x n} (hit : natural x = some n) :
    ∃ e, x = indexRaw e ∧ e.normal = .lit n := by
  simp [natural,numeral,Option.bind_eq_some_iff] at hit
  obtain ⟨e,parsed,_,ok⟩ := hit
  exact ⟨e,parseIndex_iff.mp parsed,ground_normal ok⟩

theorem natural_exact {x n} (hit : natural x = some n) :
    ∃ e, x = indexRaw e ∧ ∀ ρ, eval ρ e = n := by
  obtain ⟨e,rfl,ok⟩ := natural_normal hit
  exact ⟨e,rfl,fun ρ => by rw [← Ix.eval_normal,ok]; rfl⟩

private theorem values_exact {as : Args} {ns : List Nat} (hit : values ρ as = some ns) (k : Nat) :
    FreeArgs k as ∧ ∀ W δ μ, arguments (atoms W) (families W) ρ δ μ as = address ns := by
  cases as with
  | nil => cases hit; exact ⟨trivial,fun _ _ _ => rfl⟩
  | ty => contradiction
  | nat x xs =>
    simp [values,numeral,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨u,⟨_,val⟩,rest,tail,rfl⟩ := hit
    obtain ⟨free,output⟩ := values_exact (as:=xs) tail k
    have eq : eval ρ x = u := by
      have done := ground_ok val ρ
      rw [eval_replace] at done
      exact done
    exact ⟨free,fun W δ μ => by rw [arguments,eq,output W δ μ]; rfl⟩

termination_by structural as

private theorem location_exact (ok : location k ρ a = some ns) :
    ∃ as, At k a as ∧ FreeArgs k as ∧
      ∀ W δ μ, arguments (atoms W) (families W) ρ δ μ as = address ns := by
  obtain ⟨xs,directAt,valuesAt⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨xs,?_,values_exact valuesAt k⟩
  cases a with
  | base x =>
    cases x <;> simp [direct] at directAt
    exact directAt.2 ▸ .atom directAt.1
  | family => simp [direct] at directAt; exact directAt.2 ▸ .family directAt.1
  | _ => contradiction



-- The recursive judgment records a constructor at the exact term,
-- including every field and all nested child occurrences.
mutual
  inductive Concrete (d : DataBlock) : Raw → List Nat → Subject → Prop where
    | node {j name f a args ns fs} :
      d.ctors[j]? = some (name,f) → readTy [] f = some a →
      (∀ W δ μ, Build d.family.id W (member d W) (address ns) (fun _ => 0) δ μ a fs) →
      Matches d args fs →
      Concrete d (apps (.atom (objectKey (d.first+j))) args) ns
        (.node d.family.id (d.first+j) fs)

  inductive Matches (d : DataBlock) : List Raw → Fields → Prop where
    | nil : Matches d [] []
    | natural {x n xs fs q} : Subject.natural x = some n → Matches d xs fs →
        Matches d (x::xs) (.natural q n :: fs)
    | child {x ns v xs fs q} : Concrete d x ns v → Matches d xs fs →
        Matches d (x::xs) (.child q (address ns) v :: fs)
end

theorem Concrete.member (hit : Concrete d t ns v) (W) :
    Subject.member d W (address ns) v := by
  cases hit with
  | @node j name f a args ns fs slot form build _ =>
    apply member_iff.mpr
    exact ⟨j,name,f,a,_,_,_,fs,slot,form,rfl,build W (fun _ => False) (fun _ _ => False)⟩

theorem Matches.length (hit : Matches d xs fs) : xs.length = fs.length := by
  induction xs generalizing fs with
  | nil => cases hit; rfl
  | cons x xs ih =>
    cases hit with
    | natural _ next | child _ next => exact congrArg Nat.succ (ih next)

private theorem fields_ok {child : Reader}
    (checked : ∀ {t ns v}, child t = some (ns,v) → Concrete d t ns v)
    (ok : fields child d.family.id ρ a xs = some (ns,fs)) :
    Matches d xs fs ∧ ∀ W δ μ, Build d.family.id W (member d W) (address ns) ρ δ μ a fs := by
  induction xs generalizing ρ a ns fs with
  | nil =>
    simp [fields,Option.bind_eq_some_iff] at ok
    obtain ⟨_,atIndex,rfl,rfl⟩ := ok
    obtain ⟨args,hit,free,eq⟩ := location_exact atIndex
    exact ⟨.nil,fun W δ μ => .result hit free (eq W δ μ)⟩
  | cons x xs ih =>
    cases a <;> try contradiction
    case pi q b =>
      simp [fields,Option.bind_eq_some_iff] at ok
      obtain ⟨n,actual,_,tail,next,rfl,rfl⟩ := ok
      obtain ⟨matching,build⟩ := ih next
      exact ⟨.natural actual matching,fun W δ μ => .natural (build W δ μ)⟩
    case arr q dom b =>
      simp [fields,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨js,atIndex,_,v,childAt,rfl,_,tail,next,rfl,rfl⟩ := ok
      obtain ⟨args,hit,free,eq⟩ := location_exact atIndex
      obtain ⟨matching,build⟩ := ih next
      have term := checked childAt
      refine ⟨.child term matching,?_⟩
      intro W δ μ
      rw [← eq W δ μ]
      exact .child hit free (by rw [eq]; exact term.member W) (build W δ μ)

theorem read_concrete (ok : read d t = some (ns,v)) : Concrete d t ns v := by
  unfold read at ok
  generalize 256 = fuel at ok
  induction fuel generalizing t ns v with
  | zero => contradiction
  | succ n ih =>
    rw [readAt] at ok
    split at ok <;> try contradiction
    rename_i key args head
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨eq,name,f,hit,a,ready,_,fs,done,rfl,rfl⟩ := ok
    generalize key/3-d.first = ordinal at *
    obtain ⟨matching,built⟩ := fields_ok (fun {_ _ _} => ih) done
    have raw := Eliminators.spine_eq t
    rw [head] at raw
    rw [← raw]
    simp only
    rw [eq]
    exact .node hit ready built matching

theorem read_member (ok : read d t = some (ns,v)) (W) :
    Subject.member d W (address ns) v := (read_concrete ok).member W


def charge : Field Subject → Kernel.Grade
  | .natural q _ | .child q .. | .premise q => q
  | .typeArg _ | .motiveArg .. => .zero

theorem Build.grades {X : Fiber} {W i ρ δ μ} (h : Build k W X i ρ δ μ a fs) :
    fs.map charge = CaseFlow.mixedGrades a := by
  induction h with
  | result hit => cases hit <;> rfl
  | natural _ ih | typeArg _ ih | motiveArg _ ih | premise _ _ _ ih | child _ _ _ _ ih =>
    simp only [List.map_cons,charge,ih,CaseFlow.mixedGrades]

theorem Build.declared_grades {X : Fiber} {W i ρ δ μ} {f}
    (h : Build k W X i ρ δ μ a fs) (typed : readTy [] f = some a) :
    fs.map charge = CaseFlow.grades f := by
  simp [readTy,guard,Option.bind_eq_some_iff] at typed
  exact h.grades.trans (CaseFlow.ix_grades f typed.2.1).1.symm

theorem read_exact (ok : read d t = some (ns,v)) :
    ∃ j name f args fields, d.ctors[j]? = some (name,f) ∧
      t = apps (.atom (objectKey (d.first+j))) args ∧
      v = .node d.family.id (d.first+j) fields ∧ Matches d args fields ∧
      fields.map charge = CaseFlow.grades f ∧
      args.length = (Eliminators.telescope f.dataRaw).1.length := by
  cases read_concrete ok with
  | node slot form build seen =>
    have exact := (build (fun _ _ => False) (fun _ => False) noMotives).declared_grades form
    refine ⟨_,_,_,_,_,slot,rfl,rfl,seen,exact,?_⟩
    have size := congrArg List.length exact
    rw [CaseFlow.grades,List.length_map,List.length_map] at size
    exact seen.length.trans size

#print axioms natural_normal
#print axioms natural_exact
#print axioms read_concrete
#print axioms read_member
#print axioms Build.declared_grades
#print axioms read_exact
end No.IndexPositive.Subject

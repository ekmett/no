import CoreGraphShape
import SourceGraph
import DecimalText

/- The emitted table is paired with a proof-only array of the raw
   terms denoted by its rows. Every reference points into the prefix
   that was present before the row was pushed. -/
namespace No.CoreGraph
set_option autoImplicit false
open Explicit (Raw)
open EventText (Header TermRow Rows emit indexBody objectKey)
open EventText.CoreReduct (dimensions extent)

theorem extent_empty (t : Raw) (d : Nat) : extent [] d t = dimensions t := by
  unfold dimensions
  suffices ∀ i j, extent [] i t = extent [] j t from this d 0
  induction t <;> intros <;> simp [extent] <;> grind

inductive Entry (h : Header) (xs : Array Raw) : TermRow → Raw → Prop where
  | var {j} : j < 256 → Entry h xs (.syntaxRow ["var",toString j]) (.var j)
  | global {j} : j < h.objects.length → Entry h xs (.object j) (.atom (objectKey j))
  | lam {i : Nat} {x} : xs[i]? = some x → Entry h xs (.syntaxRow ["lam",toString i]) (.lam x)
  | proj {i : Nat} {side x} : xs[i]? = some x →
      Entry h xs (.syntaxRow [if side then "fst" else "snd",toString i]) (.proj side x)
  | app {i j : Nat} {x y} : xs[i]? = some x → xs[j]? = some y →
      Entry h xs (.syntaxRow ["app",toString i,toString j]) (.app x y)
  | pair {i j : Nat} {x y} : xs[i]? = some x → xs[j]? = some y →
      Entry h xs (.syntaxRow ["pair",toString i,toString j]) (.pair x y)

inductive History (h : Header) : Array TermRow → Array Raw → Prop where
  | nil : History h #[] #[]
  | push {rs xs r t} : History h rs xs → Entry h xs r t →
      (∀ j, r = .object j → .object j ∉ rs) →
      (dimensions t).1 ≤ 16384 → (dimensions t).2 ≤ 256 →
      History h (rs.push r) (xs.push t)

variable {h : Header} {xs ys : Array Raw} {r : TermRow} {t : Raw} {s : Rows}

theorem History.size {rs} (log : History h rs xs) : rs.size = xs.size := by
  induction log <;> simp_all

private abbrev Key := Option Nat × List String

private def key : TermRow → Key
  | .object n => (some n,[])
  | .syntaxRow fields => (none,fields)
  | .omitted => (none,[])

-- The same intern key always describes the same syntax in a fixed
-- prefix. No injectivity assumption on the hash function is needed.
private def meaning (xs : Array Raw) : Key → Option Raw
  | (some n,_) => some (.atom (objectKey n))
  | (none,["var",x]) => return .var (← x.toNat?)
  | (none,["lam",x]) => do return .lam (← xs[← x.toNat?]?)
  | (none,["fst",x]) => do return .proj true (← xs[← x.toNat?]?)
  | (none,["snd",x]) => do return .proj false (← xs[← x.toNat?]?)
  | (none,["app",x,y]) => do return .app (← xs[← x.toNat?]?) (← xs[← y.toNat?]?)
  | (none,["pair",x,y]) => do return .pair (← xs[← x.toNat?]?) (← xs[← y.toNat?]?)
  | _ => none

private theorem Entry.meaning_eq (e : Entry h xs r t) : meaning xs (key r) = some t := by
  cases e with
  | @proj i side x hit => cases side <;> simp_all [meaning,key,DecimalText.read_nat]
  | _ => simp_all [meaning,key,DecimalText.read_nat]

private def Extends (xs ys : Array Raw) := ∀ (i : Nat) x, xs[i]? = some x → ys[i]? = some x

private theorem Entry.lift (e : Entry h xs r t) (ext : Extends xs ys) : Entry h ys r t := by
  cases e <;> constructor <;> first | assumption | exact ext _ _ (by assumption)

private structure Good (h : Header) (s : Rows) (xs : Array Raw) : Prop where
  log : History h s.terms xs
  cached : ∀ k i, s.shared[k]? = some i → ∃ r t, key r = k ∧ xs[i]? = some t ∧ Entry h xs r t
  objects : ∀ j, .object j ∈ s.terms → s.shared[key (.object j)]? ≠ none

private theorem Good.push (ok : Good h s xs) (e : Entry h xs r t)
    (fresh : s.shared[key r]? = none) (sz : (dimensions t).1 ≤ 16384)
    (dep : (dimensions t).2 ≤ 256) :
    Good h ⟨s.terms.push r,s.shared.insert (key r) s.terms.size⟩ (xs.push t) := by
  have ext : Extends xs (xs.push t) := by
    intro i x atI
    have lt := (Array.getElem?_eq_some_iff.mp atI).choose
    simp [Array.getElem?_push,Nat.ne_of_lt lt,atI]
  constructor
  · exact .push ok.log e (by rintro j rfl hj; exact ok.objects j hj fresh) sz dep
  · intro k i hit
    simp only [Std.HashMap.getElem?_insert,beq_iff_eq] at hit
    split at hit
    · next eq =>
      cases hit
      exact ⟨r,t,eq,by simp [ok.log.size],e.lift ext⟩
    · obtain ⟨a,b,eq,atI,entry⟩ := ok.cached _ _ hit
      exact ⟨a,b,eq,ext _ _ atI,entry.lift ext⟩
  · intro j mem
    simp only [Std.HashMap.getElem?_insert,beq_iff_eq]
    split
    · simp
    · next ne =>
      rcases Array.mem_push.mp mem with old|rfl
      · exact ok.objects j old
      exact False.elim (ne rfl)

private theorem emit_eq (s : Rows) (e : Entry h xs r t) :
    (emit r).run s =
      match s.shared[key r]? with
      | some i => some (i,s)
      | none => if s.terms.size < 16384 then
          some (s.terms.size,⟨s.terms.push r,s.shared.insert (key r) s.terms.size⟩)
        else none := by
  cases hit : s.shared[key r]? <;> cases r <;> try cases e
  all_goals
    simp only [key] at hit
    simp [emit,StateT.run_bind,hit,guard] <;> split <;> rfl

private theorem emitted (ok : Good h s xs) (e : Entry h xs r t)
    (room : xs.size < 16384) (sz : (dimensions t).1 ≤ 16384)
    (dep : (dimensions t).2 ≤ 256) :
    ∃ i out, ∃ ys : Array Raw, (emit r).run s = some (i,out) ∧ Good h out ys ∧
      ys[i]? = some t ∧ Extends xs ys ∧ ys.size ≤ xs.size+1 := by
  rw [emit_eq s e]
  cases hit : s.shared[key r]? with
  | none =>
    have lt : s.terms.size < 16384 := by rw [ok.log.size]; exact room
    refine ⟨s.terms.size,_,xs.push t,if_pos lt,ok.push e hit sz dep,by simp [ok.log.size],?_,by simp⟩
    intro i x atI
    have hi := (Array.getElem?_eq_some_iff.mp atI).choose
    simp [Array.getElem?_push,Nat.ne_of_lt hi,atI]
  | some i =>
    obtain ⟨r',u,same,a,b⟩ := ok.cached _ _ hit
    have eq := b.meaning_eq
    rw [same,e.meaning_eq] at eq
    cases eq
    exact ⟨i,s,xs,rfl,ok,a,fun _ _ => id,by omega⟩

theorem lam_dims (x : Raw) :
    dimensions (.lam x) = ((dimensions x).1+1,(dimensions x).2+1) := by
  change Index.Dimensions.next (extent [] 1 x) = _
  rw [extent_empty]
  rfl

private theorem indexed_aux {d fuel : Nat} (plain : Plain h d t) (good : Good h s xs)
    (room : xs.size + (dimensions t).1 ≤ 16384) (depth : (dimensions t).2 ≤ fuel)
    (scope : d+fuel ≤ 256) :
    ∃ i out, ∃ ys : Array Raw, (indexBody h fuel t).run s = some (i,out) ∧ Good h out ys ∧
      ys[i]? = some t ∧ Extends xs ys ∧ ys.size ≤ xs.size+(dimensions t).1 := by
  induction plain generalizing xs s fuel with
  | @var d j bound =>
    simp [dimensions,extent] at depth room
    cases fuel with
    | zero => omega
    | succ f =>
      rw [indexBody]
      exact emitted good (.var (by omega : j < 256)) (by omega) (by simp [dimensions,extent])
        (by simp [dimensions,extent])
  | @global d j valid =>
    simp [dimensions,extent] at depth room
    cases fuel with
    | zero => omega
    | succ f =>
      have div : objectKey j / 3 = j := by unfold objectKey; omega
      simp only [indexBody,div,if_true,bind_pure]
      exact emitted good (.global valid) (by omega) (by simp [dimensions,extent]) (by simp [dimensions,extent])
  | @lam d x child ih =>
    rw [lam_dims] at depth room ⊢
    cases fuel with
    | zero => omega
    | succ f =>
      obtain ⟨a,r,ys,em,prior,atA,ext,cost⟩ := ih (fuel:=f) good (by omega) (by omega) (by omega)
      obtain ⟨i,out,zs,yes,valid,here,more,len⟩ :=
        emitted prior (.lam atA) (by omega) (by rw [lam_dims]; omega) (by rw [lam_dims]; omega)
      exact ⟨i,out,zs,by simp [indexBody,StateT.run_bind,em,yes],valid,here,
        fun _ _ hit => more _ _ (ext _ _ hit),by omega⟩
  | @proj d side x child ih =>
    change (dimensions x).2 + 1 ≤ fuel at depth
    change xs.size + ((dimensions x).1 + 1) ≤ _ at room
    cases fuel with
    | zero => omega
    | succ f =>
      obtain ⟨a,r,ys,em,prior,atA,ext,cost⟩ := ih (fuel:=f) good (by omega) (by omega) (by omega)
      obtain ⟨i,out,zs,yes,valid,here,more,len⟩ :=
        emitted prior (.proj (side:=side) atA) (by omega)
          (by change (dimensions x).1+1 ≤ _; omega) (by change (dimensions x).2+1 ≤ _; omega)
      exact ⟨i,out,zs,by simp [indexBody,StateT.run_bind,em,yes],valid,here,
        fun _ _ hit => more _ _ (ext _ _ hit),by change _ ≤ xs.size + ((dimensions x).1+1); omega⟩
  | @app d x y _ _ ihx ihy | @pair d x y _ _ ihx ihy =>
    change max (dimensions x).2 (dimensions y).2 + 1 ≤ fuel at depth
    change xs.size + ((dimensions x).1 + (dimensions y).1 + 1) ≤ _ at room
    cases fuel with
    | zero => omega
    | succ f =>
      obtain ⟨a,r,ys,ea,prior,atA,ext,cost⟩ := ihx (fuel:=f) good (by omega) (by omega) (by omega)
      obtain ⟨b,u,zs,eb,prior',atB,ext',cost'⟩ := ihy (fuel:=f) prior (by omega) (by omega) (by omega)
      have atA' := ext' _ _ atA
      have sz : (dimensions x).1 + (dimensions y).1 + 1 ≤ 16384 := by omega
      have dep : max (dimensions x).2 (dimensions y).2 + 1 ≤ 256 := by omega
      first
      | obtain ⟨i,out,ws,yes,valid,here,more,len⟩ :=
          emitted prior' (.app atA' atB) (by omega) sz dep
        exact ⟨i,out,ws,by simp [indexBody,StateT.run_bind,ea,eb,yes],valid,here,
          fun _ _ hit => more _ _ (ext' _ _ (ext _ _ hit)),
          by change _ ≤ xs.size + ((dimensions x).1+(dimensions y).1+1); omega⟩
      | obtain ⟨i,out,ws,yes,valid,here,more,len⟩ :=
          emitted prior' (.pair atA' atB) (by omega) sz dep
        exact ⟨i,out,ws,by simp [indexBody,StateT.run_bind,ea,eb,yes],valid,here,
          fun _ _ hit => more _ _ (ext' _ _ (ext _ _ hit)),
          by change _ ≤ xs.size + ((dimensions x).1+(dimensions y).1+1); omega⟩

theorem rows (ok : Plain h 0 t) (size : (dimensions t).1 ≤ 16384)
    (depth : (dimensions t).2 ≤ 256) :
    ∃ i out, ∃ xs : Array Raw, (indexBody h 256 t).run {} = some (i,out) ∧
      History h out.terms xs ∧ xs[i]? = some t ∧ xs.size ≤ 16384 := by
  have empty : Good h {} #[] := ⟨.nil,by simp,by simp⟩
  obtain ⟨i,out,ys,em,good,root,_,cost⟩ :=
    indexed_aux ok empty (by simpa using size) depth (by decide)
  exact ⟨i,out,ys,em,good.log,root,by simp at cost; omega⟩

#print axioms rows
end No.CoreGraph

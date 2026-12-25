import WordQuestion

/- Clip the old disagreement window at one physical wire. Fixed
   exclusions apply to the original endpoints. The first admissible
   equality in incident order remains available for the next hop. -/
namespace No.WordPool.Review
open Centered SharedCalc.Pooled AffineView Separator Views

private structure Mask where
  range : Region := ⟨some (single 0),none,[]⟩
  left : Bool := true
  right : Bool := true

private def tighten (s : Store) (m : Mask) (a b : Option Word) : Option Mask := do
  let l ← Views.tighten s true m.range.low a
  let u ← Views.tighten s false m.range.high b
  return {m with range := ⟨l,u,m.range.excluded⟩}

private def peer (i x y : Nat) := if x = i then y else x

private def neighbor (fixed : Nat → Option Word) (i : Nat) (previous : Option Nat) :
    Incidence.Factor → Option Nat
  | .equal x y =>
    let j := peer i x y
    if (fixed j).isNone && j != i && some j != previous then some j else none
  | _ => none

private def adjust (h : Hash) (s : Store) (strict lower : Bool) (a : Word) :=
  if strict then operation h s (if lower then .add else .sub) a (single 1)
  else some (a,s)

private def compare (h : Hash) (s : Store) (m : Mask) (strict lower : Bool) (w : Option Word) :
    Option (Mask × Store) := do
  let some a := w | return (m,s)
  let (b,t) ← adjust h s strict lower a
  let out ← if lower then tighten t m (some b) none else tighten t m none (some b)
  return (out,t)

private def step (h : Hash) (s : Store) (fixed : Nat → Option Word) (i : Nat)
    (q : Question) (m : Mask) : Incidence.Factor → Option (Mask × Store)
  | .equal x y => do
    let w := fixed (peer i x y)
    return (← tighten s m w w,s)
  | .different x y =>
    match fixed (peer i x y) with
    | none => some (m,s)
    | some k => some ({m with left := m.left && q.low != k, right := m.right && q.high != k},s)
  | .less x y => compare h s m true (y == i) (fixed (peer i x y))
  | .atMost x y => compare h s m false (y == i) (fixed (peer i x y))
  | .between lo hi j => do
    if i = j then return (← tighten s m (fixed lo) (fixed hi),s)
    return (m,s)
  | _ => some (m,s)

private def scan (h : Hash) (fixed : Nat → Option Word) (i : Nat) (prev : Option Nat)
    (q : Question) : Store → Mask → Option Nat → Incidence.Graph →
      Option (Mask × Option Nat × Store)
  | s,m,next,[] => some (m,next,s)
  | s,m,next,f::fs => do
    let (n,t) ← step h s fixed i q m f
    scan h fixed i prev q t n (next <|> neighbor fixed i prev f) fs

private def finish (s : Store) (q : Question) (m : Mask) : Option (Option Question) := do
  if q.points then
    let left := m.left && (← allows s m.range q.low)
    let right := m.right && (← allows s m.range q.high)
    if !(left || right) then return none
    return some ⟨true,if left then q.low else q.high,if right then q.high else q.low⟩
  -- A clipped singleton may have come from a wider span. Only the
  -- original singleton has had its one value checked against holes.
  let some l ← Views.tighten s true m.range.low (some q.low) | failure
  let some u ← Views.tighten s false m.range.high (some q.high) | failure
  if (← Arithmetic.lessSigned s u l) || (q.low == q.high && !m.left) then return none
  return some ⟨false,l,u⟩

def clip (h : Hash) (s : Store) (fixed : Nat → Option Word) (i : Nat)
    (previous : Option Nat) (q : Question) (fs : Incidence.Graph) :
    Option (Option Question × Option Nat × Store) := do
  let (m,next,t) ← scan h fixed i previous q s {} none fs
  return (← finish t q m,next,t)

variable {h : Hash} {s t : Store} {fixed : Nat → Option Word} {i : Nat} {previous : Option Nat}
  {q : Question} {m : Mask} {l u x y : Int} {v : Values} {fs : Incidence.Graph}

private structure Good (s : Store) (m : Mask) (l u x : Int) : Prop where
  bounds : ∃ d, Represents s m.range d ∧ d.allows x
  left : x = l → m.left = true
  right : x = u → m.right = true

private theorem Good.kept (g : Good s m l u x) (old : Preserves s.values t.values) :
    Good t m l u x := by
  obtain ⟨d,rep,hit⟩ := g.bounds
  exact ⟨⟨d,rep.kept old,hit⟩,g.left,g.right⟩

private theorem cut_ok (live : History h s) (g : Good s m l u x)
    {a b : Option Word} {p r : Option Int} (left : Views.Reads s a p) (right : Views.Reads s b r)
    (lower : ∀ z ∈ p, z ≤ x) (upper : ∀ z ∈ r, x ≤ z) :
    ∃ n, tighten s m a b = some n ∧ Good s n l u x := by
  obtain ⟨d,rep,hit⟩ := g.bounds
  obtain ⟨low,lo,okL⟩ := tighten_ok live rep.low left true
  obtain ⟨high,hi,okH⟩ := tighten_ok live rep.high right false
  let extra : Domain := ⟨p,r,[]⟩
  refine ⟨{m with range := ⟨low,high,m.range.excluded⟩},by simp [tighten,lo,hi],?_⟩
  refine ⟨⟨d.intersect extra,⟨okL,okH,?_⟩,(d.intersect_iff extra x).mpr
    ⟨hit,lower,upper,by simp [extra]⟩⟩,g.left,g.right⟩
  simpa [Domain.intersect,extra] using rep.excluded

private theorem compare_ok (live : History h s) (room : s.values.size < radix)
    (g : Good s m l u x) (strict lower : Bool) {w : Option Word}
    (read : ∀ a, w = some a → Live s a y)
    (bound : if lower then (if strict then y+1 else y) ≤ x else x ≤ (if strict then y-1 else y)) :
    ∃ n t, compare h s m strict lower w = some (n,t) ∧ Growth h s t 1 ∧ Good t n l u x := by
  cases w with
  | none => exact ⟨m,s,rfl,.refl live _,g⟩
  | some a =>
    have adjusted : ∃ b t,
        adjust h s strict lower a = some (b,t) ∧ Growth h s t 1 ∧
        Live t b (if strict then (if lower then y+1 else y-1) else y) := by
      cases strict
      · exact ⟨a,s,rfl,.refl live _,read a rfl⟩
      · obtain ⟨b,t,call,held,more⟩ := applied live room
          (if lower then .add else .sub) (read a rfl) (literal s 1)
        exact ⟨b,t,call,more,by cases lower <;> simpa [SignedText.Op.eval] using held⟩
    obtain ⟨b,t,call,more,held⟩ := adjusted
    cases lower with
    | false =>
      obtain ⟨n,cut,ok⟩ := cut_ok more.live (g.kept more.same) (a:=none) (p:=none)
        (b:=some b) (r:=some _) trivial held (by simp) (by simpa using bound)
      exact ⟨n,t,by simp [compare,call,cut],more,ok⟩
    | true =>
      obtain ⟨n,cut,ok⟩ := cut_ok more.live (g.kept more.same) (b:=none) (r:=none)
        (a:=some b) (p:=some _) held trivial (by simpa using bound) (by simp)
      exact ⟨n,t,by simp [compare,call,cut],more,ok⟩

private theorem reads (known : ∀ j w, fixed j = some w → Live s w (v j)) (j : Nat) :
    Views.Reads s (fixed j) ((fixed j).map fun _ => (v j : Int)) := by
  cases got : fixed j with
  | none => trivial
  | some a => exact known _ _ got

private theorem step_ok (live : History h s) (room : s.values.size < radix)
    (known : ∀ j w, fixed j = some w → Live s w (v j))
    (lo : Live s q.low l) (hi : Live s q.high u) (g : Good s m l u (v i))
    {f : Incidence.Factor} (atWire : i ∈ f.ports) (valid : f.holds v) :
    ∃ n t, step h s fixed i q m f = some (n,t) ∧ Growth h s t 1 ∧ Good t n l u (v i) := by
  cases f with
  | domain | define => exact ⟨m,s,rfl,.refl live _,g⟩
  | between a b j =>
    by_cases same : i = j
    · subst j
      change v a ≤ v i ∧ v i ≤ v b at valid
      obtain ⟨n,call,ok⟩ := cut_ok live g (reads known a) (reads known b)
        (by cases fixed a <;> simp [valid.1]) (by cases fixed b <;> simp [valid.2])
      exact ⟨n,s,by simp [step,call],.refl live _,ok⟩
    · exact ⟨m,s,by simp [step,same],.refl live _,g⟩
  | equal a b =>
    have eq : v (peer i a b) = v i := by
      simp [Incidence.Factor.ports,Incidence.Factor.holds,peer] at atWire valid ⊢
      grind
    have r := reads known (peer i a b)
    rw [eq] at r
    obtain ⟨n,call,ok⟩ := cut_ok live g r r
      (by cases fixed (peer i a b) <;> simp) (by cases fixed (peer i a b) <;> simp)
    exact ⟨n,s,by simp [step,call],.refl live _,ok⟩
  | different a b =>
    have ne : v i ≠ v (peer i a b) := by
      simp [Incidence.Factor.ports,Incidence.Factor.holds,peer] at atWire valid ⊢
      grind
    cases slot : fixed (peer i a b) with
    | none => exact ⟨m,s,by simp [step,slot],.refl live _,g⟩
    | some k =>
      have distinct {w z} (held : Live s w z) (eq : (v i : Int) = z) : w ≠ k := by
        intro sameWord
        have value : z = (v (peer i a b) : Int) := (SharedCalc.Pooled.same live held
          (known _ _ slot)).mp sameWord
        omega
      let out := {m with left := m.left && q.low != k,right := m.right && q.high != k}
      refine ⟨out,s,by simp [step,slot,out],.refl live _,g.bounds,?_,?_⟩
      · intro eq
        simp [out,g.left eq,distinct lo eq]
      · intro eq
        simp [out,g.right eq,distinct hi eq]
  | less a b =>
    apply compare_ok live room g true (b == i) (known (peer i a b))
    simp [Incidence.Factor.ports,Incidence.Factor.holds,peer] at atWire valid ⊢
    split <;> split <;> subst_vars <;> omega
  | atMost a b =>
    apply compare_ok live room g false (b == i) (known (peer i a b))
    simp [Incidence.Factor.ports,Incidence.Factor.holds,peer] at atWire valid ⊢
    split <;> split <;> subst_vars <;> omega

private theorem scan_ok (live : History h s) (room : s.values.size + fs.length ≤ radix)
    (known : ∀ j w, fixed j = some w → Live s w (v j))
    (incident : ∀ f ∈ fs, i ∈ f.ports) (valid : ∀ f ∈ fs, f.holds v)
    (lo : Live s q.low l) (hi : Live s q.high u) (g : Good s m l u (v i)) (next : Option Nat) :
    ∃ n t, scan h fixed i previous q s m next fs =
        some (n,next <|> fs.findSome? (neighbor fixed i previous),t) ∧
      Growth h s t fs.length ∧ Good t n l u (v i) := by
  induction fs generalizing s m next with
  | nil =>
    refine ⟨m,s,?_,.refl live _,g⟩
    cases next <;> rfl
  | cons f fs ih =>
    rw [List.length_cons] at room
    obtain ⟨here,tail⟩ := List.forall_mem_cons.mp incident
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp valid
    obtain ⟨a,t,first,more,good⟩ := step_ok live (by omega) known lo hi g here ok
    have used := more.limit
    obtain ⟨b,z,later,grow,kept⟩ := ih more.live (by omega)
      (fun j w hit => (known j w hit).kept more.same) tail rest
      (lo.kept more.same) (hi.kept more.same) good (next <|> neighbor fixed i previous f)
    refine ⟨b,z,?_,by simpa [Nat.add_comm] using more.compose grow,kept⟩
    simp only [scan,first,Option.bind_eq_bind,Option.bind_some,later,List.findSome?_cons]
    cases next <;> cases neighbor fixed i previous f <;> rfl

private theorem endpoint (live : History h s) {a : Option Word} {p : Option Int}
    {b : Word} (side : Bool) (read : Views.Reads s a p) (held : Live s b y)
    (bound : ∀ z ∈ p, if side then z ≤ x else x ≤ z)
    (inner : if side then y ≤ x else x ≤ y) :
    ∃ w z, Views.tighten s side a (some b) = some (some w) ∧ Live s w z ∧
      (if side then z ≤ x else x ≤ z) := by
  obtain ⟨out,call,ok⟩ := tighten_ok live read
    (show Views.Reads s (some b) (some y) from held) side
  cases p with
  | none =>
    cases out <;> try contradiction
    exact ⟨_,y,call,ok,inner⟩
  | some z =>
    cases out <;> try contradiction
    refine ⟨_,(if side then max else min) z y,call,ok,?_⟩
    have prior := bound z rfl
    cases side <;> simp_all <;> omega

private theorem finish_ok (live : History h s)
    (lo : Live s q.low l) (hi : Live s q.high u) (g : Good s m l u x)
    (within : if q.points then x = l ∨ x = u else l ≤ x ∧ x ≤ u) :
    ∃ r, finish s q m = some (some r) ∧ Hits s r x := by
  obtain ⟨d,rep,ok⟩ := g.bounds
  cases points : q.points with
  | true =>
    rw [if_pos points] at within
    have keepL : x = l → (m.left && decide (d.allows l)) = true := by
      intro h
      exact Bool.and_eq_true_iff.mpr ⟨g.left h,decide_eq_true (h ▸ ok)⟩
    have keepR : x = u → (m.right && decide (d.allows u)) = true := by
      intro h
      exact Bool.and_eq_true_iff.mpr ⟨g.right h,decide_eq_true (h ▸ ok)⟩
    cases a : m.left && decide (d.allows l) <;> cases b : m.right && decide (d.allows u)
    · grind
    · have eq : x = u := by grind
      exact ⟨⟨true,q.high,q.high⟩,by simp only [finish,points,if_true,allows_eq rep live lo,allows_eq rep live hi,Option.bind_eq_bind,Option.bind_some,a,b] <;> rfl,
        u,u,hi,hi,by simp [eq]⟩
    · have eq : x = l := by grind
      exact ⟨⟨true,q.low,q.low⟩,by simp only [finish,points,if_true,allows_eq rep live lo,allows_eq rep live hi,Option.bind_eq_bind,Option.bind_some,a,b] <;> rfl,
        l,l,lo,lo,by simp [eq]⟩
    · exact ⟨q,by cases q; simp_all [finish,allows_eq rep live lo,allows_eq rep live hi],
        l,u,lo,hi,by simp [points,within]⟩
  | false =>
    simp only [points,Bool.false_eq_true,if_false] at within
    obtain ⟨a,l',lower,left,inside⟩ := endpoint (x:=x) live true rep.low lo ok.1 within.1
    obtain ⟨b,u',upper,right,inside'⟩ := endpoint (x:=x) live false rep.high hi ok.2.1 within.2
    have order : ¬ u' < l' := by simp at inside inside';omega
    have safe : (q.low == q.high && !m.left) = false := by
      by_cases eq : q.low = q.high
      · have same : l = u := (SharedCalc.Pooled.same live lo hi).mp eq
        simp [g.left (by omega)]
      · simp [eq]
    refine ⟨⟨false,a,b⟩,?_,l',u',left,right,⟨inside,inside'⟩⟩
    simp [finish,points,lower,upper,Centered.less live right left,order,safe]

theorem clip_ok (live : History h s) (room : s.values.size + fs.length ≤ radix)
    (known : ∀ j w, fixed j = some w → Live s w (v j))
    (incident : ∀ f ∈ fs, i ∈ f.ports) (valid : ∀ f ∈ fs, f.holds v)
    (hit : Hits s q (v i)) :
    ∃ q' next t, clip h s fixed i previous q fs = some (some q',next,t) ∧
      Growth h s t fs.length ∧ Hits t q' (v i) ∧
      ∀ j ∈ next, fixed j = none ∧ v i = v j ∧ ∃ f ∈ fs, j ∈ f.ports := by
  obtain ⟨l,u,lo,hi,within⟩ := hit
  have initial : Good s {} l u (v i) :=
    ⟨⟨⟨some 0,none,[]⟩,⟨literal s 0,trivial,fun j => by simp [Views.Reads]⟩,
      by simp [Domain.allows]⟩,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨m,t,seen,more,good⟩ :=
    scan_ok (previous:=previous) live room known incident valid lo hi initial none
  obtain ⟨r,done,present⟩ := finish_ok more.live (lo.kept more.same) (hi.kept more.same) good within
  refine ⟨r,fs.findSome? (neighbor fixed i previous),t,by simp [clip,seen,done],more,present,?_⟩
  intro j picked
  obtain ⟨f,mem,link⟩ := List.exists_of_findSome?_eq_some picked
  have here := incident _ mem
  have holds := valid _ mem
  cases f <;> try contradiction
  next x y =>
    simp [neighbor] at link
    obtain ⟨⟨⟨unfixed,_⟩,_⟩,rfl⟩ := link
    refine ⟨unfixed,?_,.equal x y,mem,?_⟩ <;>
      simp [peer,Incidence.Factor.holds,Incidence.Factor.ports] at here holds ⊢ <;> grind

#print axioms clip_ok
end No.WordPool.Review

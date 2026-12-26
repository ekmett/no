import ByteRound

/- One byte-domain sumcheck for a linear request and all pointwise
   constraints. The support table is an input, including on odd lanes.
   This is an algebraic game. Its terminal authentication, transcript
   generation and privacy remain separate obligations. -/
namespace No.CombinedCheck
open WireSumcheck Wiring SingleRun FreshDraw Polynomial
open WireOpening (Reply)
variable {F Ω : Type} [Lean.Grind.Field F] {q d D : Nat}

abbrev Issue (F : Type) := List F → F → Prover F
abbrev Strategy (F : Type) := F → F → Issue F

-- Only the value of the private matrix is opened. The other three
-- polynomials can be evaluated using the public statement and draws.
def finish (L : ByteRound.Rule F D) (auth : Opening F) (support request : Vector F)
    (r : List F) (scale : F) (z : List F) (target : F) :=
  ∃ y, auth z y ∧ target = evaluate request z * y +
    scale * (evaluate (ByteRound.eqWeights r) z * L.gate y (evaluate support z))

-- The d equality coordinates and the mixing scalar precede sumcheck.
def VerifyOne (L : ByteRound.Rule F D) (d : Nat) (auth : Opening F) (support request : Vector F)
    (target : F) (prove : Issue F) (path : List F) : Prop :=
  let r := path.take d
  match path.drop d with
  | [] => False
  | scale::zs => PathCheck D (finish L auth support request r scale)
      (prove r scale) target zs

def Verify (L : ByteRound.Rule F D) (d : Nat) (auth : Opening F) (support : Vector F)
    (request : Requests F) (reply : Reply F) (prove : Strategy F) : List F → Prop
  | a::b::path => VerifyOne L d auth support (request a b) (combine a b reply) (prove a b) path
  | _ => False

private structure State (F : Type) where
  v : Vector F
  a : Vector F
  w : Vector F
  e : Vector F

private def fold (s : State F) (x : F) : State F :=
  ⟨interpolate s.v x,interpolate s.a x,interpolate s.w x,interpolate s.e x⟩

private def total (L : ByteRound.Rule F D) (scale : F) (s : State F) (n : Nat) :=
  dot s.v s.w (2^n) + scale * dot (fun i => L.gate (s.v i) (s.a i)) s.e (2^n)

private theorem degree (L : ByteRound.Rule F D) (scale : F) (s : State F) (n : Nat) :
    Degree D (fun x => total L scale (fold s x) n) :=
  ((WireSumcheck.degree s.v s.w n).weaken L.two).add
    ((L.degree s.v s.a s.e n).scale scale)

private theorem endpoints (L : ByteRound.Rule F D) (scale : F) (s : State F) (n : Nat) :
    total L scale (fold s 0) n + total L scale (fold s 1) n =
      total L scale s (n+1) := by
  let w := WireSumcheck.round s.v s.w n
  let e := ByteRound.weighted L.gate s.v s.a s.e n
  change w 0 + scale*e 0 + (w 1 + scale*e 1) = _
  rw [total,← WireSumcheck.endpoints,← L.endpoints]
  change _ = w 0 + w 1 + scale*(e 0 + e 1)
  grind

private theorem terminal (L : ByteRound.Rule F D) (scale : F) (s : State F) (path : List F) :
    total L scale (path.foldl fold s) 0 = evaluate s.w path * evaluate s.v path +
      scale * (evaluate s.e path * L.gate (evaluate s.v path) (evaluate s.a path)) := by
  induction path generalizing s with
  | nil => simp [total,evaluate,dot] <;> grind
  | cons x xs ih => exact ih (fold s x)

private theorem verify_path {L : ByteRound.Rule F D} {auth : Opening F} {a w : Vector F}
    {target : F} {prove : Issue F} (r : List F) (scale : F) (zs : List F)
    (len : r.length = d) :
    VerifyOne L d auth a w target prove (r ++ scale::zs) ↔
      PathCheck D (finish L auth a w r scale) (prove r scale) target zs := by
  subst d
  simp [VerifyOne]

variable {b : Prices} {s : List Ω} {path : Ω → List F} {out : Ω → Bool}
    {L : ByteRound.Rule F D} {auth : Opening F} {v a w : Vector F} {target : F} {prove : Issue F}

private def Nonzero (v : Vector F) (d : Nat) := ∃ i < 2^d, v i ≠ 0

private theorem unique {x y : F} (nz : Nonzero v (d+1))
    (hx : ¬ Nonzero (interpolate v x) d) (hy : ¬ Nonzero (interpolate v y) d) :
    x = y := by
  obtain ⟨i,hi,bad⟩ := nz
  rw [Nat.pow_succ] at hi
  have hit (z : F) (h : ¬ Nonzero (interpolate v z) d) : interpolate v z (i/2) = 0 :=
    Classical.byContradiction fun ne => h ⟨i/2,by omega,ne⟩
  have left := hit x hx
  have right := hit y hy
  simp only [interpolate] at left right
  rcases show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega with eq | eq
  all_goals rw [eq] at bad; grind

-- Preserve a nonzero entry through the first d draws. A false table
-- can become the zero table for at most one value of each coordinate.
private theorem begin_game {k m : Nat} (v : Vector F)
    (draws : Draws q (m+d) s path) (pos : 0 < q) (price : b.N = q)
    (rest : ∀ (r : List F) (h : List Ω) (tail : Ω → List F), r.length = d → h ⊆ s →
      (∀ ω ∈ h, path ω = r ++ tail ω) → Draws q m h tail →
      (Nonzero v d → evaluate v r ≠ 0) → Covered b out h k) :
    Covered b out s (d+k) := by
  induction d generalizing s path v with
  | zero =>
    rw [Nat.zero_add]
    apply rest [] s path rfl (fun _ h => h) (fun _ _ => rfl) draws
    rintro ⟨i,lt,ne⟩
    obtain rfl : i = 0 := by simp at lt; exact lt
    exact ne
  | succ d ih =>
    obtain ⟨x,fresh,tree⟩ := draws
    let bad := fun z => Nonzero v (d+1) ∧ ¬ Nonzero (interpolate v z) d
    rw [show d+1+k = 1+(d+k) by omega]
    apply branch tree bad (one fresh pos price (fun _ _ h l => unique h.1 h.2 l.2))
    rintro t z ⟨sub,first,next⟩ safe
    apply ih (interpolate v z) next
    intro r h tail len inside split more alive
    apply rest (z::r) h tail (by simp [len]) (fun _ mem => sub (inside mem)) _ more
    · intro nz
      exact alive (Classical.byContradiction fun no => safe ⟨nz,no⟩)
    intro ω mem
    exact (first ω (inside mem)).trans (congrArg (z :: ·) (split ω mem))

-- Only the d final coordinates are supplied to the authenticator.
private theorem rounds (r : List F) (len : r.length = d) (scale : F)
    (wrong : target ≠ dot v w (2^d) + scale * evaluate (fun i => L.gate (v i) (a i)) r)
    (bound : ∀ xs y, xs.length = d → auth xs y → y = evaluate v xs)
    (draws : Draws q d s path) (pos : 0 < q) (price : b.N = q)
    (accept : ∀ ω ∈ s, out ω = true →
      VerifyOne L d auth a w target prove (r ++ scale :: path ω)) :
    Covered b out s (D*d) := by
  let init : State F := ⟨v,a,w,ByteRound.eqWeights r⟩
  have miss : target ≠ total L scale init d := by
    unfold total init
    dsimp only
    rw [← len,ByteRound.evaluate,len]
    exact wrong
  apply path_game fold (total L scale) (degree L scale) (endpoints L scale)
    init (prove r scale) (finish:=finish L auth a w r scale) miss _ draws pos price
    (fun ω h yes => (verify_path r scale _ len).mp (accept ω h yes))
  rintro xs t length ⟨y,hit,rfl⟩
  rw [terminal,bound _ _ length hit]

-- Invalid matrix. After the equality test a fresh scalar can cancel
-- the nonzero defect against any already fixed dot discrepancy once.
private theorem invalid (bad : Nonzero (fun i => L.gate (v i) (a i)) d)
    (bound : ∀ xs y, xs.length = d → auth xs y → y = evaluate v xs)
    (draws : Draws q (d+(d+1)) s path) (pos : 0 < q) (price : b.N = q)
    (accept : ∀ ω ∈ s, out ω = true → VerifyOne L d auth a w target prove (path ω)) :
    Covered b out s (d+(1+D*d)) := by
  rw [Nat.add_comm] at draws
  apply begin_game (fun i => L.gate (v i) (a i)) draws pos price
  rintro r h tail len sub start ⟨x,fresh,tree⟩ alive
  let hit := fun c => target = dot v w (2^d) + c * evaluate (fun i => L.gate (v i) (a i)) r
  have once : ∀ y z, hit y → hit z → y = z := by
    have nz := alive bad
    unfold hit
    grind
  apply branch tree hit (one fresh pos price once)
  rintro t c ⟨inside,next,rest⟩ safe
  apply rounds (L:=L) (a:=a) r len c safe bound rest pos price (prove:=prove)
  intro ω mem yes
  have here := inside mem
  have ok := accept ω (sub here) yes
  rw [start ω here,next ω mem] at ok
  exact ok

private theorem zero_dot (v : Vector F) (w : Vector F) (n : Nat)
    (h : ∀ i < n, v i = 0) : dot v w n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot,ih (fun i hi => h i (by omega)),h n (by omega)]
    grind

-- An honest round sends the sum over the remaining cube after folding
-- all four tables at the indeterminate. This uses only the known prefix.
private def play (L : ByteRound.Rule F D) (scale : F) : State F → Nat → Prover F
  | _,0,_ => fun _ => 0
  | init,n+1,[] => fun x => total L scale (fold init x) n
  | init,n+1,x::xs => play L scale (fold init x) n xs

private theorem play_ok (L : ByteRound.Rule F D) (scale : F) (init : State F)
    {last : Opening F}
    (openAt : ∀ zs, zs.length = d → last zs (total L scale (zs.foldl fold init) 0))
    (zs : List F) (len : zs.length = d) :
    PathCheck D last (play L scale init d) (total L scale init d) zs := by
  induction zs generalizing init last d with
  | nil => subst d; exact openAt [] rfl
  | cons z zs ih =>
    subst d
    refine ⟨degree L scale init _,(endpoints L scale init _).symm,?_⟩
    exact ih (fold init z) (last:=fun tail => last (z::tail))
      (fun tail h => openAt (z::tail) (by simp [h])) rfl

def honest (L : ByteRound.Rule F D) (d : Nat) (v a w : Vector F) : Issue F :=
  fun r scale => play L scale ⟨v,a,w,ByteRound.eqWeights r⟩ d

theorem complete_one (valid : ∀ i < 2^d, L.gate (v i) (a i) = 0)
    (opens : ∀ xs, xs.length = d → auth xs (evaluate v xs))
    (w : Vector F) (xs : List F) (len : xs.length = d+(d+1)) :
    VerifyOne L d auth a w (dot v w (2^d)) (honest L d v a w) xs := by
  obtain ⟨r,ys,eq,count⟩ := show ∃ r ys, xs = r ++ ys ∧ r.length = d from
    ⟨xs.take d,xs.drop d,(List.take_append_drop ..).symm,by simp [len]⟩
  subst xs
  cases ys with
  | nil => simp [count] at len
  | cons scale zs =>
    rw [verify_path r scale zs count]
    let init : State F := ⟨v,a,w,ByteRound.eqWeights r⟩
    have right : dot v w (2^d) = total L scale init d := by
      simp only [total,init,zero_dot _ _ _ valid]
      grind
    rw [right]
    apply play_ok L scale init _ zs (by simp [count] at len; omega)
    intro path length
    exact ⟨_,opens path length,terminal L scale init path⟩

theorem complete {request : Requests F} {reply : Reply F}
    (dots : ∀ x y, dot v (request x y) (2^d) = combine x y reply)
    (valid : ∀ i < 2^d, L.gate (v i) (a i) = 0)
    (opens : ∀ xs, xs.length = d → auth xs (evaluate v xs))
    (xs : List F) (len : xs.length = d+(d+1)+2) :
    Verify L d auth a request reply (fun x y => honest L d v a (request x y)) xs := by
  rcases xs with _|⟨x,_|⟨y,xs⟩⟩ <;> simp at len
  rw [Verify,← dots]
  exact complete_one valid opens _ _ len

private theorem mismatch (ok : ¬Nonzero (fun i => L.gate (v i) (a i)) d)
    (wrong : target ≠ dot v w (2^d))
    (bound : ∀ xs y, xs.length = d → auth xs y → y = evaluate v xs)
    (draws : Draws q (d+(d+1)) s path) (pos : 0 < q) (price : b.N = q)
    (accept : ∀ ω ∈ s, out ω = true → VerifyOne L d auth a w target prove (path ω)) :
    Covered b out s (d+D*d) := by
  rw [Nat.add_comm] at draws
  apply begin_game (fun i => L.gate (v i) (a i)) draws pos price
  rintro r h tail len sub start ⟨x,_,tree⟩ _
  apply reveal tree
  rintro t c ⟨inside,next,rest⟩
  apply rounds (L:=L) (a:=a) (target:=target) (w:=w) (prove:=prove)
    r len c _ bound rest pos price
  · intro ω mem yes
    have here := inside mem
    have pass := accept ω (sub here) yes
    rw [start ω here,next ω mem] at pass
    exact pass
  · rw [← ByteRound.evaluate,len,zero_dot _ _ _ (fun i h => Classical.byContradiction
      fun ne => ok ⟨i,h,ne⟩)]
    grind

theorem sound_one
    (wrong : (∃ i < 2^d, L.gate (v i) (a i) ≠ 0) ∨ target ≠ dot v w (2^d))
    (bound : ∀ xs y, xs.length = d → auth xs y → y = evaluate v xs)
    (pos : 0 < q) (draws : Draws q (d+(d+1)) s path)
    (accept : ∀ ω ∈ s, out ω = true → VerifyOne L d auth a w target prove (path ω)) :
    q * Distance.count s (fun ω => out ω = true) ≤ ((D+1)*d+1) * s.length := by
  let b : Prices := ⟨q,0,0,1,q,pos,Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)⟩
  by_cases bad : Nonzero (fun i => L.gate (v i) (a i)) d
  · rw [show (D+1)*d+1 = d+(1+D*d) by rw [Nat.succ_mul]; omega]
    exact Account.mixed (invalid (L:=L) (a:=a) (b:=b) bad bound draws pos rfl accept)
  · exact Nat.le_trans (Account.mixed
      (mismatch (L:=L) (a:=a) (b:=b) bad (wrong.resolve_left bad) bound draws pos rfl accept))
      (Nat.mul_le_mul_right _ (by rw [Nat.succ_mul]; omega))

-- If any cell is illegal, the two batching draws can be arbitrary.
-- Otherwise only a false reply needs charging at these two draws,
-- and no choice of scale can cancel its discrepancy.
theorem sound {request : Requests F} {reply correct : Reply F} {issue : Strategy F}
    (dots : ∀ x y, dot v (request x y) (2^d) = combine x y correct)
    (wrong : (∃ i < 2^d, L.gate (v i) (a i) ≠ 0) ∨ reply ≠ correct)
    (bound : ∀ xs y, xs.length = d → auth xs y → y = evaluate v xs)
    (pos : 0 < q) (draws : Draws q (d+(d+1)+2) s path)
    (accept : ∀ ω ∈ s, out ω = true → Verify L d auth a request reply issue (path ω)) :
    q * Distance.count s (fun ω => out ω = true) ≤ ((D+1)*d+1) * s.length := by
  let b : Prices := ⟨q,0,0,1,q,pos,Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)⟩
  suffices Covered b out s ((D+1)*d+1) from Account.mixed this
  by_cases bad : Nonzero (fun i => L.gate (v i) (a i)) d
  · rw [show (D+1)*d+1 = d+(1+D*d) by rw [Nat.succ_mul]; omega]
    obtain ⟨_,_,tree⟩ := draws
    apply reveal tree
    rintro h x ⟨sub,start,_,_,next⟩
    apply reveal next
    rintro t y ⟨inside,more,tail⟩
    apply invalid (L:=L) (a:=a) (w:=request x y) (target:=combine x y reply)
      (prove:=issue x y) bad bound tail pos rfl
    intro ω mem yes
    have ok := accept ω (sub (inside mem)) yes
    rw [(start ω (inside mem)).trans (congrArg (x :: ·) (more ω mem)),Verify] at ok
    exact ok
  · rw [show (D+1)*d+1 = 1+(d+D*d) by rw [Nat.succ_mul]; omega]
    apply batch_game (wrong.resolve_left bad) pos rfl draws
    intro h x y sub start tail wrong
    rw [← dots] at wrong
    apply mismatch (L:=L) (a:=a) (prove:=issue x y) bad wrong bound tail pos rfl
    intro ω mem yes
    have ok := accept ω (sub mem) yes
    rw [start ω mem,Verify] at ok
    exact ok

-- Cell 1 is outside the arithmetic prefix. The prefix rule accepts a
-- non-byte there, while the full rule requires that cell to be zero.
-- At x=2 the public weight, support and equality factor are -3, -1, 5.
#guard Id.run do
  let cast := fun x : Nat => (x : Rat)
  let v := vector [7,300]
  let a := vector [1,0]
  let w := vector [3,0]
  let g := honest (ByteRound.prefixRule cast) 1 v a w [2] 5 []
  let full := honest (ByteRound.fullRule cast) 1 v a w [2] 5 []
  return g 0 == 21 && g 1 == 0 && full 1 != 0 &&
    g 2 == -3*593 - 25*ByteCheck.constraint cast 593 1

#print axioms complete_one
#print axioms complete
#print axioms sound_one
#print axioms sound
end No.CombinedCheck

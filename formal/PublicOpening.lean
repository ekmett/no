import MaskedWire
import InterleavedView

/- One conditional opening in the selected field. The verifier knows
   the plan, layout, outside point, masked replies and proof messages.
   It never receives integer words, reserve rows or either partial sum.
   Authentication of the combined terminal value remains an interface. -/
namespace No.PublicOpening
open WireOpening WireSumcheck PaddingMask Wiring InterleavedView
variable {F Ω : Type} [Lean.Grind.Field F] {d q : Nat} {p : Rows}

def blockLength (d : Nat) := 2^d

private def join (k : Nat) (a b : Vector F) : Vector F :=
  fun i => if i < k then a i else b (i-k)

private def four (d : Nat) (w x y z : Vector F) :=
  let k := blockLength d
  join (2*k) (join k w x) (join k y z)

private theorem split_dot (k : Nat) (a b c e : Vector F) :
    dot (join k a b) (join k c e) (2*k) = dot a c k + dot b e k := by
  have start (m) (le : m ≤ k) : dot (join k a b) (join k c e) m = dot a c m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have lt : m < k := le
      rw [dot,dot,ih (by omega),join,join,if_pos lt,if_pos lt]
  have rest (m) : dot (join k a b) (join k c e) (k+m) = dot a c k + dot b e m := by
    induction m with
    | zero => rw [Nat.add_zero,start _ (by omega),dot]; grind
    | succ m ih =>
      rw [Nat.add_succ,dot,ih,dot,join,join,if_neg (by omega),if_neg (by omega),
        Nat.add_sub_cancel_left]
      grind
  rw [Nat.two_mul,rest]

private def sample (xs : List F) (f : F → F) : Vector F :=
  fun i => (xs[i]?.map f).getD 0

private theorem first_dot (v w : Vector F) (k : Nat) :
    dot v w (k+1) = w 0*v 0 + dot (fun i => v (i+1)) (fun i => w (i+1)) k := by
  induction k with
  | zero => simp [dot] <;> grind
  | succ k ih => rw [dot,ih,dot]; grind

private theorem sampled (n : Nat) (u scale : F) (v : F → F) (xs : List F)
    (k : Nat) (fit : xs.length ≤ k) :
    dot (sample xs v) (sample xs (fun x => scale * weight n u x)) k =
      scale * No.Opening.barycentric n v xs u := by
  induction k generalizing xs with
  | zero => simp at fit; subst xs; simp [dot,No.Opening.barycentric] <;> grind
  | succ k ih =>
    rw [first_dot]
    cases xs with
    | nil =>
      have tail := ih [] (by simp)
      simp [sample,No.Opening.barycentric] at tail ⊢
      change dot (fun _ => (0:F)) (fun _ => 0) k = scale * 0 at tail
      grind
    | cons x xs =>
      rw [No.Opening.barycentric]
      have tail := ih xs (Nat.le_of_succ_le_succ fit)
      change scale * weight n u x * v x + dot (sample xs v)
        (sample xs (fun x => scale * weight n u x)) k = _
      rw [tail,weight]
      grind

variable [DecidableEq F] (s : Schedule F)

-- The committed reserve occupies one contiguous sublist of roots.
-- Its public weights depend on the full interpolation domain.
theorem reserve_sum (valid : s.Valid) (coins : s.Coins) (j : Column)
    (u : F) (away : u^s.n ≠ 1) :
    No.Opening.barycentric s.n (s.noise coins j) s.reserve u =
      No.Opening.interpolate s.n (s.noise coins j) s.roots u := by
  have filtered : s.roots.filter s.reserve.contains = s.reserve := by
    have sep := List.nodup_append.mp valid.domain.distinct
    have pre := (List.nodup_append.mp sep.1).2.2
    have active : s.active.filter s.reserve.contains = [] :=
      List.filter_eq_nil_iff.mpr fun x h inR => pre x h x (List.contains_iff_mem.mp inR) rfl
    have pad : s.alignment.filter s.reserve.contains = [] :=
      List.filter_eq_nil_iff.mpr fun x h inR => sep.2.2 x
        (List.mem_append_right _ (List.contains_iff_mem.mp inR)) x h rfl
    simp only [Schedule.roots,List.filter_append,active,pad,List.nil_append,List.append_nil]
    exact List.filter_eq_self.mpr fun _ h => List.contains_iff_mem.mpr h
  have only (xs : List F) :
      No.Opening.barycentric s.n (s.noise coins j) xs u =
        No.Opening.barycentric s.n (s.noise coins j) (xs.filter s.reserve.contains) u := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases hit : x ∈ s.reserve
      · simp [No.Opening.barycentric,ih,hit]
      · simp [No.Opening.barycentric,ih,Schedule.noise,hit] <;> grind
  rw [← No.Opening.eval _ _ valid.domain.roots away,only s.roots,filtered]

private theorem reserved (valid : s.Valid) (coins : s.Coins) (j : Column)
    (u scale : F) (away : u^s.n ≠ 1) (fit : s.reserve.length ≤ blockLength d) :
    dot (sample s.reserve (s.noise coins j)) (sample s.reserve (fun x => scale * weight s.n u x))
      (blockLength d) =
      scale * No.Opening.interpolate s.n (s.noise coins j) s.roots u := by
  rw [sampled _ _ _ _ _ _ fit,reserve_sum s valid coins j u away]

-- The same four blocks occur on both sides, in order. Neither the
-- batching scalars nor the outside point enter the committed vector.
def data (_p : Rows) (cast : Nat → F) (d : Nat) (m : Nat → Encoding.Bytes)
    (coins : s.Coins) : Cells F (d+2) := fun i =>
  let reserve := fun j => sample s.reserve (s.noise coins j)
  four d (cast ∘ Encoding.decode ∘ m) (reserve .x) (reserve .y) (reserve .z) i.val

def coefficients (p : Rows) (cast : Nat → F) (d : Nat) (u : F) : Requests F :=
  fun a b =>
    let reserve := fun c => sample s.reserve (fun x => c * weight s.n u x)
    four d (Rows.weights cast p s.n s.active u a b) (reserve 1) (reserve a) (reserve b)

structure Layout (p : Rows) (d : Nat) (u : F) : Prop where
  valid : s.Valid
  order : s.active.map s.selectors = MaskedWire.selectors p
  opening : u ∈ s.points
  slots : p.plan.slots.length ≤ blockLength d
  reserve : s.reserve.length ≤ blockLength d

omit [DecidableEq F] in
private theorem trim (v w : Vector F) (k : Nat) (fit : k ≤ 2^d) :
    dot (cells (d:=d) (fun i => v i.val)) w k = dot v w k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dot,dot,ih (by omega),cells,dif_pos (show k < 2^d from fit)]

theorem combined {u : F} (layout : Layout s p d u) (r : Rows.Witness p)
    (e : Air.Encoding F q) (coins : s.Coins) (a b : F) :
    dot (cells (data s p e.cast d r.block coins)) (coefficients s p e.cast d u a b)
      (2^(d+2)) = combine a b (MaskedWire.respond s r e.cast coins u) := by
  unfold data coefficients
  dsimp only
  rw [trim _ _ _ (Nat.le_refl _),four,four]
  rw [show 2^(d+2) = 2*(2*blockLength d) by unfold blockLength; rw [Nat.pow_succ',Nat.pow_succ']]
  rw [split_dot,split_dot,split_dot]
  have away := layout.valid.outside u layout.opening
  rw [reserved s layout.valid coins .x u 1 away layout.reserve,
    reserved s layout.valid coins .y u a away layout.reserve,
    reserved s layout.valid coins .z u b away layout.reserve,blockLength,Rows.combined p e.cast r.block layout.slots]
  simp only [combine,MaskedWire.respond,Reply.get]
  grind

-- Only the polynomials on the chosen path are sent. No part of the
-- verifier predicate uses a data vector or an honest prover strategy.
structure Proof (F : Type) where
  rounds : List (F → F)
  terminal : F

def checks (y : F) (w : Vector F) (target : F) : List (F → F) → List F → Prop
  | [], [] => target = w 0 * y
  | g :: gs, x :: xs => Polynomial.Degree 2 g ∧ target = g 0 + g 1 ∧
      checks y (No.interpolate w x) (g x) gs xs
  | _, _ => False

omit [DecidableEq F] in
private theorem observed (prove : Prover F) (auth : WireSumcheck.Opening F)
    (w : Vector F) (target : F) (path : List F) :
    Check auth prove w target path ↔
      ∃ y, auth path y ∧ checks y w target (messages prove path) path := by
  induction path generalizing prove auth w target with
  | nil => rfl
  | cons x xs ih =>
    have msg : messages prove (x::xs) =
        prove [] :: messages (fun h => prove (x::h)) xs := by
      simp [messages,List.range_succ_eq_map,Function.comp_def]
    rw [Check,ih,msg]
    simp only [checks]
    grind

-- The lane challenge is the first sumcheck draw after a and b.
-- Refuse zero without retrying. Authentication here is a public
-- relation for the joint commitment and proposed terminal value.
def Accept (p : Rows) (cast : Nat → F) (d : Nat) (u : F)
    (claim : Extraction.Slot → F) (reply : Reply F) (auth : WireSumcheck.Opening F)
    (proof : Proof F) : List F → Prop
  | a :: b :: x :: xs =>
      Layout s p d u ∧ claim = Rows.claims cast p s.n s.active u reply ∧
      x ≠ 0 ∧ xs.length = d+2 ∧ auth (x::xs) proof.terminal ∧
      checks proof.terminal (publicWeights (coefficients s p cast d u a b))
        (combine a b reply) proof.rounds (x::xs)
  | _ => False

-- The public statement is correct at all five columns for one masked
-- table. Its active rows follow the residual plan in the given order.
theorem five {u : F} (layout : Layout s p d u) (r : Rows.Witness p) (e : Air.Encoding F q) :
    ∃ source : Schedule.Data F, ∀ coins : s.Coins,
      s.active.map (s.table source coins) =
        (Residual.active p.residuals).map (Wiring.gather (e.cast ∘ Record.values r.words)) ∧
      ∀ j, Rows.claims e.cast p s.n s.active u (MaskedWire.respond s r e.cast coins u) j =
        Extraction.column (s.extend source coins) j u := by
  obtain ⟨source,ok⟩ := MaskedWire.bridge s layout.valid layout.order r e
  exact ⟨source,fun coins => ⟨(ok coins).1,(ok coins).2.2.2 u (layout.valid.outside u layout.opening)⟩⟩

def transcript (M R : Cells F (d+2)) (W : Vector F) (path : List F) : Proof F :=
  let v := lanes (cells M) (cells R)
  ⟨messages (honest v (publicWeights W) (d+3)) path,evaluate v path⟩

theorem complete {u : F} (layout : Layout s p d u) (r : Rows.Witness p)
    (e : Air.Encoding F q) (coins : s.Coins) (R : Cells F (d+2))
    {auth : WireSumcheck.Opening F}
    (opens : ∀ zs, zs.length = d+3 →
      auth zs (evaluate (lanes (cells (data s p e.cast d r.block coins)) (cells R)) zs))
    (a b x : F) (nz : x ≠ 0) (xs : List F) (len : xs.length = d+2) :
    let reply := MaskedWire.respond s r e.cast coins u
    let claim := Rows.claims e.cast p s.n s.active u reply
    let proof := transcript (data s p e.cast d r.block coins) R
      (coefficients s p e.cast d u a b) (x::xs)
    Accept s p e.cast d u claim reply auth proof (a::b::x::xs) := by
  let M := data s p e.cast d r.block coins
  let v := lanes (cells M) (cells R)
  let W := coefficients s p e.cast d u a b
  have length : (x::xs).length = d+3 := by simp [len]
  have h := honest_check v (publicWeights W) (auth:=fun zs y => y = evaluate v zs)
    (fun _ _ => rfl) (x::xs) length
  obtain ⟨y,eq,passed⟩ := (observed ..).mp h
  change y = evaluate v (x::xs) at eq
  subst y
  rw [show dot v (publicWeights W) (2^(d+3)) =
      combine a b (MaskedWire.respond s r e.cast coins u) from
    (total (cells M) (cells R) W (d+2)).trans (combined s layout r e coins a b)] at passed
  exact ⟨layout,rfl,nz,len,opens _ length,passed⟩

-- Causality is a condition on a prover across tapes. The verifier on
-- one tape sees only the displayed prefix messages and terminal value.
omit [DecidableEq F] [Lean.Grind.Field F] in
def Causal (prove : Strategy F) (proof : Proof F) : List F → Prop
  | a::b::xs => proof.rounds = messages (prove a b) xs
  | _ => False

-- The original integer bytes are fixed before field selection. The
-- reserve and random lane are fixed in the selected field before this
-- game. A single terminal opening must bind them across both stages.
theorem sound {u : F} (layout : Layout s p d u)
    (prior : (Nat → Encoding.Bytes) → Prop) (r : Rows.Witness p) (fixed : prior r.block)
    (e : Air.Encoding F q) (pos : 0 < q)
    (held : s.Coins → Cells F (d+2) → Prop) (coins : s.Coins) (R : Cells F (d+2))
    (later : held coins R) {auth : WireSumcheck.Opening F}
    (binding : ∀ m, prior m → ∀ c z, held c z → ∀ zs y, zs.length = d+3 →
      auth zs y → y = evaluate (lanes (cells (data s p e.cast d m c)) (cells z)) zs)
    {reply : Reply F} (wrong : reply ≠ MaskedWire.respond s r e.cast coins u)
    {claim : Extraction.Slot → F} {tapes : List Ω} {path : Ω → List F}
    {out : Ω → Bool} {prove : Strategy F} {proof : Ω → Proof F}
    (draws : Draws q (d+3+2) tapes path)
    (causal : ∀ ω ∈ tapes, Causal prove (proof ω) (path ω))
    (accept : ∀ ω ∈ tapes, out ω = true →
      Accept s p e.cast d u claim reply auth (proof ω) (path ω)) :
    q * Distance.count tapes (fun ω => out ω = true) ≤ (1+2*(d+3)) * tapes.length := by
  let bound := fun (V S : Vector F) => ∃ m c z, prior m ∧ held c z ∧
    V = cells (data s p e.cast d m c) ∧ S = cells z
  apply InterleavedView.sound (auth:=auth) (prove:=prove) bound _ (cells R)
    ⟨r.block,coins,R,fixed,later,rfl,rfl⟩ _ (combined s layout r e coins) _ wrong pos draws
  · intro ω mem ok
    have yes := accept ω mem ok
    have play := causal ω mem
    generalize path ω = seq at yes play ⊢
    rcases seq with _ | ⟨a, _ | ⟨b, _ | ⟨x,xs⟩⟩⟩ <;> try exact False.elim yes
    obtain ⟨_,_,_,_,terminal,passed⟩ := yes
    rw [Causal] at play
    rw [play] at passed
    rw [Verify]
    exact (observed ..).mpr ⟨_,terminal,passed⟩
  · rintro V S ⟨m,c,z,h,k,rfl,rfl⟩
    exact binding m h c z k

-- Simulate the path messages and combined terminal value using only
-- the public masked reply and independent uniform cells. No commitment
-- or authentication proof is in the simulated view.
def simulate (p : Rows) (cast : Nat → F) (d : Nat) (u : F)
    (reply : Reply F) (a b x : F) (xs : List F) (U : Cells F (d+2)) : Proof F :=
  let view := InterleavedView.simulate (combine a b reply)
    (coefficients s p cast d u a b) x xs U
  ⟨view.2.2.1,view.2.2.2⟩

theorem uniform {u : F} (layout : Layout s p d u) (r : Rows.Witness p) (e : Air.Encoding F q)
    (coins : s.Coins) (a b x : F) (nz : x ≠ 0) (xs : List F) (len : xs.length = d+2)
    (all : List (Cells F (d+2))) (once : all.Nodup) (full : ∀ R, R ∈ all) :
    let reply := MaskedWire.respond s r e.cast coins u
    (all.map fun R => transcript (data s p e.cast d r.block coins) R
      (coefficients s p e.cast d u a b) (x::xs)).Perm
      (all.map (simulate s p e.cast d u reply a b x xs)) := by
  have perm := InterleavedView.uniform (data s p e.cast d r.block coins)
    (coefficients s p e.cast d u a b) nz xs len all once full
  rw [combined s layout r e coins] at perm
  have proofs := perm.map (fun v => Proof.mk v.2.2.1 v.2.2.2)
  rw [List.map_map,List.map_map] at proofs
  exact proofs

-- An accepted path with the correct masked reply gives the claimed
-- evaluation at the scheduled point, including both public selectors.
theorem verified {u : F} (layout : Layout s p d u) (r : Rows.Witness p) (e : Air.Encoding F q) :
    ∃ source : Schedule.Data F, ∀ coins : s.Coins,
      s.active.map (s.table source coins) =
        (Residual.active p.residuals).map (Wiring.gather (e.cast ∘ Record.values r.words)) ∧
      ∀ claim auth proof path,
        Accept s p e.cast d u claim (MaskedWire.respond s r e.cast coins u) auth proof path →
        ∀ j, claim j = Extraction.column (s.extend source coins) j u := by
  obtain ⟨source,ok⟩ := five s layout r e
  refine ⟨source,fun coins => ⟨(ok coins).1,?_⟩⟩
  rintro claim auth proof (_|⟨a,_|⟨b,_|⟨x,xs⟩⟩⟩) hit <;> try exact False.elim hit
  rw [Accept] at hit
  rw [hit.2.1]
  exact (ok coins).2

-- Include the masked reply and all five public claims. Enumerating
-- one independent lane vector per reserve choice gives the product
-- distribution. Commitments and their opening proofs are excluded.
def visible (p : Rows) (cast : Nat → F) (u : F) (reply : Reply F) (proof : Proof F) :=
  (reply,Rows.claims cast p s.n s.active u reply,proof)

def publicReply (p : Rows) (cast : Nat → F) (index : Nat) (coins : s.Coins) :=
  let v := s.adaptiveSim (fun _ _ => none) 0 coins
  (MaskedWire.joint s cast p v).2[index]?.getD ⟨0,0,0⟩

omit [Lean.Grind.Field F] [DecidableEq F] in
private theorem each {A B : Type} (xs : List A) {f g : A → List B}
    (same : ∀ a, (f a).Perm (g a)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact (same a).append ih

theorem joint {u : F} (layout : Layout s p d u) (r : Rows.Witness p) (e : Air.Encoding F q)
    {index} (atIndex : s.points[index]? = some u)
    (a b x : F) (nz : x ≠ 0) (xs : List F) (len : xs.length = d+2)
    (reserves : List s.Coins) (distinct : reserves.Nodup) (eachReserve : ∀ c, c ∈ reserves)
    (all : List (Cells F (d+2))) (once : all.Nodup) (full : ∀ R, R ∈ all) :
    (reserves.flatMap fun c => all.map fun R =>
      visible s p e.cast u (MaskedWire.respond s r e.cast c u)
        (transcript (data s p e.cast d r.block c) R (coefficients s p e.cast d u a b) (x::xs))).Perm
    (reserves.flatMap fun c => all.map fun U =>
      let reply := publicReply s p e.cast index c
      visible s p e.cast u reply (simulate s p e.cast d u reply a b x xs U)) := by
  let actual := fun c => MaskedWire.respond s r e.cast c u
  have replies : (reserves.map actual).Perm (reserves.map (publicReply s p e.cast index)) := by
    have perm := MaskedWire.uniform s layout.valid layout.order r e (fun _ _ => none) 0
      reserves distinct eachReserve
    have pair := perm.map (fun v => v.2[index]?.getD ⟨0,0,0⟩)
    rw [List.map_map,List.map_map] at pair
    have take (c : s.Coins) :
        (MaskedWire.observe s r e.cast (fun _ _ => none) 0 c).2[index]?.getD ⟨0,0,0⟩ = actual c := by
      change (s.points.map (MaskedWire.respond s r e.cast c))[index]?.getD _ = _
      rw [List.getElem?_map,atIndex]; rfl
    simpa only [Function.comp_def,take] using pair
  have last := replies.flatMap_right (fun reply => all.map fun U =>
      visible s p e.cast u reply (simulate s p e.cast d u reply a b x xs U))
  rw [List.flatMap_map,List.flatMap_map] at last
  apply List.Perm.trans _ last
  apply each
  intro c
  have lane := (uniform s layout r e c a b x nz xs len all once full).map
    (visible s p e.cast u (actual c))
  rw [List.map_map,List.map_map] at lane
  exact lane

#print axioms joint

#print axioms combined
#print axioms five
#print axioms complete
#print axioms sound
#print axioms uniform
#print axioms verified
end No.PublicOpening

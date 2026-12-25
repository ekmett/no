import DirectedBounds
import UnitEdge
import WordViews

/- Product residue masks belong to signed output roots in a single
   DFS pass. A skipped occurrence contributes no condition. -/
namespace No.RootResidues
open AffineView WordPool AnswerKey Separator.UnitEdge

abbrev Mask := BitVec 64
def residue (z : Int) := (z % 64).toNat

-- Read the actual magnitude's first limb. In particular an escaped
-- Word stores a pool index, distinct from the numeric offset.
private def low : Digits → Nat
  | .inline xs => (xs.head?.getD 0).toNat
  | .pooled xs => (xs.head?.getD 0).toNat

def digit (c : Cell) :=
  residue (if c.tag = .negative then -(low c.digits : Int) else (low c.digits : Int))

theorem digit_ok (c : Cell) : digit c = residue c.value := by
  obtain ⟨tag,d⟩ := c
  cases d with
  | inline xs | pooled xs =>
    cases xs <;> simp only [digit,low,Cell.value,residue,Digits.magnitude,base,
      List.head?_nil,List.head?_cons,Option.getD_none,Option.getD_some,
      show (0:UInt32).toNat = 0 by rfl,show (0:UInt64).toNat = 0 by rfl,
      List.map_nil,List.map_cons,Limbs.value] <;> split <;> omega

theorem live_digit {s : Store} {w : Word} {z : Int} (live : Centered.Live s w z) :
    ∃ c, WordPool.read s.values w false = some c ∧ digit c = residue z := by
  obtain ⟨_,c,read,val⟩ := live
  exact ⟨c,read,by rw [digit_ok,(Prod.mk.inj val).1]⟩

-- Masks may be coarser than the actual image. They need only
-- retain the legal residues from the input equation.
def Covers (m : Mask) (rs : List Nat) := ∀ r ∈ rs, m.getLsbD r

def multiples (k : Nat) := (List.range 64).map (fun r => (k*r)%64)

theorem scaled {m : Mask} {k : Int} (ok : Covers m (multiples (residue k))) (x : Int) :
    m.getLsbD (residue (k*x)) := by
  apply ok
  refine List.mem_map.mpr ⟨residue x,List.mem_range.mpr (by unfold residue;omega),?_⟩
  rw [residue,residue,residue,Int.mul_emod k x]
  rw [←Int.toNat_mul (by omega : 0 ≤ k%64) (by omega : 0 ≤ x%64)]
  have nonneg : 0 ≤ k%64 * (x%64) := Int.mul_nonneg (by omega) (by omega)
  omega

theorem linked {m : Mask} {f g : View}
    (ok : Covers m (Linked.image .mul (Linked.relative f g)
      (BitVec.allOnes 64) (BitVec.allOnes 64))) (t : Int) :
    m.getLsbD (residue (f.eval t * g.eval t)) := by
  apply ok
  exact Linked.survives (f:=f) (g:=g) (t:=t)
    (by rw [BitVec.getLsbD_allOnes]; exact decide_eq_true (by omega))
    (by rw [BitVec.getLsbD_allOnes]; exact decide_eq_true (by omega)) .mul

structure Fact where
  root : Nat
  view : View
  image : Mask

def Fact.accepts (f : Fact) (v : Assignment) :=
  f.image.getLsbD (residue (f.view.eval (v f.root))) = true

variable {v : Assignment} {root : Nat} {h : View} {m : Mask}

-- A seeded forward pass can already have a restriction on this
-- output. Combining two covering masks preserves the same wire.
theorem seeded_fact {prior : Mask} {z : Int} (output : z = h.eval (v root))
    (old : prior.getLsbD (residue z)) (image : m.getLsbD (residue z)) :
    Fact.accepts ⟨root,h,prior &&& m⟩ v := by
  simp [Fact.accepts,← output,old,image]

-- Both unseeded routes use the original product equation and the output map.
-- The multiplicands' common root can differ from the output root.
theorem linked_fact {f g : View} {t : Int}
    (eq : f.eval t * g.eval t = h.eval (v root))
    (ok : Covers m (Linked.image .mul (Linked.relative f g)
      (BitVec.allOnes 64) (BitVec.allOnes 64))) :
    Fact.accepts ⟨root,h,m⟩ v := by
  simpa only [Fact.accepts,eq] using linked ok t

theorem scaled_fact {s : Store} {w : Word} {k x : Int}
    (live : Centered.Live s w k) (eq : k*x = h.eval (v root))
    (ok : ∀ c, WordPool.read s.values w false = some c → Covers m (multiples (digit c))) :
    Fact.accepts ⟨root,h,m⟩ v := by
  obtain ⟨c,read,same⟩ := live_digit live
  have kept := ok c read
  rw [same] at kept
  simpa only [Fact.accepts,eq] using scaled kept x

-- Two signed links and one directed scale. The low digits of the
-- offsets suffice even if neither link is the identity.
def directed (f g : View) (k : Nat) : List Nat :=
  let scale : Int := if g.reflected then -(k:Int) else k
  let slope := if f.reflected then -scale else scale
  let shift := (residue g.offset : Int) + scale * residue f.offset
  (List.range 64).map (fun (r : Nat) => residue ((r:Int) * (slope*r + shift)))

theorem directed_length (f g : View) (k : Nat) : (directed f g k).length = 64 := by
  simp [directed]

private theorem lowMul {a b c d : Int} (left : a%64 = c%64) (right : b%64 = d%64) :
    a*b%64 = c*d%64 := by
  rw [Int.mul_emod,left,right,←Int.mul_emod]

theorem directed_fact {s : Store} {w : Word} {k x : Int} {f g : View}
    (live : Centered.Live s w k) (eq : x * g.eval (k * f.eval x) = h.eval (v root))
    (ok : ∀ c, WordPool.read s.values w false = some c → Covers m (directed f g (digit c))) :
    Fact.accepts ⟨root,h,m⟩ v := by
  obtain ⟨c,read,same⟩ := live_digit live
  rw [Fact.accepts]
  dsimp only
  rw [←eq]
  apply ok c read
  rw [same]
  refine List.mem_map.mpr ⟨residue x,List.mem_range.mpr (by unfold residue; omega),?_⟩
  have low (z : Int) : (residue z : Int)%64 = z%64 := by unfold residue; omega
  have offset := lowMul (low k) (low f.offset)
  have linear := lowMul (low k) (low x)
  apply congrArg Int.toNat
  apply lowMul (low x)
  cases left : f.reflected <;> cases right : g.reflected <;>
    simp [View.eval,left,right,Int.mul_add,Int.mul_sub,Int.neg_mul] <;>
    have := low g.offset <;> omega

-- The executable image uses 32-bit wrapping arithmetic and the full
-- rotation distance. Rust rotates a single 64-bit one on each trial.
private def trial (f g : View) (k r : Nat) : BitVec 32 :=
  let c := BitVec.ofInt 32 k
  let scale := if g.reflected then -c else c
  let slope := if f.reflected then -scale else scale
  let shift := BitVec.ofInt 32 (residue g.offset) + scale * BitVec.ofInt 32 (residue f.offset)
  let x := BitVec.ofInt 32 r
  x * (slope * x + shift)

def image (f g : View) (k : Nat) : Mask :=
  (List.range 64).foldl (fun m r => m ||| (1#64).rotateLeft (trial f g k r).toNat) 0

private theorem wrap (i : Int) : (BitVec.ofInt 32 i).toNat % 64 = residue i := by
  rw [BitVec.toNat_ofInt,residue]
  omega

private theorem trial_eq (f g : View) (k : Nat) :
    (List.range 64).map (fun r => (trial f g k r).toNat % 64) = directed f g k := by
  cases left : f.reflected <;> cases right : g.reflected <;>
    simp only [trial,directed,left,right,Bool.false_eq_true,if_false,if_true,
      ←BitVec.ofInt_neg,←BitVec.ofInt_mul,←BitVec.ofInt_add,wrap]

private theorem rotate_one (i n : Nat) :
    ((1#64).rotateLeft n).getLsbD i = true ↔ n % 64 = i := by
  rw [BitVec.getLsbD_rotateLeft]
  by_cases h : i < n%64
  · simp [h,BitVec.getLsbD_one]; omega
  · simp [h,BitVec.getLsbD_one]; omega

theorem image_iff (f g : View) (k i : Nat) :
    (image f g k).getLsbD i = true ↔ i ∈ directed f g k := by
  have step (rs : List Nat) (m : Mask) :
      (rs.foldl (fun a r => a ||| (1#64).rotateLeft (trial f g k r).toNat) m).getLsbD i =
        true ↔ m.getLsbD i ∨ i ∈ rs.map (fun r => (trial f g k r).toNat % 64) := by
    induction rs generalizing m with
    | nil => simp
    | cons r rs ih =>
      simp only [List.foldl_cons,ih,BitVec.getLsbD_or,Bool.or_eq_true,rotate_one,
        List.map_cons,List.mem_cons,or_assoc,eq_comm (a := i)]
  rw [image,step,trial_eq]
  simp

-- A path can reduce offsets before composing edges. The two
-- endpoints of a relative link can also be reduced separately.
def reduced (f : View) : View := ⟨f.reflected,residue f.offset⟩

theorem reduced_live {s : Store} {w : Word} {c : Cell}
    (live : Centered.Live s w h.offset) (read : WordPool.read s.values w false = some c) :
    reduced h = ⟨h.reflected,digit c⟩ := by
  obtain ⟨d,lookup,same⟩ := live_digit live
  obtain rfl := Option.some.inj (lookup.symm.trans read)
  rw [same]
  rfl

theorem reduced_comp (f g : View) :
    reduced ((reduced f).comp (reduced g)) = reduced (f.comp g) := by
  simp [reduced,View.comp,View.eval,residue]
  split <;> omega

def link (f g : View) := reduced (Linked.relative (reduced f) (reduced g))

private theorem link_eq (f g : View) : link f g = reduced (Linked.relative f g) := by
  simp [link,reduced,Linked.relative,residue]
  split <;> omega

private theorem image_reduced (f g : View) (k : Nat) :
    image (reduced f) (reduced g) k = image f g k := by
  have low (v : View) : residue (reduced v).offset = residue v.offset := by
    simp only [residue,reduced]
    omega
  simp only [image,trial,low]
  rfl

private theorem accepts_reduced :
    Fact.accepts ⟨root,reduced h,m⟩ v ↔ Fact.accepts ⟨root,h,m⟩ v := by
  simp only [Fact.accepts,View.eval,reduced,residue]
  apply iff_of_eq
  congr 2
  split <;> omega

-- The scale can put its literal in either input. Independently,
-- the product can read the dependent operand first.
def product (x y z : Nat) (swap : Bool) : Separator.Producer :=
  if swap then ⟨.mul,y,x,z⟩ else ⟨.mul,x,y,z⟩

private theorem ordered {x y z : Nat} {swap : Bool}
    (ok : DirectedBounds.holds v (product x y z swap)) : v x * v y = v z := by
  cases swap
  · exact ok
  · rw [Int.mul_comm]
    exact ok

private theorem relative {p : Forest} {i j : Nat} (same : p.root i = p.root j) :
    (Linked.relative (p.view i) (p.view j)).eval (p.lift v i) = p.lift v j := by
  simp only [Forest.lift,same,Linked.related]

-- The two root comparisons relate x to a and b to y. No assumption
-- about an ordering of equations or a shared root of x and y.
theorem selected_fact {s : Store} {w : Word} {c : Cell} {p : Forest}
    {literal a b x y z : Nat} {reverse swap : Bool}
    (scale : DirectedBounds.holds (p.lift v) (product literal a b reverse))
    (target : DirectedBounds.holds (p.lift v) (product x y z swap))
    (live : Centered.Live s w (p.lift v literal))
    (read : WordPool.read s.values w false = some c)
    (left : p.root x = p.root a) (right : p.root b = p.root y) :
    Fact.accepts ⟨p.root z, reduced (p.view z), image
      (link (p.view x) (p.view a))
      (link (p.view b) (p.view y)) (digit c)⟩ v := by
  rw [accepts_reduced,link_eq,link_eq,image_reduced]
  apply directed_fact (x := p.lift v x)
    (f := Linked.relative (p.view x) (p.view a))
    (g := Linked.relative (p.view b) (p.view y)) live
  · rw [relative left,ordered scale,relative right,ordered target]
    rfl
  · intro d lookup i mem
    obtain rfl := Option.some.inj (read.symm.trans lookup)
    exact (image_iff ..).mpr mem

-- Replacing a signed output offset by the low bits read through
-- its live pool handle leaves the test on the root unchanged.
theorem reduced_offset {s : Store} {w : Word} {c : Cell}
    (live : Centered.Live s w h.offset) (read : WordPool.read s.values w false = some c) :
    Fact.accepts ⟨root,⟨h.reflected,digit c⟩,m⟩ v ↔ Fact.accepts ⟨root,h,m⟩ v := by
  rw [←reduced_live live read,accepts_reduced]

abbrev Table := Nat → Mask

-- An ineligible occurrence supplies none and leaves the table
-- unchanged. Returning none from update requires an empty meet.
def update (s : Table) : Option Fact → Option Table
  | none => some s
  | some f =>
    let mask := s f.root &&& through f.view.inverse f.image
    if mask = 0 then none else some fun i => if i = f.root then mask else s i

def Agrees (s : Table) (v : Assignment) := ∀ i, (s i).getLsbD (residue (v i))

theorem kept {v : Assignment} {s : Table} (old : Agrees s v)
    {f : Fact} (ok : f.accepts v) :
    ∃ t, update s (some f) = some t ∧ Agrees t v := by
  have hit : (s f.root &&& through f.view.inverse f.image).getLsbD (residue (v f.root)) := by
    rw [BitVec.getLsbD_and,old,Bool.true_and]
    unfold residue
    rw [through_bit,show f.view.inverse.inverse.eval (v f.root) = f.view.eval (v f.root) by
      rw [View.inv_eq];simp]
    exact ok
  rw [update]
  split
  · next zero => simp [zero] at hit
  · refine ⟨_,rfl,?_⟩
    intro i
    dsimp only
    split
    · next same => exact same.symm ▸ hit
    · exact old i

theorem survives {v : Assignment} {facts : List (Option Fact)}
    (sound : ∀ f, some f ∈ facts → f.accepts v) :
    ∃ t, facts.foldlM update (fun _ => BitVec.allOnes 64) = some t ∧ Agrees t v := by
  have step {s : Table} (old : Agrees s v) :
      ∃ t, facts.foldlM update s = some t ∧ Agrees t v := by
    induction facts generalizing s with
    | nil => exact ⟨s,rfl,old⟩
    | cons x xs ih =>
      have tail := fun f h => sound f (List.mem_cons_of_mem _ h)
      rw [List.foldlM_cons]
      cases x with
      | none => exact ih tail old
      | some f =>
        obtain ⟨t,hit,good⟩ := kept old (sound _ List.mem_cons_self)
        rw [hit]
        exact ih tail good
  apply step
  intro i
  rw [BitVec.getLsbD_allOnes]
  exact decide_eq_true (by unfold residue; omega)

-- The first product is even, and the second is also even in its
-- own output coordinate. A shift by one makes the root masks disjoint.
#guard Id.run do
  let even : Mask := 0x5555555555555555
  let first := some (Fact.mk 0 View.identity even)
  let other := fun j => some (Fact.mk j ⟨false,-1⟩ even)
  let check := fun facts : List (Option Fact) =>
    (facts.foldlM update (fun _ => BitVec.allOnes 64)).isSome
  return !check [first,none,other 0] && !check [other 0,first] && check [first,other 1]

#print axioms seeded_fact
#print axioms live_digit
#print axioms linked_fact
#print axioms scaled_fact
#print axioms directed_length
#print axioms directed_fact
#print axioms image_iff
#print axioms reduced_comp
#print axioms reduced_live
#print axioms selected_fact
#print axioms reduced_offset
#print axioms scaled
#print axioms linked
#print axioms survives
end No.RootResidues

import GoldPublic
import GoldExtend

/- Each step subtracts the same byte times its public coefficient.
   Collect the two linear forms in the coefficient digits before
   interpolation, leaving only two cubic extensions. -/
namespace No.GoldCompress
open GoldMix GoldRate
open GoldCubic (E)
open GoldMerkle (enc point)
open EarlyGeometry (depth g h)
open EarlyRows (Column Rule)
open GoldTables (Mix)

abbrev Key := Axis × Fin 8
def keys := axes.flatMap fun a => (List.finRange 8).map fun j => (a,j)

section
variable {F : Type} [Lean.Grind.Field F]

-- The scalar list is read in the same low-then-shifted order as Batch.sum.
def collect : List Key → List F → (Key → F) → F × F
  | [],_,_ | _,[],_ => (0,0)
  | d::_,[a],f => (a*f d,0)
  | d::ds,a::b::ws,f =>
    let rest := collect ds ws f
    (a*f d+rest.1,b*f d+rest.2)

private def pairs (xn inv : F) (xs : List Key) (f : Key → F) :=
  xs.flatMap fun d => [f d*inv,xn*(f d*inv)]

private def dot (v ws : List F) (z : F) :=
  (v.zip ws).foldl (fun t x => t+x.2*x.1) z

private theorem delta (xs : List Key) (ws : List F) (a b : F)
    (xn inv byte : F) (base digits : Key → F) :
    dot (pairs xn inv xs (fun d => base d - byte*digits d)) ws a -
      dot (pairs xn inv xs base) ws b =
    a-b-byte*((collect xs ws digits).1+xn*(collect xs ws digits).2)*inv := by
  induction xs generalizing ws a b with
  | nil => simp only [collect,pairs,List.flatMap_nil,dot,List.zip_nil_left,List.foldl_nil]; grind
  | cons d ds ih =>
    rcases ws with _|⟨w,_|⟨v,ws⟩⟩
    · simp only [dot,List.zip_nil_right,List.foldl_nil,collect]; grind
    · simp only [dot,collect,pairs,List.flatMap_cons,List.cons_append,List.zip_cons_cons,
        List.zip_nil_right,List.foldl_cons,List.foldl_nil]; grind
    · rw [collect]
      change dot (pairs xn inv ds _) ws (a + w*((base d - byte*digits d)*inv) +
        v*(xn*((base d - byte*digits d)*inv))) -
        dot (pairs xn inv ds base) ws (b + w*(base d*inv)+v*(xn*(base d*inv))) = _
      rw [ih]
      grind

private theorem through (xs : List Key) (ws : List F) (prior : List F) (mask : F)
    (xn inv byte : F) (base digits : Key → F) :
    dot (prior ++ pairs xn inv xs (fun d => base d - byte*digits d)) ws mask =
    dot (prior ++ pairs xn inv xs base) ws mask -
      byte*((collect xs (ws.drop prior.length) digits).1 +
        xn*(collect xs (ws.drop prior.length) digits).2)*inv := by
  induction prior generalizing ws mask with
  | nil =>
    have := delta xs ws mask mask xn inv byte base digits
    simp only [List.nil_append,List.length_nil,List.drop_zero]
    grind
  | cons v vs ih =>
    cases ws with
    | nil =>
      simp only [dot,List.zip_nil_right,List.foldl_nil,List.drop_nil]
      cases xs <;> simp only [collect] <;> grind
    | cons w ws => exact ih ws (mask+w*v)
end

section
variable {F : Type} [Lean.Grind.Field F]

private theorem linear_fft (k : Nat) (h c : F) (u v : Nat → F) (i : Nat) :
    FFT.fft k h (fun j => c*u j + v j) i = c * FFT.fft k h u i + FFT.fft k h v i := by
  induction k generalizing h u v i with
  | zero => rfl
  | succ k ih =>
    simp only [FFT.fft]
    rw [ih (h*h) (fun j => u (2*j)) (fun j => v (2*j)),
        ih (h*h) (fun j => u (2*j+1)) (fun j => v (2*j+1))]
    split <;> grind

theorem linear (k : Nat) (h c : F) (u v : Nat → F) (x : F) :
    FFT.polynomial k h (fun j => c*u j + v j) x =
      c*FFT.polynomial k h u x + FFT.polynomial k h v x := by
  have eq : FFT.coefficients k h (fun j => c*u j + v j) =
      fun i => c*FFT.coefficients k h u i + FFT.coefficients k h v i := by
    funext i
    simp only [FFT.coefficients,linear_fft,Lean.Grind.Field.div_eq_mul_inv]
    grind
  unfold FFT.polynomial
  rw [eq,FFT.add_horner,scale_horner]

theorem interpolate (k : Nat) (h x : F) (xs : List Key) (ws : List F)
    (v : Key → Nat → F) :
    (FFT.polynomial k h (fun i => (collect xs ws (fun d => v d i)).1) x,
     FFT.polynomial k h (fun i => (collect xs ws (fun d => v d i)).2) x) =
      collect xs ws (fun d => FFT.polynomial k h (v d) x) := by
  have zero : FFT.polynomial k h (fun _ => 0) x = 0 := by
    have eq := linear k h 1 (fun _ => 0) (fun _ => 0) x
    simp only [Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.add_zero] at eq
    grind
  induction xs generalizing ws with
  | nil => simp [collect,zero]
  | cons d ds ih =>
    rcases ws with _ | ⟨a,_|⟨b,ws⟩⟩
    · simp [collect,zero]
    · have eq := linear k h a (v d) (fun _ => 0) x
      simp only [Lean.Grind.Semiring.add_zero,zero] at eq
      simp only [collect,zero,eq]
    · simp only [collect]
      rw [linear k h a (v d),linear k h b (v d)]
      exact congrArg (fun r : F × F =>
        (a*FFT.polynomial k h (v d) x+r.1, b*FFT.polynomial k h (v d) x+r.2)) (ih ws)
end

def blank (p : Public E) : Public E := {p with weight := fun _ _ => 0}

private def head :=
  (List.finRange 8).map (Rule.bit (A:=Axis)) ++ axes.map Rule.late ++
    axes.flatMap (fun j => (List.finRange 8).map (Rule.init j))

private theorem order :
    GoldRate.rules = head ++ keys.map (fun d => Rule.step d.1 d.2) := by
  simp only [GoldRate.rules,head,keys,List.map_flatMap,List.map_map,Function.comp_def]

private def initial (xn : E) (u : Row) (r : Rules) :=
  columns.flatMap (fun j => [u j,xn*u j]) ++ head.flatMap fun j =>
    let q := r j * (xn-1)⁻¹
    if EarlyMasked.localOnly j then [q] else [q,xn*q]

private theorem decompose (xn : E) (u : Row) (r : Rules) :
    values xn u r = initial xn u r ++ pairs xn (xn-1)⁻¹ keys (fun d => r (.step d.1 d.2)) := by
  simp only [values,order,List.flatMap_append,List.flatMap_map,List.append_assoc,initial,
    pairs]
  rfl

private theorem unchanged (s : Spec) (xn : E) (p : Public E) (u v : Row) :
    initial xn u (evaluate s p u v) = initial xn u (evaluate s (blank p) u v) := by
  simp only [initial,head,List.flatMap_append,List.flatMap_assoc,List.flatMap_map,evaluate,blank]

private theorem remove {F : Type} [Lean.Grind.Field F] (a b c x d z : F) :
    a - (b + c*x + d + z) = a - (b + c*0 + d + z) - c*x := by grind

private theorem step (s : Spec) (p : Public E) (u v : Row) :
    (fun d : Key => evaluate s p u v (.step d.1 d.2)) =
    fun d => evaluate s (blank p) u v (.step d.1 d.2) - EarlyRows.chunk u*p.weight d.1 d.2 := by
  funext d
  exact remove ..

private theorem cut (xn : E) (u : Row) (r : Rules) : (initial xn u r).length = 129 := by
  rfl

def amount (p : Public E) (ws : List E) :=
  collect keys (ws.drop 129) fun d => p.weight d.1 d.2

def corrected (xn : E) (u : Row) (ab : E × E) (z : E) :=
  z - EarlyRows.chunk u * (ab.1+xn*ab.2)*(xn-1)⁻¹

theorem corrected_eq (s : Spec) (p : Public E) (xn : E) (u v : Row)
    (ws : List E) (mask : E) :
    corrected xn u (amount p ws)
      (dot (values xn u (evaluate s (blank p) u v)) ws mask) =
    dot (values xn u (evaluate s p u v)) ws mask := by
  rw [decompose,decompose,unchanged s xn p,step s p]
  have eq := through keys ws (initial xn u (evaluate s (blank p) u v)) mask
    xn (xn-1)⁻¹ (EarlyRows.chunk u)
    (fun d => evaluate s (blank p) u v (.step d.1 d.2)) (fun d => p.weight d.1 d.2)
  rw [cut] at eq
  exact eq.symm

private def digit (s : Spec) (d : Key) : Nat → E :=
  EarlyRows.weight enc s d.1 d.2

private def aggregate (s : Spec) (ws : List E) (i : Nat) :=
  collect keys ws (fun d => digit s d i)

structure Tables where
  plain : Array E
  shifted : Array E

-- Bind the list of 48 scalars before visiting any input rows.
@[noinline] def build (P : Nat) (s : Spec) (ws : List E) : Tables :=
  let row := aggregate s (ws.drop 129)
  ⟨GoldExtend.table P (fun i => (row i).1),GoldExtend.table P (fun i => (row i).2)⟩

def Tables.get (t : Tables) (i : Nat) :=
  (t.plain[i]?.getD 0,t.shifted[i]?.getD 0)

abbrev expected (P : Nat) (s : Spec) (i : Nat) :=
  publicCols (depth P) s (fun z => FFT.polynomial (depth P) (h enc P) z (point P i))

theorem lookup {P : Nat} (fit : depth P ≤ 30) (s : Spec) (ws : List E)
    (i : Nat) (hi : i < 2^(depth P+2)) :
    (build P s ws).get i = amount (expected P s i) ws := by
  simp only [build,Tables.get,GoldExtend.lookup _ fit hi,amount,expected,publicCols_weight]
  exact interpolate (depth P) (h enc P) (point P i) keys (ws.drop 129) (digit s)

def atRow (P : Nat) (s : Spec) (ws : List E) (pub : Public E)
    (ab : E × E) : GoldTables.Eval :=
  fun x first last next more mask =>
    corrected (x^(2^depth P : Nat)) (join first last) ab
      (mixAt (2^depth P) s ws pub x first last next more mask)

theorem agree {P : Nat} (fit : depth P ≤ 30) (s : Spec) (ws : List E)
    (i : Nat) (hi : i < 2^(depth P+2)) :
    atRow P s ws (blank (expected P s i)) ((build P s ws).get i) (point P i) =
      direct P s ws (point P i) := by
  rw [lookup fit s ws i hi]
  funext first last next more mask
  exact corrected_eq s (expected P s i) _ _ _ _ _

#print axioms interpolate
#print axioms corrected_eq
#print axioms agree
end No.GoldCompress

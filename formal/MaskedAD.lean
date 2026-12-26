import SupportBytes

/- Public linear requests on the physical, compact body. The header
   is outside the byte domain. Each masked column reads its own reserve
   and has zero weight on the other two reserves and the odd lane. -/
namespace No.MaskedAD
set_option exponentiation.threshold 512
open Encoding RetainedRecord PaddingMask WireOpening SupportDot
open PublicMatrix (Witness Coin coins)
variable {P : Record.Plan} {c : Profile P} {h : Nat} {header bs : Bytes}
  {x : Witness (.retained P c) h} {F : Type} [Lean.Grind.Field F] {q : Nat}

def slot : Column → Extraction.Slot
  | .x => .x
  | .y => .y
  | .z => .z

def reserve (cast : Nat → F) (n : Nat) (u : F) (rs : List F) :=
  rs.flatMap fun t => block cast 64 (Wiring.weight n u t)

def columns (w z : List F) : Column → List F
  | .x => w ++ z ++ z
  | .y => z ++ w ++ z
  | .z => z ++ z ++ w

def request (P : Record.Plan) (c : Profile P) (h : Nat)
    (s : Schedule F) (cast : Nat → F) (u : F) (j : Column) :=
  let head := RetainedOpening.request P c.allow c.bytes cast s.n s.active u (slot j)
  let w := reserve cast s.n u s.reserve
  let lanes := (SupportOpening.live (.retained P c)).length + 3*h
  head ++ (columns w (List.replicate (h*64) 0) j ++ List.replicate (lanes*64) 0)

variable {s : Schedule F}

theorem reserve_length (cast : Nat → F) (n : Nat) (u : F) (rs : List F) :
    (reserve cast n u rs).length = rs.length * 64 := by
  simp [reserve,List.length_flatMap,block_length,List.map_const']

theorem head_length (P : Record.Plan) (c : Profile P) (s : Schedule F)
    (cast : Nat → F) (u j) :
    (RetainedOpening.request P c.allow c.bytes cast s.n s.active u j).length = (widths P c).sum :=
  (RetainedOpening.length P c.allow c.bytes cast _ (fun _ => 0)).1.trans (encode_size c _)

theorem payload (P : Record.Plan) (c : Profile P) (h : Nat) (s : Schedule F)
    (cast : Nat → F) (u j) :
    (request P c h s cast u j).take (widths P c).sum =
      RetainedOpening.request P c.allow c.bytes cast s.n s.active u (slot j) := by
  rw [request,← head_length P c s cast u (slot j)]
  exact List.take_left

theorem length (P : Record.Plan) (c : Profile P) (count : s.reserve.length = h)
    (cast : Nat → F) (u j) :
    (request P c h s cast u j).length = SupportBody.size P c h := by
  cases j <;> simp only [request,List.length_append,head_length,columns,
    List.length_replicate,reserve_length,count,SupportBody.size,SupportOpening.draws] <;> omega

private theorem reserve_eval (e : Air.Encoding F q) (n : Nat) (u : F)
    (v : F → F) (rs : List F) (cs : List Coin)
    (same : cs.map (fun t => e.cast (decode (little 64 t.val))) = rs.map v) :
    linear e.cast (reserve e.cast n u rs) (cs.flatMap fun t => little 64 t.val) =
      Opening.barycentric n v rs u := by
  induction rs generalizing cs with
  | nil => rfl
  | cons t rs ih =>
    cases cs with
    | nil => contradiction
    | cons b cs =>
      obtain ⟨head,tail⟩ := List.cons.inj same
      dsimp only at head
      have line := block_eval e (Wiring.weight n u t) (little 64 b.val)
        (cs.flatMap fun z => little 64 z.val) (reserve e.cast n u rs)
      rw [little_length,ih cs tail,head] at line
      exact line

def samples (x : Witness (.retained P c) h) (j : Column) :=
  (List.ofFn (x.reserve j)).flatMap fun t => little 64 t.val

private theorem samples_length (x : Witness (.retained P c) h) (j : Column) :
    (samples x j).length = h*64 := by
  simp [samples,List.length_flatMap,little_length,List.map_const']

variable [DecidableEq F]

private theorem sampled (e : Air.Encoding F q) (valid : s.Valid) (count : s.reserve.length = h)
    {u : F} (away : u^s.n ≠ 1) (x : Witness (.retained P c) h) (j : Column) :
    linear e.cast (reserve e.cast s.n u s.reserve) (samples x j) =
      Opening.interpolate s.n (s.noise (coins x s e.cast count) j) s.roots u := by
  rw [← PublicOpening.reserve_sum s valid _ _ _ away]
  apply reserve_eval
  apply List.ext_getElem (by simp [count])
  intro i hi hj
  simp only [List.length_map,List.length_ofFn] at hi hj
  have hit := PublicMatrix.reserve_value x s e valid count j i
  rw [PublicMatrix.reserveBlock,dif_pos hi,List.getElem?_eq_getElem hj] at hit
  simp only [List.getElem_map,List.getElem_ofFn]
  exact hit

private theorem split (x : Witness (.retained P c) h) :
    SupportBody.body x = encodeFor P c.allow c.bytes (Record.values x.record.words) ++
      (samples x .x ++ (samples x .y ++ (samples x .z ++
        (List.ofFn fun k => x.lane (LaneSupport.slot (SupportFrame.shape (.retained P c) h) k)).flatMap
          fun t => little 64 t.val))) := by
  have head := List.take_left (l₁:=List.ofFn (x.reserve .x) ++ List.ofFn (x.reserve .y) ++
      List.ofFn (x.reserve .z)) (l₂:=List.ofFn x.lane)
  simp only [List.length_append,List.length_ofFn,show h+h+h = 3*h by omega] at head
  rw [SupportBody.body,SupportFrame.packed,PublicMatrix.coinList,head]
  simp only [List.flatMap_append,List.append_assoc,samples]

omit [DecidableEq F] in
private theorem linear_zero (cast : Nat → F) (n : Nat) (bs : Bytes) :
    linear cast (List.replicate n 0) bs = 0 := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil => rfl
    | cons b bs => rw [List.replicate_succ,linear,ih]; grind

theorem reply (hit : SupportBody.read P c h header bs = some x)
    (e : Air.Encoding F q) (valid : s.Valid) (count : s.reserve.length = h)
    {u : F} (away : u^s.n ≠ 1) (j : Column) :
    linear e.cast (request P c h s e.cast u j) bs =
      (MaskedWire.respond s x.record e.cast (coins x s e.cast count) u).get (slot j) := by
  obtain ⟨ok,_,_,rfl⟩ := SupportBody.read_iff.mp hit
  have eq := Rows.direct_retained (x.record.read ok) e s.n s.active u
  change Rows.direct e.cast (.retained P c) s.n s.active u x.record.block = _ at eq
  rw [split,MaskedWire.respond,eq]
  cases j <;>
    simp (disch := simp only [head_length,encode_size,reserve_length,
        List.length_replicate,count,samples_length]) only
      [request,columns,List.append_assoc,linear_append,linear_zero,sampled e valid count away,
       Reply.get,RetainedOpening.direct,slot] <;> grind

open WireSumcheck (vector combine Requests)

def requests (P : Record.Plan) (c : Profile P) (h : Nat)
    (s : Schedule F) (cast : Nat → F) (u : F) : Requests F :=
  let w := fun j => vector (request P c h s cast u j)
  fun a b i => w .x i + a * w .y i + b * w .z i

-- The odd bytes are live byte-domain coordinates but do not enter the
-- masked tape replies. Positions beyond the physical body are zero too.
omit [DecidableEq F] in
theorem padding (P : Record.Plan) (c : Profile P) (count : s.reserve.length = h)
    (cast : Nat → F) (u a b : F) {i : Nat} (off : (widths P c).sum + 3*h*64 ≤ i) :
    requests P c h s cast u a b i = 0 := by
  have zero (j) : vector (request P c h s cast u j) i = 0 := by
    have size : (columns (reserve cast s.n u s.reserve) (List.replicate (h*64) 0) j).length =
        3*h*64 := by
      cases j <;> simp only [columns,List.length_append,reserve_length,count,
        List.length_replicate] <;> omega
    simp only [vector,request]
    rw [List.getElem?_append_right (by rw [head_length]; omega),head_length,
      List.getElem?_append_right (by rw [size]; omega),List.getElem?_replicate]
    split <;> rfl
  simp only [requests,zero]
  grind

-- A field vector need not encode bytes. This total serves as the
-- reference for the joint check even if a byte constraint fails.
def response (P : Record.Plan) (c : Profile P) (h : Nat)
    (s : Schedule F) (cast : Nat → F) (u : F) (v : WireSumcheck.Vector F) : Reply F :=
  let get := fun j => Wiring.dot v (vector (request P c h s cast u j)) (2^depth P c h)
  ⟨get .x,get .y,get .z⟩

omit [DecidableEq F] in
theorem combined (P : Record.Plan) (c : Profile P) (h : Nat)
    (s : Schedule F) (cast : Nat → F) (u : F) (v : WireSumcheck.Vector F) (a b : F) :
    Wiring.dot v (requests P c h s cast u a b) (2^depth P c h) =
      combine a b (response P c h s cast u v) := by
  let w := fun j => vector (request P c h s cast u j)
  have eq (k) : Wiring.dot v (requests P c h s cast u a b) k =
      Wiring.dot v (w .x) k + a*Wiring.dot v (w .y) k + b*Wiring.dot v (w .z) k := by
    induction k with
    | zero => simp only [Wiring.dot]; grind
    | succ k ih => simp only [Wiring.dot,ih]; unfold requests w; grind
  exact eq _

theorem response_eq (hit : SupportBody.read P c h header bs = some x)
    (e : Air.Encoding F q) (valid : s.Valid) (count : s.reserve.length = h)
    {u : F} (away : u^s.n ≠ 1) :
    response P c h s e.cast u (bytes e.cast bs) =
      MaskedWire.respond s x.record e.cast (coins x s e.cast count) u := by
  let v := bytes e.cast bs
  let w := fun j => vector (request P c h s e.cast u j)
  have len := (SupportBody.exact_length.mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)).2
  have col (j) : Wiring.dot v (w j) (2^depth P c h) =
      (MaskedWire.respond s x.record e.cast (coins x s e.cast count) u).get (slot j) := by
    rw [← reply hit e valid count away]
    exact WireSumcheck.linear_dot _ _ _ _ (len ▸ fits P c h)
      ((length P c count e.cast u j).trans len.symm)
  simp only [response]
  rw [col,col,col]
  rfl

theorem dots (hit : SupportBody.read P c h header bs = some x)
    (e : Air.Encoding F q) (valid : s.Valid) (count : s.reserve.length = h)
    {u : F} (away : u^s.n ≠ 1) (a b : F) :
    Wiring.dot (bytes e.cast bs) (requests P c h s e.cast u a b) (2^depth P c h) =
      combine a b (MaskedWire.respond s x.record e.cast (coins x s e.cast count) u) := by
  rw [combined,response_eq hit e valid count away]

omit [DecidableEq F] in
theorem response_congr (P : Record.Plan) (c : Profile P) (h : Nat)
    (s : Schedule F) (cast : Nat → F) (u : F) {v v' : WireSumcheck.Vector F}
    (same : ∀ i < 2^depth P c h, v i = v' i) :
    response P c h s cast u v = response P c h s cast u v' := by
  have eq (w : WireSumcheck.Vector F) (k : Nat) (le : k ≤ 2^depth P c h) :
      Wiring.dot v w k = Wiring.dot v' w k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Wiring.dot,Wiring.dot,ih (by omega),same k le]
  simp only [response,eq _ _ (Nat.le_refl _)]

#print axioms payload
#print axioms length
#print axioms reply
#print axioms padding
#print axioms combined
#print axioms response_eq
#print axioms dots
#print axioms response_congr
end No.MaskedAD

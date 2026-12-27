import LFRelativeTapeSound

/- Compute the two coordinate maxima of a symbolic call before the
   linear constraints are applied. Different choices may attain size
   and depth. These maxima impose no new compiler rejection. -/
namespace No.LFRelative.Envelope
set_option autoImplicit false
open Explicit (Raw)
open EventText (closeLams)
open EventText.CoreReduct (dimensions extent visit visit_iff)
open Index.Dimensions (Dim join)
open Eliminators (apps)
open Select (Pick selected)

def peak : List Operand → Dim
  | [] => (0,0)
  | x::xs =>
    let a := dimensions x.term
    let b := peak xs
    (max a.1 b.1,max a.2 b.2)

def calls (start : Dim) (ports : List (List Operand)) : Dim :=
  ports.foldl (fun m row => join m (peak row)) start

def bound (s : Source) (b : Branch) : Dim :=
  let d := calls (1,1) b.ports
  (d.1+s.arity,d.2+s.arity)

def Below (x y : Dim) := x.1 ≤ y.1 ∧ x.2 ≤ y.2

private theorem enters (k : Nat) (body : Raw) :
    dimensions (closeLams k body) = ((dimensions body).1+k,(dimensions body).2+k) := by
  have go : ∀ j, extent [] j (closeLams k body) =
      ((dimensions body).1+k,(dimensions body).2+k) := by
    induction k with
    | zero =>
      intro j
      have h := EventText.CoreReduct.size_exact [] body 0 j
      rw [← Eliminators.serial_parallel] at h
      exact h
    | succ k ih =>
      intro j
      rw [closeLams,extent,ih]
      rfl
  exact go 0

private theorem inside (x : Operand) {row : List Operand} (hit : x ∈ row) :
    Below (dimensions x.term) (peak row) := by
  induction row with
  | nil => contradiction
  | cons y xs ih =>
    rcases List.mem_cons.mp hit with rfl | rest
    · exact ⟨Nat.le_max_left ..,Nat.le_max_left ..⟩
    · exact ⟨Nat.le_trans (ih rest).1 (Nat.le_max_right ..),
        Nat.le_trans (ih rest).2 (Nat.le_max_right ..)⟩

private theorem extend {ps js xs} (ok : selected ps js = some xs) {t : Raw} {d : Dim}
    (prior : Below (dimensions t) d) :
    Below (dimensions (apps t (xs.map Operand.term))) (calls d ps) := by
  induction ps generalizing js xs t d with
  | nil => cases js <;> cases ok; exact prior
  | cons row rows ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      simp [selected,Option.bind_eq_some_iff] at ok
      obtain ⟨x,hit,ys,tail,rfl⟩ := ok
      have here := inside x (List.mem_of_getElem? hit)
      apply ih tail (t:=.app t x.term) (d:=join d (peak row))
      change Below (join (dimensions t) (dimensions x.term)) _
      simp only [Below,join] at *
      omega

theorem upper {bs : List Branch} {p : Pick} {s : Source} {e : Raw}
    (picked : instantiatePick s bs p = some e) :
    ∃ b, bs[p.branch]? = some b ∧ Below (dimensions e) (bound s b) := by
  simp [instantiatePick,Option.bind_eq_some_iff] at picked
  obtain ⟨b,head,xs,ok,rfl⟩ := picked
  have shape := extend ok (t:=.atom b.head) (d:=(1,1)) (by constructor <;> exact Nat.le_refl _)
  refine ⟨b,head,?_⟩
  rw [enters]
  exact ⟨Nat.add_le_add_right shape.1 _,Nat.add_le_add_right shape.2 _⟩

def coordinate (depth : Bool) (d : Dim) := if depth then d.2 else d.1

private theorem maximum (depth : Bool) (xs : List Operand) (ne : xs ≠ []) :
    ∃ (j : Nat) (x : Operand), xs[j]? = some x ∧ coordinate depth (dimensions x.term) = coordinate depth (peak xs) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have eq : coordinate depth (peak (x::xs)) =
        max (coordinate depth (dimensions x.term)) (coordinate depth (peak xs)) := by
      cases depth <;> rfl
    rw [eq]
    by_cases lt : coordinate depth (peak xs) ≤ coordinate depth (dimensions x.term)
    · exact ⟨0,x,rfl,(Nat.max_eq_left lt).symm⟩
    · have rest : xs ≠ [] := by
        rintro rfl
        exact lt (by cases depth <;> exact Nat.zero_le _)
      obtain ⟨j,y,hit,got⟩ := ih rest
      exact ⟨j+1,y,hit,got.trans (Nat.max_eq_right (Nat.le_of_not_ge lt)).symm⟩

private theorem can_reach (depth : Bool) (ps : List (List Operand))
    (ne : ∀ row ∈ ps, row ≠ []) (t : Raw) :
    ∃ (js : List Nat) (xs : List Operand), selected ps js = some xs ∧
      coordinate depth (dimensions (apps t (xs.map Operand.term))) =
        coordinate depth (calls (dimensions t) ps) := by
  induction ps generalizing t with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons row rows ih =>
    obtain ⟨top,tail⟩ := List.forall_mem_cons.mp ne
    obtain ⟨j,x,hit,got⟩ := maximum depth row top
    obtain ⟨js,xs,sel,attain⟩ := ih tail (.app t x.term)
    refine ⟨j::js,x::xs,by simp [selected,hit,sel],attain.trans ?_⟩
    have same (ds : List (List Operand)) (a b : Dim)
        (h : coordinate depth a = coordinate depth b) :
        coordinate depth (calls a ds) = coordinate depth (calls b ds) := by
      induction ds generalizing a b with
      | nil => exact h
      | cons p ds step =>
        apply step (join a (peak p)) (join b (peak p))
        cases depth <;> simp_all only [coordinate,join,↓reduceIte,Bool.false_eq_true]
    apply same rows _ (join (dimensions t) (peak row))
    change coordinate depth (join (dimensions t) (dimensions x.term)) = _
    cases depth <;> simp only [coordinate,join,↓reduceIte,Bool.false_eq_true] at got ⊢ <;> rw [got]

theorem attained {bs : List Branch} {i : Nat} {b : Branch} (s : Source)
    (head : bs[i]? = some b) (ne : ∀ row ∈ b.ports, row ≠ []) (depth : Bool) :
    ∃ js term, instantiatePick s bs ⟨i,js⟩ = some term ∧
      coordinate depth (dimensions term) = coordinate depth (bound s b) := by
  obtain ⟨js,xs,picked,eq⟩ := can_reach depth _ ne (.atom b.head)
  refine ⟨js,closeLams s.arity (apps (.atom b.head) (xs.map Operand.term)),
    by simp [instantiatePick,head,picked],?_⟩
  rw [enters]
  cases depth <;> exact congrArg (· + s.arity) eq

-- The raw replay checker and the graph decoder share these structural
-- limits. Neither the byte limit nor total checker work is inferred.
def Fits (term : Raw) := (visit term 32768).isSome

theorem fits_iff (term : Raw) : Fits term ↔ Below (dimensions term) (32768,256) := by
  simp only [Fits,Below,Option.isSome_iff_exists,visit_iff]
  constructor
  · rintro ⟨_,_,small,short⟩
    exact ⟨small,short⟩
  · rintro ⟨small,short⟩
    exact ⟨32768-(dimensions term).1,by omega,small,short⟩

theorem eligible {bs : List Branch} {i : Nat} {b : Branch} (s : Source)
    (head : bs[i]? = some b) (ne : ∀ row ∈ b.ports, row ≠ []) :
    Below (bound s b) (32768,256) ↔
    ∀ js e, instantiatePick s bs ⟨i,js⟩ = some e → Fits e := by
  constructor
  · intro limits js e chosen
    obtain ⟨_,eq,small⟩ := upper chosen
    cases Option.some.inj (eq.symm.trans head)
    exact (fits_iff e).mpr ⟨Nat.le_trans small.1 limits.1,Nat.le_trans small.2 limits.2⟩
  · intro fits
    obtain ⟨js,x,sel,size⟩ := attained s head ne false
    obtain ⟨ks,y,hit,depth⟩ := attained s head ne true
    exact ⟨Nat.le_trans (Nat.le_of_eq size.symm) ((fits_iff x).mp (fits js _ sel)).1,
      Nat.le_trans (Nat.le_of_eq depth.symm) ((fits_iff y).mp (fits ks _ hit)).2⟩

theorem readback {source path : String} (t : Target source path)
    {words : List Nat} (ok : Record.check t.tape words = true) :
    ∃ e b, t.read words = some e ∧ Solution t e ∧ b ∈ t.bs ∧ Below (dimensions e) (bound t.s b) := by
  obtain ⟨e,raw,solved⟩ := t.extract ok
  obtain ⟨_,_,chosen⟩ := solved.picked
  obtain ⟨b,head,le⟩ := upper chosen
  exact ⟨e,b,raw,solved,List.mem_of_getElem? head,le⟩

private theorem prechecked {s : Source} {dag : String} {left rest : Nat}
    {g : EventText.Subject.Graph} (ok : checkGraph s dag left = .ok (g,rest)) :
    Fits g.term := by
  unfold checkGraph checkGraphWith at ok
  simp only [List.size_toArray] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i u n passed
  split at ok <;> try contradiction
  cases ok
  rw [check,checkOpen_iff] at passed
  obtain ⟨_,initial,_⟩ := Option.bind_eq_some_iff.mp passed
  obtain ⟨⟨m,read⟩,_,_⟩ := Option.bind_eq_some_iff.mp initial
  exact (fits_iff _).mpr (visit_iff.mp read).2

-- A successfully projected graph always fits at its actual choice,
-- regardless of the size of another option in the same port.
theorem supplied {source path dag full : String} (t : Target source path)
    (ok : t.record dag = some full) :
    ∃ g words, LFRelative.read t.s dag = some g ∧
      t.read words = some g.term ∧ Fits g.term ∧ full = Compare.words words ++ "\n" := by
  obtain ⟨g,ws,hit,eq,_,raw,_,pass⟩ := t.exact_record ok
  obtain ⟨⟨_,_⟩,done⟩ := (verify_iff t.parsed t.valid).mp pass
  cases Option.some.inj ((checkGraph_read done).symm.trans hit)
  exact ⟨_,ws,hit,raw,prechecked done,eq⟩

#print axioms upper
#print axioms attained
#print axioms fits_iff
#print axioms eligible
#print axioms readback
#print axioms supplied
end No.LFRelative.Envelope

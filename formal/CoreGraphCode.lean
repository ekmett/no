import CoreGraphRows

namespace No.CoreGraph
set_option autoImplicit false
open Explicit (Raw)
open EventText (Header Graph TermRow Cell atCell cell termGraph sourceGraph)
open EventText.CoreReduct (dimensions extent)
open CheckEvents (Node)

variable {h : Header} {xs : Array Raw} {rs : Array TermRow} {cs : Array Cell}

private theorem number {i : Nat} (bound : i < 16384) :
    EventText.number (toString i) = some i := by
  have fit := (DecimalText.length_iff i 8).mpr ⟨by decide,by omega⟩
  simp [EventText.number,fit,DecimalText.read_nat,guard]

private theorem active {i : Nat} (hist : History h rs xs) (lt : i < xs.size) :
    (match rs[i]? with
      | some (.syntaxRow _) | some (.object _) => true
      | _ => false) = true := by
  induction hist with
  | nil => simp at lt
  | @push rs xs r t hist entry _ _ _ ih =>
    rw [Array.getElem?_push,hist.size]
    by_cases eq : i = xs.size
    · rw [if_pos eq]
      cases entry <;> rfl
    · rw [if_neg eq]
      exact ih (by simp at lt; omega)

private def code (cs : Array Cell) (i : Nat) := (atCell cs i).bind Cell.code

private theorem Code.extend {k : Nat} {t : Raw} (old : Code (code cs) k t) (c : Cell) :
    Code (code (cs.push c)) k t := by
  have lift : ∀ i n, code cs i = some n → code (cs.push c) i = some n := by
    intro i n eq
    cases i with
    | zero => change none = some n at eq; contradiction
    | succ i =>
      simp [code,atCell,guard] at eq ⊢
      cases hi : cs[i]? with
      | none => simp [hi] at eq
      | some a =>
        have lt := (Array.getElem?_eq_some_iff.mp hi).choose
        simpa [Array.getElem?_push,Nat.ne_of_lt lt] using eq
  induction old <;> constructor <;> first | assumption | apply lift; assumption

private def At (cs : Array Cell) (i : Nat) (t : Raw) : Prop :=
  ∃ c : Cell, cs[i]? = some c ∧ c.term = true ∧ c.size = (dimensions t).1 ∧
    c.depth = (dimensions t).2 ∧ Code (code cs) (i+1) t

private structure Parsed (rs : Array TermRow) (xs : Array Raw) (cs : Array Cell) : Prop where
  size : cs.size = xs.size
  get : ∀ i t, xs[i]? = some t → At cs i t
  unique : (cs.toList.filterMap Cell.object?).Nodup
  reflect : ∀ k, k ∈ cs.toList.filterMap Cell.object? → .object k ∈ rs

private theorem Parsed.push {c : Cell} {r : TermRow} {t : Raw}
    (ok : Parsed rs xs cs) (last : At (cs.push c) cs.size t)
    (meaning : ∀ j, c.object? = some j → r = .object j)
    (fresh : ∀ j, r = .object j → .object j ∉ rs) :
    Parsed (rs.push r) (xs.push t) (cs.push c) := by
  constructor
  · simp [ok.size]
  · intro i u hit
    rw [Array.getElem?_push] at hit
    split at hit
    · next eq => cases hit; rw [eq,← ok.size]; exact last
    · obtain ⟨a,hi,term,sz,dp,tree⟩ := ok.get i u hit
      have lt := (Array.getElem?_eq_some_iff.mp hi).choose
      exact ⟨a,by simp [Array.getElem?_push,Nat.ne_of_lt lt,hi],term,sz,dp,tree.extend c⟩
  · cases cj : c.object? with
    | none => simpa [cj] using ok.unique
    | some j =>
      have absent : j ∉ cs.toList.filterMap Cell.object? :=
        fun mem => fresh j (meaning j cj) (ok.reflect j mem)
      simp [cj,List.nodup_append,ok.unique]
      rintro _ x mem hit rfl
      exact absent (List.mem_filterMap.mpr ⟨x,by simpa,hit⟩)
  · intro k mem
    simp only [Array.toList_push,List.filterMap_append,List.mem_append] at mem
    rcases mem with old | new
    · exact Array.mem_push.mpr (.inl (ok.reflect k old))
    · exact Array.mem_push.mpr (.inr (meaning k (by simpa using new)).symm)

-- A motive candidate still has the application node required by Code.
private theorem app_decl (a b : Cell) (i j : Nat)
    (term : a.term = true) (has : ∃ n, a.code = some n) (arg : b.term = true) :
    ∃ d, EventText.apply a b i j = some d ∧
      (d = .code (.app i j) ∨ ∃ f p, d = .ambiguous (.app i j) f p) := by
  rcases a with ⟨d,refs,size,depth⟩
  cases d <;> simp [Cell.term,Cell.code] at term has
  all_goals
    simp [EventText.apply,arg,guard]
    split <;> simp

private def step (h : Header) (live : Nat → Bool) (r : TermRow) (cs : Array Cell) :
    Option (ForInStep (Array Cell)) := do
  let c ← match r with
    | .omitted => pure ({decl := .universe} : Cell)
    | .object k => do
      guard (k < h.objects.length)
      pure {decl := .code (.global k)}
    | .syntaxRow fields => do
      let c ← cell h h.metadata cs fields
      guard (c.refs.all live)
      pure c
  guard (c.depth ≤ 256 ∧ c.size ≤ 32768)
  let cs := cs.push c
  pure PUnit.unit
  pure (.yield cs)

private theorem top (cs : Array Cell) (c : Cell) : code (cs.push c) (cs.size+1) = c.code := by
  simp [code,atCell,guard]

private theorem replay_row {t : Raw} {r : TermRow} {live : Nat → Bool}
    (entry : Entry h xs r t) (ok : Parsed rs xs cs) (bound : xs.size ≤ 16384)
    (active : ∀ i, i < xs.size → live (i+1) = true)
    (sz : (dimensions t).1 ≤ 16384) (dep : (dimensions t).2 ≤ 256) :
    ∃ c, step h live r cs = some (.yield (cs.push c)) ∧ At (cs.push c) cs.size t ∧
      ∀ j, c.object? = some j → r = .object j := by
  have num : ∀ i x, xs[i]? = some x → EventText.number (toString i) = some i ∧ live (i+1) = true := by
    intro i x hi
    have lt := (Array.getElem?_eq_some_iff.mp hi).choose
    exact ⟨number (by omega),active _ lt⟩
  cases entry with
  | @var j lt =>
    refine ⟨{decl := .code (.var j)},?_,⟨_,Array.getElem?_push_eq,rfl,by simp [dimensions,extent],
      by simp [dimensions,extent],.var (by rw [top]; rfl)⟩,by simp [Cell.object?,Cell.code]⟩
    simp [step,cell,number (by omega : j < 16384),guard]
  | @global j lt =>
    refine ⟨{decl := .code (.global j)},?_,⟨_,Array.getElem?_push_eq,rfl,rfl,rfl,
      .global (by rw [top]; rfl)⟩,by simp [Cell.object?,Cell.code]⟩
    simp [step,lt,guard]
  | @lam i x hi =>
    obtain ⟨ni,li⟩ := num _ _ hi
    obtain ⟨a,ca,ta,sa,da,tree⟩ := ok.get _ _ hi
    rw [lam_dims] at sz dep
    refine ⟨⟨.code (.lam (i+1)),[i+1],a.size+1,a.depth+1⟩,?_,
      ⟨_,Array.getElem?_push_eq,rfl,by rw [lam_dims]; simp [sa],by rw [lam_dims]; simp [da],
        .lam (by rw [top]; rfl) (tree.extend _)⟩,by simp [Cell.object?,Cell.code]⟩
    have size : a.size+1 ≤ 32768 := by omega
    have depth : a.depth+1 ≤ 256 := by omega
    simp [step,cell,ni,ca,ta,li,guard,size,depth]
  | @proj i side x hi =>
    obtain ⟨ni,li⟩ := num _ _ hi
    obtain ⟨a,ca,ta,sa,da,tree⟩ := ok.get _ _ hi
    change (dimensions x).1+1 ≤ _ at sz
    change (dimensions x).2+1 ≤ _ at dep
    refine ⟨⟨.code (.proj side (i+1)),[i+1],a.size+1,a.depth+1⟩,?_,
      ⟨_,Array.getElem?_push_eq,rfl,congrArg Nat.succ sa,congrArg Nat.succ da,
        .proj (by rw [top]; rfl) (tree.extend _)⟩,by simp [Cell.object?,Cell.code]⟩
    have size : a.size+1 ≤ 32768 := by omega
    have depth : a.depth+1 ≤ 256 := by omega
    cases side <;> simp [step,cell,ni,ca,ta,li,guard,size,depth]
  | @pair i j x y hi hj =>
    obtain ⟨ni,li⟩ := num _ _ hi
    obtain ⟨nj,lj⟩ := num _ _ hj
    obtain ⟨a,ca,ta,sa,da,left⟩ := ok.get _ _ hi
    obtain ⟨b,cb,tb,sb,db,right⟩ := ok.get _ _ hj
    change (dimensions x).1+(dimensions y).1+1 ≤ _ at sz
    change max (dimensions x).2 (dimensions y).2+1 ≤ _ at dep
    refine ⟨⟨.code (.pair (i+1) (j+1)),[i+1,j+1],a.size+b.size+1,max a.depth b.depth+1⟩,?_,
      ⟨_,Array.getElem?_push_eq,rfl,by simp only [sa,sb]; rfl,by simp only [da,db]; rfl,
        .pair (by rw [top]; rfl) (left.extend _) (right.extend _)⟩,
      by simp [Cell.object?,Cell.code]⟩
    have size : a.size+b.size+1 ≤ 32768 := by omega
    have depth : max a.depth b.depth+1 ≤ 256 := by omega
    simp [step,cell,ni,nj,ca,cb,ta,tb,li,lj,guard,size,depth]
  | @app i j x y hi hj =>
    obtain ⟨ni,li⟩ := num _ _ hi
    obtain ⟨nj,lj⟩ := num _ _ hj
    obtain ⟨a,ca,ta,sa,da,left⟩ := ok.get _ _ hi
    obtain ⟨b,cb,tb,sb,db,right⟩ := ok.get _ _ hj
    have has : ∃ n, a.code = some n := by
      suffices ∃ n, code cs (i+1) = some n by simpa [code,atCell,guard,ca] using this
      cases left <;> exact ⟨_,by assumption⟩
    obtain ⟨d,decl,kind⟩ := app_decl a b (i+1) (j+1) ta has tb
    change (dimensions x).1+(dimensions y).1+1 ≤ _ at sz
    change max (dimensions x).2 (dimensions y).2+1 ≤ _ at dep
    have size : a.size+b.size+1 ≤ 32768 := by omega
    have depth : max a.depth b.depth+1 ≤ 256 := by omega
    refine ⟨⟨d,[i+1,j+1],a.size+b.size+1,max a.depth b.depth+1⟩,?_,
      ⟨_,Array.getElem?_push_eq,?_,by simp only [sa,sb]; rfl,by simp only [da,db]; rfl,
        .app (by rw [top]; rcases kind with rfl|⟨_,_,rfl⟩ <;> rfl) (left.extend _) (right.extend _)⟩,?_⟩
    · simp [step,cell,ni,nj,ca,cb,decl,li,lj,guard,size,depth]
    · rcases kind with rfl|⟨_,_,rfl⟩ <;> rfl
    · rcases kind with rfl|⟨_,_,rfl⟩ <;> simp [Cell.object?,Cell.code]

-- The continuation quantifies over the unparsed suffix so the induction
-- follows the order in which the builder appended its rows.
private theorem replay (hist : History h rs xs) (bound : xs.size ≤ 16384)
    {live : Nat → Bool} (valid : ∀ i, i < xs.size → live (i+1) = true) :
    ∃ cs, Parsed rs xs cs ∧ ∀ tail : List TermRow,
      forIn (rs.toList ++ tail) #[] (step h live) = forIn tail cs (step h live) := by
  induction hist with
  | nil => exact ⟨#[],⟨rfl,by simp,by simp,by simp⟩,fun _ => rfl⟩
  | @push rs xs r t hist entry fresh sz dep ih =>
    simp only [Array.size_push] at bound valid
    have smaller : xs.size ≤ 16384 := by omega
    have live' : ∀ i, i < xs.size → live (i+1) = true := fun i lt => valid i (by omega)
    obtain ⟨cs,ok,run⟩ := ih smaller live'
    obtain ⟨c,hit,last,meaning⟩ := replay_row entry ok smaller live' sz dep
    refine ⟨_,ok.push last meaning fresh,fun tail => ?_⟩
    rw [Array.toList_push,List.append_assoc,run,List.singleton_append,List.forIn_cons,hit]
    rfl

private def liveRow (rs : Array TermRow) (i : Nat) : Bool :=
  match rs[i-1]? with
  | some (.syntaxRow _) | some (.object _) => i > 0
  | _ => false

theorem History.read {i : Nat} {t : Raw}
    (hist : History h rs xs) (bound : xs.size ≤ 16384) (root : xs[i]? = some t) :
    ∃ g : Graph, termGraph h rs [] (i+1) = some g ∧ Code g.code g.root t := by
  have valid : ∀ i, i < xs.size → liveRow rs (i+1) = true := by
    intro j lt
    simpa [liveRow] using active hist lt
  have ready := valid _ (Array.getElem?_eq_some_iff.mp root).choose
  obtain ⟨cs,ok,run⟩ := replay hist bound valid
  have scanned : forIn rs #[] (step h (liveRow rs)) = some cs := by
    simpa using run []
  obtain ⟨a,atA,term,_,_,tree⟩ := ok.get _ _ root
  have atRoot : atCell cs (i+1) = some a := by simp [atCell,guard,atA]
  refine ⟨EventText.project cs i true,?_,tree⟩
  have uniq : (EventText.project cs i true).objects.Nodup := ok.unique
  unfold termGraph
  change (do
    guard ([i+1].all (liveRow rs))
    let cells ← forIn rs #[] (step h (liveRow rs))
    for j in [i+1] do guard (← atCell cells j).term
    guard (EventText.project cells i true).objects.Nodup
    pure (EventText.project cells i true)) = _
  simp [ready,guard,scanned,List.forIn_cons,atRoot,term,uniq]

theorem indexed {t : Raw} (ok : Plain h 0 t)
    (size : (dimensions t).1 ≤ 16384) (depth : (dimensions t).2 ≤ 256) :
    ∃ g : Graph, sourceGraph h t = some g ∧ Code g.code g.root t := by
  obtain ⟨i,out,xs,hit,hist,root,bound⟩ := rows ok size depth
  obtain ⟨g,read,tree⟩ := hist.read bound root
  exact ⟨g,by simp [sourceGraph,hit,read],tree⟩

#print axioms History.read
#print axioms indexed

end No.CoreGraph

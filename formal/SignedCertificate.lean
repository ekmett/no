import InputCharge
import AnswerDisplay
import OpeningRanks

/- A displayed answer can have several completions. The checked
   certificate records the preimage as a separate sequence of bare
   signed numbers. Fix the source before comparing either text. -/
namespace No.SignedCertificate
open SignedText SignedOpening
open DecimalText (signed spaced separated spaced_unique)

private theorem marks (z : Int) :
    let cs := (signed z).data
    ' ' ∉ cs ∧ ')' ∉ cs ∧ ('-' ∈ cs ↔ z < 0) ∧
      DecimalText.decimalValue (cs.filter Char.isDigit) = z.natAbs := by
  obtain ⟨outside,kept,value⟩ := DecimalText.punctuation z.natAbs
  by_cases neg : z < 0 <;>
    simp [signed,neg,kept,value,outside ' ' (by decide),
      outside ')' (by decide),outside '-' (by decide)]

private theorem signed_eq (x y : Int) : signed x = signed y ↔ x = y := by
  refine ⟨fun eq => ?_,congrArg _⟩
  obtain ⟨_,_,sign,value⟩ := marks x
  obtain ⟨_,_,negative,digits⟩ := marks y
  rw [eq] at sign value
  have same := sign.symm.trans negative
  have mag := value.symm.trans digits
  omega

private theorem words_eq (xs ys : List Int) :
    spaced (xs.map signed) = spaced (ys.map signed) ↔ xs = ys := by
  have disjoint (zs : List Int) : ∀ x ∈ zs.map signed, ' ' ∉ x.data := by
    intro x mem
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
    exact (marks z).1
  refine ⟨fun eq => ?_,by rintro rfl; rfl⟩
  have same := spaced_unique (disjoint _) (disjoint _) eq
  clear eq
  induction xs generalizing ys with
  | nil => simpa using same.symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq,signed_eq] at same
      rw [same.1,ih _ same.2]

-- A right parenthesis terminates the claim, even when there are
-- no visible slots. The optional input row is always nonempty.
private theorem delimiter (xs : List Int) (tail : List Char) :
    (spaced (xs.map signed) ++ ')' :: tail).takeWhile (· != ')') = spaced (xs.map signed) := by
  rw [List.takeWhile_append_of_pos]
  · simp
  · intro c mem
    obtain ⟨w,token,inside⟩ := List.mem_flatMap.mp mem
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp token
    rcases List.mem_cons.mp inside with rfl|hit
    · decide
    · exact bne_iff_ne.mpr (fun eq => (marks z).2.1 (eq ▸ hit))

private def extras (xs : List Int) : List Char :=
  match xs with
  | [] => []
  | _::_ => "\n%inputs".data ++ spaced (xs.map signed) ++ ['.']

private theorem extras_eq (xs ys) : extras xs = extras ys ↔ xs = ys := by
  refine ⟨fun eq => ?_,congrArg _⟩
  match xs,ys with
  | [],[] => rfl
  | [],_::_ | _::_,[] => contradiction
  | _::_,_::_ =>
    exact (words_eq ..).mp (List.append_cancel_left (List.append_cancel_right eq))

private theorem spelling (d : Problem) (a : Array Int) :
    (certificate d a).data =
      ("%check decide : (".data ++ d.query.name.data) ++
        (spaced ((d.call.shown a).toList.map signed) ++
          ')' :: '.' :: extras (d.call.hidden a).toList) := by
  generalize shown : d.call.shown a = outputs
  generalize hidden : d.call.hidden a = inputs
  rw [certificate,shownText,inputSuffix,shown,hidden]
  cases inputs with
  | mk words =>
    cases words <;> simp [extras,separated,spaced,Array.isEmpty]

theorem certificate_eq (d : Problem) (a b : Array Int) :
    certificate d a = certificate d b ↔
      d.call.shown a = d.call.shown b ∧ d.call.hidden a = d.call.hidden b := by
  refine ⟨fun eq => ?_,?_⟩
  · have raw := congrArg String.data eq
    rw [spelling,spelling] at raw
    have tail := List.append_cancel_left raw
    have front := congrArg (List.takeWhile (· != ')')) tail
    rw [delimiter,delimiter] at front
    rw [front] at tail
    have rest := (List.cons.inj (List.cons.inj (List.append_cancel_left tail)).2).2
    exact ⟨Array.toList_inj.mp ((words_eq ..).mp front),
      Array.toList_inj.mp ((extras_eq ..).mp rest)⟩
  · rintro ⟨shown,inputs⟩
    simp [certificate,shownText,inputSuffix,shown,inputs]

theorem opened {d text next body more a b}
    (first : Association d text body a) (second : Association d next more b) :
    certificate d a = certificate d b ↔
      Boundary.compactFields text = Boundary.compactFields next :=
  (certificate_eq ..).trans (coordinates first second).symm

def display (d : Problem) (a : Array Int) :=
  AnswerSupport.render d.query (d.call.shown a).toList

theorem visible (d : Problem) (a b) :
    display d a = display d b ↔ d.call.shown a = d.call.shown b := by
  rw [display,display,AnswerKey.render_eq,Array.toList_inj]

theorem ranked {d text next body more a b p}
    (first : Association d text body a) (second : Association d next more b)
    (ok : AnswerSupport.support d.call (SignedText.within d) = some p) :
    let i := p.keys.idxOf (d.call.shown a).toList
    let j := p.keys.idxOf (d.call.shown b).toList
    (display d a = display d b ↔ i = j) ∧
      (certificate d a = certificate d b ↔ i = j ∧ d.call.hidden a = d.call.hidden b) := by
  obtain ⟨rank,rest⟩ := OpeningRanks.same_rank first second ok
  exact ⟨(visible ..).trans rank.symm,(opened first second).trans rest⟩

-- The same hidden position can be a copy of a direct source variable,
-- or a private operand whose runtime sort is determined by its sign.
def Origin (d : Application) (a : Array Int) (i : Nat) (v : Int) : Prop :=
  let j := d.arity + i
  ∃ arg, d.args[j]? = some arg ∧ a[j]? = some v ∧
    a[arg.origin]? = some v ∧ (arg.natural = true → 0 ≤ v) ∧
    if arg.origin < d.arity then
      (d.shown a)[arg.origin]? = some v ∧ d.native a j = arg.natural
    else
      (d.hidden a)[arg.origin-d.arity]? = some v ∧ d.native a j = decide (0 ≤ v)

theorem input_origin {d : Application} {a} (realized : d.Realizes a)
    {i : Nat} {v} (slot : (d.hidden a)[i]? = some v) : Origin d a i v := by
  let j := d.arity + i
  have found : a[j]? = some v := by
    rw [Application.hidden,Array.getElem?_extract] at slot
    split at slot
    · exact slot
    · contradiction
  obtain ⟨within,eq⟩ := Array.getElem?_eq_some_iff.mp found
  have arg : j < d.args.size := by rw [realized.1]; exact within
  have pair : (d.args[j],a[j]) ∈ d.args.zip a :=
    Array.mem_of_getElem (i:=j) (h:=by simp;omega) Array.getElem_zip
  obtain ⟨nat,root,_⟩ := realized.2.1 _ pair
  dsimp only at nat root
  rw [eq] at nat root
  have inside := (Array.getElem?_eq_some_iff.mp root).choose
  have kind : d.native a (d.arity + i) =
      if d.args[j].origin < d.arity then d.args[j].natural else decide (0 ≤ v) := by
    change d.native a j = _
    rw [Application.native,Array.getElem?_eq_getElem arg,found]
    rfl
  refine ⟨d.args[j],Array.getElem?_eq_getElem arg,found,root,nat,?_⟩
  by_cases direct : d.args[j].origin < d.arity
  · rw [if_pos direct,kind,if_pos direct]
    refine ⟨?_,rfl⟩
    rw [Application.shown,Array.getElem?_extract,if_pos (by omega),Nat.zero_add,root]
  · rw [if_neg direct,kind,if_neg direct]
    refine ⟨?_,rfl⟩
    have index : d.arity + (d.args[j].origin - d.arity) = d.args[j].origin := by omega
    rw [Application.hidden,Array.getElem?_extract,if_pos (by omega),index,root]

private theorem mapped {α β : Type} {f : α → Option β} {xs ys}
    (ok : List.mapM f xs = some ys) {i : Nat} {y} (seen : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ f x = some y := by
  induction xs generalizing ys i with
  | nil => cases ok; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨a,head,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,done,last⟩ := Option.bind_eq_some_iff.mp rest
    cases last
    cases i with
    | zero =>
      obtain rfl := Option.some.inj seen
      exact ⟨x,rfl,head⟩
    | succ i => exact ih done (i:=i) seen

def InputRow (q : Application) (lines : List String) (g : SignedGraph.Graph) (i : Nat) (v : Int) :=
  let n := q.args.size - q.arity
  ∃ row label j, (lines.reverse.take n).reverse[i]? = some row ∧
    row.splitOn " " = ["input",label] ∧ EventText.number label = some j ∧
    g.symbols[j]? = some (.int v)

def Located (q : Application) (text : String) (g : SignedGraph.Graph) : Prop :=
  let n := q.args.size - q.arity
  ∃ lines, EventText.tableBody "NO-LF-1" text 262144 = some lines ∧
    ((lines.reverse.drop (n+1)).take q.rows.length).reverse = q.rows ∧
    ∀ (i : Nat) v, g.inputs[i]? = some v → InputRow q lines g i v

theorem located {q text g} (decoded : SignedGraph.decode q text = some g) : Located q text g := by
  unfold SignedGraph.decode at decoded
  obtain ⟨lines,body,rest⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨ids,names,checks⟩ := Option.bind_eq_some_iff.mp rest
  split at checks <;> try contradiction
  rename_i footer suffix cut
  split at checks <;> try contradiction
  obtain ⟨_,same,more⟩ := Option.bind_eq_some_iff.mp checks
  obtain ⟨state,_,finish⟩ := Option.bind_eq_some_iff.mp more
  clear decoded rest checks more
  obtain ⟨decl,nodes,order,seen,σ⟩ := state
  obtain ⟨a,_,finish⟩ := Option.bind_eq_some_iff.mp finish
  obtain ⟨t,_,finish⟩ := Option.bind_eq_some_iff.mp finish
  obtain ⟨_,_,finish⟩ := Option.bind_eq_some_iff.mp finish
  obtain ⟨_,_,finish⟩ := Option.bind_eq_some_iff.mp finish
  split at finish <;> try contradiction
  obtain ⟨⟨head,term⟩,_,finish⟩ := Option.bind_eq_some_iff.mp finish
  obtain ⟨_,_,finish⟩ := Option.bind_eq_some_iff.mp finish
  obtain ⟨_,_,finish⟩ := Option.bind_eq_some_iff.mp finish
  obtain ⟨values,lookup,last⟩ := Option.bind_eq_some_iff.mp finish
  cases last
  refine ⟨lines,body,?_,?_⟩
  · rw [← List.drop_drop,cut]
    simpa [guard] using same
  · intro i v present
    obtain ⟨j,found,value⟩ := mapped lookup (i:=i) (y:=v) (by simpa using present)
    obtain ⟨row,atRow,bound⟩ := mapped names found
    split at bound <;> try contradiction
    rename_i label eq
    refine ⟨row,label,j,atRow,eq,bound,?_⟩
    obtain ⟨atom,look,eqn⟩ := Option.bind_eq_some_iff.mp value
    split at eqn <;> try contradiction
    cases eqn
    exact look

-- Only the source gives meaning to the bare input words. The graph
-- symbol is a signed literal. Its use as a natural comes from the
-- original binder or from a private operand's runtime sign.
theorem linked {width source wire raw graph body claim}
    (ok : SignedOpening.link width source wire raw graph = some (body,claim)) :
    ∃ d text a g, problem width source = some d ∧
      String.fromUTF8? raw = some text ∧ Association d text body a ∧
      (∃ xs count, Calc.fields d.call.family = some (xs,count) ∧
        d.call.rows = queryRows d.call.family.name count xs ∧ d.call.casts = xs.map Calc.cast) ∧
      SignedGraph.decode d.call graph = some g ∧ Located d.call graph g ∧
      SignedGraph.Applied g.symbols g.family d.call.family.sorts.toList.reverse
        g.goal (d.call.shown a) ∧ g.inputs = d.call.hidden a ∧
      (∀ (i : Nat) v, g.inputs[i]? = some v → Origin d.call a i v) ∧
      claim = certificate d a ∧
      ∀ next more b, Association d next more b →
        (display d a = display d b ↔ d.call.shown a = d.call.shown b) ∧
        (claim = certificate d b ↔ Boundary.compactFields text = Boundary.compactFields next) ∧
        (claim = certificate d b ↔ a = b) := by
  obtain ⟨d,text,a,g,src,_,_,parsed,_,assoc,decoded,applied,inputs,_,rfl⟩ :=
    SignedOpening.linked ok
  have lexical := (Application.parsed (problem_ok src).1).2.2
  refine ⟨d,text,a,g,src,parsed,assoc,lexical,decoded,located decoded,applied,inputs,?_,rfl,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,realized⟩ := assoc
    intro i v slot
    exact input_origin realized (by rwa [← inputs])
  · intro next more b other
    refine ⟨visible ..,opened assoc other,?_⟩
    rw [certificate_eq]
    refine ⟨?_,by rintro rfl; exact ⟨rfl,rfl⟩⟩
    rintro ⟨shown,hidden⟩
    calc
      a = d.call.shown a ++ d.call.hidden a := (d.call.rejoin a).symm
      _ = d.call.shown b ++ d.call.hidden b := by rw [shown,hidden]
      _ = b := d.call.rejoin b

-- The sign counts against the word limit. Even the most negative
-- decoded assignment fits, with room for its leading minus.
private theorem fits_word {d : Problem} {source width}
    (src : problem width source = some d) {z : Int} (fits : Signed.Fits d.plan.k z) :
    integer (signed z) = some z := by
  obtain ⟨n,size,_,limit,_⟩ := TextRecord.decoded_layout (problem_ok src).2.2
  change 2*d.plan.width = 16*n at size
  have bits : d.plan.k ≤ 255 := by unfold SignedPlan.Plan.k; omega
  have cap := Nat.pow_le_pow_right (by decide : 0 < 2) bits
  unfold Signed.Fits Signed.bias at fits
  have mag : z.natAbs ≤ 2^255 := by omega
  rw [read_limit]
  apply Nat.lt_of_le_of_lt mag
  split <;> decide

private theorem fields {xs : List Int} (valid : ∀ z ∈ xs, integer (signed z) = some z) :
    (xs.map signed).mapM integer = some xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨read,more⟩ := List.forall_mem_cons.mp valid
    simp [List.mapM_cons,read,ih more]

theorem readback {width source d text body a} (src : problem width source = some d)
    (opened : Association d text body a) :
    ((d.call.shown a).toList.map signed).mapM integer = some (d.call.shown a).toList ∧
    ((d.call.hidden a).toList.map signed).mapM integer = some (d.call.hidden a).toList := by
  obtain ⟨_,_,_,_,_,_,_,_,_,built,_⟩ := opened
  have fits := ((succeeds d a).mp (Option.isSome_iff_exists.mpr ⟨_,built⟩)).2.1
  have all : ∀ z ∈ (d.call.shown a).toList ++ (d.call.hidden a).toList,
      integer (signed z) = some z := by
    intro z mem
    rw [← Array.toList_append,Application.rejoin,Array.mem_toList_iff] at mem
    exact fits_word src (fits z mem)
  obtain ⟨left,right⟩ := List.forall_mem_append.mp all
  exact ⟨fields left,fields right⟩

-- Read only the source arity and the emitted text. Every charged
-- position, and the position of a failed tick, traces to the original
-- input row and graph symbol. Distinct slots can refer to one symbol.
theorem charged {width source wire raw graph body claim}
    (ok : SignedOpening.link width source wire raw graph = some (body,claim)) :
    ∃ d text a g lines xs count, problem width source = some d ∧
      String.fromUTF8? raw = some text ∧ Association d text body a ∧
      SignedGraph.decode d.call graph = some g ∧
      EventText.tableBody "NO-LF-1" graph 262144 = some lines ∧
      InputCharge.capture d.call claim = some (g.inputs,InputCharge.visits d.call a) ∧
      Calc.fields d.call.family = some (xs,count) ∧ d.call.InputOrder xs count ∧
      let ids := Application.ordinals count xs
      g.inputs.size = ids.length ∧ ids.Pairwise (· < ·) ∧
      ∀ fuel i, let t := InputCharge.charge (InputCharge.visits d.call a) fuel
        i ∈ t.paid ∨ t.unpaid = some i →
        ∃ id v, ids[i]? = some id ∧ g.inputs[i]? = some v ∧
          Origin d.call a i v ∧ InputRow d.call lines g i v ∧
          (InputCharge.visits d.call a).count i = (toString v.natAbs).length ∧
          t.paid.count i ≤ (toString v.natAbs).length ∧
          (t.unpaid = some i → t.paid.count i < (toString v.natAbs).length) := by
  obtain ⟨d,text,a,g,src,bytes,assoc,lexical,decoded,whereFrom,_,inputs,origins,rfl,_⟩ := linked ok
  obtain ⟨lines,read,_,rows⟩ := whereFrom
  obtain ⟨xs,count,parsed,_,_⟩ := lexical
  have order := Application.input_order (problem_ok src).1 parsed
  have valid : d.call.Realizes a := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,valid⟩ := assoc
    exact valid
  let ids := Application.ordinals count xs
  have size : g.inputs.size = ids.length := by
    have width : d.call.args.size = d.call.arity + ids.length := order.2.1
    simp [inputs,Application.hidden,← valid.1,width]
  refine ⟨d,text,a,g,lines,xs,count,src,bytes,assoc,decoded,read,?_,parsed,order,size,?_,?_⟩
  · rw [inputs,InputCharge.checked src valid]
  · rw [Application.ordinals,QueryRows.resolve_eq count xs order.1]
    exact List.pairwise_lt_range.filter _
  · intro fuel i t reached
    obtain ⟨v,hit,counts⟩ := InputCharge.reached reached
    rw [← inputs] at hit
    have within : i < ids.length := size ▸ (Array.getElem?_eq_some_iff.mp hit).choose
    exact ⟨_,v,List.getElem?_eq_getElem within,hit,origins i v hit,rows i v hit,counts⟩

#print axioms charged
#print axioms readback
#print axioms input_origin
#print axioms located
#print axioms linked
#print axioms certificate_eq
#print axioms opened
#print axioms visible
#print axioms ranked
end No.SignedCertificate

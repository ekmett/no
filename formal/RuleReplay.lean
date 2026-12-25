import RuleGround

/- Produce an ordinary LF certificate for one concrete free tree. The
   executable retains the premise proofs that the output interpreter drops.
   Replay supplies the declarations and the query independently. -/
namespace No.RuleTree.Replay
open No.Totality

structure Witness (s : Signature) where
  value : Tree s
  proof : Term
  left : Nat

private structure Answers (s : Signature) where
  values : Env s := []
  proofs : List (Nat × Term) := []
  left : Nat

private def Answers.insert {s} (a : Answers s) (i : Nat) (w : Witness s) : Answers s :=
  ⟨(i,w.value) :: a.values, (i,w.proof) :: a.proofs, w.left⟩

-- Return levels are fresh. Use the same keys for results and proofs,
-- then put each proof in the position of its premise in the telescope.
-- Recurse at the declared family of each call, including when siblings
-- consume the same child or happen to return the same output.
private def gather (p : Plan) (r : Clause) (t : Tree p.inputs)
    (recur : Member p → Tree p.inputs → Nat → Option (Witness p.outputs)) :
    List Call → Answers p.outputs → Option (Answers p.outputs)
  | [],a => some a
  | c :: cs,a =>
    if h : c.family ∈ p.families then do
      let x ← child r t c.input
      let w ← recur ⟨c.family,h⟩ x a.left
      gather p r t recur cs (a.insert c.result w)
    else none

private def argument (p : Plan) (r : Clause) (t : Tree p.inputs) (a : Answers p.outputs) :
    Binder × Nat → Option (Bool × Term)
  | (.param h _,i) => do
    if r.fields.contains i then return (h, encode (← child r t i))
    else return (h, encode (← a.values.lookup i))
  | (.call _ _ v,_) => return (false, ← a.proofs.lookup v)

-- Pay for an expanded tree before encoding it. A clause can duplicate
-- a returned variable or revisit a child, even at small recursion depth.
private def charge {s} : Tree s → Nat → Option Nat
  | .node op xs,n => do
    let price := op.val.1.utf8ByteSize + 3
    guard (price ≤ n)
    (List.finRange op.val.2).foldlM (fun k i => charge (xs i) k) (n-price)

def derive (p : Plan) : Nat → Member p → Tree p.inputs → Nat → Option (Witness p.outputs)
  | 0,_,_,_ => none
  | n+1,f,t,budget => do
    let r ← select p f t
    let overhead := r.name.utf8ByteSize + 3 * (r.telescope.length + 1)
    guard (overhead ≤ budget)
    let left ← charge t (budget - overhead)
    let a ← gather p r t (derive p n) r.calls { left }
    let value ← r.result.construct a.values
    let left ← charge value a.left
    let spine ← r.telescope.zipIdx.mapM (argument p r t a)
    return ⟨value,.app r.name spine,left⟩

variable {p : Plan} {r : Clause} {f : Member p} {t : Tree p.inputs}

private def Returns (p : Plan) (r : Clause) (t : Tree p.inputs)
    (cs : List Call) (a : Answers p.outputs) : Prop :=
  ∀ c ∈ cs, ∃ x y d, child r t c.input = some x ∧ a.values.lookup c.result = some y ∧
    a.proofs.lookup c.result = some d ∧ Ground p c.family x y d

private theorem gather_ok {n} {cs : List Call} {a final : Answers p.outputs}
    (ih : ∀ g x budget w, derive p n g x budget = some w →
      run (rules p) n (g,x) = some w.value ∧ Ground p g.val x w.value w.proof)
    (fresh : (cs.map Call.result).Nodup)
    (ok : gather p r t (derive p n) cs a = some final) :
    perform (run (rules p) n) (follow p f r t cs a.values) = r.result.construct final.values ∧
    Returns p r t cs final ∧
    ∀ i ∉ cs.map Call.result, final.values.lookup i = a.values.lookup i ∧
      final.proofs.lookup i = a.proofs.lookup i := by
  induction cs generalizing a with
  | nil =>
    cases ok
    refine ⟨?_,by simp [Returns],by simp⟩
    rw [follow]
    split <;> rename_i h <;> exact h.symm
  | cons c cs next =>
    rw [gather] at ok
    split at ok <;> try contradiction
    rename_i member
    obtain ⟨x,hx,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨w,hw,rest⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨runx,ground⟩ := ih ⟨c.family,member⟩ x a.left w hw
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp fresh
    obtain ⟨value,returns,old⟩ := next tail rest
    refine ⟨?_,?_,?_⟩
    · simpa [follow,member,hx,perform,runx,Answers.insert] using value
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | more
      · obtain ⟨y,d⟩ := old _ absent
        exact ⟨x,w.value,w.proof,hx,by simpa [Answers.insert] using y,
          by simpa [Answers.insert] using d,ground⟩
      · exact returns k more
    · intro i hi
      simp only [List.map_cons,List.mem_cons,not_or] at hi
      simpa [Answers.insert,List.lookup_cons,beq_eq_false_iff_ne.mpr hi.1] using old i hi.2

private theorem mapped {f : α → Option β} {xs ys} (ok : List.mapM f xs = some ys) :
    ys.length = xs.length ∧
    ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = some y := by
  induction xs generalizing ys with
  | nil => cases ok; exact ⟨rfl,by simp⟩
  | cons x xs ih =>
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨y,hy,rest,tail,rfl⟩ := ok
    obtain ⟨len,get⟩ := ih tail
    refine ⟨by simp [len],?_⟩
    intro i z hit
    cases i with
    | zero => have : x = z := Option.some.inj hit; subst z; exact ⟨y,rfl,hy⟩
    | succ i => exact get i z hit

private theorem argument_ok {a i b arg} (valid : r.valid p = true)
    (entries : Returns p r t r.calls a) (atIx : r.telescope[i]? = some b)
    (ok : argument p r t a (b,i) = some arg) :
    Fills p r t a.values i b arg := by
  cases b with
  | param h sort =>
    have disjoint := (List.nodup_append.mp (schedule valid).1).2.2
    simp [argument] at ok
    split at ok
    · rename_i hit
      obtain ⟨x,hx,e⟩ := Option.bind_eq_some_iff.mp ok
      exact ⟨fun _ => ⟨x,hx,(Option.some.inj e).symm⟩,
        fun hy => (disjoint _ hit _ hy rfl).elim⟩
    · rename_i miss
      obtain ⟨y,hy,e⟩ := Option.bind_eq_some_iff.mp ok
      exact ⟨fun hx => (miss hx).elim,fun _ => ⟨y,hy,(Option.some.inj e).symm⟩⟩
  | call g u v =>
    obtain ⟨x,y,d,hx,hy,hd,g⟩ := entries ⟨i,g,u,v⟩ (call_iff.mpr atIx)
    change a.proofs.lookup v = some d at hd
    exact ⟨x,y,d,hx,hy,g,by simpa [argument,hd] using ok.symm⟩

theorem sound {n budget w} (valid : validate p = true)
    (ok : derive p n f t budget = some w) :
    run (rules p) n (f,t) = some w.value ∧ Ground p f.val t w.value w.proof := by
  induction n generalizing f t budget w with
  | zero => contradiction
  | succ n ih =>
    simp [derive,Option.bind_eq_some_iff,guard] at ok
    obtain ⟨r,found,_,_,_,a,gathered,u,out,_,_,spine,filled,rfl⟩ := ok
    obtain ⟨mem,family,shape⟩ := selected found
    have hr := (coverage valid).1 _ mem
    have fresh := (List.nodup_append.mp (schedule hr).1).2.1
    obtain ⟨result,entries,_⟩ := gather_ok (f:=f) (fun _ _ _ _ => ih) fresh gathered
    obtain ⟨len,slots⟩ := mapped filled
    refine ⟨by rw [run,rules,found]; exact result.trans out,?_⟩
    rw [← family]
    refine apply_spine mem hr shape (by simpa using len) ?_ out
    intro i b hit
    obtain ⟨arg,atIx,fit⟩ := slots i (b,i) (by simp [List.getElem?_zipIdx,hit])
    exact ⟨arg,atIx,argument_ok hr entries hit fit⟩

def render : Term → String
  | .app name [] => name
  | .app name args =>
    let items := args.map fun a =>
      let text := render a.2
      if a.1 then "{" ++ text ++ "}" else text
    "(" ++ name ++ " " ++ String.intercalate " " items ++ ")"
decreasing_by
  rename_i h
  have smaller := List.sizeOf_lt_of_mem h
  cases a
  simp at smaller ⊢
  omega

-- Reconstruct a prefix tree using declared arities. Both callers check
-- grouping and visibility by printing the result back exactly.
def parseTree {α : Type} (text : String)
    (lookup : String → Option (Nat × (List α → Option α))) : Option α := do
  guard (text.utf8ByteSize ≤ 65536)
  let flat := text.map fun c => if c == '(' || c == ')' || c == '{' || c == '}' then ' ' else c
  let words := (flat.splitOn " ").filter (!·.isEmpty)
  guard (words.length ≤ 128)
  let mut stack : List α := []
  for name in words.reverse do
    let (arity,build) ← lookup name
    let args := stack.take arity
    guard (args.length = arity)
    stack := (← build args) :: stack.drop arity
  let [t] := stack | failure
  return t

def inputTree (s : Signature) (text : String) : Option (Tree s) :=
  parseTree text fun name => do
    let (_,arity) ← s.find? (·.1 == name)
    return (arity, fun args =>
      if h : (name,args.length) ∈ s then some (.node ⟨(name,args.length),h⟩ args.get)
      else none)

def statement (p : Plan) (t : Tree p.inputs) (u : Tree p.outputs) (d : Term) : String :=
  let goal := Term.app p.family [(false,encode t),(false,encode u)]
  "%check " ++ render d ++ " : " ++ render goal ++ "."

def issue (p : Plan) (input : String) : Option String := do
  let t ← inputTree p.inputs input
  guard (render (encode t) = input)
  let w ← derive p (rank t + 1) p.root t 262144
  return statement p t w.value w.proof

theorem issued {p : Plan} (valid : validate p = true) {input text}
    (h : issue p input = some text) :
    ∃ t u d, render (encode t) = input ∧ run (rules p) (rank t + 1) (p.root,t) = some u ∧
      Ground p p.family t u d ∧ text = statement p t u d := by
  simp [issue,Option.bind_eq_some_iff,guard] at h
  obtain ⟨t,_,given,w,ok,rfl⟩ := h
  obtain ⟨result,ground⟩ := sound valid ok
  exact ⟨t,w.value,w.proof,given,result,ground,rfl⟩

def certificate (plan input : String) : Option String := do
  let p ← decode plan
  guard (validate p)
  issue p input

theorem certified {plan input text} (h : certificate plan input = some text) :
    ∃ p, decode plan = some p ∧ validate p = true ∧
      ∃ t u d, render (encode t) = input ∧ run (rules p) (rank t + 1) (p.root,t) = some u ∧
        Ground p p.family t u d ∧ text = statement p t u d := by
  simp [certificate,Option.bind_eq_some_iff,guard] at h
  obtain ⟨p,parsed,valid,ok⟩ := h
  exact ⟨p,parsed,valid,issued valid ok⟩

#print axioms sound
#print axioms certified
end No.RuleTree.Replay

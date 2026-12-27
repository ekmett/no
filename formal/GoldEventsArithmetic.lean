import GoldEventsSound
import LFRelativeAnfSound

/- Each arithmetic row in the supplied graph has a value at the
   completed LF signature. Operands of a temporary expand using only
   the preceding rows of that query, even when an address is shared. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature)
open EventText.Subject.Replay (Has)
namespace Anf

def Evaluated (c : Context) (σ : Signature) (rows : List Binding) :=
  ∀ i d, rows[i]? = some d → ∃ x y n,
    Expands c (rows.take i) true d.lhs x ∧ Expands c (rows.take i) true d.rhs y ∧
    Eval σ (.app (.app d.op.head x) y) n

variable {c : Context} {σ : Signature} {s u : Builder} {a b : Raw}

private theorem Evaluated.push {rs : List Binding} {op : Op} {x y : Ref} {n j : Nat}
    (old : Evaluated c σ rs) (l : Expands c rs true x a) (r : Expands c rs true y b)
    (eval : Eval σ (.app (.app op.head a) b) n) :
    Evaluated c σ (rs ++ [⟨j,op,x,y⟩]) := by
  intro i d hit
  by_cases earlier : i < rs.length
  · rw [List.getElem?_append_left earlier] at hit
    rw [List.take_append_of_le_length (Nat.le_of_lt earlier)]
    exact old i d hit
  · have len := (List.getElem?_eq_some_iff.mp hit).choose
    simp at len
    have eq : i = rs.length := by omega
    subst i
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at hit
    cases hit
    rw [List.take_left]
    exact ⟨a,b,n,l,r,eval⟩

-- Noncomputed arguments can be opaque names. A computation, in
-- contrast, evaluates both operands before emitting its result.
private def Available (σ : Signature) (t : Raw) :=
  computedArgument t → ∃ n, Eval σ t n

private theorem advance {x : Ref} {numeric : Bool}
    (hit : lower c numeric a s = some (x,u)) (tracked : Tracked c s)
    (old : Evaluated c σ s.rows.toList) (value : Available σ a) :
    Evaluated c σ u.rows.toList := by
  induction numeric,a,s using lower.induct generalizing x u with
  | case1 =>
    simp [lower,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,_,rfl,rfl⟩ := hit
    exact old
  | case2 numeric m s =>
    rw [lower] at hit
    by_cases small : m < 2^256
    · simp only [guard,small,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some] at hit
      split at hit <;> cases hit <;> exact old
    · simp [guard,small] at hit; contradiction
  | case3 numeric f a b s left right =>
    rw [lower] at hit
    obtain ⟨op,read,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨p,t⟩,first,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨q,v⟩,second,hit⟩ := Option.bind_eq_some_iff.mp hit
    have same : f = op.head := by cases f <;> cases read <;> rfl
    obtain ⟨n,eval⟩ := value (by rw [same]; cases op <;> rfl)
    have args : Available σ a ∧ Available σ b := by
      cases eval with
      | sum l r _ | product l r _ => exact ⟨fun _ => ⟨_,l⟩,fun _ => ⟨_,r⟩⟩
    obtain ⟨mid,_,l⟩ := tracked.step first
    obtain ⟨_,more,r⟩ := mid.step second
    have good := right t second mid (left first tracked old args.1) args.2
    dsimp only at hit
    split at hit
    · cases hit; exact good
    · cases hit
      rw [same] at eval
      simp only [emit,Array.toList_push]
      exact good.push (l.keep more) r eval
  | case4 _ _ _ noName noNum noCall =>
    rw [lower.eq_4 _ _ _ _ noName noNum noCall] at hit
    contradiction

private theorem available (steps : Computed σ a b) :
    ∀ x ∈ (Eliminators.spine a).2, Available σ x := by
  induction steps with
  | head => simp [Eliminators.spine]
  | push _ value ih =>
    intro x mem
    simp only [Eliminators.spine,List.mem_append,List.mem_singleton] at mem
    rcases mem with prior|rfl
    · exact ih _ prior
    cases value with
    | name | literal => intro bad; contradiction
    | sum l r bound => exact fun _ => ⟨_,.sum l r bound⟩
    | product l r bound => exact fun _ => ⟨_,.product l r bound⟩

theorem evaluated {refs : List Ref} (steps : Computed σ a b)
    (built : fields c (Eliminators.spine a).2 {} = some (refs,u)) :
    Evaluated c σ u.rows.toList := by
  have all {args : List Raw} {rs : List Ref} {start : Builder}
      (hit : fields c args start = some (rs,u)) (tracked : Tracked c start)
      (old : Evaluated c σ start.rows.toList) (vals : ∀ t ∈ args, Available σ t) :
      Evaluated c σ u.rows.toList := by
    induction args generalizing rs start with
    | nil => cases hit; exact old
    | cons arg args ih =>
      rw [fields] at hit
      obtain ⟨⟨_,_⟩,first,more⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨⟨_,_⟩,rest,done⟩ := Option.bind_eq_some_iff.mp more
      cases done
      exact ih rest (tracked.step first).1 (advance first tracked old (vals _ List.mem_cons_self))
        (fun t mem => vals t (List.mem_cons_of_mem _ mem))
  exact all built (tracked_empty c) (by simp [Evaluated]) (available steps)

#print axioms evaluated

end Anf

variable {src dag : String} {s : Schedule} {roots : List Root} {us : List Usage.Flow}
    {j : Nat} {q : Query}

private def Names (c : Context) := ∀ d ∈ c.decls, LFSyntax.constantName d.name

private theorem Names.add {c : Context} {name : String} (ok : Names c)
    (legal : LFSyntax.constantName name) (t : Syntax.Term) : Names (c.add name t) := by
  simp [Names,Context.add,Array.mem_push]
  grind [Names]

-- Recover the actual final context, including declarations after the
-- syntactic query and the slot for each earlier source definition.
private theorem requested (ok : Parsed src s) :
    ∃ c xs, c.decls.toList = s.decls ∧ Names c ∧ Requested c xs c.budget s.queries := by
  have all {defs n c ids pending checks fields sch}
      (h : Ordered defs n c ids pending checks fields sch) (seen : Names c) :
      ∃ last xs, last.decls.toList = sch.decls ∧ Names last ∧
        Requested last xs last.budget sch.queries := by
    induction h with
    | done _ asked => exact ⟨_,_,rfl,seen,asked⟩
    | query _ _ ih | fixed _ _ _ ih => exact ih seen
    | goal w _ ih | decl _ w _ ih => exact ih (seen.add w.legal _)
    | defined legal _ _ _ _ ih => exact ih (seen.add legal _)
  exact all ok.rows (by simp [Names])

namespace Anf

private abbrev Clean (x : String) := '\n' ∉ x.data
private theorem digits (n : Nat) : Clean (toString n) :=
  (DecimalText.punctuation n).1 _ rfl

private theorem Clean.append {x y : String} (a : Clean x) (b : Clean y) :
    Clean (x ++ y) := by simpa [Clean] using And.intro a b

private theorem cleanName {name : String} (ok : LFSyntax.constantName name) : Clean name := by
  simp only [LFSyntax.constantName,LFSyntax.identifier,Bool.and_eq_true,List.all_eq_true] at ok
  intro bad
  have := ok.1.1.1.2 '\n' bad
  contradiction

variable {c : Context} {b : Builder}

private theorem cleanRef {rs : List Binding} {x : Ref} {a : Raw} {flag : Bool}
    (names : Names c) (ok : Expands c rs flag x a) : Clean x.text := by
  cases ok with
  | literal => exact digits _
  | named hit _ _ =>
    exact Clean.append (Clean.append (by decide) (cleanName (names _ (Array.mem_of_getElem? hit))))
      (by decide)
  | call => exact Clean.append (by decide) (digits _)

private theorem cleanJoin {x : String} {xs : List String} (all : ∀ y ∈ x::xs, Clean y) :
    Clean (String.intercalate " " (x::xs)) := by
  induction xs generalizing x with
  | nil => exact all x List.mem_cons_self
  | cons y ys ih =>
    change Clean (String.intercalate " " ((x ++ " " ++ y)::ys))
    apply ih
    intro z mem
    rcases List.mem_cons.mp mem with rfl|prior
    · exact ((all x List.mem_cons_self).append (by decide)).append (all y (by simp))
    exact all z (by simp [prior])

private theorem labels (x : String) (xs : List String) :
    "query " ++ String.intercalate "\nquery " (x::xs) =
      String.intercalate "\n" ((x::xs).map ("query " ++ ·)) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    change "query " ++ String.intercalate "\nquery " ((x ++ "\nquery " ++ y)::ys) =
      String.intercalate "\n" (("query " ++ x ++ "\n" ++ ("query " ++ y))::ys.map ("query " ++ ·))
    rw [ih]
    simp only [List.map_cons,show "\nquery " = "\n" ++ "query " from rfl,
      String.append_assoc]

private theorem position {name : String} {rs : List Ref} {args : List Raw}
    (names : Names c) (head : LFSyntax.constantName name) (order : Ordered c b)
    (recovered : Recovers c b rs args) {i : Nat} {d : Binding}
    (here : b.rows.toList[i]? = some d) :
    (("query " ++ display name rs b.rows.toList).splitOn "\n")[i]? =
      some ("query " ++ d.row) := by
  let goal := "(" ++ String.intercalate " " (name :: rs.map Ref.text) ++ ")"
  let lines := b.rows.toList.map Binding.row ++ [goal]
  have clean : ∀ x ∈ lines, Clean x := by
    intro x hit
    rcases List.mem_append.mp hit with mem|last
    · obtain ⟨row,issued,rfl⟩ := List.mem_map.mp mem
      obtain ⟨_,_,_,_,_,l,r⟩ := order.issued _ issued
      have left := cleanRef names l
      have right := cleanRef names r
      unfold Binding.row
      cases row.op <;> repeat' first | exact left | exact right | exact digits _ | apply Clean.append | decide
    cases List.mem_singleton.mp last
    change Clean ("(" ++ _ ++ ")")
    apply Clean.append _ (by decide)
    apply Clean.append (by decide)
    apply cleanJoin
    intro x mem
    rcases List.mem_cons.mp mem with rfl|r
    · exact cleanName head
    obtain ⟨ref,m,rfl⟩ := List.mem_map.mp r
    clear here hit last mem r
    induction rs generalizing args with
    | nil => contradiction
    | cons x xs ih =>
      cases args with
      | nil => contradiction
      | cons a rest =>
        rcases List.mem_cons.mp m with rfl|more
        · exact cleanRef names recovered.2.1
        exact ih recovered.2.2 more
  have full : lines ≠ [] := by simp [lines]
  have combine : "query " ++ String.intercalate "\nquery " lines =
      String.intercalate "\n" (lines.map ("query " ++ ·)) := by
    cases eq : lines with
    | nil => contradiction
    | cons => exact labels _ _
  have split := CharSplit.split_intercalate '\n' (xs := lines.map ("query " ++ ·))
    (by simp [full]) (by
      intro x mem
      obtain ⟨y,atRow,rfl⟩ := List.mem_map.mp mem
      exact Clean.append (by decide) (clean _ atRow))
  change (("query " ++ String.intercalate "\nquery " lines).splitOn "\n")[i]? = _
  rw [combine,split,List.getElem?_map]
  unfold lines
  rw [List.getElem?_append_left, List.getElem?_map,here]
  · rfl
  simpa using (List.getElem?_eq_some_iff.mp here).choose

-- The same checked signature supplies both the types and the values.
-- A temporary occupies a physical query line, never a global slot.
def AtLine (c : Context) (σ : Signature) (raw : List String) (start : Nat)
    (rows : List Binding) :=
  ∀ i d, rows[i]? = some d →
    raw[start+i]? = some ("query " ++ d.row) ∧
    (∀ e ∈ rows, e.out = d.out → e = d) ∧
    ∃ x y n, Expands c (rows.take i) true d.lhs x ∧ Expands c (rows.take i) true d.rhs y ∧
      Eval σ (.app (.app d.op.head x) y) n ∧
      ∃ u, Derives σ (.app (.app d.op.head x) y) .nat u ∧ Usage.run u [] = some []

private theorem atLine {σ : Signature} {name : String} {rs : List Ref} {a actual : Raw}
    {pre suffix : List String} (names : Names c) (head : LFSyntax.constantName name)
    (globals : ∀ i d, c.decls[i]? = some d → σ.globals (i+3) = some d.ty)
    (computed : Computed σ a actual) (order : Ordered c b)
    (built : fields c (Eliminators.spine a).2 {} = some (rs,b))
    (recovered : Recovers c b rs (Eliminators.spine a).2) :
    AtLine c σ (pre ++ (("query " ++ display name rs b.rows.toList).splitOn "\n") ++ suffix)
      pre.length b.rows.toList := by
  intro i d here
  have line := position names head order recovered here
  obtain ⟨x,y,n,l,r,value⟩ := evaluated computed built i d here
  refine ⟨?_,(order.lookup (List.mem_of_getElem? here)).1,x,y,n,l,r,value,?_⟩
  · rw [List.append_assoc,List.getElem?_append_right (Nat.le_add_right ..),
      Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp line).choose]
    exact line
  · obtain ⟨u,hx,ux⟩ := l.typed_at globals
    obtain ⟨v,hy,uy⟩ := r.typed_at globals
    have hop : Derives σ d.op.head (.pi .one .nat (.pi .one .nat .nat)) .skip := by
      cases d.op
      · exact .add
      · exact .mul
    exact ⟨_,.app (.app hop hx) hy,by simp [Usage.run,Quantitative.arg,ux,uy]⟩

end Anf

open Roots

-- Retain the actual reader state just before this query, so two
-- identical query blocks cannot witness each other's positions.
def Occurs (s : Schedule) (dag : String) (r : Root) (q : Query)
    (raw : List String) (start : Nat) :=
  ∃ table pre item post st, dictionary (source s) = some table ∧
    EventText.tableBody "NO-LF-1" dag 262144 = some raw ∧
    items raw [] = some (pre ++ item::post) ∧
    pre.foldlM (step (context s table)) {pending := s.slots} = some st ∧
    Bound s st item r ∧ item.annotation = some (q.pattern.splitOn "\n") ∧
    item.text.splitOn " " = ["check",toString r.goal,toString r.value] ∧
    start = (pre.flatMap Item.lines).length

-- Connect the physical block, its final check, and the judgment at
-- the original source expression, keeping the submitted term and flow.
def ArithmeticAnswer (s : Schedule) (dag : String) (roots : List Root) (us : List Usage.Flow)
    (j : Nat) (q : Query) :=
  ∃ r u, ∃ σ : Signature,
    roots[s.targets.length+j]? = some r ∧ us[s.targets.length+j]? = some u ∧
    (∀ i, σ.globals (i+3) = s.decls[i]?.map Entry.ty) ∧
    (∀ i t, σ.env.body (i+3) = some t ↔
      (i < s.decls.length ∧ s.definitions[i]? = some t) ∨
      ∃ z ∈ roots.take s.targets.length, z.ordinal = i ∧ z.term = t) ∧
    Computed σ q.goal r.actual ∧ FormedObject σ q.goal ∧
    Has σ r.term q.goal u ∧ Usage.run u [] = some [] ∧
    ∃ c raw start rs b name, c.decls.toList = s.decls ∧ Occurs s dag r q raw start ∧
      q.pattern = "query " ++ Anf.display name rs b.rows.toList ∧
      Anf.fields c (Eliminators.spine q.goal).2 {} = some (rs,b) ∧ 0 < b.rows.size ∧
      Anf.Recovers c b rs (Eliminators.spine q.goal).2 ∧
      Anf.AtLine c σ raw start b.rows.toList

theorem Certificate.arithmetic (cert : Certificate src dag s roots us)
    (site : s.queries[j]? = some q) (active : q.arithmetic) : ArithmeticAnswer s dag roots us j q := by
  obtain ⟨c,xs,same,names,questions⟩ := requested cert.parsed
  obtain ⟨ground,recovered,_⟩ := questions.computed site active
  obtain ⟨r,u,σ,atRoot,atFlow,slot,globals,bodies,real,formed,typed,used⟩ := cert.query site
  obtain ⟨source,_,original⟩ := real.original ground formed typed
  simp only [Realizes,ground,active,↓reduceIte] at real
  obtain ⟨raw,lines,table,_,input,_,split,full,dict,_,_,_,_,_,all,_⟩ := cert.origin.rows
  obtain ⟨st,item,atLine,bound⟩ := all _ (List.mem_of_getElem? atRoot)
  obtain ⟨pre,post,rfl,scanned,_⟩ := atLine.before
  rcases bound.exact with ⟨_,decl,_⟩|⟨_,_,found,ann,check,_⟩
  · have := (List.getElem?_eq_some_iff.mp decl).choose
    omega
  rw [slot,Nat.add_sub_cancel_left] at found
  cases Option.some.inj (found.symm.trans site)
  obtain ⟨_,d,_,rs,b,_,entry,_,_,_,built,pattern,issued,_,_,order,refs⟩ := recovered
  refine ⟨r,u,σ,atRoot,atFlow,globals,bodies,real.1,source,original,used,
    c,raw,(pre.flatMap Item.lines).length,rs,b,d.name,same,
    ⟨table,pre,item,post,st,dict,input,split,scanned,bound,ann,check,rfl⟩,pattern,built,issued,refs,?_⟩
  rw [←full,List.flatMap_append,List.flatMap_cons,Item.lines,ann,pattern]
  simp only [Option.getD_some,List.append_assoc,List.cons_append,List.nil_append]
  rw [←List.append_assoc]
  apply Anf.atLine names (names d (Array.mem_of_getElem? entry)) _ real.1 order built refs
  intro i e read
  rw [globals,←same,Array.getElem?_toList,read]
  rfl

#print axioms Certificate.arithmetic

end No.LFRelative.Sequence

namespace No.GoldEvents
set_option autoImplicit false
open LFRelative.Sequence
open NativeWorld (hashes)

-- One certificate for the entire public schedule, including every
-- declaration, every binding, and the original arithmetic queries.
theorem arithmetic_sound {s : Files} {dag src : String} {sch : Schedule}
    (files : load s = some (dag,src)) (joint : EventRoute.select src = some sch)
    (mode : GoldProtocol.Mode) (obs : GoldFinish.Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (statement s mode) mode obs)
      (fun ω => (∃ b ∈ obs.value (hashes ω), read s mode (hashes ω) b = true) ∧
        ¬∃ rs us, Certificate src dag sch rs us ∧
          ∀ j q, sch.queries[j]? = some q → q.arithmetic → ArithmeticAnswer sch dag rs us j q) := by
  apply reports s mode obs
  intro established
  obtain ⟨rs,us,cert⟩ := (joint_iff files joint).mp established.holds
  exact ⟨rs,us,cert,fun _ _ => cert.arithmetic⟩

#print axioms arithmetic_sound

end No.GoldEvents

import CoreText
import Quotient
import CaseConversion

/- Test adapter for installed eliminators in a NO-LF-1 dependency graph. Rust
   checks the canonical graph and its proof against the original source.
   Here the declaration rows supply the inputs to the shape comparison.
   Identify atoms by graph position and check primitive declarations
   before interpreting their application trees as arithmetic. -/
open No.Explicit No.Eliminators

-- A bare lambda in function position needs the map ascription recovered
-- by the proof. Rust can present the result of contracting it separately.
private def beta : Raw → Option Raw
  | .app (.lam b) x => some (instantiate [x] 0 b)
  | _ => none

example {d s σ goal lhs mid rhs}
    (ok : No.Quotient.checkedLift d s σ goal lhs = some mid)
    (after : No.EventText.underLams beta mid = some rhs) :
    Forward σ.env lhs mid ∧ Forward σ.env mid rhs ∧
    (∃ product v, Signature.under (Signature.ascribed product) σ goal mid = some (mid,v) ∧
      No.Usage.run v [] = some []) ∧
    ∃ n t, mid = No.EventText.closeLams n t ∧ ∀ env : Signature, env.infer t = none := by
  obtain ⟨step,typed⟩ := No.Quotient.checkedLift_sound ok
  obtain ⟨n,t,u,rfl,rfl,hit⟩ := No.EventText.underLams_some after
  cases t <;> try contradiction
  rename_i f x
  cases f <;> try contradiction
  cases hit
  refine ⟨step,?_,typed,n,_,rfl,fun env => env.lambda_app ..⟩
  clear step typed ok after
  induction n with
  | zero => exact .beta
  | succ _ ih => exact .lam ih

private def constant (tag name : String) (ty : Raw) (info : List String)
    (slot : Nat) : Option Raw := do
  match name with
  | "nat" =>
    guard (tag = "const" ∧ info = [] ∧ ty = .universe)
    return .nat
  | "add" | "mul" =>
    guard (tag = "const" ∧ info = [] ∧ ty = .pi .one .nat (.pi .one .nat .nat))
    return if name == "add" then .add else .mul
  | _ => return .atom slot

private def check (title : String) (lines : List String) : Option Bool := do
  let family :: modes := title.splitOn " " | failure
  let "NO-LF-1" :: body := lines | failure
  let footer :: rest := body.reverse | failure
  let ["bind",_,_,_] := footer.splitOn " " | failure
  let mut nodes : Array Entry := #[]
  let mut names : Std.HashMap String (Nat × Raw × List String) := ∅
  let mut defs : Std.HashMap Nat Raw := ∅
  let mut ctors : Std.HashMap Nat ((Nat × Raw) × Nat) := ∅
  let mut unrelated := []
  for line in rest.reverse do
    let fields := line.splitOn " "
    let get := fun (s : String) => do return (← nodes[← s.toNat?]?).raw
    let e ← match fields with
      | tag :: name :: ty :: info => do
        if tag == "const" || tag == "def" then
          let a ← get ty
          guard (!names.contains name)
          names := names.insert name (nodes.size,a,info)
          if tag == "def" then
            let [b] := info | failure
            let t ← get b
            defs := defs.insert nodes.size t
            unrelated := a :: t :: unrelated
          else
            match info with
            | ["constructor",position,count] =>
              let i ← position.toNat?
              guard (!ctors.contains i)
              ctors := ctors.insert i ((nodes.size,a),← count.toNat?)
            | ["eliminator",_] => pure ()
            | ["class"] => guard (name == "classOf")
            | ["lift"] => guard (name == "lift")
            | [] => unrelated := a :: unrelated
            | _ => failure
          pure ⟨← constant tag name a info nodes.size,1,1⟩
        else
          let row := if tag == "implicit" || tag == "arrow" then "pi" :: fields.tail else fields
          node nodes [] (fun _ _ => none) row
      | _ => node nodes [] (fun _ _ => none) fields
    guard (nodes.size < 16384 && e.size ≤ 32768 && e.depth ≤ 256)
    nodes := nodes.push e
  let body := fun name => do
    let (i,_,_) ← names[name]?
    defs[i]?
  if title == "quot lift" || title == "quot beta" then
    let (e,eq,[_]) ← names["eq"]? | failure
    let (q,kind,[]) ← names["quot"]? | failure
    let (c,intro,["class"]) ← names["classOf"]? | failure
    let (l,elim,["lift"]) ← names["lift"]? | failure
    let (_,sound,[]) ← names["sound"]? | failure
    let p : Prefix := ⟨id,fun i => defs[i]?,fun _ => none,some (l,c)⟩
    let (_,target,_) ← names["lhs"]?
    let (_,other,_) ← names["rhs"]?
    guard (target = other)
    let types := names.fold (fun m _ v => m.insert v.1 v.2.1) (∅ : Std.HashMap Nat Raw)
    let σ : Signature := ⟨p,fun i => types[i]?,[],defs.size⟩
    let raw ← No.Quotient.checkedLift ⟨e,q,c,l⟩ ⟨eq,← body "eq",kind,intro,sound,elim⟩
      σ (expose p defs.size target) (← body "lhs")
    let result ← if title == "quot beta" then No.EventText.underLams beta raw else some raw
    return decide (result = (← body "rhs"))
  let (f,kind,[]) ← names[family]? | failure
  let rows ← (List.range ctors.size).mapM fun i => do
    let (c,count) ← ctors[i]?
    guard (count = ctors.size)
    return c
  let s : Family := ⟨f,kind,rows⟩
  let elim := fun suffix => do
    let (op,a,["eliminator",arity]) ← names[family ++ suffix]? | failure
    guard ((← arity.toNat?) = s.indices.length+1)
    return (op,a)
  let simple ← elim "_case"
  let dep ← elim "_caseDep"
  let ind ← elim "_ind"
  let declarations := fun | Rule.simple => simple | .dependent => dep | .induction => ind
  let types := fun m => (declarations m).2
  if let [mode] := modes then
    -- These graphs include declarations after the data block such as a
    -- dependent motive and an algebra. Rust verifies the source signature.
    let m ← match mode with
      | "case" => some Rule.simple
      | "caseDep" => some Rule.dependent
      | "ind" => some Rule.induction
      | _ => none
    return No.EventText.matchesCase s types m (declarations m).1 (← body "lhs") (← body "rhs")
  return modes.isEmpty && validate s types && unrelated.all (clean f 0)

def main : IO Unit := do
  let stdin ← IO.getStdin
  let batches := (← stdin.readToEnd).trim.splitOn "\n\n"
  for batch in batches do
    let family :: rows := batch.splitOn "\n" | throw (IO.userError "missing family")
    IO.println (if (check family rows).getD false then "accept" else "reject")

import GoldBatchAlign
import GoldBatchAction

/- The observer and the assignment policy see the same prelude and
   ordered history. Each attempt consumes one fresh tape, including
   when the writer refuses. Stopping leaves later tapes untouched. -/
namespace No.GoldWriterBatch
open Encoding (Bytes)
open NativeCalls (Program)
open NativeFri (Suite)
open NativeWorld (Tape hashes)
open SingleRelease (Source Space Original)
open GoldWriterSpace (Supply)
open BatchAdaptive (Observer Strategy Event Output Prelude Transcript)
open BatchPolicy (History Policy)
open BatchSuite (install)
open LateMask (Close)
noncomputable section

abbrev Act (B : Type) := History B → Option Bytes

variable {A B : Type} {P : Record.Plan}

def prepend (e : Event) (out : Transcript A) : Transcript A := (e::out.1,out.2)

def play (h : Suite) (first : Prelude B) :
    Observer A → List Event → List (Act B) → Transcript A
  | .stop a,_,_ => ([],some a)
  | .ask q next,es,vs =>
    let reply := q.answer h
    let e := Event.read ⟨q,reply⟩
    prepend e (play h first (next reply) (es ++ [e]) vs)
  | .attempt _,_,[] => ([],none)
  | .attempt next,es,a::vs =>
    let f := a (first,es)
    let e := Event.release f
    prepend e (play h first (next f) (es ++ [e]) vs)

variable (c : Source P) (pre : Program B) (k : Strategy B A)
    (inputs : History B → List Nat) (policy : Policy B P) (h : Suite)

def execute (actions : List (Act B)) : Output B A :=
  let first := pre.run h
  (first,play h first (k first) [] actions)

def raw (t : Bytes) : Act B := fun past => release c h (inputs past) t
def field (z : Seed) : Act B := fun past => issue c h (policy past) z

private theorem aligned (x : Tape) {s : Space P} {supply : Supply P} {r : Nat} {vs : List Slot}
    (hit : vs ∈ times r (slots s supply)) (first : Prelude B) (p : Observer A)
    (es : List Event) (ws : List Slot) (sub : ws ⊆ vs) :
    let os := vs.map layer
    let full := install P (hashes x) os
    BatchPolicy.run policy full first os p es (ws.map (writer c x)) =
      play full first p es ((ws.map Prod.fst).map (field c policy full)) := by
  induction p generalizing es ws with
  | stop => rfl
  | ask q next ih =>
    simp only [BatchPolicy.run,play]
    rw [ih _ _ _ sub]
    rfl
  | attempt next ih =>
    cases ws with
    | nil => rfl
    | cons v ws =>
      have tail : ws ⊆ vs := fun _ h => sub (List.mem_cons_of_mem _ h)
      simp only [List.map_cons,BatchPolicy.run,play,field]
      rw [show (writer c x v).nonce = v.1.nonce from rfl,issue_eq c x hit (sub List.mem_cons_self)]
      rw [ih _ _ _ tail]
      rfl

theorem interact (x : Tape) {s : Space P} {supply : Supply P} {r : Nat} {vs : List Slot}
    (hit : vs ∈ times r (slots s supply)) :
    let full := install P (hashes x) (vs.map layer)
    BatchPolicy.interact k policy pre x (vs.map (writer c x)) =
      execute pre k full ((vs.map Prod.fst).map (field c policy full)) := by
  rw [BatchPolicy.online]
  rw [show BatchPolicy.layers (vs.map (writer c x)) = vs.map layer by
    rw [BatchPolicy.layers,List.map_map]; rfl]
  exact congrArg (_,·) (aligned c policy x hit _ _ _ _ (List.Subset.refl _))

-- Hold all other actions fixed. The history that chooses this private
-- input depends only on prior actions and the shared oracle, so the
-- one-action law applies before revealing the next tape.
theorem vary {xs ys : List (Act B)} {q : Nat}
    (step : ∀ past, Close 1 q (xs.map fun a => a past) (ys.map fun a => a past))
    (first : Prelude B) (p : Observer A) (es : List Event) (l rest : List (Act B)) :
    Close 1 q (xs.map fun a => play h first p es (l ++ a::rest))
      (ys.map fun a => play h first p es (l ++ a::rest)) := by
  induction p generalizing es l with
  | stop v =>
    have freeze := (step (first,es)).map (fun _ => (([],some v) : Transcript A))
    simpa only [play,List.map_map,Function.comp_def] using freeze
  | ask addr next ih =>
    let reply := addr.answer h
    let event := Event.read ⟨addr,reply⟩
    have law := (ih reply (es ++ [event]) l).map (prepend event)
    simpa only [play,List.map_map,Function.comp_def] using law
  | attempt next ih =>
    cases l with
    | nil =>
      let more := fun f => prepend (.release f)
        (play h first (next f) (es ++ [.release f]) rest)
      simpa only [List.nil_append,play,more,List.map_map,Function.comp_def] using
        (step (first,es)).map more
    | cons v l =>
      let f := v (first,es)
      have law := (ih f (es ++ [.release f]) l).map (prepend (.release f))
      simpa only [List.cons_append,play,List.map_map,Function.comp_def] using law

def byteTapes (P : Record.Plan) := ProverBytes.tape (GoldPaddedStream.limit P)

theorem byte_pos (P : Record.Plan) : 0 < (byteTapes P).length := by
  rw [byteTapes,ProverBytes.size]
  exact Nat.pow_pos (by decide)

def streamed (r : Nat) :=
  (times r (byteTapes P)).map fun tapes =>
    execute pre k h (tapes.map (raw c inputs h))

def original (supply : Supply P) (r : Nat) :=
  (times r (population supply)).map fun seeds =>
    execute pre k h (seeds.map (field c policy h))

theorem fixed (supply : Supply P) (r : Nat)
    (valid : ∀ past, Record.check P (inputs past) = true)
    (orig : ∀ past, Original (policy past) (inputs past)) :
    Close 1 (r*(3*2^256)) (streamed c pre k inputs h r) (original c pre k policy h supply r) := by
  let xs := (byteTapes P).map (raw c inputs h)
  let ys := (population supply).map (field c policy h)
  have step (past) : Close 1 (3*2^256)
      (xs.map fun a => a past) (ys.map fun a => a past) := by
    simp only [xs,ys,List.map_map,Function.comp_def,raw,field]
    exact action c supply h _ _ (valid past) (orig past)
  have live : 0 < xs.length ∧ 0 < ys.length := by
    rw [show xs.length = (byteTapes P).length from List.length_map ..,
      show ys.length = (population supply).length from List.length_map ..]
    exact ⟨byte_pos _,population_pos _⟩
  have law := BatchHybrid.hybrid (List.range r) (fun _ => xs) (fun _ => ys) (execute pre k h)
    (q:=3*2^256) (fun _ _ => live) (by
      intro before i after count l hl right hr
      let first := pre.run h
      have one := (vary h step first (k first) [] l right).map (first,·)
      simpa only [List.map_map,Function.comp_def,execute,first] using one)
  have left := BatchHybrid.map_product (fun _ : Nat => byteTapes P)
    (raw c inputs h) (List.range r)
  have right := BatchHybrid.map_product (fun _ : Nat => population supply)
    (field c policy h) (List.range r)
  simp only [xs,ys,List.length_range] at law
  rw [← left,← right,List.map_map,List.map_map] at law
  exact law

#print axioms vary
#print axioms interact
#print axioms fixed
end
end No.GoldWriterBatch

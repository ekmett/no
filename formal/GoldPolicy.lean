import GoldRelease

/- The public program describes only stage inputs, roots, budgets,
   byte traffic and continuations. Compilation derives the complete
   typed schedule from those data. -/
namespace No.GoldPolicy
open GoldRegistry GoldJournal GoldScript GoldAgenda
open NativeRaw (Support)
open NativeWorld (Tape hashes pool)
open LinkedRetry (Parameters Stage)
open Encoding (Bytes)
variable {p : Parameters} {I : Type}

structure Rules (reg : Registry p I) where
  valid : Nat → I → Prop
  budget : I → List Stage → List Stage
  left : I → List Stage → List Stage → Reply → List Stage
  reader : ∀ i tree {fuel cache z rest}, valid fuel i →
    (∀ d ∈ cache, ((Draw.key d).engine,(Draw.key d).message) ∉ reg.inputs i) →
    z.Perm (budget i rest) →
    GoldReaders.Reader fuel cache z (reg.inputs i)
      (fun r => reg.added i tree r ++ cache) (left i z rest)

inductive Command (I : Type) where
  | send (proofs : List Bytes)
  | declare (root : MerklePrefix.Pin) (next : Command I)
  | issue (id : I) (rest : List Stage) (next : Reply → Command I)

variable {reg : Registry p I} (rules : Rules reg)

def script : Command I → List Stage → Script I
  | .send proofs,_ => .send proofs
  | .declare root next,z => .declare root (script next z)
  | .issue id rest next,z =>
    let left := rules.left id z rest
    .issue id left (fun a => script (next a) (left a))

-- Each check is local to the branch. New stream ownership also
-- implies freshness of every coordinate at that message.
def Ready (fuel : Nat) (support : Support) (ω : Tape) :
    Command I → Support → List MerklePrefix.Pin → Nat → Nat → List Stage → Prop
  | .send _,_,_,_,_,_ => True
  | .declare root next,used,decl,D,R,z =>
    0 < R ∧ Ready fuel support ω next used (root :: decl) D (R-1) z
  | .issue id rest next,used,decl,D,R,z =>
    let keys := reg.inputs id
    let a := response reg ω id
    keys ⊆ support ∧ (∀ k ∈ keys, k ∉ used) ∧ keys.Nodup ∧ prefixes keys ≤ D ∧
    reg.roots id ⊆ decl ∧ rules.valid fuel id ∧ z.Perm (rules.budget id rest) ∧
    Ready fuel support ω (next a) (keys ++ used) decl (D-prefixes keys) R (rules.left id z rest a)

def Owns (used : Support) (cache : Cache p) :=
  ∀ d ∈ cache, ((Draw.key d).engine,(Draw.key d).message) ∈ used

private theorem owned {keys used : Support} {ω : Tape} {s : List Tape}
    {write : Reply → Cache p} {left : Reply → List Stage} {cache : Cache p} {z : List Stage}
    (decode : Decode (observe hashes keys) keys write left s cache z)
    (old : Owns (keys ++ used) cache) (mem : ω ∈ s) :
    Owns (keys ++ used) (write (observe hashes keys ω)) := by
  induction decode with
  | done finish => rw [(finish ω mem).1]; exact old
  | split test _ _ l r =>
    cases eq : test (observe hashes keys ω)
    · exact r old (by simp [mem,eq])
    · exact l old (by simp [mem,eq])
  | issue key q answer hit _ _ _ _ ih =>
    apply ih (answer (observe hashes keys ω)) _ (NativeRaw.member.mpr ⟨mem,rfl⟩)
    intro d h
    rcases List.mem_cons.mp h with rfl|prior
    · exact List.mem_append_left _ hit
    · exact old d prior

private theorem extended (a : Reply) (keys : Support) (tree : Tree) :
    tree ⊆ extend a keys tree := by
  induction keys generalizing tree with
  | nil => exact List.Subset.refl _
  | cons k keys ih =>
    obtain ⟨g,msg⟩ := k
    cases g with
    | blake => exact fun _ h => ih _ (List.mem_cons_of_mem _ h)
    | shake => exact ih tree

variable {fuel D R horizon : Nat} {support : Support} {ω : Tape}
  {x : State p} {z : List Stage} {decl : List MerklePrefix.Pin} {cmd : Command I}

theorem schedule (fit : fuel ≤ horizon) (room : 256 ≤ horizon) (den : p.N = Goldilocks.p^3)
    (mem : ω ∈ pool support horizon) (used : Owns x.used x.cache)
    (seen : ∀ root ∈ decl, MerklePrefix.Event.declare root ∈ x.tree)
    (ok : Ready rules fuel support ω cmd x.used decl D R z) :
    GoldReaders.Scheduled fuel support ω (compile reg (script rules cmd z) x) x D R z ∧
    Ordered reg ω (script rules cmd z) x.tree := by
  induction cmd generalizing x decl D R z with
  | send => exact ⟨trivial,trivial⟩
  | declare root next ih =>
    have future := ih (x:={x with tree := .declare root :: x.tree}) (decl:=root::decl)
      (R:=R-1) (D:=D) (z:=z) used (by
        intro a hit
        rcases List.mem_cons.mp hit with rfl | old
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (seen a old)) ok.2
    exact ⟨⟨ok.1,future.1⟩,future.2⟩
  | issue id rest next ih =>
    obtain ⟨allowed,new,distinct,budget,declared,valid,spent,more⟩ := ok
    have reader := rules.reader id x.tree (cache:=x.cache) valid
      (fun d hit fresh => new _ fresh (used d hit)) spent
    have branch := (GoldBlind.Scoped.start hashes (pool support horizon)).weaken
      (show [] ⊆ x.used from by simp)
    have decode := GoldReaders.decode reader fit room den allowed new _ branch
    let a := response reg ω id
    let y := advance x (reg.inputs id) (write reg id x) a
    have owns : Owns y.used y.cache := owned decode
      (fun d hit => List.mem_append_right _ (used d hit)) mem
    obtain ⟨go,order⟩ := ih a (x:=y) (decl:=decl) owns
      (fun root hit => extended a _ _ (seen root hit)) more
    exact ⟨⟨allowed,new,distinct,budget,reader,go⟩,
      fun _ hit => seen _ (declared hit),order⟩

#print axioms schedule
end No.GoldPolicy

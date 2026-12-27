"""Black-box LF and compiler checks. No compiler implementation is trusted by LF."""
import itertools
import re
from pathlib import Path
import random
import subprocess
import sys
import tempfile

binary = Path(sys.argv[1]).resolve()
examples = Path(__file__).resolve().parents[1] / "examples"
runs = 0


def run(source, reject=None, *, flags=(), caller=None):
    global runs
    runs += 1
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "test.no"
        path.write_text(source)
        if "%import caller" in source:
            if caller is None:
                caller = (examples / "caller.no").read_text()
            path.with_name("caller.no").write_text(caller)
        result = subprocess.run([binary, *flags, path], cwd=d, text=True,
                                env={"PATH": "/nonexistent", "HOME": d},
                                timeout=15, capture_output=True)
        if reject is None:
            assert result.returncode == 0, (source[-450:], result.stderr)
        else:
            messages = (reject,) if isinstance(reject, str) else reject
            assert result.returncode == 2 and any(m in result.stderr for m in messages), (
                source[-450:], reject, result.returncode, result.stderr)
            if "--certify" in flags:
                assert result.stdout == "", "a failed certificate escaped"
        return result.stdout.splitlines()


# Every name in a lambda head binds, including fn.
assert run("fn : nat -o nat = x => x\nlast : nat -> nat -> nat = fn x => x\n"
           "%norm last 20 22 : nat\n%norm fn 8 : nat")[-2:] == ["ok %norm = 22","ok %norm = 8"]
run("bad : nat -o nat = fn x => x", "lambda requires an expected pi type")
run("k : (nat -o nat) -o nat\nv : nat = k (fn=>fn)")
run("k : (nat -o nat) -o nat\nv : nat = k x => x", "lambda requires an expected pi type")
run("curried : nat -> nat -> nat = x => y=>x")
run("%rule fn : pass 0\n%query pass 0")

# Each rule or query has its own uppercase variables. Repetitions share.
pairs = "pair : nat -> nat -> type\na : pair 1 2\nb : pair 3 3\n"
assert run(pairs+"%query pair Value Value\n%query pair Value 2\n%query pair _ _")==[
    "pair 3 3", "pair 1 2", "pair 1 2"]
run(pairs+"%query pair ?x ?x", "uppercase variable")
run("id : ?t -o ?t = x => x", "uppercase variable")
run("%rule r : test ?x", "uppercase variable")
run("%rule R : test 1", "constant names must start lowercase")
run("%data t : type where\n  Upper : t", "constant names must start lowercase")
run("%contra back = back", "unknown LF name back")

# Application notation follows the declared path, even through aliases.
offer = "offer : type = (nat -> nat) & (nat -> nat)\nchoose : offer = <x => 1, x => 2>\n"
run(offer+"%norm choose 0 : nat", "application expects")
for side, expected in [("fst",1),("snd",2)]:
    path = offer+f"%apply offer = {side}\nalias = offer\nalso : alias = choose\n"
    assert run(path+"%norm also 0 : nat")[-1] == f"ok %norm = {expected}"
    run(path+"%apply offer = fst", "duplicate %apply")
    run(path+"%norm also 0 1 : nat", "application expects")
    run(path+"%check (x => also x) : nat -o nat", "unavailable")
run(offer+"%apply offer =", "nonempty")
run(offer+"%apply offer = snd fst", "additive pair")
run(offer+"%apply choose = fst", "type family")
run("t : type = nat & nat\n%apply t = snd", "must project a function")
run("t : type = nat\n%apply t = snd", "additive pair")
run("f : type = nat & ({0 a : type} -> a -o a)\n%apply f = snd\n"
    "v : f = <0, a x => x>\n%check v {nat} 1 : nat\n%check v 1 : nat")

# Both telescope spellings check the same explicit arguments in order.
opened = "0 a : type, x y : a, 1 h : eq a x y. eq a x y"
closed = "(0 a : type, x y : a, 1 h : eq a x y) -> eq a x y"
for signature, expected in [(opened, closed), (closed, opened)]:
    run(f"""%use foundation
keep : {signature} = a x y h => h
%check keep : {expected}
%check keep nat 2 2 (refl nat 2) : eq nat 2 2""")

# Omitting the grade in a named binder means unrestricted use.
run("dup : (m : nat) -> nat = m => add m m\n%check dup : nat -> nat")
run("drop : (m : nat) -> nat = m => 0\n%check drop : (x : nat) -> nat")
run("dup : (w : nat) -> nat = w => add w w")
# Each comma starts a fresh grade. An unrestricted group can be copied
# after either an erased or a linear parameter.
run("copy : 0 n : nat, x y : nat. nat = n x y => add x x")
run("mix : (1 n : nat, x : nat) -> nat = n x => add n (add x x)")
run("bad : (0 n : nat, 1 x : nat) -> nat = n x => add x x", "unavailable")
run("bad : 1 n : nat, 0 x : nat. nat = n x => add n x", "erased variable")
run("sum : (w x : nat) -> nat = w x => add w x\n%check sum : nat -> nat -> nat")
run("p : nat -> type\nuse : (m n : nat, 1 x : p n) -> p n = m n x => x")
run("f : (m : nat) -> nat = x => x\n%check f : nat -o nat","type mismatch")
run("bad : (2 n : nat) -> nat","expected quantity")
run("bad : (1 n : nat) -> nat = x => add x x","unavailable")
run("bad : (0 n : nat) -> nat = x => x","erased variable")
run("bad : {2 n : nat} -> nat","expected quantity")

# Linear units, their duals and the small elimination boundary.
units=(examples/"units.no").read_text()
results=run(units)
assert results.count("ok %norm = 42")==3 and "ok refuteCancellation" in results
run("bad : void -o type = v => absurd v", "expected type, inferred kind")
run("bad : void -o type = v => absurd {type} v", "expected type, inferred kind")
run("bad : void -o type = v => v type", "expected type, inferred kind")
run("bad : not nat -o type = n => contradict 1 n", "expected type, inferred kind")
run("bad : () -o nat = u => 0", "unused at scope exit")
run("bad : nat -o top = x => toTop 0", "unused at scope exit")
run("bad : top -o nat = t => unpack t (a x => x)", "type mismatch")
run("bad : nat -o nat -o nat = x y => contradict x y", "type mismatch")
run("%rule bad : void", "cannot conclude LF name void")
run("%check (n => n) : not void -o not void")
# Inverse inference through not and generative type constructors.
cancel="""use : {0 a : type} -> not a -o nat
known : not nat -o nat = n => use n
known2 : nat -o nat = n => use n
tycon : type -> type
pick : {0 a : type} -> tycon a -o nat
known3 : tycon nat -o nat = n => pick n
any : (0 f : type -> type) -> {0 a : type} -> f a -o nat
explicit : (0 f : type -> type) -> f nat -o nat = f x => any f {nat} x
"""
run(cancel)
run(cancel+"ambiguous : (0 f : type -> type) -> f nat -o nat = f x => any f x",
    "cannot infer implicit")
run(cancel+"bad : tycon void -o nat = x => pick {nat} x", "type mismatch")
run(cancel+"late : (0 f : type -> type) -> {0 a : type} -> f a -o tycon a -o nat\n"
    "ok : (0 f : type -> type) -> f nat -o tycon nat -o nat = f x y => late f x y")
run("foo : type -> type = a => nat\ntake : {0 a : type} -> foo a -o nat\nbad = take 42",
    "cannot infer implicit")
run("t : nat -> type\ntake : {0 n : nat} -> t (mul n 0) -o nat\n"
    "bad : (0 i : nat) -> t (mul i 0) -o nat = i x => take x", "cannot infer implicit")
run("t : nat -> type\ntake : {0 n m : nat} -> t (add n m) -o nat\n"
    "bad : (0 i j : nat) -> t (add i j) -o nat = i j x => take x", "cannot infer implicit")
run("t : nat -> type\ntake : {0 n : nat} -> t (add 1 n) -o nat\n"
    "ok : (0 i : nat) -> t (add 1 i) -o nat = i x => take x")
print("Units: duality, injectivity, abstract families and cancellation passed")

# An equation with one known operand at each step has a unique natural
# preimage. Check the actual inferred argument in both orientations.
for expr, value in [("add n 0", lambda n: n), ("add 7 n", lambda n: n + 7),
                    ("mul n 9", lambda n: n * 9), ("mul 3 (add n 1)", lambda n: 3 * (n+1)),
                    ("add (mul 5 n) 2", lambda n: 5*n + 2)]:
    for n in (0, 1, 2**300 + 7):
        preimage = (f"t : nat -> type\nhit : t {value(n)}\n"
                    f"make : {{0 n : nat}} -> t ({expr})\n"
                    f"read : {{1 n : nat}} -> t ({expr}) -> nat = n x => n\n")
        assert run(preimage + f"%check make : t {value(n)}\n%norm read hit : nat")[-1] == f"ok %norm = {n}"
run("t : nat -> type\nk = add 2 1\nshift : nat -> nat = n => add 7 (mul n k)\n"
    "one : {0 n : nat} -> t (shift n)\n%check one : t 13")
scale = 2**263 + 91
run(f"t : nat -> type\nmk : {{0 n : nat}} -> t (mul {scale} n)\n"
    f"%check mk : t {scale * (scale + 1)}")
# A later index can make a previously ambiguous inverse determinate.
for op, result in [("add", 9), ("mul", 18)]:
    late = f"r : nat -> nat -> type\nmk : {{0 i j : nat}} -> r ({op} i j) j\n"
    run(late + f"%check mk : r {result} 3")
# Neither side starts as a numeral. Solving the second index makes
# the first equation an exact inverse.
assert run("r : nat -> nat -> type\nmk : {0 n : nat} -> r (mul n 2) n\n"
           "read : {1 i : nat} -> r (add i 1) 3 -> nat = i x => i\n"
           "%norm read mk : nat")[-1] == "ok %norm = 5"
run("r : nat -> nat -> type\nmk : {0 i j : nat} -> r (mul i j) i\n"
    "%check mk : r 0 0", "cannot infer implicit")
for expr, target in [("mul n 0", 1), ("mul n 3", 7), ("add 4 n", 3)]:
    run(f"t : nat -> type\na : (0 n : nat) -> t ({expr})\n%synth bad : t {target}",
        "unresolved")
run("t : nat -> type\na : {0 n : nat} -> t (mul 0 n)\n%check a : t 0", "cannot infer implicit")
run("t : nat -> type\na : {0 n m : nat} -> t (add n m)\n%check a : t 6", "cannot infer implicit")
run("t : nat -> type\na : {0 n : nat} -> t (mul n 0)\n%check a {37} : t 0")
for op in ["int_add", "int_mul", "sub"]:
    run(f"t : int -> type\na : {{0 i : int}} -> t ({op} i 3)\n%check a : t 12",
        "cannot infer implicit")
run("t : int -> type\na : {0 n : nat} -> t (int_add (of_nat n) 3)\n"
    "%check a : t 12", "cannot infer implicit")
# Inversion may expose a higher-order pattern, subject to the same
# scope and distinct-variable checks as a direct equation.
under = "t : nat -> type\nf : {0 h : nat -> nat} -> (0 j : nat) -> t (add (h j) 1)\n"
run(under + "%check f : (0 j : nat) -> t 5")
run(under.replace("nat -> nat}", "nat -> nat -> nat}").replace("h j", "h j j")
    + "%check f : (0 j : nat) -> t 5", "cannot infer implicit")
run("t : nat -> type\nf : {0 n : nat} -> (0 j : nat) -> t (add n 1)\n"
    "%check f : (0 j : nat) -> t (add j 1)", "younger binder")

# Reusing each subtree twice gives a small declaration graph. Omitting
# the other component's type argument must not unfold it into a tree.
shared = ("expr : type\ne0 : expr\nbin : expr -> expr -> expr\n"
          "proof : expr -> type\nproved : (0 e : expr) -> proof e\n"
          "token : type -> type\ndone : {0 a : type} -> token a\n" +
          "".join(f"e{i+1} = bin e{i} e{i}\n" for i in range(32)))
for term in ("done {nat}", "done"):
    run(shared + f"%check <proved e32, {term}> : proof e31 & token nat",
        "type mismatch", flags=("--steps", "100000"))

# Matching this same graph must still infer the source-visible alias.
assert run(shared + "alias : type = nat\nw : expr -> type -> type\n"
           "make : {0 t : type} -> w e32 t\nask : w e32 alias -> type\n"
           "found : ask make\n%query ask make",
           flags=("--proof",)) == ["%check found : (ask (make {alias}))"]

# These positive examples mirror the impredicative rules in formal/Core.lean.
core = """gamma : type = not ((0 a : type) -> not nat)
seven : gamma = counter nat 7
recover : gamma -o nat = c => unpack c (a n => n)
%norm recover seven : nat
missing : not ((0 a : type) -> a) = counter (lt 1 0) decide
identity : type = (0 a : type) -> a -o a
ident : identity = a x => x
%check ident identity : identity -o identity
"""
assert "ok %norm = 7" in run(core)

# Solver-only rules cannot add branches to LF predicates. Check both
# declaration orders, and keep search programs free to call typed goals.
sig = "pick : nat -> type\n"
fact = "small : pick 10\n"
query = "%query pick _"
assert run(sig + fact + query) == ["pick 10"]
assert run("%rule " + fact + query) == ["pick 10"]
assert run(sig + fact + query, flags=("--proof",)) == ["%check small : (pick 10)"]
run("%rule " + fact + query, "typed LF constructor", flags=("--proof",))
run("%rule " + fact + "%check small : nat", "unknown LF name small")
for flags in [(),("--proof",),("--draw",),("--air","16")]:
    run(sig + "%rule " + fact + query, "%rule cannot conclude LF name pick", flags=flags)
    run("%rule foo : void\n%query void", "%rule cannot conclude LF name void", flags=flags)
run("%rule " + fact + sig + query, "already has a search-only %rule")
run("%rule foo : 1 = 1 -> void", "cannot conclude LF name void")
run("%rule foo : lt 1 0", "cannot conclude LF name lt")
run("%rule foo : p\n%data p : type where\n  ctor : p", "already has a search-only %rule")
run("%rule foo : eq 0 0\n%use foundation", "already has a search-only %rule")
run("foo : void\n%check foo : void")
assert run(sig+fact+"%rule choose : pick N -> chosen N\n%query chosen _")==["chosen 10"]
run("map : type\n%query map [] 0 []", "undefined relation map")
assert run("map : type\nx : map\n%query map",flags=("--proof",))==["%check x : map"]

# First-order unification alone accepts 7 at abstract type A. Check
# the actual LF judgment before reporting even a search-only display.
abstract = "alpha : type\nx : alpha\nq : alpha -> type\nmake : (0 z : alpha) -> q z\n"
for flags in [(), ("--draw",), ("--bits","0"), ("--witness",)]:
    run(abstract + "%query q 7", "expected alpha, inferred nat", flags=flags)
run(abstract + "%query all q 7", "expected alpha, inferred nat")
run(abstract + "%query all q 7", "expected alpha, inferred nat", flags=("--draw",))
assert run(abstract+"%query q x")==["q x"]
wide=2**320+11
typed="p : nat -> type\nmake : (0 x : nat) -> p x\n"
assert run(typed+f"%query p ({wide}+1)\n%query p {wide}")==[f"p {wide+1}",f"p {wide}"]
assert run(typed+"%query p (1+2)",flags=("--proof",))==["%check (make 3) : (p 3)"]
# Subtraction in LF stays signed even when the resulting value is positive.
for flags in [(),("--proof",),("--draw",),("--draw-answers",)]:
    run(typed+"%query p (sub 4 2)","computed",flags=flags)

# The inferred telescope has a specified order, even if the first
# occurrence order disagrees. Lowercase binders can shadow a global.
relation="p : nat -> nat -> type\n"
run(relation+"r : {Y X} -> p X Y\n%check r {2} {3} : p 3 2")
run(relation+"r : {y} -> {x} -> p x y\n%check r {2} {3} : p 3 2")
run(relation+"n : nat\nr : {n} -> p n n\n%check r {2} : p 2 2")
run("id : {A} -> A -o A = x => x\n%check id 5 : nat")
run("id : {a} -> a -o a = x => x\n%check id 5 : nat")
run("r : {} -> nat", "expected a name")
run("r : {X X} -> X -o X", "duplicate inferred pi parameter")
run("r : {X} -> nat", "cannot infer type of X")
dependent="p : (0 a : type) -> a -> type\n"
run(dependent+"r : {X A} -> p A X", "order conflicts")
run(dependent+"r : {X} -> p A X\n%check r {nat} {2} : p nat 2")
run("%data l : type -> type where\n  empty : {a} -> l a\n%check empty : l nat")
assert run("%synth id : {a} -> a -o a", flags=("--proof",))[0].startswith("id = ")

lists = """%use lists
claim : list nat -> type
keep : claim [1,2]
"""
assert run(lists+"%query claim [1,_]", flags=("--proof",)) == ["%check keep : (claim [1, 2])"]
run(lists+"%check [1,2] : list nat")
run(lists+"%check [[1,2], []] : list (list nat)")
# A let body inherits the surrounding comma, even through a lambda
# or another let. The brackets still introduce ordinary list values.
run(lists+"%check [let x = 1 in let y = 2 in [x,y], []] : list (list nat)")
run(lists+"%check <let x = 1 in y => [x,y], [3]> : (nat ⊸ list nat) & list nat")
# The two names before => bind ordinary variables even when one
# shadows a class. The application in the list is an ordinary call.
run(lists+"%class action a where\n  step : a ⊸ a\n"
    "%check (action A => [action A]) : (nat ⊸ nat) ⊸ nat ⊸ list nat")
run(lists+"%check [1,nat] : list nat", "type mismatch")
run(lists+"%check [1|2] : list nat", "type mismatch")
run("nil : nat\n%use lists", "duplicate")
run("foo : nat = [1]", "require %use lists")
run(lists+"g : {0 Xs : list nat} -> claim Xs -> claim Xs = Xs h => h")
run(lists+"g : claim Xs -> claim Xs = h => h")
run(lists+"column : list nat -> list nat -> type\n%query column [] []", "undefined relation column")
assert run(lists+"column : list nat -> list nat -> type\nnever : column [1] [2]\n%query column [1] _",
           flags=("--proof",)) == ["%check never : (column [1] [2])"]

# Saturated scalar definitions can meet a numeral in either direction.
facts = "square : nat -> type\nnine : square 9\nsixteen : square 16\n"
for definition in ("double : nat -o nat = x => mul 2 x", "double = mul 2",
                   "double : nat -o nat = mul 2", "times = mul\ndouble = times 2"):
    file = facts + definition + "\neight = add 3 5\n"
    queries = "%query square (double eight)\n%query square (double (double 4))\n%query square (double 7)"
    for flags in ((), ("--no-jit",)):
        assert run(file + queries, flags=flags) == [
            "square (double 8)", "square (double (double 4))", "no_answer"]
        assert run(file + "%query square (double X)", flags=flags) == ["square (double 8)"]

# The term used for a shared parameter need not equal the one in a
# noninjective constructor index. The later field can pin either sign.
for arguments, query, result in [
    ("(f 2) (-2)", "(f X) X", "(f (-2)) (-2)"),
    ("(-2) (f 2)", "X (f X)", "(-2) (f (-2))"),
    ("16 (-2)", "(f (f X)) X", "(f (f (-2))) (-2)"),
]:
    prefix = "f : int -> int = x => int_mul x x\ngate : int -> int -> type\n"
    assert run(prefix + f"yes : gate {arguments}\n%query gate {query}") == ["gate " + result]

# Preserve each input's own domain through arithmetic and widening.
assert run("f = add 1\np : nat -> type\na : p 0\n%query p (f X)") == ["no_answer"]
assert run("f = int_add 1\np : int -> type\na : p 0\n%query p (f X)") == ["p (f (-1))"]
assert run("f : nat -> int = x => int_add 1 (of_nat x)\np : int -> type\n"
           "a : p 0\nb : p 3\n%query all p (f X)") == ["p (f 2)"]
assert run("p : nat -> type\nf = mul 2\na : p (f 8)\n"
           "%query p 16\n%query p (f X)\n%query p _") == ["p 16", "p (f 8)", "p (f 8)"]
assert run("p : nat -> type\nf : nat -o nat\na : p (f 8)\n"
           "%query p (f 8)\n%query p 16") == ["p (f 8)", "no_answer"]
assert run("p : int -> type\na : p (-6)\nf = sub 2\n%query p (f 8)") == ["p (f 8)"]

# One transparent type drives both search and the public arithmetic plan.
triangle=(examples/"pythagoras.no").read_text()
assert run(triangle,flags=("--proof",)) == ["%check decide : (triple 7 24 25)"]
assert run(triangle.replace("%query", "%query all")) == ["triple 7 24 25","triple 15 20 25"]
assert run(triangle.replace("_ _ 25", "15 _ 25"), flags=("--proof",)) == [
    "%check decide : (triple 15 20 25)"]
assert run(triangle.replace("_ _ 25", "24 7 25")) == ["no_answer"]
assert run(triangle.replace("_ _ 25", "7 24 26")) == ["no_answer"]
run(triangle.split("%query")[0]+"%check decide : triple 7 24 26", "wrong polarity")
shared = """same : nat -> nat -> type = x y =>
  not (ne (add (mul x x) (mul x x)) y)
%query same 6 _"""
assert run(shared,flags=("--proof",)) == ["%check decide : (same 6 72)"]
public=run(shared,flags=("--air","32"))
assert sum(line.startswith("mul ") for line in public)==1
assert sum(line.startswith("add ") for line in public)==1

# Even with a literal argument, a local helper must preserve the public
# multiplication gate that the direct expression produces.
literal = """small : nat -> type
small x = lt x 4 & lt (square 3) 10
  where
    square : nat -> nat
    square n = mul n n
%query small _"""
direct = "small : nat -> type = x => lt x 4 & lt (mul 3 3) 10\n%query small _"
plan = run(direct, flags=("--air", "32"))
assert any(line.startswith("mul ") for line in plan)
assert run(literal, flags=("--air", "32")) == plan

assert run("r : nat -> type = x => not (lt x 3) & not (lt 4 x)\n%query all r _") == ["r 3","r 4"]
assert run("r : nat -> type = x => not (lt x 4) & not (lt 3 x)\n%query r _") == ["no_answer"]

# Arithmetic premises use the same comparisons as a family body. Each
# premise takes one proof, even when it supplies several search constraints.
premises = """fact : nat -> type
here : fact 2
result : nat -> type
step : (0 i : nat, 0 j : nat) ->
  (not (lt i 1) & not (lt 3 i)) -> fact i ->
  (ne i 0 & not (ne j (mul i i))) -> result j
%query result _"""
assert run(premises,flags=("--proof",)) == ["%check (step 2 4 decide here decide) : (result 4)"]

def integer_term(n):
    return f"({n})" if n<0 else str(n)

signed_premises = """point : int -> nat -> type
sample : (0 x : int, 0 n : nat, 0 t : int) ->
  (not (lt x -2) & not (lt 2 x)) -> not (ne t x) ->
  not (ne (mul t t) n) -> point x n
%query all point _ _"""
assert sorted(run(signed_premises)) == sorted(
    f"point {integer_term(x)} {x*x}" for x in range(-2,3))
assert run("p : nat -> type\nbad : (0 n : nat) -> not (ne n -1) -> p n\n%query p _") == ["no_answer"]
# Compare the typed clause and the transparent family independently
# against the same finite truth table, including both boundary points.
for atom,truth in [("lt x y",lambda x,y:x<y),("ne x y",lambda x,y:x!=y)]:
    for negative in (False,True):
        condition=f"not ({atom})" if negative else atom
        body=("not (lt x -2) & not (lt 2 x) & not (lt y -2) & not (lt 2 y) & "+condition)
        args="\n%query all pair _ _"
        family=f"pair : int -> int -> type = x y => {body}"
        clause=f"pair : int -> int -> type\nok : (0 x : int, 0 y : int) -> ({body}) -> pair x y"
        expected=sorted(f"pair {integer_term(x)} {integer_term(y)}" for x,y in itertools.product(range(-2,3),repeat=2)
                        if truth(x,y)!=negative)
        for form in (family,clause):
            assert sorted(run(form+args))==expected,form
# Bounds, nested operations and explicit widening must resolve the same
# closed operands in constructor premises and transparent families.
for sort,low,cap in [("nat",0,3),("int",-3,0),("int",2**270,2**270+3)]:
    limits=f"lo : {sort} = {low}\nhi : {sort} = add {cap-1} 1\n"
    guards="not (lt x lo) & lt x hi & ne (add x 1) hi"
    family=f"p : {sort} -> type = x => {guards}"
    rule=f"p : {sort} -> type\na : (0 x : {sort}) -> ({guards}) -> p x"
    expected=sorted(f"p {integer_term(x)}" for x in range(low,cap-1))
    for declaration in (family,rule):
        assert sorted(run(limits+declaration+"\n%query all p _"))==expected
cast="hi : nat = 2\np : int -> type\nc : (0 x : int) -> lt -2 x -> lt x (of_nat hi) -> p x"
assert run(cast+"\n%query all p _")==["p (-1)","p 0","p 1"]

# The same closed calls can sit inside a checked family or a premise.
definitions = "twice = mul 2\nshift = sub 2\n"
guards = ("lt (twice 1) n & ne n (twice 2) & lt n (twice 3) & "
          "lt (shift 4) (of_nat n)")
for declaration in (f"p : nat -> type = n => {guards}",
                    f"p : nat -> type\nok : (0 n : nat) -> ({guards}) -o p n"):
    for flags in ((), ("--no-jit",)):
        assert sorted(run(definitions + declaration + "\n%query all p _", flags=flags)) == [
            "p 3", "p 5"]
assert run(definitions + "p : nat -> type\nok : p (twice (add 4 4))\n%query p 16") == ["p 16"]
assert run(definitions + "p : nat -> type\nknown : p 7\nc : nat\n"
           "stuck : lt (twice c) 4 -o p 1\n%query all p _") == ["p 7", "unresolved"]

# An opaque comparison cannot be decided just by unifying its operands.
# Failing to find evidence for q also gives no evidence for not q.
opaque = """q : type
unknown : nat
p : nat -> type
ok : p 1
missing : not q -> p 2
mixed : (lt 1 2 & q) -> p 3
stuck : not (ne unknown unknown) -> p 4
%query all p _"""
assert run(opaque) == ["p 1","unresolved"]
pred="small : nat -> type = x => lt x 2\nanother : small 0\nyes : type = lt 0 1\n"
for declaration in [
    "p : nat -> type\nuse : (0 x : nat) -> (small x & yes) -> p x",
    "p : nat -> type = x => small x & yes",
]:
    assert run(pred+declaration+"\n%query all p _")==["p 0","p 1","p 0"]
# A predicate with the same checked decision admits the earlier named
# proof as well as both decision answers. The pair above uses it on the left.
for body in ("x => small x", "small", "x => lt x 2"):
    declarations = pred + f"p : nat -> type = {body}\n"
    assert run(declarations + "%query all p _") == ["p 0", "p 0", "p 1"]
# A direct call admits both the checked comparison and the named proof.
assert run(pred+"p : type\na : small 0 -> p\n%query all p")==["p","p"]
short="window : nat -> nat -> type = n x => lt n x & lt x 4\np : nat -> type = window 1"
assert run(short+"\n%query all p _")==["p 2","p 3"]
partial="window : nat -> nat -> type = n x => lt n x & lt x 4\np : nat -> nat -> type = n => window n"
assert run(partial+"\n%query all p 1 _")==["p 1 2","p 1 3"]
perm_alias=("bound : nat -> type = x => lt 0 x & lt x 3\n"
            "arrange : nat -> nat -> type = x y => bound x & bound y & ne x y")
certificate = run(perm_alias, flags=("--jit-proof",))
assert any(re.fullmatch(r"\s*0 \w+ \w+ : nat\.", line) for line in certificate), certificate
assert run(perm_alias + "\n" + "\n".join(certificate))[-1] == "ok %check"
query=perm_alias+"\n%query all arrange _ _"
assert run(query)==run(query,flags=("--no-jit",))==["arrange 1 2","arrange 2 1"]
# Unfold a supplied function in a closed guard. An open function
# variable still requires a witness before the comparison can reduce.
function = "q : (nat -o nat) -> type = f => lt (f 1) 2\n"
guarded = "p : nat -> type\nuse : (q (x => x) & lt 0 1) -> p 1\n%query all p _"
assert run(function + guarded) == ["p 1"]
assert run(function.replace("(f 1) 2", "(f 1) 1") + guarded) == ["no_answer"]
unknown = "p : nat -> type\nuse : (0 f : nat -o nat) -> (q f & lt 0 1) -> p 1\n%query all p _"
assert run(function + unknown) == ["unresolved"]
alias="above : (0 n : nat) -> type = lt 1\np : nat -> type\n"
assert run(alias+"a : (0 lt : nat) -> (above lt & ne lt 3) -> p lt\n%query p 2")==["p 2"]
assert run(alias+"a : (0 lt : nat -> type) -> (lt 2 & above 2) -> p 1\n%query all p _")==["unresolved"]

# Grade zero suspends usage obligations throughout the argument, including
# newly bound variables. No occurrence there consumes a live resource.
erased = """%use foundation
copy : nat -o refine nat (y => nat) =
  x => pack nat (y => nat) x (add x x)
drop : nat -o refine nat (y => nat -o nat) =
  x => pack nat (y => nat -o nat) x (z => 0)
"""
run(erased)
run(erased.replace("z => 0", "z => add z z"))
run(erased.replace("z => 0", "z => void"), "expected nat, inferred type")
run(erased.replace("x (z => 0)", "0 (z => x)"), "unused at scope exit")
run(erased.replace("x (add x x)", "(add x x) x"), "unavailable at this occurrence")

assert run((examples / "linear.no").read_text())[-1] == "ok %check"
run("%check 4 : Nat", "unknown LF name Nat")
run("Nat : type", "constant names must start lowercase")
assert run("%check 4 : nat") == ["ok %check"]
run("%check (x => <x, x>) : nat -o nat & nat")
run("%check (x => <x, add 1 x>) : nat -o nat & nat")
run("%check (x => <x, 0>) : nat -o nat & nat", "inferred many")
run("%check (x => <0, x>) : nat -o nat & nat", "inferred many")
run("%check (x => <0, x>) : nat -> nat & nat")
run("%check (x => add (add 1 x) (add 1 x)) : nat -o nat", "inferred many")
run("%check (x => add x x) : nat -o nat", "unavailable at this occurrence")
# x is gone before the erased argument, but still has its original level.
run("use : nat -o (0 n : nat) -> nat\n%check (x y => add (use x x) y) : nat -o nat -o nat")
run("use : nat -o (0 n : nat) -> nat\n%check (x y => add (use x y) x) : nat -o nat -o nat", "unavailable at this occurrence")
run("%check (x y => <x, y>) : nat -o nat -o nat & nat", "different resources")
run("%check (x => 0) : nat -o nat", "inferred 0")
run("%check (x => x) : (0 x : nat) -> nat", "requires 0")
run("f : nat -> nat\n%check (x => f x) : nat -o nat", "inferred many")
run("f : (0 n : nat) -> nat\n%check (x => f x) : nat -o nat", "inferred 0")
run("f : (0 n : nat) -> nat\n%check (x => add x (f x)) : nat -o nat")
run("%check (x => x => x) : nat -o nat -o nat", "inferred 0")
run("%check (x y => <add x y, add y x>) : nat -o nat -o nat & nat")
run("%check (x y => <add x y, y>) : nat -o nat -o nat & nat", "inferred many")
run("alpha : type\n%check (n p => cut n p) : not alpha -o alpha -o void")
run("alpha : type\n%check (n p => cut p n) : not alpha -o alpha -o void")
run("alpha : type\nbeta : type\n%check (n p => cut n p) : not alpha -o beta -o void",
    "type mismatch")
run("%check (x => x) : not nat -o not (not (not nat))")
run("%check 3 : not nat", "type mismatch")
run("%check cut 0 0 : void", "type mismatch")
run("%check type : type", "type mismatch")
run("family : type -> type\n%check family nat : type")
run("bad : (type -> type) -> type", "type mismatch")
run("bad : type -o type", "quantity 0")
run("bad : (A : type) -> A -> A", "quantity 0")
run("bad : (1 A : type) -> A -o A", "quantity 0")
run("family : type -> type\nbad = family type", "type mismatch")
run("family : type -> type\nbad = family family", "type mismatch")
run("family : type -> type\nbad = family 3", "type mismatch")
run("f : nat\nf : nat", "duplicate")
run("f : nat = f", "unknown LF name")
run("n : 1", "expected LF type")
run("%check fst 1 : nat", "projection")
run("%check (x => x) : (2 x : nat) -> nat", "quantity")
run("alpha : type\n%check (x => x) : alpha -o alpha", "budget", flags=("--steps", "1"))
# A declaration ends at EOF or an aligned line. A virtual boundary
# cannot supply a missing arrow after a named binder.
run("x : nat")
run("x : (n : nat)\n  nat", "near line 2): expected '->'")
run("  x : nat\ny : nat", "line 2: declaration starts before the first column")
run("x : nat.", "unexpected explicit '.'")

# Widening preserves values and linear use. A signed result, even when
# positive, cannot silently inhabit nat. Compare normalization against
# Python's exact arithmetic and check the same equality as an LF index.
for a, b in [(3, 8), (8, 8), (2**260 + 3, 2**65 + 1)]:
    term = f"mul (sub {a} {b}) (add 1 -3)"
    value = (a - b) * -2
    assert run(f"at : int -> type\np : at ({term})\n%check p : at {value}\n"
               f"%norm {term} : int")[-1] == f"ok %norm = {value}"
run("shift : nat -o int -o int = n i => add n i\n%check decide : lt (shift 3 -4) 0")
run("twice : nat -o int = n => add n (sub n 1)", "unavailable")
run("%check decide : lt -2 -3", "wrong polarity")
run("%check sub 4 2 : nat", "expected nat, inferred int")
run("%check -1 : nat", "expected nat, inferred int")
# A generalized function learns its result type from its use. Enabling
# mixed arithmetic elsewhere cannot remove that expected type.
for prefix in ("", "unused : int\n"):
    run(prefix + "flat : nat -> type\ngeneral : (0 a : nat) -> flat (add (F a) 5)\n"
        "%check general {(x => x)} 3 : flat 8")
    run(prefix + "id : A -o A = x => x\ngeneral : (0 a : nat) -> not (ne (F a) (id (F a)))\n"
        "%check general {(x => x)} 3 : not (ne 3 3)")
run("general : (0 a : nat) -> lt (F a) (mul -2 (F a))\n"
    "%check general {(x => sub 0 x)} 3 : lt -3 6")
run("family : nat -> type\nx : family 41\n%check x : family (add 40 2)", "type mismatch")
wide = 2**256 - 1
run(f"family : nat -> type\nx : family {wide*wide}\n%check x : family (mul {wide} {wide})")
dependent = """
pred_r : nat -> nat -> type
first : nat -> nat -> nat = a b => a
transport : (0 n : nat, 0 m : nat) -> pred_r n m -o pred_r (first n m) m =
  n m h => h
"""
run(dependent)
run(dependent.replace("first n m", "first m n"), "type mismatch")
print("LF: usage, additive scopes, dependence, refutation, wide indices and rejection checks passed")

refute = (examples / "refute.no").read_text()
assert "ok %find bad = counter 10 decide" in run(refute)
run("%check decide : lt 5 5", "wrong polarity")
run("%check decide : not (lt 0 1)", "wrong polarity")
run("%check decide : not (lt 5 5)")
run("%check decide : not nat", "closed lt")
run("%check (x => decide) : (0 x : nat) -> lt x 5", "closed lt")
run("%check counter 9 decide : not ((i : nat) -> lt i 10)", "wrong polarity")
run("%check counter 10 decide : not ((i : nat) -> lt i 10)")
run("%check counter 9 decide : nat", "negated dependent product")
run("%check counter 9 0 : not (nat -o nat)", "type mismatch")
run("%check (x n => counter x n) : nat -o not nat -o not (nat -> nat)", "inferred many")
run("%check (x n => counter x n) : nat -o not nat -o not ((0 y : nat) -> nat)", "inferred 0")
run("%find bad through 9 : not ((i : nat) -> lt i 10)", "unresolved")
run("%find bad through 99 : not ((i : nat) -> lt i (add i 1))", "unresolved")
assert run("%find bad through 30 : not ((i : nat) -> lt (mul i i) 169)") == [
    "ok %find bad = counter 13 decide"]
run(f"%check decide : lt {wide} {wide+1}")
run(f"%check decide : not (lt {wide+1} {wide})")
print("Refutation: independent terms, checked search, scope, witness quantity and polarity passed")

law = (examples / "compiler.no").read_text()


def wrong_caller(old, new):
    caller = (examples / "caller.no").read_text()
    assert old in caller
    run(law, "type mismatch", caller=caller.replace(old, new, 1))


# A finite and an infinite caller agree up to the final stop request.
observers = """
inputs : env = i => add 20 i
tree = bin (var 1) (num 7)
other = bin (var 1) (bin (num 3) (num 4))
program = jit (seal tree)
one = tick zero
two = tick one
saved = push 28 empty
prior = snoc start 1
live : depth -o view = d => watch nat repeatRead inputs d 3 halt empty start program
finite : depth -o view = d => watch depth (readFor 3) inputs d two halt empty start program
%check watchOK tree nat repeatRead inputs two 3 halt empty start :
  eq view (live two) (pending (push 23 (push 23 saved)) (snoc (snoc prior 3) 3))
%check snd (divergenceOK tree nat repeatRead inputs 3 halt empty start)
  (repeatDiverges inputs 3 saved prior) :
  diverges nat repeatRead inputs 3 (observe inputs halt empty start program)
%check fst (separate one inputs 3 saved prior) one : eq view (live one) (finite one)
%check fst (separate two inputs 3 saved prior) zero : eq view (live two) (finite two)
%check snd (separate two inputs 3 saved prior) : eq view (live (tick two)) (finite (tick two)) -o void
resultAtStop = loaded two inputs 3 saved prior
%check settledStable depth (readFor 3) inputs (tick two) two (ready saved prior)
  resultAtStop (snd (readForOK two inputs 3 saved prior)) :
  eq view (finite (tick (tick two))) (settled resultAtStop)
%check probeFault nat repeatRead inputs two 3 prior :
  eq view (watch nat repeatRead inputs two 3 (add_op halt) empty start program)
  (settled (underflow prior))
callers : views (compile tree) (compile other) =
  fst (allViews (compile tree) (compile other))
  (preserves tree other (identical (denote tree) (reads tree)))
%check snd (allViews (compile tree) (compile other)) callers :
  equivalent (compile tree) (compile other)
"""
run(law + observers)
run(law + observers + "%check refl view (live (tick two)) : "
    "eq view (live (tick two)) (finite (tick two))", "type mismatch")
wrong_caller("runOne c (ready s h)", "runOne c (ready s (snoc h 0))")
run(law.replace("zero => stop", "zero => segment (load_op i halt) zero"), "type mismatch")
run(law.replace("=> segment (load_op i halt) i", "=> stop"), "type mismatch")
# A stalled and a delayed load agree at the first horizon. The two
# disjoint pulses must accumulate before the addition and suffix can run.
read_scenario = """
inputs : env = i => add 20 i
one = tick zero
two = tick one
tree = twoReads 1 3
suffix = load_op 5 halt
program = compile tree suffix
initial = ready (push 99 empty) start
onlyFirst : pulses = d h i => case h of
  start => supplied
  snoc t j => discardHistory t gate waiting
laterLoads : signal = h i => case h of
  start => waiting
  snoc past j => discardHistory past gate supplied
both : pulses = d => case d of
  zero => onlyFirst zero
  tick t => case t of
    zero => laterLoads
    tick u => unavailable
"""
loading = read_scenario + """
%check waitSecond onlyFirst inputs 1 3 suffix (push 99 empty)
  (d => refl gate supplied) (d => refl gate waiting) :
  stalls onlyFirst inputs program initial
%check fst (internalOK tree suffix onlyFirst inputs initial)
  (waitSecond onlyFirst inputs 1 3 suffix (push 99 empty)
  (d => refl gate supplied) (d => refl gate waiting)) :
  beforeReturn onlyFirst inputs tree suffix initial
prefix = pending (push 21 (push 99 empty)) (snoc start 1)
%check compilerAt tree (seen onlyFirst two) inputs suffix (settled initial) :
  eq view (survey onlyFirst inputs two program initial) prefix
%check refl view prefix : eq view (survey both inputs one program initial) prefix
finalState = ready (push 25 (push 44 (push 99 empty))) (snoc (snoc (snoc start 1) 3) 5)
%check settledCompiler tree suffix (seen both two) inputs (push 99 empty) start finalState
  (refl view (settled finalState)) :
  eq state (run inputs suffix (push 44 (push 99 empty)) (snoc (snoc start 1) 3)) finalState
%check surveyStable both inputs two program initial finalState (refl view (settled finalState)) :
  eq view (survey both inputs (tick two) program initial) (settled finalState)
%check inspectFault program unavailable inputs (snoc start 7) :
  eq view (survey onlyFirst inputs zero (add_op program) (ready empty (snoc start 7)))
  (settled (underflow (snoc start 7)))
"""
run(law + loading + """
%check refl view prefix : eq view (survey onlyFirst inputs two program initial)
  (pending (push 21 (push 99 empty)) (snoc start 3))
""", "type mismatch")
run(law + loading + "%check refl view prefix : eq view (survey both inputs two program initial) prefix",
    "type mismatch")
client_scenario = """
three = tick two
left = compile (num 7) halt
partial = pending (push 21 (push 7 (push 99 empty))) (snoc start 1)
# Distinct cursor values can wait independently. A later stop at
# cursor two cannot replace its already supplied segment.
wire : generator depth = pulse p => case p of
  zero => stop
  tick q => case q of
    zero => case pulse of
      zero => await
      tick t => segment (push_op 5 suffix) zero
    tick r => case pulse of
      zero => segment (load_op 1 halt) one
      tick t => stop
runClient : depth -> depth -> depth -> view = r t d =>
  dispatch depth wire both inputs r t d two left initial
fetched = ready (push 25 (push 5 (push 21 (push 7 (push 99 empty)))))
  (snoc (snoc start 1) 5)
"""
# Read availability and the number of caller requests can advance
# separately. A blocked command prevents both the addition and the
# following segment from running. The same execution can later resume.
combined = loading + client_scenario + """
steps : depth -> command depth = p => case p of
  zero => stop
  tick q => case q of
    zero => segment suffix zero
    tick r => segment (compile tree halt) one
middle = pending (push 44 (push 7 (push 99 empty))) (snoc (snoc start 1) 3)
done = ready (push 25 (push 44 (push 7 (push 99 empty)))) (snoc (snoc (snoc start 1) 3) 5)
%check streamOK (num 7) depth steps both inputs one three two halt initial :
  eq view (stream depth steps both inputs one three two left initial) partial
frozen : (0 d : depth) -> eq view (stream depth steps both inputs one (tick d) two left initial) partial =
  d => freeze depth steps (survey both inputs one) d one (compile tree halt)
  (ready (push 7 (push 99 empty)) start) (push 21 (push 7 (push 99 empty))) (snoc start 1)
  (refl view partial)
%check refl view middle : eq view (stream depth steps both inputs two one two left initial) middle
%check streamStable depth steps both inputs two three (nextSignals both two)
  three three (sameBudget three) two left initial done (refl view (settled done)) :
  eq view (stream depth steps both inputs three three two left initial) (settled done)
%check streamStable depth steps both inputs two two (sameSignals (seen both two))
  three (tick three) (nextBudget three) two left initial done (refl view (settled done)) :
  eq view (stream depth steps both inputs two (tick three) two left initial) (settled done)
%check waitingSegment depth steps onlyFirst inputs two one (compile tree halt) (push 7 (push 99 empty)) start
  (refl (command depth) (steps two))
  (waitSecond onlyFirst inputs 1 3 halt (push 7 (push 99 empty))
  (d => refl gate supplied) (d => refl gate waiting)) :
  unsettled depth steps onlyFirst inputs two left initial
%check external nat repeatRead both inputs 3 left initial
  (repeatDiverges inputs 3 (push 7 (push 99 empty)) start) :
  unsettled nat repeatRead both inputs 3 left initial
allReads : pulses = d => available
productive : (d : depth) ->
  eq view (stream nat repeatRead allReads inputs one d 3 left initial)
  (snapshot (loaded d inputs 3 (push 7 (push 99 empty)) start)) =
  d => trans view (stream nat repeatRead allReads inputs one d 3 left initial)
  (probe nat repeatRead inputs d 3 (machine inputs left initial))
  (snapshot (loaded d inputs 3 (push 7 (push 99 empty)) start))
  (sessionReady nat repeatRead inputs d 3 left initial)
  (repeatOK d inputs 3 (push 7 (push 99 empty)) start)
%check productive two :
  eq view (stream nat repeatRead allReads inputs one two 3 left initial)
  (pending (push 23 (push 23 (push 7 (push 99 empty)))) (snoc (snoc start 3) 3))
faulty : nat -> command nat = i => segment (load_op i (add_op halt)) 5
%check driveFault nat faulty (survey both inputs two) one 5 (snoc start 1) :
  eq view (stream nat faulty both inputs two two 1 halt (ready empty start))
  (settled (underflow (snoc start 1)))

frozenSecond : (1 d : depth) -> eq view (runClient one two (tick d)) partial =
  d => waitReply depth (poll depth wire one) one (survey both inputs two)
  (ready (push 21 (push 7 (push 99 empty))) (snoc start 1)) (refl (command depth) await) d
%check dispatchOK (num 7) depth wire both inputs two one three two halt initial :
  eq view (runClient two one three) (pending (push 5 (push 21 (push 7 (push 99 empty)))) (snoc start 1))
%check refl view (snapshot fetched) : eq view (runClient two two two) (snapshot fetched)
%check refl view (settled fetched) : eq view (runClient two two three) (settled fetched)
%check stableBounds depth wire both inputs two (tick three) two three three (tick three)
  (more one three (more zero two (fromZero two))) (nextBudget two) (nextBudget three)
  two left initial fetched (refl view (settled fetched)) :
  eq view (runClient (tick three) three (tick three)) (settled fetched)
%check dispatchReady depth steps inputs three two left initial :
  eq view (dispatch depth (i => steps) prompt inputs one one three two left initial)
  (probe depth steps inputs three two (machine inputs left initial))
%check refl view (settled (underflow start)) :
  eq view (dispatch depth wire both inputs zero zero three two (add_op halt) (ready empty start))
  (settled (underflow start))
again : generator nat = pulse i => case pulse of
  zero => repeatRead i
  tick t => stop
repeats : (i : nat, d : depth) ->
  eq (command nat) (poll nat again (tick d) i) (repeatRead i) =
  i d => keepReply nat again i one (tick d) (repeatRead i)
  decide (more zero d (fromZero d)) (refl (command nat) (repeatRead i))
%check refl view (pending (push 23 (push 23 empty)) (snoc (snoc start 3) 3)) :
  eq view (dispatch nat again prompt inputs two one two 3 halt (ready empty start))
  (pending (push 23 (push 23 empty)) (snoc (snoc start 3) 3))
"""
# A blocked command retains its request. Its issued segment spends
# that request even if the segment then waits for a load.
resumption = (examples / "resumption.no").read_text()
run(resumption + read_scenario + client_scenario + """
clientAt : depth -> depth -> depth -> checkpoint depth =
  r t d => beginAt depth wire both inputs r t d two left initial
continueAt = resumeAt depth wire both inputs
beforeCommand : checkpoint depth = atCaller zero two (push 7 (push 99 empty)) start
replyPoint : checkpoint depth = atCaller two one (push 21 (push 7 (push 99 empty))) (snoc start 1)
loadPoint : checkpoint depth =
  atLoad one zero 5 halt (push 5 (push 21 (push 7 (push 99 empty)))) (snoc start 1)
%check refl (checkpoint depth) beforeCommand : eq (checkpoint depth) (clientAt two two zero) beforeCommand
%check refl (checkpoint depth) replyPoint : eq (checkpoint depth) (clientAt one one three) replyPoint
%check refl (checkpoint depth) loadPoint : eq (checkpoint depth) (clientAt two one three) loadPoint
%check resumeBounds depth wire both inputs one two one one three three
  (nextBudget one) (sameBudget one) (sameBudget three) two left initial :
  eq (checkpoint depth) (continueAt two one zero replyPoint) loadPoint
%check refl (checkpoint depth) loadPoint : eq (checkpoint depth) (continueAt two one zero loadPoint) loadPoint
%check refl (checkpoint depth) (finished fetched) :
  eq (checkpoint depth) (continueAt two two zero loadPoint) (clientAt two two three)
%check resumeView depth wire both inputs two two one two three three
  (sameBudget two) (nextBudget one) (sameBudget three) two left initial :
  eq view (checkpointView depth (continueAt two two zero loadPoint)) (settled fetched)
moreCommands : (d : depth) ->
  eq (checkpoint depth) (continueAt two two d beforeCommand) (clientAt two two d) =
  d => resumeBounds depth wire both inputs two two two two zero d
  (sameBudget two) (sameBudget two) (fromZero d) two left initial
%check moreCommands three :
  eq (checkpoint depth) (continueAt two two three beforeCommand) (finished fetched)
%check replayAt depth wire both inputs two two zero two left initial :
  eq view (checkpointView depth beforeCommand) (pending (push 7 (push 99 empty)) start)
%check replayAt depth wire both inputs one one three two left initial :
  eq view (checkpointView depth replyPoint) partial
%check replayAt depth wire both inputs two one three two left initial :
  eq view (checkpointView depth loadPoint) (runClient two one three)
%check refl (checkpoint depth) (finished fetched) :
  eq (checkpoint depth) (continueAt three three one (finished fetched)) (finished fetched)
%check refl (checkpoint depth) (finished (underflow (snoc start 1))) :
  eq (checkpoint depth)
  (continueAt two two three (beginAt depth wire both inputs zero zero zero two
  (add_op suffix) (ready empty (snoc start 1))))
  (finished (underflow (snoc start 1)))
""")
run(law + combined)
run(law + combined + """
%check refl view partial : eq view (stream depth steps both inputs two three two left initial) partial
""", "type mismatch")
# Constant folding preserves every interrupted observation, so
# the lifted compiler can consume either representative.
run(law + """
tree = twoReads 1 3
numbered : env = i => add 20 i
first : pulses = d h i => case h of
  start => supplied
  snoc t j => discardHistory t gate waiting
%check checkedAt tree nat repeatRead first numbered (tick zero) (tick zero) 5 halt (ready empty start) :
  eq view (inspectTarget nat repeatRead first numbered (tick zero) (tick zero) 5 halt (ready empty start)
  (compileAt (classAt tree)))
  (pending (push 21 empty) (snoc start 1))
%check forgetOK tree :
  eq target (forgetTarget (compileAt (classAt tree))) (jit (seal tree))
constantFold : (0 n m : nat) -> readsAt (bin (num n) (num m)) (num (add n m)) =
  n m send rho time u => onState (v =>
  eq view (evaluateAt (seen send time) rho (bin (num n) (num m)) (settled v))
  (evaluateAt (seen send time) rho (num (add n m)) (settled v))) u
  <s h => refl view (settled (ready (push (add n m) s) h)),
  h => refl view (settled (underflow h))>
old = bin (num 3) (num 4)
new = num 7
compatible : streams (compile old) (compile new) = preservesAt old new (constantFold 3 4)
%check reflectsAt old new compatible : readsAt old new
%check terminal (compile old) (compile new) compatible numbered (load_op 2 halt) empty start :
  eq state (ready (push 22 (push 7 empty)) (snoc start 2)) (ready (push 22 (push 7 empty)) (snoc start 2))
%check sound expr readsAt old new (constantFold 3 4) : eq sourceAt (classAt old) (classAt new)
""")
# The pushed zero is visible before address 3 answers. The old
# observer receives the same value and the same successful read.
run(law + """
numbered : env = i => add 20 i
%check oldZero 3 : zeroLaw -o eq source (seal (plusZero 3)) (seal (var 3))
%check differentSources 3 : eq sourceAt (classAt (plusZero 3)) (classAt (var 3)) -o void
a = compileAt (classAt (plusZero 3))
b = compileAt (classAt (var 3))
sample0 : targetAt -o view = inspectTarget nat stopNow prompt numbered zero (tick zero) 0 halt (ready empty start)
%check refl view (pending (push 0 empty) start) : eq view (sample0 a) (pending (push 0 empty) start)
%check refl view (pending empty start) : eq view (sample0 b) (pending empty start)
%check refl state (ready (push 23 empty) (snoc start 3)) :
  eq state (observe numbered halt empty start (forgetTarget a))
  (observe numbered halt empty start (forgetTarget b))
""")
assert run(law + """
inputs : env = i => add 20 i
tree = bin (var 1) (var 3)
prior = snoc start 9
events = snoc (snoc prior 1) 3
later = load_op 5 halt
%check executeOK tree inputs later empty prior :
  eq state (observe inputs later empty prior (jit (seal tree)))
  (ready (push 25 (push 44 empty)) (snoc events 5))
%check faultAfter tree later inputs prior :
  eq state (run inputs (compile tree (add_op later)) empty prior) (underflow events)
twice = bin (var 1) (bin (num 7) (var 1))
%check executeOK twice inputs halt (push 99 empty) prior :
  eq state (observe inputs halt (push 99 empty) prior (jit (seal twice)))
  (ready (push 49 (push 99 empty)) (snoc (snoc prior 1) 1))
%norm observe inputs (add_op later) empty prior (jit (seal tree)) : state
""")[-1] == ("ok %norm = (caller::underflow "
             "((caller::snoc ((caller::snoc ((caller::snoc caller::start) 9)) 1)) 3))")
# Swapping reads can keep the numeric answer while changing the history.
reads = """
alias : env = i => 21
forward = bin (var 1) (var 3)
reverse = bin (var 3) (var 1)
%check refl nat 42 : eq nat (denote forward alias) (denote reverse alias)
%check (q => contradict (snd (swapReads 1 3) q (n => lt n 2) decide) decide) :
  equivalent (compile forward) (compile reverse) -o void
%check executeOK forward alias halt empty start :
  eq state (observe alias halt empty start (jit (seal forward)))
  (ready (push 42 empty) (snoc (snoc start 1) 3))
"""
run(law + reads)
run(law + reads.replace("(snoc start 1) 3", "(snoc start 3) 1"), "type mismatch")
assert run(law + """
tree = bin (bin (num 1) (num 2)) (num 3)
caller = push 99 empty
suffix = push_op 4 (add_op halt)
inputs : env = i => i
%check executeOK tree inputs suffix caller start :
  eq state (observe inputs suffix caller start (jit (seal tree))) (ready (push 10 caller) start)
%check executeOK tree inputs (add_op halt) caller start :
  eq state (observe inputs (add_op halt) caller start (jit (seal tree)))
  (ready (push 105 empty) start)
%check refl state (underflow start) :
  eq state (run inputs (add_op suffix) empty start) (underflow start)
%check reflects tree (num 6) (compilerOK tree) : same tree (num 6)
%check preserves (bin (num 20) (num 22)) (bin (num 22) (num 20)) (identical (constant 42) quiet) :
  equivalent (plus (lit 20) (lit 22)) (plus (lit 22) (lit 20))
%norm observe inputs suffix caller start (jit (seal tree)) : state
""")[-1] == "ok %norm = ((caller::ready ((caller::push 10) ((caller::push 99) caller::empty))) caller::start)"
wrong_caller("=> x (y (add_op k))", "=> y (x (add_op k))")
run(law.replace("(hy rho (add_op k)", "(hx rho (add_op k)"), "unavailable")
wrong_caller("x (y (add_op k))", "x (y k)")
wrong_caller("push (add m n) rest", "push (mul m n) rest")
wrong_caller("push (rho i) s", "push (rho 0) s")
wrong_caller("ready (push (rho i) s) (snoc h i)", "ready (push (rho i) s) h")
wrong_caller("=> y (x h)", "=> x (y h)")
wrong_caller("underflow h => underflow h", "underflow h => ready empty h")
run(law + "bad : correct (constant 43) quiet (lit 42) = literal 42", "type mismatch")
run(law + "leak = lift block equivalent code (c => c halt) (x y h => h (i => i) halt empty start)",
    "type mismatch")
source = (examples / "machine.no").read_text()
compiler = source.split("%query")[0]
# The suffix consumes one caller value and leaves the next intact.
run(compiler + """
%query commute (bin (num 2) (num 3)) (add_op (push_op 10 (add_op halt)))
  (push 7 (push 100 empty)) _ (push 22 (push 100 empty))
""", flags=("--proof",))
assert run(compiler + """
%query commute (num 5) (add_op halt) empty _ _
%query compiled (bin (num 20) (num 22)) (push_op 22 (push_op 20 (add_op halt))) 42
%query compiled (bin (num 20) (num 22)) _ 52
""") == ["no_answer"] * 3


def encode(tree):
    if len(tree) == 1:
        return f"(num {tree[0]})", tree[0]
    x, m = encode(tree[0])
    y, n = encode(tree[1])
    return f"(bin {x} {y})", m + n


# Pin only the tree and its independently calculated sum. Pass each
# complete answer, including the emitted code, to the separate producer.
rng = random.Random(2026)
trees = [[[wide], [wide]], [[0], [0]], [7]]
for size in range(2, 10):
    leaves = [[rng.randrange(1000)] for _ in range(size)]
    while len(leaves) > 1:
        j = rng.randrange(len(leaves) - 1)
        leaves[j:j+2] = [leaves[j:j+2]]
    trees.append(leaves[0])
goals = [f"%query compiled {expr} _ {m}" for expr, m in map(encode, trees)]
answers = run(compiler + "\n".join(goals))
assert len(answers) == len(trees)
queries = [f"%query compile ({answer}) _" for answer in answers]

producer = (examples / "certify.no").read_text()
cert_flags = ("--certify", examples / "compiler.no")


def certify(text, reject=None):
    return run(text, reject, flags=cert_flags)


checks = certify(producer)
assert len(checks) == 3
assert checks[0].endswith(": (compiled (bin (num 20) (num 22)) (push_op 20 (push_op 22 (add_op halt))) 42)")
assert run(law + "\n".join(checks))[-3:] == ["ok %check"] * 3
run(law + checks[0].replace(": (compiled (bin (num 20)", ": (compiled (bin (num 21)"), "type mismatch")
run(law + checks[0].replace(" 42)", " 52)"), "type mismatch")
run(law + checks[0].replace("push_op 20 (push_op 22", "push_op 22 (push_op 20"), "type mismatch")
certify(producer.replace("emit F (add_op K) Tail", "emit F K Tail"), "type mismatch")
certify(producer.replace("emit F (add_op K) Tail Y U -o emit E",
                         "emit E (add_op K) Tail Y U -o emit F"), "type mismatch")
certify(producer.replace("(sequence T U)", "(sequence U T)"), "type mismatch")
certify(producer.replace("(fetch I)", "(fetch 0)"), "type mismatch")
certify(producer.replace("(add M N)", "(mul M N)"), "type mismatch")
certify(producer.replace("%query compile", "%query all compile"), "single answer")
certify(producer + "%query compile (compiled (num 5) _ 6) _", "no ground")
certify("%rule invalid : test nat (-1)\n%query test _ _","expected nat, inferred int")
certify("%rule invalid : test nat [1]\n%query test _ _","ground LF")
run(producer,"budget", flags=(*cert_flags, "--steps", "1"))
assert certify("%rule neg : test (not (lt 3 1)) decide\n%query test _ _") == [
    "%check decide : (not (lt 3 1))"]

# An offer for the weaker claim can use the very same reversed pushes.
swapped, = certify("""
%rule swap : test (agrees (bin (num 20) (num 22)) (push_op 22 (push_op 20 (add_op halt))) 42)
  (offer (identical (constant 42) quiet)
  (finish (constant 42) quiet (lit 42) (literal 42)))
%query test _ _
""")
assert run(law + swapped)[-1] == "ok %check"

claims = certify(producer.split("%query compile")[0] + "\n".join(queries))
assert len(claims) == len(trees)
assert run(law + "\n".join(claims))[-len(trees):] == ["ok %check"] * len(trees)

# 64 literals and 63 additions put halt at depth 128 in the claim.
# The surrounding search call contributes no nodes to that LF term.
balanced = "(num 1)"
for _ in range(6):
    balanced = f"(bin {balanced} {balanced})"
deep = f"%query compile (compiled {balanced} _ _) _"
claim, = certify(producer.split("%query compile")[0] + deep)
assert run(law + claim)[-1] == "ok %check"
certify(producer + f"%query compile (compiled (bin {balanced} (num 1)) _ _) _",
        "certificate too deep")

# An open argument anywhere in the call still requires backtracking.
for args in ("X nat 1", "[1 | X] nat 1", "0 X 1", "0 nat X"):
    incomplete = f"%rule open : propose {args}\n"
    query = "%query propose _ _ _"
    certify(incomplete + query, "no ground certificate")
    assert certify(incomplete + "%rule done : propose 0 nat 2\n" + query) == ["%check 2 : nat"]
print(f"Compiler: {len(trees)} emitted blocks, caller stacks, ordered reads and underflow checked")
print("Relational proof terms: checked on emission, replayed and mutation-tested")
assert run("answer = add 40 2\n%check answer : nat") == ["ok answer", "ok %check"]
assert run("alpha = nat\nid : alpha -o alpha = x => x\n%check id 1 : alpha")[-1] == "ok %check"
assert run("sig : type\ndef : sig\nquery = def\n%check query : sig")[-1] == "ok %check"
run("bad = x => x", "expected pi type")
run("bad = type", "kind cannot")
run("bad : nat = type", "type mismatch")
assert run("alpha : type\nalpha = nat\n%check 1 : alpha")[-1] == "ok %check"
run("alpha : type\nx : alpha\nalpha = nat", "duplicate")
run("k : (nat -o nat) -o nat\nleak = k (x => 0)", "requires 1")
run("bad : nat = bad", "unknown LF")
run("bad : nat. next : nat", "unexpected explicit '.'")
assert run("%rule r : N = 22%5 -> rem N\n%query rem _") == ["rem 2"]
vectors = (examples / "vectors.no").read_text()
assert run(vectors)[-1] == "ok %check"
run(vectors + "%check matrix : vec 3 (vec 2 nat)", "type mismatch")
run(vectors + "%check matrix : vec 2 (vec 3 nat)", "type mismatch")
run(vectors + "%check matrix : vec 2 (vec 2 token)", "type mismatch")
run(vectors + "bad = cons 1 nat 0 (nil nat)", "type mismatch")
run(vectors + "bad = nil type", "type mismatch")
run(vectors + "bad = nil vec", "type mismatch")
run(vectors + "bad = nil 0", "type mismatch")
run(vectors + "bad = pair token 1 2", "type mismatch")
run(vectors + "bad : token -o two token = x => pair token x x", "inferred many")
run(vectors + "bad : token -o vec 0 token = x => nil token", "inferred 0")
run(vectors + "f : (0 a : type, 1 x : a) -> vec 1 a = a x => singleton a x")
run(vectors + "w : (0 n : nat) -> vec 0 (lt n 9) = n => nil (lt n 9)")
run(vectors + "b : (0 a : type) -> vec 0 (a & a) = a => nil (a & a)")
run(vectors + "bad : (0 a b : type) -> a -o vec 1 b = a b x => singleton a x", "type mismatch")
print("Polymorphic vectors: element types, nested indices, erased and linear binders passed")
implicit = (examples / "implicit.no").read_text()
assert run(implicit)[-1] == "ok %check"
run(implicit + "bad = nil", "cannot infer implicit")
run(implicit + "bad = nil {type}", "type mismatch")
run(implicit + "bad = mul {2} 3", "braced argument")
run(implicit + "bad = cons {3} 8 nil", "type mismatch")
run(implicit + "%check two : vec 1 nat", "type mismatch")
run(implicit + "bad = cons 8 (nil {token})", "type mismatch")
run(implicit + "unknown : {0 x : nat} -> nat\nbad = unknown", "cannot infer implicit")
# Braces affect only the arguments in that group. The first argument
# may be inferred, and the last remains in the scope of both indices.
run("""%use foundation
keep : {0 a : type}, x y : a, {1 h : eq a x y}. eq a x y = a x y h => h
%check keep : {0 a : type} -> (x y : a) -> {1 h : eq a x y} -> eq a x y
%check keep 2 2 {refl nat 2} : eq nat 2 2
%check keep {nat} 2 2 {refl nat 2} : eq nat 2 2""")
assert run("f : 1 n : nat, {x : nat}. nat = n x => add n (add x x)\n"
           "%norm f 2 {20} : nat")[-1] == "ok %norm = 42"
# A closed codomain lets the normalized type be read back literally.
printed, = run("%norm ({0 i : nat} -> (x : nat) -> {y : nat} -> nat) : type")
assert printed == "ok %norm = {0 _ : nat}, _ : nat, {_ : nat}. nat"
assert run(f"%norm ({printed.removeprefix('ok %norm = ')}) : type") == [printed]
run(implicit + "f : {1 x : nat}. nat = x => x\ngood = f {7}")
run(implicit + "f : {1 x : nat} -> nat = x => 1", "requires 1")
run(implicit + "f : {0 x : nat} -> nat = x => x", "requires 0")
# Implicit groups default to unrestricted. A name spelled w contributes
# its own parameter, including when it precedes another name.
assert run("dup : {w : nat} -> nat = w => add w w\n%norm dup {21} : nat")[-1] == "ok %norm = 42"
assert run("sum : {w x : nat} -> nat = w x => add w x\n%norm sum {19} {23} : nat")[-1] == "ok %norm = 42"
run("f : {0 i : nat, x : nat, 1 y : nat} -> nat = i x y => add y (add x x)")
run("bad : {w x : nat} -> nat = x => add x x", "type mismatch")

# Both spellings parse in tight syntax. Render the linear arrow
# canonically, then reparse the displayed type and replay the proof.
printed, = run("%norm ((nat -o nat)⊸nat⊸nat) : type")
assert printed == "ok %norm = ((nat ⊸ nat) ⊸ (nat ⊸ nat))"
assert run(f"%norm ({printed.removeprefix('ok %norm = ')}) : type") == [printed]
# Π and λ prefix the same binders. Inferred {x} keeps its own syntax.
run("id : Π1 x : nat. nat = λx => x\n%check id : nat ⊸ nat")
run("take : Π{0 a : type}, 1 x : a. a = λ a => λx => x\n%check take 2 : nat")
run("id : {x} -> x⊸x = y => y\n%check id {nat} 5 : nat")
linear = "a : type\n%synth use : (a -o a) -o a -o a"
compact = linear.replace(" -o ", "⊸")
graph = run(compact, flags=("--proof-graph",))
assert graph == run(linear, flags=("--proof-graph",))
with tempfile.TemporaryDirectory() as directory:
    proof = Path(directory) / "linear.dag"
    proof.write_text("\n".join(graph) + "\n")
    assert run(linear, flags=("--verify-proof", proof)) == ["verified 1 LF obligation"]
run(implicit + "f : {1 a : type} -> a -o a", "quantity 0")
run(implicit + "bad : token -o vec 2 token = x => cons x (cons x nil)", "inferred many")
run(implicit + "alias : {0 a : type} -> a -o vec 1 a = singleton")
run(implicit + "f : {0 a : type} -> a -o a = a x => x\nt = f 42\ns = f t")
run(implicit + "f : {0 a : type} -> a -o a = a x => x\nn = f (nil {nat})")
run(implicit + "v : (0 n : nat) -> vec n nat -o vec (add n 1) nat = n xs => cons 3 xs")
run(implicit + "pack : {0 a : type} -> (nat -o a) -o a\nbad = pack (x => (nil {vec x nat}))", "younger binder")
run(implicit + "p : nat -> type\nat : {0 x : nat} -> p x\n%check at : p 4")
run(implicit + "p : nat -> type\nat : {0 x : nat} -> p x\n%check at {3} : p 4", "type mismatch")
assert run("p : nat -> type\nat : {0 x : nat} -> p x\n%query p 4", flags=("--proof",)) == [
    "%check (at {4}) : (p 4)"]
general=(examples/"generalize.no").read_text()
assert "ok %norm = 42" in run(general)
run(general+"bad : (0 x y : tm) -> indexed x (K y)","younger binder")
run(general+"bad : (0 x : tm) -> of (F x) -o of (F 1)","type mismatch")
run(general+"bad : (0 x : tm) -> of (F x) -o of (F x x)","application expects a function")
run(general+"bad : (0 x : tm) -> P x -o P 42","type mismatch")
run(general+"%check applyAt {(x => derive x)} : (0 x : tm) -> indexed x (derive x)")
run(general+"twoArgs : (0 x : tm, 0 y : of x) -> P x y -o P x y = x y h => h")
run(general+"%check pass {(t => of t)} : (0 x : tm) -> of x -o of x")
run(general+"%check cons {nat} {0} 42 nil : vec 1 nat")
run(general+"%check id {nat} 42 : nat")
run(general+"%check cons {0} {nat} 42 nil : vec 1 nat","type mismatch")
run("id : A -o A = x => x\n%check id 7 : nat")
run("id : A -o A = x => x\n%check id 7 : nat\nid2 : A -o A = x => id x")
run("alpha : type\nid : alpha -o alpha = x => x\n%check id 7 : nat","type mismatch")
run("id : a -o a = x => x","unknown LF name a")
run("p : nat -> type\nh : p N = N","erased variable")
run("p : nat -> type\nh : p X -o X","expected LF type or kind")
run("p : nat -> type\nh : (0 N : nat) -> p N -> p N = n x => x")
run("eq : (0 a : type) -> a -> a -> type\nrefl : eq A X X\n%check refl {nat} {1} : eq nat 1 1")
run("%synth identity : A -o A\n%check identity 42 : nat")
print("Implicit arguments: expected types, nested indices, scope, quantities and proof replay passed")
# No term is supplied in this source. Replay the surface result as an
# ordinary definition, independently of the search directive.
transpose = (examples / "transpose.no").read_text()
library, goal = transpose.split("%synth transpose : ")
answer = run(transpose)[-1].split(" = ",1)[1]
assert "(replicate m nil)" in answer and "zipWith cons" in answer, answer
definition = library + "transpose : " + goal.strip() + " = " + answer + "\n"
run(definition + "%check transpose 2 3 nat : vec 2 (vec 3 nat) -o vec 3 (vec 2 nat)")
run(definition + "%check transpose 0 3 nat : vec 0 (vec 3 nat) -o vec 3 (vec 0 nat)")
run(definition + "%check transpose 2 3 nat : vec 2 (vec 3 nat) -o vec 2 (vec 3 nat)", "type mismatch")
run(definition.replace("replicate m nil", "replicate n nil"), "erased variable in live term")
run(definition.replace("replicate m nil", "replicate 3 nil"), "type mismatch")
assert run(transpose.replace("vec m (vec n a)","vec n (vec m a)"))[-1].endswith("x => x")
# At the old bound these controls must run to an inconclusive result.
# Deeper search can use all its fuel but must never publish a proof.
def missing_witness(src):
    run(src, "unresolved", flags=("--synth-depth", "4"))
    assert not run(src, ("unresolved", "LF step budget exhausted"), flags=("--proof",))

# Partial applications at the inner callback introduce more proof
# paths. Check the shallow failure and the full depth independently.
erased_width = transpose.replace(", m : nat,", ", 0 m : nat,")
run(erased_width, "unresolved", flags=("--synth-depth", "1"))
run(erased_width, "unresolved", flags=("--synth-depth", "4"))
for flags in [(), ("--synth-depth", "4")]:
    assert not run(erased_width, ("unresolved", "LF step budget exhausted"),
                   flags=("--proof", *flags))
width = transpose.replace(", m : nat,", ", 1 m : nat,")
run(width, "unresolved")
linear_width = width.replace("replicate : n : nat,", "replicate : 1 n : nat,")
linear_answer = run(linear_width)[-1].split(" = ", 1)[1]
# Both the original witness and the new selection must remain ordinary
# definitions at linear width. Their eta expansions can differ.
for body in (answer, linear_answer):
    run(linear_width.replace("%synth transpose", "transpose").rstrip() + " = " + body +
        "\n%check transpose 2 3 nat : vec 2 (vec 3 nat) -o vec 3 (vec 2 nat)")
run(library.split("replicate :")[0] + "%synth t : "+goal, "unresolved")
one_step = ("--synth-depth", "1")
# Isolate one indexed application with short premises. Further nested
# applications can exhaust the budget when an operation is removed.
one_answer = run(transpose, flags=one_step)[-1].split(" = ", 1)[1]
run(library + "transpose : " + goal.strip() + " = " + one_answer +
    "\n%check transpose 2 3 nat : vec 2 (vec 3 nat) -o vec 3 (vec 2 nat)")
for name in ("fold","replicate","zipWith","nil","cons"):
    before, rest = library.split(name + " :",1)
    lines = rest.splitlines(keepends=True)[1:]
    while lines and lines[0].startswith(" "):
        lines.pop(0)
    reduced = before + "".join(lines)
    missing = reduced+"%synth t : "+goal
    run(missing, "unresolved", flags=one_step)
    assert not run(missing, ("unresolved", "LF step budget exhausted"), flags=("--proof",))
renamed = transpose
for a,b in [("transpose","swap"),("fold","reduce"),("zipWith","combine"),
            ("replicate","copies"),("vec","block"),("nil","empty"),("cons","prepend")]:
    renamed=renamed.replace(a,b)
assert "combine prepend" in run(renamed)[-1]
run("alpha : type\n%synth id : alpha -o alpha\n%check id : alpha -o alpha")
run("alpha : type\n%synth both : alpha -o alpha & alpha")
run("alpha : type\nbeta : type\n%synth drop : alpha -o beta -> beta", "unresolved")
run("alpha : type\nbeta : type\n%synth weak : alpha -> beta -o beta")
print("Synthesis: indexed fold, renamed vocabulary, replay, rectangular shape and ablations passed")
# Independent interpretation of the returned surface term. Only applications,
# minimal lambda syntax and the following interpretations are in scope here.
def interpret_suggestion(source):
    tokens = source.replace("(", " ( ").replace(")", " ) ").split()[::-1]

    def read():
        t = tokens.pop()
        if t == "(":
            v = read()
            assert tokens.pop() == ")"
        else:
            names=[t]
            for word in reversed(tokens):
                if word in ["(",")","=>"]:
                    break
                names.append(word)
            if len(tokens)>=len(names) and tokens[-len(names)]=="=>":
                del tokens[-len(names):]
                body=read()
                for name in reversed(names):
                    body=("lambda",name,body)
                return body
            v = t
        while tokens and tokens[-1] != ")":
            arg = tokens.pop()
            if arg == "(":
                arg = read()
                assert tokens.pop() == ")"
            v = ("apply", v, arg)
        return v

    def apply(t, scope):
        if isinstance(t, str):
            return scope[t]
        kind, a, b = t
        if kind == "lambda":
            return lambda x: apply(b, {**scope, a: x})
        return apply(a, scope)(apply(b, scope))

    def fold(xs):
        def result(p, base, step):
            ys = base
            for i, x in enumerate(reversed(xs)):
                ys = step(i)(x)(ys)
                assert len(ys) == p(i+1)[0]
            return ys
        return lambda p: lambda z: lambda f: result(p, z, f)

    tree = read()
    assert not tokens
    return apply(tree, {
        "nil": (),
        "cons": lambda h: lambda t: (h,) + t,
        "vec": lambda n: lambda a: (n,a),
        "replicate": lambda n: lambda v: (v,) * n,
        "zipWith": lambda f: lambda xs: lambda ys: tuple(f(x)(y) for x,y in zip(xs,ys,strict=True)),
        "fold": fold,
    })


candidate = interpret_suggestion(answer)
for n in range(8):
    for m in range(8):
        board = tuple(tuple((r,c) for c in range(m)) for r in range(n))
        expected = tuple(tuple((r,c) for r in range(n)) for c in range(m))
        assert candidate(n)(m)(tuple)(board) == expected
print("Transpose model: interpreted the returned term on 64 shapes including empty axes")
patterns=(examples / "patterns.no").read_text()
assert "ok flipped" in run(patterns)
run(patterns.replace("two (x y => join y x)", "two join"),"type mismatch")
run(patterns+"%check both : (0 x y : tm) -> of (join x y)")
run(patterns+"%check flipped : two (u v => join v u)")
run(patterns+"%check both : (0 x y : tm) -> of (join y x)","type mismatch")
run(patterns+"%check swap (x y => both y x) : two join")
run(patterns.replace("of (f y x)", "of (f x x)"),"cannot infer implicit")
run(patterns.replace("of (f y x)", "of (f y (join x y))"),"cannot infer implicit")
unary = """
capture : {0 f : tm -> tm} ->
  ((0 x y : tm) -> of (f x)) -o of (lam (x => x))
"""
run(patterns+unary+"bad = capture (x y => both x y)", "younger binder")
run(patterns+unary+"good = capture (x y => both x x)")
run(patterns+unary.replace("{0 f : tm -> tm}", "{1 f : tm -o tm}")+
    "bad = capture (x y => both x x)", "inferred many")
run(patterns+"""
wrap : (0 t : tm) -> of (lam (x => join t x))
abstract : {0 f : tm -> tm} -> ((0 x : tm) -> of (f x)) -o of (lam (x => x))
ex = abstract (x => wrap x)
""")
run(patterns+"""
picked : {0 f : tm -> tm} -> ((0 x : tm) -> of (f x)) -o of (lam (x => x))
outer : (0 t : tm) -> of (lam (x => x)) =
  t => picked (x => both t x)
""")
deferred=(examples/"deferred.no").read_text()
run(deferred)
run(deferred.replace("of (g x y)", "of (g y x)"))
run(deferred.replace("(0 z : tm. of z -o of (f z)) -o family h", "family h")
    .replace("(z r => r)",""),"cannot infer implicit")
# Resolve g such that the right-hand side would capture y in f x.
capture=deferred.split("wider :")[0]+"""
bad : {0 f : tm -> tm} -> {0 g : tm -> tm -> tm} ->
  ((0 x y : tm) -> of (f x) -o of (g x y)) -o
  ((0 x y : tm) -> of y -o of (g x y)) -o tm
escape = bad (x y p => p) (x y p => p)
"""
run(capture,"younger binder")
run(capture.replace("of y -o","of x -o"))
linear_g = deferred.replace("0 g : tm -> tm -> tm", "1 g : tm -o tm -o tm")
assert linear_g != deferred
run(linear_g,"inferred 0")
# In both variants only y survives the first equation. The composite
# argument in the second equation is outside the pattern fragment until
# pruning discards that position. Permuting the other spine preserves y.
prune = """tm : type
of : tm -> type
join : tm -o tm -o tm
two : (tm -> tm -> tm) -> type
infer : {0 f g : tm -> tm -> tm} ->
  ((0 x y z : tm) -> of (f x y) -o of (g y z)) -o
  ((0 t : tm) -> of t -o of (f (join t t) t)) -o two g
ex = infer (x y z h => h) (t h => h)
%check ex : two (u v => u)
"""
run(prune)
same = prune.replace("f g :", "f :").replace("g y z", "f z y").replace(
    "two g", "two f").replace("u v => u", "u v => v")
run(same)
run(prune.replace("g y z", "g z y").replace("u v => u", "u v => v"))
run(prune.replace("{0 f g", "{1 f g").replace("tm -> tm -> tm", "tm -o tm -o tm"), "inferred 0")
run("""tm : type
of : tm -> type
join : tm -o tm -o tm
base : tm
infer : {0 f : tm -> tm} -> {0 g : tm -> tm -> tm} ->
  ((0 x y : tm) -> of (f x) -o of (join x (g x y))) -o
  ((0 t : tm) -> of t -o of (g t (join t t))) -o of (f base)
ex = infer (x y h => h) (t h => h)
%check ex : of (join base base)
""")
run("""tm : type
of : tm -> type
join : tm -o tm -o tm
infer : {0 f : tm -> tm} ->
  ((0 x : tm) -> of (f x) -o of (join (f x) x)) -o tm
ex = infer (x h => h)
""","occurs check")
# A nested lambda keeps its own argument and the shared outer one.
under = """tm : type
of : tm -> type
join : tm -o tm -o tm
base : tm
wrap : (tm -> tm) -> tm
infer : {0 f : tm -> tm} -> {0 g : tm -> tm -> tm -> tm} ->
  ((0 x y : tm) -> of (f x) -o of (wrap (z => g y z x))) -o
  ((0 s t : tm) -> of (join t s) -o of (g base s t)) -o of (f base)
ex = infer (x y h => h) (s t h => h)
%check ex : of (wrap (a => join base a))
"""
run(under)
run(under.replace("join t s", "join s t"), "type mismatch")
run(under.replace("g y z x", "g y z y"), "cannot infer implicit")
# An in-scope non-pattern can survive abstraction unchanged. Its sibling
# determines the head later, without decomposing the application.
run("""tm : type
of : tm -> type
base : tm
pack : (tm -> tm) -> tm -> tm
infer : {0 f g : tm -> tm} ->
  ((0 x : tm) -> of (f x) -o of (pack g (g base))) -o
  (of (f base) -o of (pack (z => z) base)) -o of (g base)
ex = infer (x h => h) (h => h)
%check ex : of base
""")
# A redex in an inferred type stays well scoped inside an open cut.
run("""tm : type
of : tm -> type
proof : (0 f : tm -> tm, 0 x : tm) -> of (f x)
refute : (0 x : tm) -> not (of x)
ok : (0 x : tm) -> void = x => cut (proof (z => z) x) (refute x)
""")
run("bad = (x => x) 0", "lambda requires")
print("HOAS patterns: abstracted identity, permutations, outer capture, scope and usage checks passed")
hypo=(examples/"hypothetical.no").read_text()
proofs=run(hypo)
body=next(s for s in proofs if s.startswith("ok %synth typedId")).split(" = ",1)[1]
assert body.startswith("intro (") and " => " in body,body
base=hypo.split("%synth typedId")[0]
run(base + "test : of (lam (x => x)) = "+body)
run(base + "%synth nested : of (lam (x => lam (y => y)))","unresolved")
# If the typing assumption is unrestricted, the unused outer one can be dropped.
loose=base.replace("of x -o", "of x ->")
run(loose + "%synth nested : of (lam (x => lam (y => y)))")
route=proofs[-1].split(" = ",1)[1]
assert "pair (" in route
run(hypo.split("%synth routed")[0]+"routed : (alpha -o gamma) -o (beta -o delta) -o beta -o alpha -o epsilon = "+route)
run(hypo.replace("beta -o alpha -o epsilon", "beta -o epsilon"),"unresolved")
run(hypo.replace("gamma -o delta -o epsilon", "gamma -> delta -o epsilon"),"unresolved")
run("alpha : type\nbeta : type\ngamma : type\ndelta : type\n%synth compose : (gamma -o delta) -o (beta -o gamma) -o (alpha -o beta) -o alpha -o delta")
run("alpha : type\nk : alpha -o alpha\n%synth impossible : alpha", "unresolved")
# The first B proof uses A, which must be saved for the second argument.
choice = "alpha : type\nbeta : type\ngamma : type\nepsilon : type\nf : alpha -o beta\ng : gamma -o beta\n"
assert "pair (g x)" in run(choice+"pair : beta -o alpha -o epsilon\n%synth t : gamma -o alpha -o epsilon")[-1]
assert "<g x, x>" in run(choice+"pair : (beta & gamma) -o alpha -o epsilon\n%synth t : gamma -o alpha -o epsilon")[-1]
atoms = [f"alpha{i}" for i in range(9)]
wide = "".join(f"{a} : type\n" for a in atoms)+"epsilon : type\ncombine : "+" -o ".join(atoms)+" -o epsilon\n"
run(wide+"%synth t : "+" -o ".join(atoms[::2]+atoms[1::2])+" -o epsilon")
dep=(examples/"dependent.no").read_text()
assert run(dep)[-1].endswith("build n p q")
run(dep.replace("pred_q n.","pred_q 0."),"unresolved")
run(dep.replace("1 n : nat, 1 p", "0 n : nat, 1 p"),"unresolved")
run(dep.replace("pred_p n -o pred_q n", "pred_p n -> pred_q n"),"unresolved")
run(dep.replace("1 n : nat","0 n : nat"))
run(dep.replace("1 n : nat","n : nat"))
run(dep.replace("pred_p n -o pred_q n -o pred_r n", "pred_p n -o pred_q n -o pred_r (add n 1)").replace("pred_q n. pred_r n", "pred_q n. pred_r (add n 1)"))
# The result fixes n before the tail proof is chosen. This consumes no
# decoder bits. The synthesized term still has to spend each input once.
vectors = ("vec : nat -> type -> type\nnil : (0 a : type) -> vec 0 a\n"
           "cons : (0 n : nat, 0 a : type) -> a -o vec n a -o vec (add n 1) a\n")
single = vectors + "%synth singleton : (0 a : type) -> a -o vec 1 a"
proof = run(single, flags=("--proof",))
assert proof == run(single, flags=("--proof", "--bits", "-"))
assert "cons 0" in proof[0]
run(single.replace("vec 1 a", "vec 2 a"), "unresolved")
run(single.replace("a -o vec 1 a", "a -o a -o vec 2 a"))
run("p : nat -> type\nmake : (1 i : nat) -> p (add 1 i)\n"
    "%synth bad : nat -o p 4", "unresolved")
alternatives = ("p : nat -> type\nshift : (0 n : nat) -> p (add 2 n)\n"
                "scale : (0 n : nat) -> p (mul n 2)\n%synth hit : p 8")
answers = run(alternatives, flags=("--bit-depth", "1"))
assert sorted(row.split("hit = ")[1] for row in answers) == ["scale 4", "shift 6"]
# Indexed elimination has one forced branch. Its short premise must
# elaborate to the same graph with or without an address, including
# widening after application and projection through an additive pair.
for required, available in (("int", "(a -o nat) -o a"), ("void", "void"),
                            ("int", "(b & (a -o nat)) -o a")):
    claim = ("idx : type\na : type\nb : type\ntoken : idx -> type\nresult : idx -> type\n"
             f"elim : {{0 n : idx}} -> token n -o (0 p : idx -> type) -> {required} -o p n\n"
             f"%synth go : (0 n : idx) -> token n -o {available} -o result n")
    graph = run(claim, flags=("--proof-graph", "--synth-depth", "0"))
    assert run(claim, flags=("--proof-graph", "--synth-depth", "0", "--bits", "-")) == graph
    reached = run(claim, flags=("--bit-depth", "6"))
    graphs = [run(claim, flags=("--proof-graph", "--range", "--bits", line.split()[0]))
              for line in reached if "go = " in line]
    assert graph in graphs
    assert run(claim, flags=("--proof-graph",)) in graphs

# A left-over choice of erased argument has identical resources in
# both branches, but only one choice makes the rest of the type work.
exists=(examples/"choose.no").read_text()
assert run(exists)[-1].endswith("mk b pb qb")
run(exists.replace("pb : pred_p b", "pa : pred_p a"),"unresolved")
# A motive can depend on its argument and on erased outer parameters.
# The direct family and its reindexing leave identical resources.
package = (examples/"fold-package.no").read_text()
# A constant motive can use an index from the goal. A later check
# can require either the original dependent motive or this new proof.
ty = package.split("%synth suspend : ")[1].strip()
with tempfile.TemporaryDirectory() as d:
    cert = Path(d) / "package.proof"
    motives = ["a i x g result run => run (n => a (i n)) x g",
               "a i x g result run => run (n => a (i 1)) (g x) (z => z)"]
    for body, other in itertools.permutations(motives):
        required = package + (f"\naccepted : (0 f : ({ty})) -> type\n"
                              f"keeper : accepted ({body})\n%check keeper : accepted suspend")
        cert.write_text(f"suspend = {other}\n")
        run(required, "type mismatch", flags=("--verify-proof", cert))
        cert.write_text(f"suspend = {body}\n")
        expected = run(required, flags=("--compile-proof", cert))
        # Extra arithmetic choices split the index intervals, so the
        # two motives can need different numbers of address bits.
        for mode in [(), ("--bit-depth", "10")]:
            cert.write_text("\n".join(run(required, flags=("--proof", *mode))) + "\n")
            assert run(required, flags=("--verify-proof", cert)) == ["verified 1 LF obligation"]
        # In the shallow tree recover the exact written graph, even
        # if search can also supply a convertible expanded step.
        depth = ("--synth-depth", "2")
        paths = run(required, flags=(*depth, "--bit-depth", "8"))
        assert expected in [run(required, flags=(*depth, "--range", "--bits", row.split()[0],
                                                 "--proof-graph"))
                            for row in paths if ") suspend = " in row]
digits = (examples/"fold-algebra.no").read_text()
assert run(digits)[-1] == "ok %norm = 42"
assert run(digits.replace("observed :", "loop : algebra -> algebra\nobserved :"))[-1] == "ok %norm = 42"
run(digits.split("%synth")[0]+"%check decide : observed <zero, append>",
    "wrong polarity")
# Both arms may spend the same linear resource once. Sequential use or
# a pair that consumes a different resource in each arm is invalid.
offers = ("resource : type\nval : type\nl : resource -o val\nr : resource -o val\n"
          "accept : val & val -> type\ngood : (0 x : resource) -> accept <l x, r x>\n"
          "done : type\nuse : (1 p : val & val) -> accept p -o done\n"
          "%synth build : resource -o done")
assert run(offers, flags=("--proof",)) == run(offers, flags=("--proof","--bit-depth","3"))
run(offers.replace("(1 p", "(p"), "unresolved")
run(offers.replace("accept p -o done", "accept p -o resource -o done"), "unresolved")
run("a : type\nb : type\nok : a & b -> type\nyes : (0 p : a & b) -> ok p\n"
    "done : type\nuse : (1 p : a & b) -> ok p -o done\n%synth bad : a -o b -o done",
    "unresolved")
# Erasure reaches the whole lambda, including a fresh linear binder.
# The outer input must still be available for the final live premise.
capture = ("a : type\nb : type\nok : (a -o b) -> type\ndone : type\n"
           "yes : (0 y : b) -> ok (x => y)\n"
           "use : (0 f : a -o b) -> ok f -o b -o done\n%synth capture : b -o done")
run(capture)
for grade in ("", "1 "):
    run(capture.replace("(0 f", f"({grade}f"), "unresolved")
# A nested application inherits erasure. An unused linear binder in its
# argument is legal here, while a live use of that function is invalid.
run("a : type\nb : type\nbox : type\nmake : (a -o b) -o box\npred : box -> type\n"
    "given : (0 y : b) -> pred (make (x => y))\nout : type\n"
    "go : (0 t : box) -> pred t -o b -o out\n%synth capture : b -o out")
# Counterexamples require a separate refutation for the constructed pair.
deny = "a : type\nb : type\nx : a\ny : b\np : a & b -> type\n"
claim = "%synth reject : not ((t : a & b) -> p t)"
run(deny + "denied : not (p <x,y>)\n" + claim)
run(deny + claim, "unresolved")
# A result which fixes the argument requires no choice of presentation.
fixed = ("a : type\nid : a -o a\nout : (a -o a) -> type\n"
         "make : (0 f : a -o a) -> out f\n%synth pick : out (y => y)")
assert run(fixed, flags=("--proof","--bits","-")) == run(fixed, flags=("--proof",))
# A witness can be a whole elimination spine. The unused box and all
# eight packings leave the same residual. Only one index admits evidence.
for args in itertools.product(("a", "b"), repeat=3):
    witness = "wrap (pack " + " ".join(args) + ")"
    packed = ("source : type\nmiddle : type\nbox : type\na : source\nb : source\n"
              "pack : source -o source -o source -o middle\nwrap : middle -o box\n"
              "unused : box\npred : box -> type\nresult : type\n"
              f"pb : pred ({witness})\nmk : (0 x : box) -> pred x -o result\n"
              "%synth build : result")
    proof = run(packed, flags=("--proof",))
    assert f"mk ({witness}) pb" in proof[0]
    leaf, = run(packed, flags=("--bit-depth","4"))
    assert proof == run(packed, flags=("--proof","--bits",leaf.split()[0]))
# Inside a witness, the result fixes the linear input. Each choice of
# erased index then determines the type of the final argument.
run("source : type\nindex : type\na : index\nb : index\ntag : index -> type\n"
    "ta : tag a\ntb : tag b\nbox : source -> type\n"
    "wrap : (1 y : source, 0 i : index) -> tag i -o box y\n"
    "pred : (0 y : source) -> box y -> type\nresult : source -> type\n"
    "mk : (0 z : source, 1 x : box z) -> pred z x -o result z\n"
    "%synth build : (1 v : source) -> pred v (wrap v b tb) -o result v")
# This witness has depth three but 8,000 leaves. Finishing one child
# must release its native stack frames before the next child starts.
wide = "s : type\na : s\nb : type\nc : type\nd : type\n"
for head, dom, cod in [("f","s","b"), ("g","b","c"), ("h","c","d")]:
    wide += head + " : " + (dom + " -> ")*20 + cod + "\n"
run(wide + "pred : d -> type\ngive : (0 x : d) -> pred x\nresult : type\n"
    "mk : (0 x : d) -> pred x -o result\n%synth build : result",
    flags=("--steps","5000000"))
# Erasure preserves the entire offer and its argument. Linear use spends
# both, and an unrestricted witness cannot capture either.
offer = ("source : type\nbox : type\noffer : type = (source -o box) & source\n"
         "pred : box -> type\nresult : type\n"
         "mk : (1 x : box) -> pred x -o result\n"
         "%synth build : (1 p : offer, 1 a : source) -> pred (fst (p) a) -o result")
run(offer)
shared = offer.replace("pred x -o result", "pred x -o offer -o source -o result")
run(shared, "unresolved")
run(shared.replace("(1 x", "(0 x"))
run(shared.replace("(1 x", "(x"), "unresolved")
run("box : type\nloop : box -o box\npred : box -> type\nresult : type\n"
    "mk : (0 x : box) -> pred x -o result\n%synth build : result", "unresolved")
run("source : type\nbox : type\nwrap : source -o box\na : source\n"
    "pred : box -> type\nref : not (pred (wrap a))\n"
    "%synth bad : not ((x : box) -> pred x)")
# Move a local under another binder in a later argument type.
for witness in ("x", "(f x)"):
    run("alpha : type\nf : alpha -o alpha\npred_p : alpha -> alpha -> type\nepsilon : type\n"
        "go : (1 x : alpha) -> ((0 y : alpha) -> pred_p x y) -o epsilon\n"
        f"%synth go2 : (1 x : alpha) -> ((0 z : alpha) -> pred_p {witness} z) -o epsilon")
swap=(examples/"swap.no").read_text()
assert run(swap)[-1].endswith("<snd (x), fst (x)>")
run("alpha : type\nbeta : type\ngamma : type\n%synth project : alpha & (beta & gamma) -o gamma")
run("alpha : type\nbeta : type\ngamma : type\nuse : alpha -o beta -o gamma\n%synth bad : alpha & beta -o gamma","unresolved")
run("alpha : type\nbeta : type\ngamma : type\n%synth call : ((alpha -o beta) & gamma) -o alpha -o beta")
print("Backward chaining: hypothetical introduction, recursive proofs and exact resource splits passed")
tensor=(examples/"tensor.no").read_text()
res=run(tensor)
assert "ok %norm = 42" in res and "ok %norm = ((observe 10) decide)" in res
assert any("exchange = " in line and "unpack" in line and "counter" in line for line in res)
run(tensor+"bad : tensor_type nat nat -o nat = p => unpack p (x y => x)","unused at scope exit")
run(tensor+"bad : tensor_type nat nat -o nat = p => unpack p (x y => add x (add y x))","unavailable at this occurrence")
run(tensor+"bad : tensor_type nat nat -o nat = p => unpack p (x y => add (fold p) (add x y))","unavailable at this occurrence")
run(tensor+"bad : not small -o nat = p => unpack p (n evidence => n)","unused at scope exit")
run(tensor+"wrong : not small -o nat = p => unpack p (n h => observe 3 h)","type mismatch")
run(tensor+"bad : nat -o nat = x => unpack x add","negated")
run(tensor+"ok : tensor_type nat nat -o nat -o nat = p n => unpack p (x y => add (add x y) n)")
erased="hide : type = not ((0 n : nat) -> not nat)\n"
run(erased+"bad : hide -o nat = p => unpack p (n x => add n x)","erased variable")
run(erased+"read : hide -o nat = p => unpack p (n x => x)")
run(tensor+"%norm (p => unpack p add) : tensor_type nat nat -o nat")
# Eliminating evidence into type would project a type out of an impredicative
# existential. That encodes type : type and proves LT 1 0 by Hurkens's paradox.
run("gamma : type = not ((0 a : type) -> not nat)\n"
    "el : (0 c : gamma) -> type = c => unpack c (a n => a)","expected an object type")
run("family : (0 s : nat + nat) -> type = s => cases s (x => nat) (x => void)","expected an object type")
evidence=(examples/"evidence.no").read_text()
answers=run(evidence)
for name,form in [("reject","inl"),("apart","counter"),("exclude","cut"),("merge","cases"),("large","counter (fifteen) (decide)")]:
    assert any(line.startswith("ok %synth "+name+" = ") and form in line for line in answers)
run("alpha : type\n%synth nope : not alpha","unresolved")
run("alpha : type\nbeta : type\n%synth no : alpha -o not beta -o not (alpha -> beta)","unresolved")
run("alpha : type\nbeta : type\n%synth nope : alpha -o not beta -o void","unresolved")
run("alpha : type\nbeta : type\n%synth swap : alpha + beta -o beta + alpha")
run("alpha : type\nbeta : type\n%synth consume : (alpha -o beta) -o (alpha + alpha) -o beta")
run("alpha : type\nbeta : type\n%synth no : alpha + beta -o alpha","unresolved")
run("%synth true : lt 4 7\n%synth false : not (ne 7 7)")
run("%synth no : not (lt 4 7)","unresolved")
missing_witness(evidence.replace("fifteen = 15","fifteen = 5"))
contra=(examples/"contra.no").read_text()
dual=run(contra)
assert "ok %contra reject = negative => inl (negative)" in dual
assert "ok %contra counterexample = negative => counter (fixed) (negative)" in dual
run(contra.replace("first by n => inl n","first by n => inr n"),"cut equation")
run(contra+"opaque : alpha -o beta\n%contra nope = opaque","closed transparent")
run(contra+"many : alpha -> alpha = x => x\n%contra nope = many","linear input")
run("family : (1 x : nat) -> type = x => nat\n%contra bad = family", "inferred kind")
run(contra+"%contra wrong = lookup by p t n => counter 0 n", "type mismatch")
# Direct conversion must still hold after substituting a stuck case for
# the offer. The index in the challenge refers to the entire original case.
choice = "chooseTables : tables + tables -o tables = d => cases d (x => x) (y => y)"
for lhs, rhs in [
    ("cut (pick (chooseTables d)) n", "cut (chooseTables d) (rejectPick (chooseTables d) n)"),
    ("cut n (pick (chooseTables d))", "cut (rejectPick (chooseTables d) n) (chooseTables d)"),
]:
    forms = run(contra + choice + f"""
law : (0 d : tables + tables, 0 n : not (at (snd (chooseTables d))),
  0 p : void -> type) -> p ({lhs}) -o p ({rhs}) = d n p h => h
%norm (d n => {lhs}) : (1 d : tables + tables) -> not (at (snd (chooseTables d))) -o void
%norm (d n => {rhs}) : (1 d : tables + tables) -> not (at (snd (chooseTables d))) -o void
""")
    assert forms[-1] == forms[-2], forms
# A parameter moves beneath the fresh branch binder and must remain free.
run("both : (leftEvidence : nat) -> (nat -o nat) -o nat & nat = "
    "leftEvidence f => <f leftEvidence, f leftEvidence>\n%contra dual = both")
run(contra+"bad : alpha -o beta + beta = x => inl x","type mismatch")
run(contra+"bad : alpha -o alpha = x => inr x","expected an additive sum")
run(contra+"%check (x => x) : not (alpha + beta) -o (not alpha & not beta)")
run(contra+"%check (x => x) : not (alpha & beta) -o (not alpha + not beta)")
run(contra+"%check (s => cut s (inl fixed)) : (not alpha & not beta) -o void")
run(contra+"%check (s => cut s (inr fixed)) : (not alpha & not beta) -o void", "type mismatch")
run(contra+"%check (s => cases s (x => x) (x => x)) : alpha + alpha -o alpha")
run(contra+"%check (s => cases s (x => fixed) (x => x)) : alpha + alpha -o alpha", "inferred 0")
run(contra+"bind : alpha -o alpha -o alpha\nok : alpha -o alpha + alpha -o alpha = a s => cases s (x => bind a x) (y => bind y a)")
run(contra+"bind : alpha -o alpha -o alpha\nbad : alpha -o alpha + alpha -o alpha = a s => cases s (x => bind a x) (y => y)", "inferred many")
run(contra+"injected : alpha + beta = inl fixed\npick : alpha + beta -o alpha = s => cases s (x => x) (y => fixed)","inferred 0")
run(implicit + contra)
run(contra+"%contra rejectAgain = first\n%check rejectAgain : not alpha -o not alpha + not alpha")
print("Contraposition: both additive directions, nested projections, fixed arguments, and bad cut rejected")
digit=(examples/"refinement.no").read_text()
assert run(digit)[-1]=="ok again"
for n in (0,10,2**300):
    run(digit.replace("digit_ok 7 decide", f"digit_ok {n} decide"),"wrong polarity")
run(digit + "bad : digit -o digit_ok 7 = d => d (digit_ok 7) (x h => h)","erased variable in live term")
run(digit + "bad : digit -o nat = d => d nat (x h => add x x)","inferred many")
run(digit + "bad : digit -o nat = d => d nat (x h => 0)","inferred 0")
run(digit + "%check refl nat 8 : eq nat (readDigit seven) 8", "type mismatch")
run("value : type\n%use foundation", "duplicate LF")
run("%use foundation\n%use foundation\n%check refl nat 77 : eq nat 77 77")
run("%use other", "unknown library 'other'")
reflect=(examples/"reflection.no").read_text()
assert run(reflect)[-1]=="ok %check"
run(reflect.replace("num 22","num 23"),"type mismatch")
run(reflect + "bad = lift expr same expr (e => e) (x y h => h)", "type mismatch")
# Counts of literals can distinguish 20+22 from 42. The supplied evidence
# certifies agreement of evaluation, not agreement of the counts.
size = "size : expr -o nat = e => e nat (n => add 1 (mul n 0)) add\n"
run(reflect + size + "%check refl nat 2 : eq nat (size example) 2\n%check refl nat 1 : eq nat (size (num 42)) 1")
run(reflect + size + "bad = lift expr same nat size (x y h => h)", "type mismatch")
run(reflect + "bad : behavior -o expr = q => q", "type mismatch")
run(reflect + "bad : eq nat 3 4 = refl nat 3", "type mismatch")
run(reflect + "%check sym nat 5 5 (refl nat 5) : eq nat 5 5")
print("Foundation: refinements, quotient lifting, reflection and invalid observers passed")
assert "ok executeOK" in run(reflect)
bad=reflect.replace("k (add a b)", "k (mul a b)")
# Stop at the addition lemma. Reject incorrect code before any JIT run.
run(bad.split("# Induction is available")[0],"type mismatch")
run(reflect.replace("builtNum 22","builtNum 21"),"type mismatch")
run(reflect + "leak : target -o code = c => c", "type mismatch")
run(reflect + "bad = pack expr built example (builtNum 42)", "type mismatch")
run(reflect + """
many = sum example (sum (num 1) example)
w = builtSum example (sum (num 1) example) builtExample
  (builtSum (num 1) example (builtNum 1) builtExample)
%check refl nat 85 : eq nat (executeProgram (pack expr built many w)) 85
%check compilerOK many w nat (n => mul n 3) :
  eq nat (compile many nat (n => mul n 3)) 255
""")
wide=2**350+1
run(reflect + f"""large = sum (num {wide}) (num 8)
evidence = builtSum (num {wide}) (num 8) (builtNum {wide}) (builtNum 8)
%check refl nat {wide+8} : eq nat (executeProgram (pack expr built large evidence)) {wide+8}""")
print("Compiler: checked induction, quotient lift, arbitrary continuation, wrong instruction and wide execution")
levels=(examples/"levels.no").read_text()
assert [s[11:] for s in run(levels) if s.startswith("ok %norm = ")] == [
    "(_ => (_ => #1))", "(_ => (_ => (#1 #0)))",
    "(_ => (_ => ((add #1) #0)))", "0 _ : nat. ((lt #0) 8)", "420"]
# Every position across skew-tree boundaries. Reference substitution is
# checked independently by %norm, even when the context has shadowing.
for depth in (1,2,3,4,7,8,15,16,31,32):
    names=[f"x{i}" for i in range(depth)]
    prefix="%norm ("+" ".join(names)+" => "
    suffix=") : "+"nat -> "*depth+"nat"
    result=run("\n".join(prefix+x+suffix for x in names))
    assert result==["ok %norm = "+"(_ => "*depth+f"#{i}"+")"*depth
                    for i in reversed(range(depth))]
assert run("%norm (x x => x) : nat -> nat -> nat")[-1].endswith("#0))")
run("%norm (x => add x x) : nat -o nat", "unavailable at this occurrence")
# A neutral eliminator that unfolds beneath another eliminator needs its
# result type on readback. The same unannotated source remains invalid.
run("f : type = nat -o nat\nchoose : f + f -o f = d => cases d (x => x) (x => x)\n"
    "%norm (d x => choose d x) : (f + f) -o nat -o nat")
run("pkg : type = not ((0 i : nat) -> not (nat & nat))\n"
    "out : pkg -o nat & nat = q => unpack q (i n => n)\n%norm (q => snd (out q)) : pkg -o nat")
# A generated eliminator computes without a defining equation. Missing
# that computation cannot refute a source whose evidence already checks.
colors = """%data color : type where
  red : color
  blue : color
motive : (0 x : color) -> type = x => color
methods : color & color = <blue,red>
gate : color -> color -> type
"""
for fact, query in [("blue red", "X (color_ind motive X methods)"),
                    ("X (color_ind motive X methods)", "blue red")]:
    goal = "gate " + query.replace("X", "blue")
    source = colors + f"ok : gate {fact}\n%query gate {query}"
    with tempfile.TemporaryDirectory() as d:
        cert = Path(d) / "answer"
        cert.write_text(f"%check ok : {goal}")
        assert run(source, flags=("--verify-proof", cert)) == ["verified 1 LF obligation"]
    assert run(source) == [goal]
    assert run(source, flags=("--bits", "-")) == [f"- [0/1, 1/1) {goal}"]

# A premise can determine the subject after its use. Undo the failed
# red branch before reducing the application at blue.
late = colors.split("gate :")[0] + """
swap : color -> color = x => color_ind motive x methods
pin : color -> type
r : pin red
b : pin blue
test : color -> type
yes : test red
ask : color -> type
"""
for call in ("swap X", "color_ind motive X methods"):
    for body in (f"test ({call}) -> pin X", f"pin X -> test ({call})"):
        program = late + f"join : {body} -> ask X\n%query all ask _"
        assert run(program) == run(program, flags=("--no-jit",)) == ["ask blue"]
assert run(late + "%query test (swap X)") == ["test (swap blue)"]
assert run(late + "join : pin X -> ask (swap X)\n%query all ask _") == [
    "ask (swap red)", "ask (swap blue)"]

# A delayed case can reveal a wire, a rigid context or another case
# before every input closes. Keep the selected caller and paid path.
select_color = late + """paint : color -> color -> color = x y => case x of
  red => blue
  blue => y
"""
for body in ("test (paint X Y) -> pin X", "pin X -> test (paint X Y)"):
    program = select_color + f"join : {body} -> ask Y\n%query ask _"
    direct = program.replace("test (paint X Y)", "test (swap X) -> test Y")
    assert run(program) == run(program, flags=("--no-jit",)) == ["ask red"]
    for bit, result in (("0", "no_answer"), ("1", "ask red")):
        mode = ("--bits", bit)
        expected = f"{bit} [{bit}/2, {int(bit)+1}/2) {result}"
        assert run(program, flags=mode) == run(direct, flags=mode) == [expected]
    with tempfile.TemporaryDirectory() as d:
        cert = Path(d) / "answer"
        for flag in ("--proof", "--proof-graph"):
            cert.write_text("\n".join(run(program, flags=("--bits", "1", flag))) + "\n")
            assert run(program, flags=("--verify-proof", cert)) == ["verified 1 LF obligation"]

for expr in ("swap (paint blue X)", "paint (swap red) (swap (paint blue X))"):
    assert run(select_color + f"%query all test ({expr})") == [f"test ({expr.replace('X', 'blue')})"]
inner = select_color.replace("blue => y", "blue => swap y")
assert run(inner + "%query all test (paint blue X)") == ["test (paint blue blue)"]
# A neutral opponent must not force constructor selection. It can
# itself be the witness for the wire returned by the other side.
neutral = select_color.replace("yes : test red", "u : color")
assert run(neutral + "ok : test (swap u)\n%query test (paint blue X)") == [
    "test (paint blue (swap u))"]
opposite = neutral + "ok : test (paint blue X)\n%query test (swap u)"
assert run(opposite) == ["test (swap u)"]
with tempfile.TemporaryDirectory() as d:
    cert = Path(d) / "answer"
    cert.write_text("\n".join(run(opposite, flags=("--proof-graph",))) + "\n")
    assert run(opposite, flags=("--verify-proof", cert)) == ["verified 1 LF obligation"]
assert run(inner.replace("yes : test red", "u : color\nyes : test (swap u)") +
           "%query test (paint blue X)") == ["unresolved"]

# The repeated field fails after a tentative binding. The blue
# branch must recover the original unbound wire.
rollback = late.replace("yes : test red", "pair : color -> color -> color\nyes : test (pair red blue)") + """
paint : color -> color -> color = x y => case x of
  red => pair y y
  blue => pair y blue
join : test (paint X Y) -> pin X -> ask Y
%query all ask _"""
assert run(rollback) == run(rollback, flags=("--no-jit",)) == ["ask red"]
assert run(rollback, flags=("--draw",)) == run(rollback, flags=("--draw", "--cold"))

payload = late + """%data box : type where
  pack : color -> box
peek : box -> color = x => case x of
  pack y => y
%query test (peek (pack X))"""
assert run(payload) == ["test (peek (pack red))"]

hidden = late.replace("yes : test red", "wrap : {0 y : color} -> color\nyes : test (wrap {red})") + """
show : color -> {0 y : color} -> color = x y => case x of
  red => red
  blue => wrap {y}
"""
for args in ("blue", "blue {_}", "blue {X}"):
    assert run(hidden + f"%query test (show {args})") == ["test (show blue {red})"]

# A selected handler may first apply a nested operator under a rigid
# constructor. An unrelated declaration using that operator at full
# arity must not affect the answer or the paid constructor address.
wrapped = colors.split("gate :")[0] + """
swap : color -> color = x => color_ind motive x methods
%data switch : type where
  off : switch
  on : switch
%data bundle : type where
  wrap : color -> color -> bundle
test : bundle -> type
yes : test (wrap red red)
"""
for domain, binder, op, arg, known in (
        ("", "", "swap x", "", "swap X"),
        ("(color -> color) -> ", "f ", "f x", "swap ", "swap X"),
        ("(color -o (color & color) -o color) -> ", "f ", "f x methods",
         "(color_case {color}) ", "color_case {color} X methods")):
    make = wrapped + f"""make : switch -> {domain}color -> color -> bundle = z {binder}x y => case z of
  off => wrap ({op}) y
  on => wrap y ({op})
"""
    query = f"%query test (make off {arg}X Y)"
    answer = f"test (make off {arg}blue red)"
    extra = f"see : color -> type\nknown : see ({known})\n"
    for flags, expected in [((), answer), (("--no-jit",), answer),
                            (("--bits", "0"), "0 [0/2, 1/2) no_answer"),
                            (("--bits", "1"), f"1 [1/2, 2/2) {answer}")]:
        assert run(make + query, flags=flags) == run(make + extra + query, flags=flags) == [expected]
    assert run(make + query, flags=("--draw",)) == run(make + query, flags=("--draw", "--cold"))

# The same selected constructor must fit the case and every other field.
shade = """%data shade : nat -> type where
  red : shade 0
  blue : shade 1
methods : nat & nat = <1,1>
"""
select = "(shade_case {nat} {I} X methods)"
for sort, item, value in [("shade 1", "X", "blue"), ("list (shade 1)", "[X]", "[blue]")]:
    query = f"%use lists\n{shade}gate : {sort} -> nat -> type\nok : gate {item} 1\n%query all gate {item} {select}"
    assert run(query) == [f"gate {value} (shade_case {{nat}} {{1}} blue methods)"]
    assert run(query.replace("{I}", "{0}")) == ["no_answer"]
two = shade + "gate : nat -> nat -> type\nok : gate 1 1\n"
assert run(two + "%query all gate (shade_case {nat} {0} X methods) (shade_case {nat} {1} X methods)") == ["no_answer"]
nested = """idx : type
z : idx
s : idx -> idx
one : idx = s z
%data key : idx -> type where
  k1 : key one
  k2 : key (s (s z))
  k3 : key z
methods : nat & (nat & nat) = <1,<1,1>>
read : (0 i : idx) -> key (s i) -> nat = i x => key_case {nat} {s i} x methods
gate : nat -> type
ok : gate 1
%query all gate (read I X)"""
assert run(nested) == ["gate (read z k1)", "gate (read (s z) k2)"]
# A stuck opponent can match an opaque inhabitant.
neutral = shade + "u : shade 1\ngate : nat -> type\nok : gate (shade_case {nat} {1} u methods)\n"
assert run(neutral + "%query gate (shade_case {nat} {1} X methods)") == ["unresolved"]

# Shared syntax retains its sort at each dependent occurrence.
mixed = """%data key : (0 a b : type) -> a -> b -> type where
  left : key nat int 1 (of_nat 1)
  right : key int nat (of_nat 1) 1
methods : nat & nat = <7,7>
gate : nat -> type
ok : gate 7
"""
for expression in ("1", "add 1 0", "add Y 1"):
    call = f"gate (key_case {{nat}} {{T}} {{U}} {{{expression}}} {{{expression}}} X methods)"
    assert run(mixed + "%query all " + call) == [
        "gate (key_case {nat} {nat} {int} {1} {1} left methods)",
        "gate (key_case {nat} {int} {nat} {1} {1} right methods)"]
    source = mixed + "%query " + call
    for bit in ("0", "1"):
        with tempfile.TemporaryDirectory() as d:
            cert = Path(d) / "answer"
            graph = run(source, flags=("--bits", bit, "--proof-graph"))
            cert.write_text("\n".join(graph) + "\n")
            assert run(source, flags=("--verify-proof", cert)) == ["verified 1 LF obligation"]

# An applied natural can widen only after the type index is known.
typed = "id : nat -> nat = z => z\n" + mixed
goal = "gate (key_case {nat} {T} {U} {id 1} {id 1} X methods)"
both = ["gate (key_case {nat} {nat} {int} {id 1} {id 1} left methods)",
        "gate (key_case {nat} {int} {nat} {id 1} {id 1} right methods)"]
for flags in [(), ("--no-jit",)]:
    assert run(typed + "%query all " + goal, flags=flags) == both
for bit, expected in enumerate(both):
    mode = ("--bits", str(bit))
    source = typed + "%query " + goal
    assert run(source, flags=mode) == [f"{bit} [{bit}/2, {bit+1}/2) {expected}"]
    with tempfile.TemporaryDirectory() as d:
        cert = Path(d) / "answer"
        cert.write_text("\n".join(run(source, flags=(*mode, "--proof-graph"))) + "\n")
        assert run(source, flags=("--verify-proof", cert)) == ["verified 1 LF obligation"]

# The same natural argument can be learned from the selected index.
open_goal = goal.replace("id 1", "id Y")
assert run(typed + "%query all " + open_goal) == both
assert run(typed + "%query all " + open_goal, flags=("--draw",)) == run(
    typed + "%query all " + open_goal, flags=("--draw", "--cold"))

# A supplied motive without the subject and handlers is still data.
case_prefix = colors.split("gate :")[0] + "gate : (color -o (color & color) -o color) -> type\n"
partial = case_prefix + "ok : gate (color_case {color})\n%query gate (color_case {color})"
assert run(partial) == ["gate (color_case {color})"]
assert run(partial, flags=("--proof",)) == ["%check ok : (gate (color_case {color}))"]
named_case = partial.replace("ok : gate (color_case {color})",
                             "prefix : color -o (color & color) -o color = color_case {color}\nok : gate prefix")
assert run(named_case) == run(partial)
# Equal outputs of a saturated eliminator need not imply equal inputs.
constant = colors.replace("<blue,red>", "<red,red>") + (
    "ok : gate (color_case {color} red methods) blue\n%query gate (color_case {color} X methods) X")
assert run(constant) == ["gate (color_case {color} blue methods) blue"]

# Comparison of a higher-order argument or a case tree can resume once
# its inputs close. Keep the original application in the checked claim.
data = colors.split("motive :")[0] + """
id : color -> color = x => x
act : (color -> color) -> color -> color = f x => f x
swap : color -> color = x => case x of
  red => blue
  blue => red
gate : color -> type
"""
for term in ("act id red", "swap blue", "swap (swap red)"):
    goal = f"gate ({term})"
    source = data + f"yes : gate red\n%query {goal}"
    assert run(source) == [goal]
    assert run(data + f"yes : {goal}\n%query gate red") == ["gate red"]
    assert run(data + f"no : gate blue\n%query {goal}") == ["no_answer"]
    with tempfile.TemporaryDirectory() as d:
        cert = Path(d) / "evidence"
        for mode in ("--proof", "--proof-graph"):
            cert.write_text("\n".join(run(source, flags=(mode,))) + "\n")
            assert run(source, flags=("--verify-proof", cert)) == ["verified 1 LF obligation"]
# A branch can expose a definition that has no precomputed comparison.
nested = data + """box : color -> color
paint : color -> color = x => case x of
  red => box (swap red)
  blue => box (swap blue)
yes : gate (box red)
%query gate (paint blue)"""
assert run(nested) == ["gate (paint blue)"]
# Rebuild list parameters and signed payloads at the expected domain.
listed = """%use lists
color : type
red : color
blue : color
emit : {0 a : type} -> a -o list a -o color
read : list color -> color = x => case x of
  nil => red
  cons h t => emit h t
gate : color -> type
yes : gate (emit blue [red])
"""
for row in ("[blue, red]", "(cons {color} blue (cons {color} red (nil {color})))"):
    goal = f"gate (read {row})"
    assert run(listed + f"%query {goal}") == [goal]
assert run(listed + "%query gate (read [])") == ["no_answer"]
for value in (0, 7, 2**326+9, -(2**342+1)):
    token = str(value) if value >= 0 else f"({value})"
    signed = f"""%data packet : type where
  pack : int -> packet
read : packet -> int = x => case x of
  pack n => n
gate : int -> int -> type
yes : gate {token} {token}
%query gate X (read (pack X))"""
    assert run(signed) == [f"gate {token} (read (pack {token}))"]

# Reducing the data eliminator projects the originally checked handlers.
run("%data b : type where\n  off : b\n  on : b\np : type = nat & nat\n"
    "%norm (d => b_case {nat} on (cases d (x => x) (y => y))) : (p + p) -o nat")
run("p : type = nat & nat\n%norm (d => snd (cases d (x => x) (x => x))) : (p+p) -o nat",
    "requires an expected type")
assert run(reflect+"%norm executeProgram checkedExample : nat")[-1]=="ok %norm = 42"
assert run(contra+"%norm (x n => cut (swap x) n) : alpha & beta -o not (beta & alpha) -o void")[-1].count("cut #2")==2
assert run(contra+"%norm (x n => cut x (counterexample n)) : (alpha -o beta) -o not beta -o void")[-1].endswith("cut (#1 fixed) #0))")

# Read both orientations back at the same type and compare to substitution.
# The witness is linear here. A projected refutation also exercises quotation
# when a cut would otherwise start with an injection.
projected = """
offer : type = (nat -o nat) & nat
concrete : offer = <y => add 1 y, 0>
choose : offer + offer -o offer = d => cases d (x => x) (y => y)
challenge : nat -o not nat -o not offer = x n => inl (counter x n)
"""
for args, t, n, ty in [
    ("t x m", "t", "(fst m)", "offer -o nat -o (not nat & not nat) -o void"),
    ("d x n", "(choose d)", "n", "(offer + offer) -o nat -o not nat -o void"),
    ("x n", "concrete", "n", "nat -o not nat -o void"),
]:
    f, g = f"(fst {t} x)", f"(challenge x {n})"
    cuts = [(f,n), (t,g), (n,f), (g,t)]
    forms = run(projected + "\n".join(
        f"%norm ({args} => cut {a} {b}) : {ty}" for a,b in cuts))
    assert forms[-4] == forms[-3] and forms[-2] == forms[-1], forms
assert run(levels+f"%norm mul {2**281} {2**327} : nat")[-1]==f"ok %norm = {2**608}"
print("NbE: captured levels, skew environments, cuts, quotient execution and wide naturals passed")
data=(examples/"data.no").read_text()
assert [s for s in run(data) if s.startswith("ok %norm")] == [
    "ok %norm = on", "ok %norm = ((plus (lit 2)) (lit 1))",
    "ok %norm = ((((cons nat) 0) 4) (nil nat))",
    "ok %norm = ((((cons nat) 1) 5) ((((cons nat) 0) 4) (nil nat)))"]
bit=data.split("flip :")[0]
run(bit+"%check bit_case {nat} : bit -o nat & nat -o nat")
run(bit+"%check bit_caseDep : (0 p : bit -> type, 1 x : bit) -> p off & p on -o p x", "type mismatch")
run(bit+"%check bit_caseDep : (0 p : (0 x : bit) -> type, 1 x : bit) -> p off & p on -o p x")
assert run(bit+"%norm case off of\n  on => 0\n  off => 42\n : nat")[-1]=="ok %norm = 42"
assert run(bit+"%norm case on of\n  on => case off of\n    off => 7\n    on => 1\n  off => 2\n : nat")[-1]=="ok %norm = 7"
run(bit+"%check (x y => case x of\n  off => y\n  on => y\n ) : bit -o nat -o nat")
run(bit+"%check (x y => case x of\n  off => y\n  on => 0\n ) : bit -o nat -o nat","different resources")
run(bit+"%check (x => case x of\n  off => x\n  on => x\n ) : bit -o bit","unavailable")
run(bit+"%check case on of\n  off => 1\n : nat","non-exhaustive")
run(bit+"%check case on of\n  off => 1\n  off => 0\n : nat","duplicate case")
run(bit+"%check case on of\n  off => off\n  on => 0\n : bit","type mismatch")
run(data+"%check case on of\n  off => on\n  nil => off\n : bit","different families")
run(data.replace("plus r l","plus r r"),"unavailable")
run(data.replace("cons x rest => cons x rest","cons x rest => nil"),"type mismatch")
run(data.replace("plus r l","lit 0"),"unused")
run("%data bad : type where\n  make : nat","constructor must return")
run("%data bad : type where\n  roll : (bad -o nat) -o bad","direct constructor field")
run("hide : type -> type\n%data bad : type where\n  roll : hide bad -o bad","direct constructor field")
run("%data nothing : type where","at least one")
run("%data b : type where\noff : b", "line 2: expected an indented block")
run("%data b : type where\n  off : b\n%end", "found '%end'")
run(bit+"%norm case off of\n  | on => 0\n  | off => 42 : nat", "found '|'")
triple="%data tri : type where\n  aa : tri\n  bb : tri\n  cc : tri\n"
for n,tag in enumerate(["aa","bb","cc"]):
    assert run(triple+f"%norm case {tag} of\n  bb => 1\n  aa => 0\n  cc => 2\n : nat")[-1]==f"ok %norm = {n}"
run("%data box : type where\n  make : nat -o box\n%norm case (make 2) of\n  make x => add x 1\n : nat")
assert run(triple+"%norm case cc of\n  aa => 1\n  bb => 2\n  cc => 3\n : nat")[-1]=="ok %norm = 3"
assert run(data+"%norm rebuild (nil {nat}) : vec 0 nat")[-1]=="ok %norm = (nil nat)"
run(data.replace("cons x rest => cons x rest", "cons {T} {K} x rest => cons {T} {K} x rest"))
run(data.replace("cons x rest => cons x rest", "cons {T} {K} x rest => cons {T} {0} x rest"),"type mismatch")
induction=(examples/"induction.no").read_text()
assert run(induction)[-3:]==["ok %norm = 42","ok %norm = 84","ok %check"]
run(induction.replace("k (add a b)","k (mul a b)"),"type mismatch")
run(induction.replace("add left right","add left left"),"unavailable")
run(induction.replace("add left right","eval x"),"unknown LF name eval")
run(induction.replace("preserves x y h","preserves y x h"),"type mismatch")
assert "ok executeOK" in run(induction)
run(induction.replace("x => x)\nresultOK", "x => add 1 x)\nresultOK"),"type mismatch")
run(induction+"bad : nat -o expr -o nat = k e => expr_ind (t => nat) e "
    "<n => add n k,x y l r => add l r>","unavailable")
run(induction+"bad : expr -o nat = e => expr_ind (t => nat) e "
    "<n => n,x y l r => add (eval x) (add l r)>","erased variable")
run(data.replace("cons x ih","cons x tail"),"erased variable")
run(data+"%norm (a x => rebuildAll (cons x (nil {a}))) : (0 a : type) -> a -o vec 1 a")
assert run(induction.replace("sum (num 19)",f"sum (num {2**290+19})").replace(")) 84",f")) {2**291+84}"))[-1]=="ok %check"
print("Induction: structural proof, indexed tail, erased subtrees, linear hypotheses and wrong compiler rejected")
print("Data: recursive and indexed families, checked cases, scope, usage and positivity")

# The complete evaluation has more than 96 selected heads and a nested
# application path deeper than eight. Its output feeds the next premise.
twice = (examples / "stlc.no").read_text().split("input :")[0]
twice += """twice : tm = lam (f => lam (x => app f (app f x)))
input : tm = app (app twice (app twice (app twice (app twice id)))) (lit 37)
"""
query = twice + "%query eval input _"
assert run(query) == ["eval input (lit 37)"]
proof, = run(query, flags=("--proof",))
assert run(query, flags=("--witness",)) == ["eval input (lit 37)", "  " + proof]
with tempfile.TemporaryDirectory() as d:
    path = Path(d) / "answer"
    path.write_text(proof + "\n")
    assert run(query, flags=("--verify-proof", path)) == ["verified 1 LF obligation"]
assert run(twice + "%query eval input (lit 38)") == ["no_answer"]
assert run(twice + "%query all eval input _") == ["eval input (lit 37)"]
assert run(query, flags=("--steps", "80")) == ["budget_exhausted"]
def decoded_proof(src):
    # A bounded walk can reach the higher-order arm without a preceding
    # binding. Check the selected proof independently at its source.
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "answer"
        path.write_text("\n".join(run(src, flags=("--proof", "--bit-depth", "6"))) + "\n")
        assert run(src, flags=("--verify-proof", path)) == ["verified 1 LF obligation"]

decoded_proof(query)

# A recursive alternative must not starve a later base rule. A failed
# attempt must leave the same goal available in a fresh query.
language = """tm : type
lam : (tm -> tm) -> tm
id : tm = lam (x => x)
p : tm -> type
"""
recursive = language + "again : p X -> p X\ndone : p (lam F)\n"
assert run(recursive + "%query p id\n%query p id") == ["p id", "p id"]
assert run(recursive + "%query p id", flags=("--steps", "1")) == ["budget_exhausted"]
# The first declaration reaches a binder past the current depth.
# Its saved rival can already finish, so it must get its turn.
ordered = language + """a : tm
b : tm
q : tm -> type
r : tm -> type
prior : q X -> p X
later : (tm -o tm) -> p b
go : r X -> q X
finish : (tm -o tm) -> r a
%query p _
"""
assert run(ordered) == ["p b"]
assert run(ordered, flags=("--proof",))[0].startswith("%check later ")
blocked = language + """pick : (0 f : tm -> tm) -> p (lam f)
holds : tm -> type
wrap : p (lam F) -> holds (lam F)
%query holds id
"""
assert run(blocked) == ["unresolved"]
# The higher-order branch is absent from the first-order projection.
# Only a rigid clash rules it out. A transparent name can hide a lambda.
mixed = language + "lit : tm\nother : tm\nok : p lit\nlater : (tm -o tm) -> p (lam F)\n"
pinned = mixed + "%query p lit"
assert run(pinned) == ["p lit"]
assert run(pinned, flags=("--bits", "-")) == ["- [0/1, 1/1) p lit"]
assert run(mixed + "%query all p other") == ["no_answer"]
# The callback has recursive alternatives. The short identity proof
# survives even when the remaining search exceeds its budget.
found = run(mixed + "%query all p id")
assert found[0] == "p id"
assert found[1:] in ([], ["unresolved"], ["budget_exhausted"])
decoded_proof(mixed + "%query p id")
# A fact with a repeated parameter can clash only after its first
# occurrence has been matched. Aliases agree by conversion, open
# results remain searchable and a rejected sibling leaves no bindings.
facts = language + """a : tm
b : tm
alias : tm = a
lit : tm -> tm
same : tm -> tm -> type
repeat : same (lit X) (lit X)
abstract : same (lam F) (lam F)
"""
miss = "%query same (lit a) (lit b)"
assert run(facts + miss) == ["no_answer"]
assert run(facts + "%query same (lit a) _") == ["same (lit a) (lit a)"]
alias = facts + "%query same (lit a) (lit alias)"
assert run(alias, flags=("--proof",))[0].startswith("%check repeat ")
later = facts + "later : same (lit a) (lit b)\n" + miss
assert run(later, flags=("--proof",)) == ["%check later : same (lit a) (lit b)"]

# Search knows T before the premise, but the raw reader sees it
# only after the argument. An inferred lambda has no expected domain
# at that point. Only publish a suggestion that elaborates as printed.
dependent = """tm : type
p : (0 t : type) -> (tm -> tm) -> type
under : {0 t : type} -> {0 f : tm -> tm} -> t -> p t f
id : tm -> tm = x => x
"""
synthesis = dependent + "%synth demo : p (tm -> tm) id"
with tempfile.TemporaryDirectory() as d:
    path = Path(d) / "evidence"

    def replay_suggestion(source, mode):
        words = run(source, flags=(mode,))
        path.write_text("\n".join(words) + "\n")
        assert run(source, flags=("--verify-proof", path)) == ["verified 1 LF obligation"]

    replay_suggestion(synthesis, "--proof")
    ambiguous = dependent + "endo : type = tm -> tm\n%query p endo id"
    answer, = run(ambiguous)
    witness = run(ambiguous, flags=("--witness",))
    # A later search may find another printable proof. Success must
    # survive fresh replay. An incomplete search must emit no certificate.
    if answer == "unresolved":
        assert witness == [answer]
        for mode in ("--proof", "--proof-graph"):
            assert run(ambiguous, "", flags=(mode,)) == []
    else:
        assert answer.startswith("p ") and witness[0] == answer
        replay_suggestion(ambiguous, "--proof")
        replay_suggestion(ambiguous, "--proof-graph")

# A quick fact need not scan a long unrelated suffix. If its implicit
# argument remains open, however, that suffix can contain a usable rule.
noise = "".join(f"unused{i} : tm\n" for i in range(256))
quick = language + "a : tm\nok : p a\nother : p (lam F)\n"
assert run(quick + noise + "%query p a", flags=("--steps", "128")) == ["p a"]
late = language + "blocked : {0 y : tm} -> p (lam F)\n" + noise + "ok : p (lam F)\n"
assert run(late + "%query p id", flags=("--proof",)) == ["%check ok : p id"]

# A local rival appears only under the hypothetical premise. The nearer
# hypothesis fits the type but leaves the outer linear one unconsumed.
local = """tm : type
a : tm
tag : tm -> type
key : tm -> type
intro : (tag a -o tag a -> tag a) -> key a
"""
proof, = run(local + "%query key _", flags=("--proof",))
assert run(local + proof)[-1] == "ok %check"

# Both application heads start flexible. Only after the final premise
# supplies the functions can the earlier equation eliminate a sibling.
joint = """tm : type
a : tm
b : tm
id : tm -> tm = x => x
other : tm -> tm = x => b
holds : tm -> (tm -> tm) -> type
mk : holds (F a) F
select : (tm -> tm) -> (tm -> tm) -> type
bad : select id other
good : select id id
ticket : tm -> type
yes : holds (G a) F -> select F G -> ticket a
"""
proof, = run(joint + "%query ticket _", flags=("--proof",))
assert run(joint + proof)[-1] == "ok %check"
assert "good" in proof

# A result family or a hypothetical premise can appear only after
# reduction. All three evidence views must agree with the actual answer.
family = "tm : type\na : tm\nb : tm\np : tm -> type\n"
for alias in [
    "q : type = p a\nhit : (tm -o tm) -> q",
    "q : tm -> type = x => p x\nhit : (tm -o tm) -> q a",
    "q : type = (tm -o tm) -> p a\nhit : q",
    "q : type = tm -o tm\nhit : q -> p a",
    "tag : tm -> type\nq : type = tag a -o tag a\nhit : (q -o q) -> p a",
]:
    for sibling in ("", "other : p b", "other : (tm -o tm) -> p b"):
        sig = family + alias + "\n" + sibling + "\n"
        source = sig + "%query p a"
        assert run(source) == ["p a"]
        assert run(source, flags=("--witness",))[0] == "p a"
        claim, = run(source, flags=("--proof",))
        assert run(sig + claim)[-1] == "ok %check"

# A successful application still has a continuation. Only the final
# tag works here, and the next binding sees the actual chosen callback.
choices = "".join(f"u{i} : type\nk{i} : tag u{i}\n" for i in range(5))
late_family = ("tag : type -> type\nt : type\n" + choices +
               "lift : {0 a : type}. (a -o a) -> tag a -> t\n")
later = late_family + ("%synth chosen : t\naccept : t -> type\n"
                       "ok : accept (lift (x => x) k4)\n%check ok : accept chosen\n"
                       "%synth next : accept chosen")
# The outer plan also carries an inferred index and a written callback.
braced = late_family + ("u : type\nx : u\np : u -> type\nkey : p x\nout : type\n"
                        "wrap : {0 i : u}, {1 f : u -o u}. p i -> t -> out\n"
                        "%synth chosen : out\naccept : out -> type\n"
                        "ok : accept (wrap {x} {z => z} key (lift (v => v) k4))\n"
                        "%check ok : accept chosen\n%synth next : accept chosen")
with tempfile.TemporaryDirectory() as d:
    evidence = Path(d) / "choice.graph"
    for src, mode in [(later, ()), (later, ("--synth-depth", "1")), (braced, ())]:
        graph = run(src, flags=(*mode, "--proof-graph"))
        evidence.write_text("\n".join(graph) + "\n")
        assert run(src, flags=("--verify-proof", evidence)) == ["verified 2 LF obligations"]

# A missing projection alone cannot justify either undefined or no_answer.
miss = "bad : (tm -o tm) -> p b\n"
assert run(family + miss + "%query p a") == ["no_answer"]
assert run(family + miss + "%query p a", flags=("--witness",)) == ["no_answer"]
# A named independent operand now permits the same rigid exclusion.
independent = family + "bad : (0 x : tm) -> (tm -o tm) -> p b\n"
assert run(independent + "%query p a") == ["no_answer"]
claim, = run(independent + "%query p b", flags=("--proof",))
assert run(independent + claim)[-1] == "ok %check"
# The next domain really uses x. A checked application exists even
# when the search cannot determine this type parameter.
dependent = family + "bad : (0 x : type) -> (x -o x) -> p b\n"
assert run(dependent + "%check bad tm (i => i) : p b")[-1] == "ok %check"
answer = run(dependent + "%query p b")
if answer != ["unresolved"]:
    assert answer == ["p b"]
    claim, = run(dependent + "%query p b", flags=("--proof",))
    assert run(dependent + claim)[-1] == "ok %check"
for fact in ("", "other : p b"):
    sig = family + miss + fact + "\nmagic : {0 t : type} -> t\n"
    request = sig + "%query p a"
    answer, = run(request)
    if answer != "unresolved":
        assert answer == "p a"
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "magic.proof"
            path.write_text("\n".join(run(request, flags=("--proof",))) + "\n")
            assert run(request, flags=("--verify-proof", path)) == ["verified 1 LF obligation"]
    assert run(sig + "%check magic {p a} : p a")[-1] == "ok %check"

# A long chain of unrelated aliases must not drain subsequent queries.
chain = family + "t0 : type = p a\nr : nat -> type\nfact : r 1\n"
chain += "".join(f"t{i} : type = t{i-1}\n" for i in range(1, 101))
chain += "".join(f"h{i} : (tm -o tm) -> t100\n" for i in range(100))
assert run(chain + "%query r _\n" * 110, flags=("--steps", "32")) == ["r 1"] * 110
rivals = language + "a : tm\nquick : p a\n" + "".join(
    f"arm{i} : p (lam F)\n" for i in range(32))
assert run(rivals + "%query p a", flags=("--steps", "128")) == ["p a"]

print("Higher-order search: deep witnesses, deferred premises and bounded alternatives passed")

# Hypothetical judgments with outputs that are inputs to later premises.
for linear in [False,True]:
    source=(examples/("linear-stlc.no" if linear else "stlc.no")).read_text()
    base=source.split("input :")[0]
    def solve(expr):
        return run(base+"input : tm = "+expr+"\n%query eval input _\n%query of input _")
    assert solve("app id (app id (lit 37))")==["eval input (lit 37)","of input base"]
    assert solve("app (lam (f => app f (lit 0))) id")==["eval input (lit 0)","of input base"]
    assert solve("app (lit 1) (lit 2)")==["no_answer","no_answer"]
    assert solve("app (lam (x => lit 1)) (lit 42)")==[
        "eval input (lit 1)", "no_answer" if linear else "of input base"]
    assert solve("app (app (lam (x => lam (y => x))) (lit 7)) (lit 42)")==[
        "eval input (lit 7)", "no_answer" if linear else "of input base"]
    renamed=source.replace("eval","runCBV").replace("pres","safe").replace("of","hasType")
    assert "safeApp" in run(renamed, flags=("--proof",))[-1]
    # Evaluation can use non-linear syntax. An explicit typing proof
    # still has to respect the local assumption's quantity.
    dropped="term : of (lam (x => lit 1)) (arr base base) = ofLam (x h => ofLit)"
    run(base+dropped,"unused at scope exit" if linear else None)
    changed, edits = re.subn(r"^presLit[ \t]*:.*(?:\n[ \t]+.*)*",
        "presLit : pres (evLit {99}) (ofLit {99}) (ofLit {99})", source, flags=re.M)
    assert edits == 1 and changed != source
    run(changed,"uncovered input of pres: evLit ofLit",flags=("--proof",))
    run(changed.replace("%covers pres +E +D -Result",""),"no ground certificate",flags=("--proof",))
    fragment=source.split("# Synthesize")[0]
    assert run(fragment)[-1]=="ok %covers pres (3 covered, 6 incompatible)"
    for part in ["Lit","Lam","App"]:
        removed=re.sub(r"^pres"+part+r" : [^\n]*(?:\n[ \t]+[^\n]*)*\n","",fragment,flags=re.M|re.S)
        run(removed,f"uncovered input of pres: ev{part} of{part}")
    run(fragment.replace("%freeze tp tm of eval pres","%freeze tp tm eval pres"),
        "coverage requires frozen family of")
    run(fragment.replace("%covers pres +E +D -Result", "%covers pres +E -D -Result"),
        "coverage pattern differs")
    run(fragment.replace("() (eval _ _) (pres _ _ _)", "(bind) (eval _ _) (pres _ _ _)"),
        "coverage requires a declared empty world")
mode="r : nat -> nat -> type\n"
check_mode="%mode r +in -out\n"
run(mode+check_mode+"ok : r X X")
run(mode+"ok : r X X\n"+check_mode)
run(mode+check_mode+"bad : r X Y","output needs undetermined")
run(mode+"bad : r X Y\n"+check_mode,"mode error in bad")
run(mode+check_mode+"bad : r Y Y -> r X Y","premise 1 input needs undetermined")
run(mode+check_mode+"ok : r X Z -> r Z Y -> r X Y")
run(mode+"%mode r +X *Y\nany : r X Y")
run(mode+"%mode r +X -X","must be distinct")
run(mode+"%mode r +X","too few mode")
run(mode+"%mode r +X -Y -Z","too many mode")
run(mode+check_mode+check_mode,"duplicate mode")
run(mode+check_mode+"s : nat -> type\nbad : s X -> r X 1","needs a mode for s")
run("r : {0 a : type} -> nat -> type\n%mode r +N","cannot infer mode")
run("r : type -> type -> type\n%mode r +X -Y\ninv : r (not X) X")
run("r : type -> type -> type\n%mode r +X -Y\n"
    "bad : {0 f : type -> type} -> {0 x : type} -> r (f x) x","input pattern")
source=(examples/"stlc.no").read_text()
bad_eval=source.replace("eval M (lam F) -> eval N V -> eval (F V) W ->",
                        "eval (F V) W -> eval M (lam F) -> eval N V ->")
run(bad_eval,"mode error in evApp: premise 1 input")
bad_pres=source.replace("  pres e3 (db v dv) dw ->","").replace(
    "  pres e1 d1 (ofLam db) ->","  pres e3 (db v dv) dw -> pres e1 d1 (ofLam db) ->")
run(bad_pres,"mode error in presApp: premise 1 input")
# All six schedules for each application rule. The third call
# must follow both of its producers, in either order.
for name in ["stlc","linear-stlc"]:
    prefix=(examples/(name+".no")).read_text().split("# Synthesize")[0]
    for calls,sep,rule in [
            (["eval M (lam F)", "eval N V", "eval (F V) W"], " -> ", "evApp"),
            (["pres e1 d1 (ofLam db)", "pres e2 d2 dv", "pres e3 (db v dv) dw"],
             " ->\n  ", "presApp")]:
        # A reordered evApp has a different type, so check that
        # judgment before the declaration of its client presApp.
        signature = prefix.split("pres :")[0] if rule=="evApp" else prefix
        assert sep.join(calls) in signature
        for order in itertools.permutations(calls):
            run(signature.replace(sep.join(calls),sep.join(order)),
                None if order[-1]==calls[-1] else "mode error in "+rule)
# Well-moded recursion may still be partial or loop.
run(mode+check_mode+"loop : r X Y -> r X Y")
# A mode establishes data flow. A separate order must descend.
tree="tm : type\ns : tm -> tm\nr : tm -> tm -> type\n"
directive="%mode r +X -Y\n"
order="%terminates X (r X _)\n"
loop="loop : r X Y -> r X Y\n"
smaller="step : r X Y -> r (s X) Y\n"
run(tree+directive+smaller+order)
run(tree+directive+order+smaller)
run(tree+directive+order+"one : r X Y -> r (s (s X)) Y")
run(tree+directive+order+loop,"does not decrease")
run(tree+directive+loop+order,"does not decrease")
run(tree+directive+order+"grow : r (s X) Y -> r X Y","does not decrease")
run(tree+directive+"%terminates Y (r _ Y)","must be an input")
run(tree+order,"requires a mode")
run(tree+directive+"%terminates X (r X)","wrong termination pattern arity")
run(tree+directive+"%terminates X (r X X)","one termination argument")
run(tree+directive+order+order,"duplicate termination order")
# A result alias can expose another product. The permutation in back
# puts the input second in the source and first in the checked family.
aliases = tree + """back : tm -> tm -> type = x y => r y x
step : tm -> tm -> type = x y => back y x -> back y (s x)
"""
clause = "rule : (0 a b : tm) -> step a b\n"
for before, after in [(directive + order, ""), ("", directive + order)]:
    case = aliases + before + clause + after
    run(case)
    run(case.replace("back y (s x)", "back y x"), "does not decrease")
    run(case.replace(order, "").replace("back y x ->", "back x y ->"),
        "premise 1 input needs undetermined")
indexed = """tag : nat -> type
through : nat -> type = i => tag i
p : {0 i : nat} -> through i -> type
%mode p +X"""
run(indexed)
run(indexed.replace("=> tag i", "=> tag 0"), "cannot infer mode")
# Each member chooses its own explicit input, checked on both sides
# of the directive. A different input may grow on a decreasing call.
mutual=tree+directive+"u : tm -> tm -> tm -> type\n%mode u +K +X -Y\n"
group="%terminates X (r X _) (u _ X _)\n"
steps="rs : u (s X) X Y -> r (s X) Y\nus : r X Y -> u K (s X) Y\n"
run(mutual+steps+group)
run(mutual+group+steps)
run(mutual+group+steps.replace("u (s X) X","u X (s X)"),"does not decrease")
run(mutual+steps.replace("u K (s X)","u (s X) X")+group,"does not decrease")
run(mutual+steps+order,"outside the declared group")
run(mutual+group+"v : tm -> tm -> type\n%mode v +X -Y\n%terminates X (v X _)\n"
    "escape : v X Y -> r (s X) Y","outside the declared group")
run(mutual+"%terminates X","expected a termination pattern")
run(mutual+group.replace("u _ X _","u _ _ _"),"missing termination argument")
run(mutual+group.replace("u _ X _","u _ _ X"),"must be an input")
run(mutual+group.replace("u _ X _","r X _"),"duplicate termination order")
run(mutual+group+"%terminates X (u _ X _)","duplicate termination order")
# The first unequal coordinate decides. A mutual call may put the
# coordinates in different slots, and later arguments may grow freely.
lex=tree+"pair : tm -> tm -> tm\nu : tm -> tm -> tm -> type\nv : tm -> tm -> tm -> type\n"+\
    "%mode u +X +Y -Z\n%mode v +Y +X -Z\n"
measure="%terminates {M N} (u M N _) (v N M _)\n"
calls="go : v Y (s X) Z -> u (s X) (s Y) Z\nback : u X (s Y) Z -> v Y (s X) Z\n"
run(lex+measure+calls)
run(lex+calls+measure)
run(lex+measure.replace("{M N}","{N M}")+calls,"does not decrease")
run(lex+measure+"grow : u (s X) Y Z -> u X (s Y) Z","does not decrease")
run(lex+measure+"same : u X Y Z -> u X Y Z","does not decrease")
# a in the call and b in its head share a raw index across the premise
# binder. A level comparison still distinguishes them.
indexed="slot : {0 a b y z : tm} -> u a y z -> u b (pair a y) z\n"
run(lex+indexed+measure,"does not decrease")
run(lex+indexed.replace("u b (pair a","u a (pair b")+measure)
for before,after,error in [
    ("{M N}","{}","at least two"),("{M N}","{M}","at least two"),
    ("{M N}","{M M}","must be distinct"),("{M N}","{_ N}","named termination"),
    ("v N M _","v N N _","one termination"),("v N M _","v N _ _","missing termination"),
    ("v N M _","v N I _","unknown termination"),("v N M _","v N _ M","must be an input")]:
    run(lex+measure.replace(before,after),error)
# Hidden indices count in the wire coordinates, but only the explicit
# arguments can be named by the termination pattern.
implicit_order="""u : type
z : u
s : u -> u
tag : u -> type
here : tag z
q : {0 t : u} -> tag t -> u -> u -> type
%mode q +A +B -C
%terminates {M N} (q N M _)
%worlds () (q _ _ _)
%freeze u tag q"""
assert run(implicit_order,flags=("--schedule","q"))[0]=="NO-SCHEDULE-2 q 2 1"
run(tree+directive+order+"alias : tm -> tm = x => x\nbad : r X Y -> r (alias X) Y",
    "input pattern")
run(source.replace("%terminates E (pres E _ _)","%terminates E (eval E _)"),
    "termination error in evApp: premise 3 does not decrease")
run(source.replace("%terminates E (pres E _ _)","%terminates D (pres _ D _)"),
    "termination error in presApp: premise 3 does not decrease")
# Regular worlds distinguish whole dependent blocks, including grades.
ctx="tm : type\nmark : tm -> type\nj : type\n"
block="%block local : block {0 x : tm} {1 h : mark x}\n"
world="%worlds (local) (j)\n"
rule="under : ((0 x : tm) -> mark x -o j) -> j\n"
run(ctx+block+world+rule)
run(ctx+block+rule+world)
run(ctx+block+world+rule.replace("mark x -o","mark x ->"),"inadmissible context")
run(ctx+block+rule.replace("mark x -o","mark x ->")+world,"inadmissible context")
run(ctx+block+world+rule.replace("mark x -o ",""),"inadmissible context")
run(ctx+block+world+"two : ((0 x : tm, 1 hx : mark x, 0 y : tm, 1 hy : mark y) -> j) -> j")
run(ctx+block+world+"cross : ((0 x : tm, 1 hx : mark x, 0 y : tm, 1 hy : mark x) -> j) -> j",
    "inadmissible context")
run(ctx+"%block earlier : some {z : tm} block {0 x : tm} {1 h : mark z}\n"+
    "%worlds (earlier) (j)\n"+rule,"inadmissible context")
run(ctx+block+"%block solitary : block {0 x : tm}\n%worlds (solitary | local) (j)\n"+rule)
run(ctx+block+"%worlds () (j)\n"+rule,"inadmissible context")
run(ctx+block+"other : type\n%worlds () (other)\n"+world+"bad : other -> j","excludes a caller block")
run(ctx+block+"other : type\n%worlds (local) (j) (other)\nok : other -> j")
run(ctx+"%worlds (unknown) (j)","unknown context block")
run(ctx+block+world+world,"duplicate world")
run(ctx+block+"%worlds (local) (j _)","wrong world pattern arity")
run(ctx+"%block bad : block {1 x : type}","quantity")
run(ctx+"%block bad : block {1 h : mark ghost}","unknown LF name")
# Unfolding an alias must retain each local's grade and scope.
wrapped = ctx + block + "out : type = j\nlocalTy : type = (0 x : tm) -> mark x -o out\n"
for before, after in [(world, ""), ("", world)]:
    case = wrapped + before + "under : localTy -> out\n" + after
    run(case)
    run(case.replace("mark x -o", "mark x ->"), "inadmissible context")
    run(case.replace("(local)", "()"), "inadmissible context")
# Freezing a family closes its constructors and dependency cone.
freeze="a : type\nstart : a\nb : type\nmk : a -> b\n%freeze b\n"
run(freeze+"more : b", "extends frozen family b")
run(freeze+"alias = b\nmore : alias", "extends frozen family b")
run(freeze+"ab : type -> type = x => x\nmore : ab b", "extends frozen family b")
run(freeze+"extra : type\nbad : (extra -> b) -> type", "makes frozen family b depend on extra")
run(freeze+"extra : type\nbad : extra -> a", "makes frozen family b depend on extra")
run(freeze+"extra : type\nalias : type = extra -> a\nbad : alias -> type",
    "makes frozen family b depend on extra")
run(freeze+"more : a\nexample : b = mk more\nextra : type\nok : b -> extra")
run(freeze+"ok : (a -> b) -> type")
run(freeze+"%freeze b", "already frozen")
run(freeze+"%freeze start", "expected a declared LF family")
run(freeze+"%freeze", "expected a family")
run(freeze+"%freeze a\nmore : a", "extends frozen family a")
run(source+"extra : eval (lit 77) (lit 77)", "extends frozen family eval")
colors="color : type\nred : color\nblue : color\np : color -> type\n%mode p +C\n%worlds () (p _)\n"
close="%freeze p color\n%covers p +C"
run(colors+"allColors : p C\n"+close)
run(colors+"redOnly : p red\n"+close,"uncovered input of p: blue")
run(colors+"redOnly : p red\nblueLoop : p blue -> p blue\n"+close)
run(colors+"x : p red\n"+close.replace("%freeze p color",""),"coverage requires frozen family p")
run(colors+"id : (0 a : type) -> a\ncoversAll : p X\n"+close,"coverage requires a rigid result")
# Distinct constructor fields are universally quantified, never solved
# by a specialized clause or by unifying the two fields with each other.
shape="pair : color -> color -> color\nr : p red\nb : p blue\n"
run(colors+shape+"diag : p (pair X X)\n"+close,"uncovered input of p: pair")
run(colors+shape+"both : p (pair X Y)\n"+close)
# Freezing a comparison does not list the independent decide proofs.
# A single declared witness cannot cover every true pair of indices.
for sort in ("nat", "int"):
    for op in ("lt", "ne"):
        cmp = "int_" + op if sort == "int" else op
        signature = f"""lo : {sort}
hi : {sort}
oneWitness : {cmp} lo hi
p : {{0 a : {sort}}} -> {{0 b : {sort}}} -> {cmp} a b -> type
%mode p +E
rule : p oneWitness
%worlds () (p _)
%freeze {cmp} p
%check decide : {cmp} 0 1"""
        error = "cannot enumerate built-in arithmetic evidence"
        run(signature+"\n%covers p +E", error)
        run(signature, error, flags=("--coverage", "p"))
    run(f"p : {sort} -> type\n%mode p +N\n%worlds () (p _)\n%freeze p\n%covers p +N",
        f"cannot split the unbounded {sort} family")
linear=(examples/"linear-stlc.no").read_text()
run(linear.replace("ofApp hf hx","ofApp hf hy",1),"binder hx requires 1, inferred 0")
run(linear.replace("of y base -o","of y base ->").replace("ofApp hf hx","ofApp hf hy"),
    "binder hx requires 1, inferred 0")
print(f"PASS: {runs} isolated runs")

"""Black-box tests. Every input is source text, never a solved matrix."""
import ast
import itertools
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
binary = Path(sys.argv[1]).resolve()
runs = 0
def run(s, *opts, error=False):
    global runs
    runs += 1
    with tempfile.TemporaryDirectory() as d:
        if isinstance(s, Path):
            file = s
        else:
            file = Path(d)/'input.no'
            file.write_text(s)
        result=subprocess.run([binary,*opts,file],text=True,cwd=d,
              env={"PATH":"/nonexistent","HOME":d},capture_output=True,timeout=45)
        assert result.returncode==(2 if error else 0), (str(s)[:120],result.returncode,result.stderr[:400])
        return (result.stderr if error else result.stdout).splitlines()

def source(name):
    return (root/"examples"/(name+".no")).read_text()


assert run("NO-COLUMNS-1 2 1 1 0 0 7 9 x") == ["NO-COLUMNS-1 1 2"]
assert run(root / "examples" / "basics.no") == [
    "square 12 144", "no_answer", "plus 3 6 9",
    *[f"pick {i} {10*i}" for i in range(1,5)],
    "numerics::total [(of_nat 3), (of_nat 4), (of_nat 5)] 12", "map {nat} {nat} [1, 2, 3] (plus 10) [11, 12, 13]",
    *[f"append {{nat}} {[1,2,3][:i]} {[1,2,3][i:]} [1, 2, 3]" for i in range(4)],
    "numerics::fact 10 3628800", "numerics::triples 3 4 5", "numerics::triples 6 8 10"]
# A typed head never gains a second, search-only solution.
assert run("%use relations\n%query all append {nat} [] [] []") == ["append {nat} [] [] []"]
assert run("%use relations\n%query append [] [] []") == ["unresolved"]
assert "cannot conclude LF name append" in run(
    "%use relations\n%rule extra : append [] [] []", error=True)[0]
positions = [f"{i} [5, 7, 5] 5" for i in (1, 3)]
parts = "2 [1, 2, 3, 4] [[1, 2], [3, 4]]"
columns = "[[1, 2], [3, 4]] [[1, 3], [2, 4]]"
orders = [f"permutation 3 {list(p)}" for p in itertools.permutations([1, 2, 3])]
assert sorted(run(root / "examples" / "structured.no")) == sorted([
    "branches (fork (fork (fork leaf leaf) leaf) leaf) 3", "red (ap (ap (ap s k) k) s) s",
    "rev {nat} [1, 2, 3] [3, 2, 1]", "residual 8 50",
    *["element {nat} " + p for p in positions],
    "chunks {nat} " + parts, "grid_layout::columns " + columns, *orders])
# Exercise the search-only operations independently on the same inputs.
assert sorted(run("""
%query all nth _ [5,7,5] 5
%query chunk 2 [1,2,3,4] _
%query column [[1,2],[3,4]] _
%query all permutation 3 [_,_,_]
""")) == sorted([*["nth " + p for p in positions], "chunk " + parts, "column " + columns, *orders])
a=1234567890123456789012345678901234567890
b=1234567
inverse = source("inverse")
assert run(inverse) == ["square 12 144","no_answer","affine 12 43","no_answer",
    "affine (-3) (-2)", f"divide {a} {b} {a//b} {a%b}", "divide (-7) 3 (-3) 2"]
print("clauses, backtracking, callbacks, lists, trees, SK, arithmetic inversion: pass")
for i,j in [(0,1),(3,5),(4,4)]:
    program=f"""%rule base : foo 0 {i}
%rule next : foo 1 {j}
%rule step : N > 1 -> foo (N-1) U -> foo (N-2) V -> R = U + V -> foo N R
"""
    vals=[i,j]
    for k in range(2,50):
        vals.append(vals[-2]+vals[-1])
    assert run(program+"".join(f"%query foo {k} _\n" for k in range(50))) == [
        f"foo {k} {v}" for k,v in enumerate(vals)]
    assert run(program.replace("N > 1","N > 1 -> N < 6")+"%query foo 6 _") == ["no_answer"]
x,y=0,1
for _ in range(10000):x,y=y,x+y
recurrence = source("recurrence")
prefix, queries = recurrence.split("%query", 1)
answers = ["fib 12 144", f"reduced 10000 {x%7919}", f"fib 10000 {x}"]
assert run(recurrence) == answers
assert run(prefix + "%query fib 12 145\n%query fib 0 _\n%query reduced 10000 5720") == [
    "no_answer"] * 3
# Cover both parity branches, including changes across powers of two.
pairs, expected = [], []
a, b = 0, 1
for n in range(1, 34):
    pairs.append(f"%query all adjacent {n} _ _\n%query all residues {n} _ _")
    expected.extend([f"adjacent {n} {a} {b}", f"residues {n} {a%7919} {b%7919}"])
    a, b = b, a + b
assert run(prefix + "\n".join(pairs)) == expected
# The original guarded search accelerator must agree on both large values.
legacy = (root / "benchmarks" / "legacy-recurrence.no").read_text()
assert run(legacy + "%query" + queries) == answers
print(f"recurrences: 150 answers, 3 guarded exceptions, fib(10000) {x.bit_length()} bits & mod 7919: pass")


def number(n):
    return f"({n})" if n < 0 else str(n)


# A divisor far wider than the step budget still has one legal
# remainder. Exact multiples include zero and both signs of the dividend.
divisor = 2**270 + 7
dividends = [-divisor-1, -divisor, -1, 0, divisor-1, divisor, divisor+1]
signature = inverse.partition("%query")[0]
calls = "".join(f"%query all divide {number(n)} {divisor} _ _\n" for n in dividends)
assert run(signature + calls, "--steps", "256") == [
    f"divide {number(n)} {divisor} {number(n//divisor)} {n%divisor}" for n in dividends]
assert run(signature + "%query divide 3 0 _ _\n%query divide 3 (-2) _ _") == [
    "no_answer", "no_answer"]

rng=random.Random(824)
program="""%rule calc : S=A+B -> D=A-B -> M=A*B -> Q=A/B -> R=A%B ->
  ops A B S D M Q R
"""
ans=[]
for k in (1,32,64,127,128,254,255,256,257,512,1024):
    for a,b in [(2**k-1,3),(rng.getrandbits(k),1+rng.getrandbits(k)),(-rng.getrandbits(k),13)]:
        program+=f"%query ops {number(a)} {b} _ _ _ _ _\n"
        ans.append("ops "+" ".join(map(number,[a,b,a+b,a-b,a*b,a//b,a%b])))
assert run(program)==ans
big=2**330+13
assert run(f"%rule sqI : Y=X**2 -> sq X Y\n%query sq _ {big*big}\n%query sq _ {big*big-1}")==[
    f"sq {big} {big*big}","no_answer"]
print("wide signed arithmetic and exact inverse squares: pass")

# A constructor's arithmetic indices must have the same values under
# relational search as under LF conversion. Widening a natural binder
# inside a signed expression leaves the original binder constraint intact.
signed = """
reading : int -> type
sense : reading (sub 2 6)
affine : nat -> int -> type
line : (0 x : nat) -> affine x (add (mul -3 x) 1)
doubled : int -> int -> type
twice : (0 x : int) -> doubled x (add x x)
partial : (int -o int) -> type
minusFrom : partial (sub 8)
"""
assert run(signed + """
%check sense : reading -4
%check line 5 : affine 5 -14
%query reading (-4)
%query affine 5 _
%query affine _ (-14)
%query affine _ 4
%query doubled _ (-14)
%query doubled _ (-15)
%query partial _
""") == ["reading (-4)", "affine 5 (-14)", "affine 5 (-14)", "no_answer",
         "doubled (-7) (-14)", "no_answer", "partial (sub 8)"]
assert len(run(signed + "%query reading (-4)\n%query affine _ (-14)", "--proof")) == 2

# Explicit widening preserves both the value and the natural domain.
# A shared variable under a cast is still the same variable.
casts = """reading : int -> type
cold : reading -1
warm : reading 1
both : nat -> int -> type
different : both 1 2
same : both 1 1
"""
queries = "%query reading (of_nat 1)\n%query both X (of_nat X)"
assert run(casts + queries) == ["reading 1", "both 1 1"]
assert len(run(casts + queries, "--proof")) == 2
assert run(casts + "%query all reading (of_nat _)") == ["reading 1"]
assert run("%query lt _ 3", "--air", "16")
assert run("%query lt (of_nat _) 3", "--air", "16", error=True)
comparisons = run("%query lt (sub 1 2) 3\n%query lt (sub 3 1) 3")
assert [line.split()[1:] for line in comparisons] == [["(-1)", "3"], ["2", "3"]]

# Even with a nonnegative result, an explicitly signed operation cannot
# silently enter a natural-only plan.
computed = "%rule go : r (sub 6 4)\n%query r _"
assert run(computed) == ["r 2"]
assert "unsupported AIR operator" in run(computed, "--air", "16", error=True)[0]

for statement in ("%query lt (-0) _", "%rule r : f (-0)\n%query f _"):
    run(statement, "--air", "16", error=True)

# Translate bounds and holes together. Both sorts enumerate the same
# nonnegative windows, including the step across the machine-word boundary.
for origin in (-2**300, -2, 0, 8, 2**64-2, 2**300):
    lo, hi = origin-1, origin+4
    for sort in (("int", "nat") if lo >= 0 else ("int",)):
        bounded = f"""window : {sort} -> type
point : (0 x : {sort}) -> lt {lo} x -> lt x {hi} -> ne x {origin} -> window x
%query all window _"""
        expected = [f"window {number(x)}" for x in range(lo+1, hi) if x != origin]
        assert sorted(run(bounded)) == sorted(expected), (sort, origin)

# An inclusive endpoint can itself be the largest machine word. Splitting
# the bounds between aliased variables still intersects them on that value.
for n in (2**64-1, 2**300):
    assert run(f"%query all between {n} {n} _") == [f"between {n} {n} {n}"]
    shared = f"%rule r : {n-1} < X -> {n+1} > Y -> span X Y\n%query all span I I"
    assert run(shared) == [f"span {n} {n}"]
    shifted = f"%rule r : between {n-1} {n} (X+1) -> offset X\n%query all offset _"
    assert sorted(run(shifted)) == sorted(f"offset {x}" for x in range(n-2, n))

for guard in ("lt x 2", "lt x 0", "lt -3 x"):
    assert run(f"""partialWindow : int -> type
point : (0 x : int) -> {guard} -> partialWindow x
%query all partialWindow _""") == ["unresolved"]

# Independent holes range over a product. Aliasing them restricts that
# product to its diagonal, including bounds carried by either binder.
pair = """pair : int -> int -> type
point : (0 x : int, 0 y : int) ->
  lt -3 x -> lt y 2 -> lt x 1 -> lt -2 y -> pair x y
"""
for query in ("_ _", "X X"):
    expected = [f"pair {number(x)} {number(y)}"
                for x, y in itertools.product(range(-2, 1), range(-1, 2))
                if query == "_ _" or x == y]
    assert sorted(run(pair + f"%query all pair {query}")) == sorted(expected)
assert sorted(run("""pair : int -> int -> type
p : (0 x : int, 0 y : nat) -> lt -3 x -> lt x 2 -> pair x (of_nat y)
%query all pair A A""")) == ["pair 0 0", "pair 1 1"]

# A transparent alias cannot change the domain of a parameter.
for ty, term, lo in [("nat", "(of_nat x)", 0), ("int", "x", -2)]:
    alias = f"""z : type = {ty}
g : int -> type
c : (0 x : z) -> lt -3 {term} -> lt {term} 2 -> g {term}
%query all g _"""
    assert sorted(run(alias)) == sorted(f"g {number(n)}" for n in range(lo, 2))

# Squaring identifies opposite integers. Inversion must recover each
# distinct preimage inside the domain, even when the root is multiword.
for guards, target, roots in [("", big*big, [-big, big]), ("", 0, [0]), ("", 2, []),
                              ("lt -3 x -> lt x 3 ->", 4, [-2, 2]), ("lt x 0 ->", 4, [-2])]:
    square = f"""sq : int -> int -> type
sqI : (0 x : int) -> {guards} sq x (mul x x)
%query all sq _ {target}"""
    expected = [f"sq {number(x)} {target}" for x in roots] or ["no_answer"]
    assert sorted(run(square)) == sorted(expected)
shifted = """sq : nat -> int -> type
sqI : (0 x : nat) -> sq x (mul (sub x 10) (sub x 10))
%query all sq _ 4"""
assert sorted(run(shifted)) == sorted(["sq 8 4", "sq 12 4"])
# Explicit bounds also determine the roots of an untyped equation.
for lo, hi in [(-3, 3), (-3, -1), (-1, 3)]:
    square = f"%rule sqI : between {number(lo)} {number(hi)} X -> X*X=4 -> sq X\n%query all sq _"
    assert run(square) == [f"sq {number(x)}" for x in range(lo, hi+1) if x*x == 4]
print("Signed LF: casts, interval translation, aliasing and inverse squares passed")

# A checked scalar family must describe the same relation when searched in
# either direction. Widening the natural factor never permits it to be negative.
scale = """scale : int -> int -> nat -> int -> type = c x n y =>
  ne x c & not (ne y (add c (mul n (sub x c))))
"""
for center in (-3, 2**260):
    y = center - 4
    query = f"%query scale {number(center)} _ 2 {number(y)}"
    assert run(scale + query) == [f"scale {number(center)} {number(center-2)} 2 {number(y)}"]
    assert len(run(scale + query, "--proof")) == 1
assert run(scale + "%query scale 2 3 _ 0") == ["no_answer"]
assert run(scale + "%query scale 2 2 1 _") == ["no_answer"]
square = """z : type = int
square : z -> int -> type = x y =>
  not (lt x -3) & not (lt 3 x) & not (ne (mul x x) y)
"""
assert sorted(run(square + "%query all square _ 4")) == ["square (-2) 4", "square 2 4"]
# A cast is observable in the plan even when its integer value is positive.
widened = """widened : nat -> type = x => not (ne (of_nat x) 1)
%query widened _"""
assert run(widened) == ["widened 1"]
assert run(widened, "--air", "16", error=True)
assert run(scale + "%query scale 2 _ 1 3", "--air", "16", error=True)


def check_grid(grid, b, clues):
    n=b*b
    digits=set(range(1,n+1))
    assert len(grid)==n and all(len(row)==n and set(row)==digits for row in grid)
    assert all(set(col)==digits for col in zip(*grid))
    for i in range(0,n,b):
        for j in range(0,n,b):
            assert {grid[i+u][j+v] for u,v in itertools.product(range(b),repeat=2)}==digits
    assert all(grid[i//n][i%n]==int(d) for i,d in enumerate(clues) if d!='0')


clues="000000000000003085001020000000507000004000100090000000500000073002010000000040009"
s=source('sudoku')
g,=run(s)
assert g.startswith("puzzle ") and "[" not in s
cells=list(map(int,g.split()[1:]))
check_grid([cells[i:i+9] for i in range(0,len(cells),9)],3,clues)
assert run(s.replace('_ _ _ _ _ 3 _ 8 5','_ _ _ _ _ 3 3 8 5'))==["no_answer"]
sig=s.split("%query puzzle")[0]
certificate,=run(s,"--proof")
assert certificate.endswith(" : ("+g+")") and certificate.count("decide")==27
assert run(sig+certificate)[-1]=="ok %check"
assert "type mismatch" in run(sig+certificate.replace("(grid 9 8","(grid 9 9"),error=True)[0]
assert run(sig+"%query row 1 2 3 4 5 6 7 8 _")==["row 1 2 3 4 5 6 7 8 9"]
assert run(sig+"%query row 1 2 3 4 5 6 7 8 8")==["no_answer"]
assert run(sig+"%query row 1 2 3 4 5 6 7 A A")==["no_answer"]
assert "wrong polarity" in run(sig+"%check decide : perm9 1 1 3 4 5 6 7 8 9",error=True)[0]
assert "wrong polarity" in run(sig+"%check decide : perm9 0 1 2 3 4 5 6 7 8",error=True)[0]
assert run('%rule go : each [X] (permutation 3) -> r X\n%query r [1,_,3]')==['r [1, 2, 3]']
assert run('%query all permutation 3 [X,X,_]')==['no_answer']
assert run('%query all between 1 3 _')==[f'between 1 3 {i}' for i in range(1,4)]
rules=(root / "tests/fixtures/native-grids.no").read_text()
small=run(rules+'%query all sudoku _ 2')
assert len(small)==len(set(small))==288
for line in small: check_grid(ast.literal_eval(line[7:-2]),2,'')
board, = run(root / "examples/grids.no")
assert board in small
print("Sudoku: scalar LF proof, invalid rows, contradiction, 288 distinct 4x4 solutions: pass")

# Every edge colour occurs exactly once at each endpoint. Check a first
# answer against the complete finite relation, independent of branch order.
def colouring(n):
    edges = list(itertools.combinations(range(n), 2))
    groups = [[k for k, edge in enumerate(edges) if v in edge] for v in range(n)]
    def ports(indices):
        return "[" + ",".join(f"E{i}" for i in indices) + "]"
    goals = [f"permutation {n-1} " + ports(g) for g in groups]
    rule = ("%use constraints\ncolours : list nat -> type\npaint : "
            + " -o ".join(goals) + " -o colours " + ports(range(len(edges))))
    return rule, groups, len(edges)


for n in (3, 4):
    rule, groups, count = colouring(n)
    expected = ["colours " + str(list(row))
                for row in itertools.product(range(1, n), repeat=count)
                if all(len({row[i] for i in g}) == n-1 for g in groups)]
    assert sorted(run(rule + "\n%query all colours _")) == sorted(expected or ["no_answer"])
    first, = run(rule + "\n%query colours _")
    assert first in (expected or ["no_answer"])
# A colour would have to pair all seven vertices. A small budget cannot
# complete the search. Interruption must not be mistaken for a refutation.
odd = colouring(7)[0] + "\n%query colours _"
assert run(odd, "--steps", "1000") == ["budget_exhausted"]
assert run(odd) == ["no_answer"]
# A separate arithmetic choice or a guard sharing a colour cannot make
# an impossible permutation system possible. Incomplete search stays open.
for extra in ("lt 0 X -o lt X 3", "ne E0 1"):
    mixed = odd.replace("-o colours", f"-o {extra} -o colours")
    assert run(mixed, "--steps", "1000") == ["budget_exhausted"]
    assert run(mixed) == ["no_answer"]
# Forbid precisely the first unguarded colour. Another cover works, and
# the price is a separate free choice whose evidence must survive.
plain = colouring(4)[0]
initial, = run(plain + "\n%query colours _")
forbidden = ast.literal_eval(initial.removeprefix("colours "))[0]
guarded = plain.replace("list nat -> type", "list nat -> nat -> type").replace(
    "-o colours", f"-o ne E0 {forbidden} -o lt 0 X -o lt X 3 -o colours")
guarded += " X\n%query colours _ _"
answer, = run(guarded)
colours, price = answer.removeprefix("colours ").rsplit(" ", 1)
assert ast.literal_eval(colours)[0] != forbidden and int(price) in (1, 2)
assert run(guarded, "--witness")[0] == answer
proof, = run(guarded, "--proof")
assert proof.endswith(f" : ({answer})")
with tempfile.TemporaryDirectory() as directory:
    evidence = Path(directory) / "guarded.proof"
    evidence.write_text(proof + "\n")
    assert run(guarded, "--verify-proof", evidence) == ["verified 1 LF obligation"]
# Without a price ceiling, one answer must also supply the private Y
# in its checked proof. The cover alone cannot settle enumeration.
unbounded = guarded.replace("lt X 3", "lt X Y")
answer, = run(unbounded)
colours, price = answer.removeprefix("colours ").rsplit(" ", 1)
row = ast.literal_eval(colours)
assert row[0] != forbidden and int(price) > 0
assert all(sorted(row[i] for i in group) == [1, 2, 3] for group in colouring(4)[1])
with tempfile.TemporaryDirectory() as directory:
    evidence = Path(directory) / "unbounded.proof"
    proof, = run(unbounded, "--proof")
    assert proof.endswith(f" : ({answer})")
    evidence.write_text(proof + "\n")
    assert run(unbounded, "--verify-proof", evidence) == ["verified 1 LF obligation"]
assert run(unbounded.replace("%query", "%query all")) == ["unresolved"]
pair = ("%use constraints\nchain : nat -> nat -> nat -> type\n"
        "both : permutation 3 [3,A,B] -o permutation 2 [B,C] -o ")
assert run(pair + "chain A B C\n%query chain X Y X")[0] in ("chain 1 2 1", "chain 2 1 2")
assert run(pair + "chain A B C\n%query chain X Y Y") == ["no_answer"]
assert run(pair + "lt B A -o chain A B C\n%query chain _ _ _") == ["chain 2 1 2"]


def check_resources():
    # Two permutations share B. The external resource need not use every
    # colour. A late pin in a second resource removes a candidate from A.
    for resource in ("allDifferent", "atMost 1"):
        for pin in (1, 2, 3):
            for block in (0, 2):
                rules = ("%use constraints\nchain : nat -> nat -> nat -> type\n"
                         f"both : permutation 3 [A,B,3] -o permutation 3 [B,C,{pin}] -o "
                         f"{resource} [A,C] -o allDifferent [A,{block}] -o chain A B C")
                expect = [f"chain {a} {b} {c}" for a, b, c in itertools.product(range(1,4), repeat=3)
                          if len({a,b,3}) == len({b,c,pin}) == 3 and a != c and a != block]
                source_query = rules + "\n%query chain _ _ _"
                assert run(source_query)[0] in (expect or ["no_answer"])
                assert sorted(run(rules + "\n%query all chain _ _ _")) == (expect or ["no_answer"])
                assert run(rules + "\n%query chain X _ X") == ["no_answer"]
                if pin == 1 and block == 0:
                    assert run(source_query, "--witness")[0] in expect
                    with tempfile.TemporaryDirectory() as folder:
                        evidence = Path(folder) / "claim"
                        for mode in ("--proof", "--proof-graph"):
                            evidence.write_text("\n".join(run(source_query, mode)) + "\n")
                            assert run(source_query, "--verify-proof", evidence) == ["verified 1 LF obligation"]
                            run(source_query.replace("[A,C]", "[A,A]"), "--verify-proof", evidence, error=True)


check_resources()
# A complete cover need not ground unrelated result fields. Retry
# ordinary search and retain the enclosing alternatives and their evidence.
pending = """%use constraints
tag : type
yes : tag
allocate : list nat -> tag -> type
open : (0 marker : tag) -> permutation 3 [A,B,C] -o
  permutation 3 [B,C,D] -o allocate [A,B,C,D] marker
"""
request = "%query allocate _ _"
# An unavailable sibling cannot erase the finite marker choice.
full = "%query all allocate _ _"
expected = [f"allocate {[a,b,c,a]} yes" for a,b,c in itertools.permutations((1,2,3))]
assert sorted(run(pending + full)) == sorted(expected)
assert sorted(run(pending + "next : nat -> tag\n" + full)) == sorted(expected + ["unresolved"])
# An unbounded payload needs a pin. A later rule can still provide one.
pending = pending.replace("yes : tag", "value : nat -> tag")
assert run(pending + request) == ["unresolved"]
later = pending + "ground : allocate [0] (value 0)\n" + request
assert run(later) == ["allocate [0] (value 0)"]
proof, = run(later, "--proof")
assert proof.endswith(" : (allocate [0] (value 0))")
print("Interacting permutations, repeated ports and extra guards passed")


def check_natural_witnesses():
    # A zero product still has an unbounded set of answers. Only the
    # first-answer path can complete the natural inputs at this leaf.
    zero = "p : nat -> nat -> type = x y => not (ne (mul x y) 0)"
    query = "\n%query p X Y"
    for guards in ("", " & ne x 0 & ne x 1 & ne x 2"):
        case = zero + guards + query
        result, = run(case)
        name, a, b = result.split()
        assert name == "p" and int(a)*int(b) == 0 and (not guards or int(a) > 2)
        assert run(case.replace("%query ", "%query all ")) == ["unresolved"]
        assert run(case, "--bits", "-")[0].endswith(" unresolved")
        assert "unresolved" in run(case, "--draw-answers", error=True)[0]
    assert run(zero + " & ne x 0 & ne y 0" + query) == ["no_answer"]
    assert run(zero + " & lt x 0" + query) == ["no_answer"]
    assert run(zero + "\n%query p 0 Y") == ["unresolved"]
    assert run(zero.replace("nat", "int").replace("mul", "int_mul") + query) == ["unresolved"]
    # Two products share a root. The same value must satisfy both tests.
    shared = "q : nat -> nat -> nat -> type = x y z => "
    result, = run(shared + "not (ne (mul x y) 0) & not (ne (mul x z) 0)\n%query q X Y Z")
    _, a, b, c = result.split()
    assert int(a)*int(b) == int(a)*int(c) == 0
    # An open output or a failed tentative value makes no negative claim.
    assert run(shared + "not (ne (mul x y) z)\n%query q X Y Z") == ["unresolved"]
    miss = "p : nat -> nat -> type\nfirst : ne (mul X Y) 0 -> p X Y\n"
    for extra in ("", "second : p 0 9\n"):
        answer, = run(miss + extra + query)
        if answer == "unresolved":
            assert not extra
        else:
            label, x, y = answer.split()
            assert label == "p" and (int(x)*int(y) != 0 or (extra and answer == "p 0 9"))


check_natural_witnesses()
# Top-level equality returns the substitution. Only nested equality is a residual.
assert run("%query Y = 0 - 1\n%query 0 - 1 = Y") == ["Y = -1","Y = -1"]
assert run("%query [Y,X] = [3,4]\n%query [X,X] = [4,5]") == ["Y = 3, X = 4","no_answer"]
assert run("%query 6 = 3 * 2\n%query X = [1,2]") == ["6 = 6","X = [1, 2]"]
assert run("%query 1 + 2 = X","--bits","0")[0].endswith("X = 3")
assert run("%query X = [X]") == ["no_answer"]
assert run("%rule go : X=[X] -> a X\n%query a _")==["no_answer"]
assert run("%rule go : a X\n%query a _")==["unresolved"]
assert run("%rule go : loop X -> loop X\n%query loop 7","--steps","32")==["budget_exhausted"]
assert "undefined relation" in run("%query missing 1",error=True)[0]
assert run("%rule go : r 2") == ["ok %rule go"]
assert "unexpected explicit '.'" in run("%rule go : r 2.", error=True)[0]
assert run("%rule go : Y=X+1 -> own X Y\n%query own 8 _","--witness")==["own 8 9","  line 1  own 8 9"]
assert run("""%rule go : F X -> Y=X+1 -> F=natural -> test X Y
%query test 4 _
%query test (-1) _""")==["test 4 5","no_answer"]
# Bare callbacks and AIR must use the same LF names as ordinary search.
assert run("natural : int -> type\nneg : natural -1\n%rule apply : F X -> go F X\n"
           "%query go natural (-1)") == ["go natural (-1)"]
assert run("%rule r : between 5 9 X -> go X\nbetween : nat -> nat -> nat -> type = "
           "x y z => not (ne z 2)\n%query go _") == ["go 2"]
assert "already has a search-only" in run("%rule old : natural 1\nnatural : nat -> type", error=True)[0]
for relation, value in [
    ("natural : nat -> type = x => not (ne x 2)\n%query natural _", 2),
    ("between : nat -> nat -> nat -> type = x y z => not (ne z 2)\n%query between 5 9 _", 2),
    ("neq : nat -> nat -> type = x y => not (ne x y)\n%query neq 3 _", 3),
]:
    assert run(relation, "--air-witness", "16") == [f"$values {value}"]
assert run('%query array [A,B] [[1,2,3],[4,5,6]]')==['array [2, 3] [[1, 2, 3], [4, 5, 6]]']
assert run('%query array [2,2] [[1,2],[3]]')==['no_answer']
assert run('%query all_distinct [9,3,9]')==['no_answer']
assert run('%query all_distinct [9,3,1]')==['all_distinct [9, 3, 1]']
assert run('%rule go : word "ab"\n%query word _')==['word [97, 98]']
assert run('%rule go : T=[1,2,3] -> pair T\n%query pair [1,9,3]')==['no_answer']
assert run("""%rule e0 : even 0
%rule o1 : odd 1
%rule es : N>1 -> odd (N-1) -> even N
%rule os : N>1 -> even (N-1) -> odd N
%query even 32
%query odd 32""")==["even 32","no_answer"]
pattern=[[(4*(r%4)+r//4+c)%16+1 for c in range(16)] for r in range(16)]
holes=[row[:] for row in pattern]
for r in range(16): holes[r][r]=None
resp=run(rules+"%query sudoku "+str(holes).replace("None","_")+" 4")
assert resp==["sudoku "+str(pattern)+" 4"]
print("callbacks, inferred shape, malformed lists, mutual recursion, 16x16 missing diagonal: pass")
assert sorted(run(source("inline"))) == sorted([
    "shifted 1", "shifted 2", "shifted 3",
    "square_after_shift (-4)", "square_after_shift 2",
    "two_roots 2", "two_roots 8",
])
# Exercise the search-only arithmetic independently. Either root is a
# valid first witness and both must check when supplied.
sq = "%rule go : (X+1)*(X+1) = 9 -> sq X"
ir = run(sq + "\n%query sq _", "--anf")
adds = [s for s in ir if " := (+ " in s]
assert len(adds) == 1, ir
temp = adds[0].split()[0]
assert sum(f" := (* {temp} {temp})" in s for s in ir) == 1, ir
for rule in (sq, "%rule go : (X+1)**2 = 9 -> sq X",
             "%rule go : Y=X+1 -> Z=X+1 -> Y*Z=9 -> sq X"):
    witness, left, right = run(rule + "\n%query sq _\n%query sq (-4)\n%query sq 2")
    assert (left, right) == ("sq (-4)", "sq 2") and witness in (left, right)
assert sorted(run("%rule roots : between 0 10 X -> (X-5)**2 = 9 -> roots X\n"
                  "%query all roots _")) == ["roots 2", "roots 8"]
assert run("%query all between 2 4 (X+1)") == [f"between 2 4 {i}" for i in (2,3,4)]
assert run("%rule go : between 2 4 (X+1) -> dom X\n%query dom 1\n%query dom 4") == ["dom 1", "no_answer"]
assert run("%rule go : head (X+1) X\n%query head 5 _") == ["head 5 4"]
assert run("%rule yesI : yes 3\n%rule go : yes (X+1) -> test X\n%query test _") == ["test 2"]
assert run("%rule go : nth (X+1) [4,5,6] 5 -> pick X\n%query pick _") == ["pick 1"]
assert run("%rule go : permutation 3 [1,X+1,3] -> sel X\n%query sel _") == ["sel 1"]
assert run("%rule go : F (X+1) -> F=between 2 4 -> late X F\n%query all late _ _") == [
    f"late {i} (between 2 4)" for i in [1,2,3]]
assert run("%rule go : T=reify (2+2=7) -> r T\n%query r _") == ["r 9"]
assert run("%rule go : X=0*(_+1) -> z X\n%query z _") == ["z 0"]
assert run("%rule go : X=1/(X-X) -> z X\n%query z 3") == ["no_answer"]
assert run("%rule go : between 0 2 X -> X-1<1 -> signed X\n%query all signed _") == ["signed 0","signed 1"]
assert run("%rule go : X=(2+3)*(3+2) -> more X\n%query more _") == ["more 25"]
raw = "%rule go : A=_+1 -> B=_+1 -> raw A B"
assert run(raw+"\n%query raw 2 3") == ["raw 2 3"]
assert len([s for s in run(raw,"--anf") if " := (+ " in s]) == 2
assert run("%rule a : f 1\n%rule b : f 1\n%rule c : f X -> f X -> t X\n%query all t _")==["t 1"]*4
assert run("%rule go : Y=X+1 -> inc X Y\n%query map [1,3,5] inc _")==["map [1, 3, 5] inc [2, 4, 6]"]
assert run("%rule u : Y=X+1 -> f X Y\n%rule v : Y=X+1 -> g X Y\n%query f 2 _\n%query g 3 _")==["f 2 3", "g 3 4"]
for use in ["f (N-1) A -> f (N-2) B", "U=N-1 -> f U A -> V=N-2 -> f V B"]:
    base="%rule one : f 1 1\n%rule two : f 2 1\n%rule go : N>2 -> "+use+" -> X=A+B -> f N X\n"
    assert run(base+"%query f 10000 _","--steps","8") == [f"f 10000 {x}"]
    guard=base.replace("N>2","N>2 -> N<=12")
    assert run(guard+"%query f 12 _\n%query f 13 _") == ["f 12 144", "no_answer"]
    assert run(guard+"%query f 12 _","--steps","8")==["budget_exhausted"]
for expr in ["D=X-4 -> D*D", "(X-4)*(X-4)", "(X-4)**2"]:
    program="%rule rootsI : between 0 9 X -> "+expr+"=K -> roots X K\n"
    got=run(program+"\n".join(f"%query all roots _ {k}" for k in range(27)))
    expected=[]
    for k in range(27):
        expected.extend([f"roots {n} {k}" for n in range(10) if (n-4)**2==k] or ["no_answer"])
    assert got==expected, (expr,got,expected)
k = 2**300 + 3
body = f"%rule go : (X+{k})*(X+{k}) = {(k+11)**2} -> wide X\n%query wide _"
assert run(body) == ["wide 11"]
assert sum(" := (+ " in line for line in run(body, "--anf")) == 1
assert run("%rule go : between 0 2 X -> X-1 < 1 -> test X\n%query all test _") == ["test 0","test 1"]
assert run("%rule go : T=X+1 -> T*T=9 -> r X\n%query r _") == ["r 2"]
assert run("%rule go : between 2 4 (X+1) -> f X\n%query all f _\n%query all f _") == ["f 1","f 2","f 3"]*2
assert run("%rule go : X+1 -> test X\n%query test 2",error=True)[0].endswith("undefined relation +/2")
assert "expected a relation" in run("%rule go : X -> bad X\n%query bad 1",error=True)[0]
assert run("%query all nth _ [1+2,2+2,1+2] 3") == ["nth 1 [3, 4, 3] 3","nth 3 [3, 4, 3] 3"]
assert run("%rule go : between 1 3 (X+1) -> between 2 4 (X+1) -> p X\n%query all p _") == ["p 1", "p 2"]
print("ANF: sharing, fresh scopes, signed intermediates, inverse calls and guards: pass")
# Replay answers from ordinary typed constructors. The type checker
# re-derives every index, including those computed by the constraint solver.
sq_sig = """square : nat -> nat -> type
sq : (0 n : nat) -> square n (mul n n)
"""
assert run(sq_sig+"%query square _ 144", "--proof") == ["%check (sq 12) : (square 12 144)"]
assert run(sq_sig+"%query square (-1) _") == ["no_answer"]
perm4="""perm4 : nat -> nat -> nat -> nat -> type = a b c d =>
  lt 0 a & lt a 5 & lt 0 b & lt b 5 & lt 0 c & lt c 5 & lt 0 d & lt d 5 &
  ne a b & ne a c & ne a d & ne b c & ne b d & ne c d
"""
assert run(perm4+"%query perm4 2 _ 4 1", "--proof") == ["%check decide : (perm4 2 3 4 1)"]
assert run("%query lt 4 8", "--proof") == ["%check decide : (lt 4 8)"]
assert run(perm4+"%check decide : not (perm4 1 1 3 4)")[-1] == "ok %check"
assert run("perm4 : type") == ["ok perm4"]
assert "unknown LF name perm9" in run("%check decide : perm9 1 2 3 4 5 6 7 8 9",error=True)[0]
assert "typed LF" in run("%rule f : opaque 1\n%query opaque 1", "--proof",error=True)[0]
assert "type mismatch" in run(sq_sig+"%check sq 10 : square 10 101",error=True)[0]
assert run("""vec : nat -> type
keep : (0 n : nat, x y : vec n) -> vec n = n x y => y
%check keep : (0 n : nat, x : vec n, y : vec n) -> vec n""")[-1]=="ok %check"
assert run("""alpha : type
a : alpha
p : alpha -> type
pa : p a
q : alpha -> type
via : (0 x : alpha) -> p x -o q x
%query q _""", "--proof")==["%check (via a pa) : (q a)"]
vs = source("vector-sudoku")
answer, = run(vs)
rows = ["(digits " + " ".join(map(str, cells[i:i+9])) + ")" for i in range(0,81,9)]
assert answer == "puzzle (board " + " ".join(rows) + ")"
vc, = run(vs, "--proof")
assert vc.count("decide") == 27 and vc.endswith(" : (" + answer + ")")
assert run(vs.split("%query")[0] + vc)[-1] == "ok %check"
assert run(vs.replace("_ _ _ _ _ 3 _ 8 5","_ _ _ _ _ 3 3 8 5")) == ["no_answer"]
print("Vector Sudoku: agrees with the scalar solution, replays all 27 premises")
# Compare all 24 solutions, not just the first path. Check that the
# optimization does not depend on names, ordering or left association.
all4 = "%query all perm4 _ _ _ _"
expected4 = ["perm4 " + " ".join(map(str,p)) for p in itertools.permutations(range(1,5))]
assert run(perm4+all4) == expected4
assert run(perm4+all4, "--no-jit") == expected4
assert run(perm4+"%query perm4 2 _ 4 1", "--proof", "--no-jit") == [
    "%check decide : (perm4 2 3 4 1)"]
assert run(perm4+all4,"--anf")[1].startswith("  (permutation ")
assert not any("permutation" in x for x in run(perm4+all4,"--anf","--no-jit"))
for decl in [perm4, perm4.replace("ne a d","ne d a"), perm4.replace("lt 0 a & lt a 5 & lt 0 b","lt 0 b & (lt 0 a & lt a 5)")]:
    decl=decl.replace("perm4","homes")
    proof="\n".join(run(decl,"--jit-proof"))
    assert proof.startswith("%check") and run(decl+proof)[-1] == "ok %check"
    assert run(decl+all4.replace("perm4","homes")) == [a.replace("perm4","homes") for a in expected4]
    assert "type mismatch" in run(decl+proof.replace("lt arg0 5","lt arg0 6",1),error=True)[0]
# Search cannot override a declared LF relation. An explicit extra LF
# assumption still changes the signature and prevents specialization.
for opts in [(), ("--jit-proof",), ("--no-jit",)]:
    assert "cannot conclude LF name perm4" in run(
        perm4+"%rule extra : perm4 1 1 1 1\n"+all4,*opts,error=True)[0]
for weakened in [perm4.replace(" & ne c d",""),perm4.replace("ne c d","ne a b"),
                 perm4.replace("lt c 5","lt c 6"),perm4.replace("ne c d","ne c c"),
                 perm4.replace("ne c d","ne c d & lt a b"),perm4+"extra : perm4 1 1 1 1\n"]:
    assert run(weakened, "--jit-proof")==[]
    assert run(weakened+all4)==run(weakened+all4,"--no-jit")
assert run(perm4.replace(" & ne c d","")+"%query perm4 1 2 3 3")==["perm4 1 2 3 3"]
assert run(sig+"%query perm9 1 2 3 4 5 6 7 8 _", "--no-jit")==["perm9 1 2 3 4 5 6 7 8 9"]
assert run(sig+"\n".join(run(s,"--jit-proof")))[-1]=="ok %check"
# A shared explicit proof prevents the singleton optimization, with
# or without a query. A pair can use a proof of either component.
alias = perm4 + "other : nat -> nat -> nat -> nat -> type = perm4\nextra : other 1 1 1 1\n"
assert run(alias, "--jit-proof") == []
assert run(alias + "%query perm4 1 1 1 1", "--proof") == ["%check extra : (perm4 1 1 1 1)"]
decisions = """a : nat -> type = x => lt x 2
b : nat -> type = a
extra : a 5
call : nat -> type
use : b X -o call X
guard : nat -> type
guarded : (b X & lt 0 1) -o guard X
%query all call _
%query all guard _"""
closed = decisions.split("%query")[0] + "%check (guarded {5} <extra, decide>) : guard 5"
assert run(closed)[-1] == "ok %check"
assert "type mismatch" in run(closed.replace("type = a", "type = x => lt x 3"), error=True)[0]
assert run(decisions) == ["call 0", "call 1", "call 5", "guard 0", "guard 1", "guard 5"]
assert run(decisions.replace("type = a", "type = x => lt x 3")) == [
    "call 0","call 1","call 2","guard 0","guard 1","guard 2"]
# An unrelated proof and an incompatible literal both leave the
# long product arithmetic. Admission must not rescan every suffix.
tree = "lt x 2 & (" * 191 + "lt x 2" + ")" * 191
for unrelated in ("ne 0 1", "lt 0 9"):
    window = f"other : {unrelated}\nwindow : nat -> type = x => {tree}\n%query window 1"
    assert "window %0" in run(window, "--anf", "--steps", "16000")
print("Permutation plans: both directions, replay, fallback, all 24 solutions, guard mutations passed")
# The LF law identifies satisfying tuples. Enumeration order is operational.
choices = source("choices")
fused = run(choices)
scalar = run(choices, "--no-jit")
assert sorted(fused) == sorted(scalar) == [
    "r 1 2 3 4", "r 2 1 3 4", "r 3 1 2 4", "r 3 2 1 4"]
for flags, answers in [((), fused), (("--no-jit",), scalar)]:
    assert run(choices.replace("%query all", "%query"), *flags) == answers[:1]
# A checked aggregate may prune branches. It must still use all caller
# premises and build the original inductive proof at a surviving leaf.
globals_lib = """%use constraints
guarded : nat -> nat -> nat -> type
admit : allDifferent [A,B,C] -o lt B A -o inDomain 1 3 [A,B,C] -o guarded A B C
conflict : nat -> nat -> type
crossed : allDifferent [A,B] -o lt A B -o lt B A -o conflict A B
"""
queries = """%query all guarded _ _ _
%query all permutation _ [1,_,3]
%query all permutation 2 [1|_]
%query all conflict _ _
"""
expected = ["guarded 2 1 3", "guarded 3 1 2", "guarded 3 2 1",
            "permutation 3 [1, 2, 3]", "permutation 2 [1, 2]", "no_answer"]
assert run(globals_lib + queries) == run(globals_lib + queries, "--no-jit") == expected
query = "%query guarded 3 1 _\n%query permutation 3 [_,2,1]"
claims = run(globals_lib + query, "--proof")
assert claims == run(globals_lib + query, "--no-jit", "--proof")
assert run(globals_lib + "\n".join(claims))[-2:] == ["ok %check", "ok %check"]
# Capacity counts positions, including aliases, without giving a distinct
# proof for each way of naming the available slots.
capacity = """%use constraints
book : nat -> list nat -> type
reserve : inDomain 0 2 [A,B,C] -o atMost K [A,B,A,C] -o book K [A,B,C]
"""
for k in (1, 2, 3):
    query = capacity + f"%query all book {k} _"
    bookings = [f"book {k} {[a,b,c]}" for a,b,c in itertools.product(range(3), repeat=3)
                if max([a,b,a,c].count(i) for i in range(3)) <= k]
    assert sorted(run(query)) == sorted(run(query, "--no-jit")) == (bookings or ["no_answer"])
limits = """%use constraints
fit : nat -> type
withLimit : inDomain 0 3 [K] -o atMost K [0,0,7] -o fit K
%query all fit _
%query atMost 0 []
%query atMost 0 [0]
%query atMost 2 [1|_]
"""
assert run(limits) == run(limits, "--no-jit") == [
    "fit 2", "fit 3", "atMost 0 []", "no_answer", "atMost 2 [1]"]
# Caller aliases count even when the premise spells different names.
assert run(capacity + "%query all book 2 [X,X,_]") == ["no_answer"]
# Compare paid addresses and intervals with the original LF walk.
paid = capacity + "%query book 2 _"
assert run(paid, "--draw", "--seed", "1") == run(paid, "--no-jit", "--draw", "--seed", "1")
# An extra constructor at either depth changes the meaning of atMost.
extra = """%use constraints
allow : limitCopies 1 X 1 [X]
twice : nat -> type
dup : inDomain 0 1 [X] -o atMost 1 [X,X] -o twice X
%query all twice _
"""
assert run(extra) == run(extra, "--no-jit") == ["twice 0", "twice 1"]
assert run("%use constraints\nover : atMost 0 [7]\n%query atMost 0 [7]") == ["atMost 0 [7]"]
# Even when the two occurrences of A could occupy different slots in
# a relaxation, the same wire must supply both values to the proof.
split = """%use constraints
venue : nat -> type
play : inDomain 0 1 [A] -o atMost 2 [0,1,A,A] -o venue A
%query all venue _
"""
assert run(split) == run(split, "--no-jit") == ["no_answer"]
# Eight positions fill dates 0..3. The remaining games must both use
# date 4, which is forbidden by a separate team constraint.
venue = """%use constraints
venue : list nat -> type
pick : inDomain 0 3 [A,B,C,D,E,F,G,H] -o inDomain 0 4 [X,Y] -o
  atMost 2 [A,B,C,D,E,F,G,H,X,Y] -o allDifferent [X,Y] -o
  venue [A,B,C,D,E,F,G,H,X,Y]
%query venue _
"""
assert run(venue, "--steps", "2048") == ["no_answer"]
# Two pins fill day 0 and A uses both slots on day 1. T has no
# deadline. Giving X and Y different days requires at least day 3.
late = """%use constraints
play : list nat -> type
book : inDomain 0 1 [A] -o inDomain 0 2 [X,Y] -o
  atMost 2 [A,T,0,A,X,Y,0,T] -o allDifferent [X,Y] -o play [A,X,Y,T]
%query play _
"""
assert run(late) == ["no_answer"]
room = late.replace("0 2 [X,Y]", "0 3 [X,Y]")
for upper in (None, 8191):
    program = room if upper is None else room.replace(
        "book :", f"book : inDomain 0 {upper} [T] -o")
    plan, = run(program)
    assert plan.startswith("play ")
    a, x, y, t = ast.literal_eval(plan.removeprefix("play "))
    assert a == 1 and {x, y} == {2, 3} and t >= 4 and (upper is None or t <= upper)
# Shared query ports consume two places. A second wire is repeated
# within the group, and both must avoid a pair of pooled pins.
pin = 2**320 + 13
fresh = f"""%use constraints
slot : list nat -> type
pick : atMost 2 [A,B,{pin},{pin},C,C] -o allDifferent [B,C] -o
  lt {pin+1} A -o ne {pin+2} C -o slot [A,B,C]
%query slot [R,R,_]
"""
answer, = run(fresh)
a, b, c = ast.literal_eval(answer.removeprefix("slot "))
assert a == b and a > pin+1 and c not in (a, pin, pin+2)
assert run(fresh, "--witness")[0] == answer
with tempfile.TemporaryDirectory() as folder:
    evidence = Path(folder)/"proof"
    for mode in ("--proof", "--proof-graph"):
        evidence.write_text("\n".join(run(fresh, mode))+"\n")
        assert run(fresh, "--verify-proof", evidence) == ["verified 1 LF obligation"]
        run(fresh.replace("atMost 2", "atMost 1"), "--verify-proof", evidence, error=True)
# A natural completion cannot fill the first constructor's open token.
partial = """%use constraints
token : type
stamp : token
ticket : nat -> token -> type
later : atMost 2 [X,X,1,1] -o ticket X Y
"""
request = "%query ticket _ _"
assert run(partial + request) == ["unresolved"]
good = partial + "now : allDifferent [X,2] -o ticket X stamp\n" + request
label, value, token = run(good)[0].split()
assert label == "ticket" and int(value) != 2 and token == "stamp"
# Even a valid fresh assignment can need a proof deeper than the
# renderer supports. Keep the later clause and the unresolved case.
deep = f"""%use constraints
task : nat -> nat -> type
begin : atMost 2 [X,X,{pin},{pin}] -o lt 9 X -o task 0 X
step : lt 0 (add N 1) -o task N X -o task (add N 1) X
"""
request = "%query task 130 _"
def check_recursive_task(answer):
    label, level, value = answer.split()
    assert (label, level) == ("task", "130") and int(value) > 9 and int(value) != pin

candidate, = run(deep + request)
later = deep + "last : task 130 9\n" + request
answer, = run(later)
if candidate == "unresolved":
    assert answer == "task 130 9"
else:
    check_recursive_task(candidate)
    if answer != "task 130 9":
        check_recursive_task(answer)
with tempfile.TemporaryDirectory() as folder:
    evidence = Path(folder)/"proof"
    for mode in ("--proof", "--proof-graph"):
        evidence.write_text("\n".join(run(later, mode))+"\n")
        assert run(later, "--verify-proof", evidence) == ["verified 1 LF obligation"]
# A single witness gives no enumeration or paid address.
single = "%use constraints\n%query allDifferent [X,2]"
assert run(single.replace("%query ", "%query all ")) == ["unresolved"]
assert run(single, "--bits", "-")[0].endswith(" unresolved")
assert run("%use constraints\n%rule make : allDifferent [X,2] -o plain X\n"
           "%query plain _") == ["unresolved"]
# Moving a ninth game inside gives a shortage even without the team.
shortage = venue.replace("allDifferent [X,Y] -o", "").replace(
    "0 4 [X,Y]", "0 3 [X] -o inDomain 0 5 [Y]")
assert run(shortage, "--steps", "2048") == ["no_answer"]
# Repeated free wires and occupied values fail before expanding a proof.
assert run("%use constraints\n%query allDifferent [0,1,A,2,3,A]\n"
           "%query permutation 5 [1,2,_,4,4]", "--steps", "20") == ["no_answer"]*2
# The hidden 4 propagates to a second list. All assignments survive
# independently of which variable branches first.
overlap = """%use constraints
pick : nat -> nat -> nat -> nat -> nat -> type
choose : permutation 4 [A,B,C,D] -o ne A 4 -o ne B 4 -o ne C 4 -o
  inDomain 2 4 [E] -o allDifferent [D,E] -o ne E B -o pick A B C D E
%query all pick _ _ _ _ _
"""
assert sorted(run(overlap)) == sorted(run(overlap, "--no-jit")) == sorted(
    f"pick {a} {b} {c} 4 {e}" for a,b,c in itertools.permutations((1,2,3))
    for e in (2,3) if b != e)
# Checked predicate aliases also dispatch inside legacy rules. The legacy
# data comparison still distinguishes red from its transparent spelling.
bridge = ("color : type\nred : color\nalias : color = red\ngate : color -> nat -> type\n"
          "take : nat -> type = n => gate red n\none : gate red 1\ntwo : take 2\n"
          "%rule left : raw alias\n%rule emit : take N -> out N\n"
          "%rule guard : take N -> raw red -> dropped N\n")
assert run(bridge + "%query all out _\n%query dropped _") == ["out 1", "out 2", "no_answer"]

# Extending a helper invalidates pruning in both transitive callers.
extension = "%use constraints\nextra : apart 1 [1]\n%query permutation 2 [1,1]"
assert run(extension) == run(extension, "--no-jit") == ["permutation 2 [1, 1]"]
shadow = "%use lists\npermutation : nat -> list nat -> type\ncustom : permutation 2 [7,7]"
assert run(shadow + "\n%query permutation 2 [7,7]", "--proof") == [
    "%check custom : (permutation 2 [7, 7])"]
# An injective assignment requires at least as many available values as
# free cells. Occupied values outside the interval cost no slots.
holes = """%use constraints
seat : list nat -> type
allocate : allDifferent [100, A,B,C,D,E,F] -o inDomain 0 6 [A,B,C,D,E,F] -o
  seat [A,B,C,D,E,F]
%query seat _
"""
answer, = run(holes)
seats = ast.literal_eval(answer.removeprefix("seat "))
assert len(seats) == len(set(seats)) == 6 and set(seats) <= set(range(7))
# Five values for six wires. Allow ample room for domain propagation
# while excluding a traversal of all partial injections.
blocked = holes.replace("100,", "100,2,4,")
assert run(blocked, "--steps", "1024") == ["no_answer"]
# The union has a spare value and every value has at least two
# supports, yet the first seven cells must share six values.
crowded = """%use constraints
seat : list nat -> type
allocate : allDifferent [A,B,C,D,E,F,G,H,I] -o
  inDomain 0 9 [A,B,C,D,E,F,G,H,I] -o inDomain 0 5 [A,B,C,D,E,F,G] -o
  seat [A,B,C,D,E,F,G,H,I]
%query seat _
"""
def shift_dates(program):
    return re.sub(r"\b[0-9]+\b", lambda m: str(2**300 + int(m[0])), program)

for schedule in (crowded, shift_dates(crowded)):
    assert run(schedule, "--steps", "1024") == ["no_answer"]
# Exactly nine values and no forced placement. The same subset
# remains impossible when the group requires a permutation.
tight = crowded.replace("allDifferent", "permutation 9").replace("0 5", "1 6")
assert run(tight, "--steps", "1024") == ["no_answer"]
# Eight workers fill eight dates despite different days off. Neither X
# nor Z can use those dates, even though no individual domain lists all
# eight. The independent deadline rules out every completion.
slots = """%use constraints
shift : list nat -> type
roster : allDifferent [11,A,B,C,D,E,F,G,H,X,Z] -o
  inDomain 10 18 [A,B,C,D,E,F,G,H,Y] -o inDomain 10 20 [X,Z] -o
  ne A 10 -o ne B 12 -o ne C 13 -o ne D 14 -o
  ne E 15 -o ne F 16 -o ne G 17 -o ne H 18 -o
  lt X Y -o shift [A,B,C,D,E,F,G,H,X,Z,Y]
%query shift _
"""
# The same dates with a wider interval and explicit exclusions,
# or translated together beyond machine-sized endpoints.
extended = slots.replace("10 20 [X,Z]", "10 20 [X] -o inDomain 10 74 [Z]" +
                         "".join(f" -o ne Z {day}" for day in range(21, 75)))
# Z can have no deadline or a separate calendar. The eight workers
# still occupy every date on which X could meet the deadline.
open_test = slots.replace("10 20 [X,Z]", "10 20 [X]")
apart = open_test.replace("lt X Y", "inDomain 100 163 [Z] -o lt X Y")
for group in ("allDifferent", "atMost 1"):
    for schedule in (slots, extended, shift_dates(slots), open_test, apart):
        assert run(schedule.replace("allDifferent", group), "--steps", "2048") == ["no_answer"]
for lo in (0, 1000, 1 << 100):
    # Two wires share two nonconsecutive values. The third is forced
    # only when the union has exactly three members.
    for hi in (lo+3, lo+4):
        calls = f"""%use constraints
tri : nat -> nat -> nat -> type
seat : allDifferent [{lo+1},A,B,C] -o inDomain {lo} {hi} [A,B,C] -o
  ne A {lo+3} -o ne B {lo+3} -o tri A B C
%query all tri _ _ _
"""
        rows = sorted(f"tri {a} {b} {c}" for a,b,c in itertools.permutations(range(lo,hi+1),3)
                      if lo+1 not in (a,b,c) and lo+3 not in (a,b))
        assert sorted(run(calls)) == sorted(run(calls, "--no-jit")) == rows
ls = source("list-sudoku")
solved, = run(ls)
assert solved.startswith("sudoku ")
grid = ast.literal_eval(solved[7:])
check_grid(grid, 3, clues)
assert list(itertools.chain.from_iterable(grid)) == cells
assert run(ls.replace("_,_,3,  _,8,5", "_,_,3,  3,8,5")) == ["no_answer"]
assert run(ls.replace("_,_,3,  _,8,5", "_,_,3,  _,8")) == ["no_answer"]
print("List Sudoku: 81 matching cells, public clues, contradiction and malformed row passed")
layout = source("grid_layout")
def compare_layout(goal, primitive):
    a = run(layout + "%query all " + goal)
    b = run("%query all " + primitive)
    assert [x.split(" ",1)[-1] for x in a] == [x.split(" ",1)[-1] for x in b]
for a in ["[]","[[],[]]","[[1,2,3],[4,5,6]]","[[1,2],[3]]","[[],[1]]"]:
    compare_layout(f"columns {a} _", f"column {a} _")
for n in (1,2,3):
    k=n*n
    a=[list(range(r*k, (r+1)*k)) for r in range(k)]
    compare_layout(f"blocks {n} {a} _", f"boxes {n} {a} _")
    boxes = [[a[r*n+i][c*n+j] for i in range(n) for j in range(n)]
             for r in range(n) for c in range(n)]
    assert run(layout + f"%query all blocks {n} _ {boxes}") == [f"blocks {n} {a} {boxes}"]
assert run(layout+"%query blocks 2 [[1,2],[3,4]] _") == ["no_answer"]
assert run(layout+"%query blocks 0 [] _") == ["no_answer"]
assert run(layout+"%query all columns _ [[1,4],[2,5],[3,6]]") == [
    "columns [[1, 2, 3], [4, 5, 6]] [[1, 4], [2, 5], [3, 6]]"]
assert run(layout+"%query columns [[X,X]] [[1],[2]]") == ["no_answer"]
assert run(layout+"%query groups {nat} 0 2 2 [1,2,3] _") == ["no_answer"]
assert run(layout+"%query all groups {nat} 0 2 2 _ [[1,2],[3,4]]") == [
    "groups {nat} 0 2 2 [1, 2, 3, 4] [[1, 2], [3, 4]]"]

# The generic layout and the specialized declaration use the same
# clues. Every row variable also occurs in a column and a box.
query = ls[ls.index("%query sudoku"):]
alternative = """%use constraints
sudoku : grid -> type
board : columns Rows Cols -o blocks 3 Rows Blocks -o
  each {row} Rows (permutation 9) -o each {row} Cols (permutation 9) -o
  each {row} Blocks (permutation 9) -o sudoku Rows
"""
shared = layout + alternative + query
assert run(shared) == [solved]
with tempfile.TemporaryDirectory() as d:
    graph = Path(d)/"layout.dag"
    graph.write_text("\n".join(run(shared, "--proof-graph"))+"\n")
    assert run(shared, "--verify-proof", graph) == ["verified 1 LF obligation"]
    run(shared.replace("_,_,3,  _,8,5", "_,_,3,  3,8,5"), "--verify-proof", graph, error=True)
term, = run(ls,"--proof")
assert term.startswith("%check (board {")
assert term.count("(columnCons ") == 9 and term.count("(boxes3 ") == 1
assert term.count("(bandCons ") == 9 and term.count("(eachCons ") == 27
assert term.count("(perm9_intro ") == 27 and term.count("decide") == 27
inferred = ls.replace("{Rows Cols Blocks} ->", "")
assert run(inferred, "--proof")==[term]
assert run(ls.split("%query")[0] + term)[-1]=="ok %check"
print("Source-defined columns and blocks: shapes, exact ordering and shared Sudoku cells passed")
print(f"PASS: {runs} isolated source runs")

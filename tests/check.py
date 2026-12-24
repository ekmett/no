"""Black-box tests. Every input is source text, never a solved matrix."""
import ast
import itertools
from pathlib import Path
import random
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
        file=Path(d)/'input.clank'
        file.write_text(s)
        result=subprocess.run([binary,*opts,file],text=True,cwd=d,
              env={"PATH":"/nonexistent","HOME":d},capture_output=True,timeout=45)
        assert result.returncode==(2 if error else 0), (s[:120],result.returncode,result.stderr[:400])
        return (result.stderr if error else result.stdout).splitlines()

def source(name):
    return (root/"examples"/(name+".clank")).read_text()

assert run(source('basics'))==[
    "square(12, 144)","no_answer","plus(3, 6, 9)",
    *[f"pick({i}, {10*i})" for i in range(1,5)],
    "total([3, 4, 5], 12)", "map([1, 2, 3], plus(10), [11, 12, 13])",
    "append([], [1, 2, 3], [1, 2, 3])", "append([1], [2, 3], [1, 2, 3])",
    "append([1, 2], [3], [1, 2, 3])", "append([1, 2, 3], [], [1, 2, 3])",
    "fact(10, 3628800)", "triples(3, 4, 5)", "triples(6, 8, 10)"]
assert run(source('structured'))==[
    "tree([[[0, 0], 0], 0], 3)", "red([[[0, 1], 1], 0], 0)",
    "rev([1, 2, 3], [3, 2, 1])", "check(8, 50)",
    "nth(1, [5, 7, 5], 5)", "nth(3, [5, 7, 5], 5)",
    "chunk(2, [1, 2, 3, 4], [[1, 2], [3, 4]])",
    "column([[1, 2, 3], [4, 5, 6]], [[1, 4], [2, 5], [3, 6]])",
    *[f"permutation(3, {list(perm)})" for perm in itertools.permutations([1,2,3])]]
a=1234567890123456789012345678901234567890
b=1234567
assert run(source('inverse'))==["square(12, 144)","no_answer","affine(12, 43)","no_answer",
    f"divide({a}, {b}, {a//b}, {a%b})"]
print("clauses, backtracking, callbacks, lists, trees, SK, arithmetic inversion: pass")
# Check a fresh relation, with arbitrary seeds and a guard that invalidates the rewrite.
for i,j in [(0,1),(3,5),(4,4)]:
    program=f"""defrel foo(0,{i})
defrel foo(1,{j})
defrel foo(n,r) do n > 1 foo(n-1,u) foo(n-2,v) r = u + v end
"""
    vals=[i,j]
    for k in range(2,50):
        vals.append(vals[-2]+vals[-1])
    assert run(program+"".join(f"query foo({k},_)\n" for k in range(50)))==[f"foo({k}, {v})" for k,v in enumerate(vals)]
    assert run(program.replace("n > 1","n > 1 n < 6")+"query foo(6,_)")==["no_answer"]
x,y=0,1
for _ in range(10000):x,y=y,x+y
assert run(source("recurrence"))==["fib(12, 144)","no_answer",f"reduced(10000, {x%7919})",f"fib(10000, {x})"]
print(f"recurrences: 150 answers, 3 guarded exceptions, fib(10000) {x.bit_length()} bits & mod 7919: pass")
rng=random.Random(824)
program="defrel ops(a,b,s,d,m,q,r) do s=a+b d=a-b m=a*b q=a/b r=a%b end\n"
ans=[]
for k in (1,32,64,127,128,254,255,256,257,512,1024):
    for a,b in [(2**k-1,3),(rng.getrandbits(k),1+rng.getrandbits(k)),(-rng.getrandbits(k),13)]:
        program+=f"query ops({a},{b},_,_,_,_,_)\n"
        ans.append(f"ops({a}, {b}, {a+b}, {a-b}, {a*b}, {a//b}, {a%b})")
assert run(program)==ans
big=2**330+13
assert run(f"defrel sq(x,y) do y=x**2 end query sq(_,{big*big}) query sq(_,{big*big-1})")==[f"sq({big}, {big*big})","no_answer"]
print("wide signed add/subtract/multiply/divide/remainder and exact inverse squares: pass")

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
check_grid(ast.literal_eval(g[len('puzzle('):-1]),3,clues)
assert run(s.replace('_,_,3, _,8,5','_,_,3, 3,8,5'))==["no_answer"]
# A callback must preserve the permutation constraint even when it suspends.
assert run('defrel r(x) do each([x],permutation(3)) end query r([1,_,3])')==['r([1, 2, 3])']
assert run('query all permutation(3, [x,x,_])')==['no_answer']
assert run('query all between(1,3,_)')==[f'between(1, 3, {i})' for i in range(1,4)]
# New puzzle with no clues, generated only from the rules.
rules=s[s.index('defrel sudoku'):s.index('query puzzle')]
small=run(rules+'query all sudoku(_,2)')
assert len(small)==len(set(small))==288
for line in small: check_grid(ast.literal_eval(line[7:-4]),2,'')
print("Sudoku: 17-clue grid, impossible grid, 288 distinct 4x4 solutions: pass")
assert run("defrel a(x) do x=[x] end query a(_)")==["no_answer"]
assert run("defrel a(x) query a(_)")==["unresolved"]
assert run("defrel loop(x) do loop(x) end query loop(7)","--steps","32")==["budget_exhausted"]
assert "undefined relation" in run("query missing(1)",error=True)[0]
assert "missing end" in run("defrel r(x) do x = 2 query r(_)",error=True)[0]
assert run("defrel own(x,y) do y=x+1 end query own(8,_)","--witness")==["own(8, 9)","  line 1  own(8, 9)"]
# A local callback may be bound after its invocation. Distinct invocations
# get fresh variables. Negative tests check that clauses remain isolated.
assert run("""defrel test(x,y) do f(x) y=x+1 f=natural() end
query test(4,_)
query test(-1,_)""")==["test(4, 5)","no_answer"]
assert run('query array([a,b],[[1,2,3],[4,5,6]])')==['array([2, 3], [[1, 2, 3], [4, 5, 6]])']
assert run('query array([2,2],[[1,2],[3]])')==['no_answer']
assert run('query all_distinct([9,3,9])')==['no_answer']
assert run('query all_distinct([9,3,1])')==['all_distinct([9, 3, 1])']
assert run('defrel word("ab") query word(_)')==['word([97, 98])']
assert run('defrel pair(t) do t=[1,2,3] end query pair([1,9,3])')==['no_answer']
assert run("defrel even(0) defrel odd(1) defrel even(n) do n>1 odd(n-1) end defrel odd(n) do n>1 even(n-1) end query even(32) query odd(32)")==["even(32)","no_answer"]
pattern=[[(4*(r%4)+r//4+c)%16+1 for c in range(16)] for r in range(16)]
holes=[row[:] for row in pattern]
for r in range(16): holes[r][r]=None
resp=run(rules+"query sudoku("+str(holes).replace("None","_")+",4)")
assert resp==["sudoku("+str(pattern)+", 4)"]
print("callback scheduling, inferred shape, malformed lists, mutual recursion, 16x16 missing diagonal: pass")
# A-normalization is scoped to a single template. Observe the actual lowered
# operands as well as the answers, including when optimization is disabled.
assert run(source("inline")) == [
    "shifted(1)", "shifted(2)", "shifted(3)", "square_after_shift(2)",
    "two_roots(2)", "two_roots(8)"
]

sq = "defrel sq(x) do (x+1)*(x+1) = 9 end query sq(_)"
ir = run(sq, "--anf")
adds = [s for s in ir if " := +(" in s]
assert len(adds) == 1, ir
temp = adds[0].split()[0]
assert sum(f" := *({temp}, {temp})" in s for s in ir) == 1, ir
assert run(sq) == ["sq(2)"]
assert run("defrel sq(x) do (x+1)**2 = 9 end query sq(_)") == ["sq(2)"]
assert run("defrel share(x) do y=x+1 z=x+1 y*z=9 end query share(_)") == ["share(2)"]
assert run("query all between(2,4,x+1)") == [f"between(2, 4, {x})" for x in (2,3,4)]
assert run("defrel dom(x) do between(2,4,x+1) end query dom(1) query dom(4)") == ["dom(1)", "no_answer"]
assert run("defrel head(x+1,x) query head(5,_)") == ["head(5, 4)"]
assert run("defrel yes(3) defrel test(x) do yes(x+1) end query test(_)") == ["test(2)"]
assert run("defrel pick(x) do nth(x+1,[4,5,6],5) end query pick(_)") == ["pick(1)"]
assert run("defrel sel(x) do permutation(3,[1,x+1,3]) end query sel(_)") == ["sel(1)"]
assert run("defrel late(x,f) do f(x+1) f=between(2,4) end query all late(_,_)") == [
    f"late({i}, between(2, 4))" for i in [1,2,3]]
assert run("defrel r(t) do t=reify(2+2=7) end query r(_)") == ["r(9)"]
assert run("defrel z(x) do x=0*(_+1) end query z(_)") == ["z(0)"]
assert run("defrel z(x) do x=1/(x-x) end query z(3)") == ["no_answer"]
assert run("defrel signed(x) do between(0,2,x) x-1<1 end query all signed(_)") == ["signed(0)","signed(1)"]
assert run("defrel more(x) do x=(2+3)*(3+2) end query more(_)") == ["more(25)"]
assert run("defrel raw(a,b) do a=_+1 b=_+1 end query raw(2,3)") == ["raw(2, 3)"]
assert len([s for s in run("defrel raw(a,b) do a=_+1 b=_+1 end", "--anf") if " := +(" in s]) == 2
# Ordinary calls must not be shared even when their arguments are identical.
assert run("defrel f(1) defrel f(1) defrel t(x) do f(x) f(x) end query all t(_)")==["t(1)"]*4
assert run("defrel inc(x,y) do y=x+1 end query map([1,3,5],inc(),_)")==["map([1, 3, 5], inc(), [2, 4, 6])"]
assert run("defrel f(x,y) do y=x+1 end defrel g(x,y) do y=x+1 end query f(2,_) query g(3,_)")==["f(2, 3)", "g(3, 4)"]
# Both spellings must use the jump under a tiny budget. Extra guards must
# force ordinary resolution and must still reject the forbidden input.
for use in ["f(n-1,a) f(n-2,b)", "u=n-1 f(u,a) v=n-2 f(v,b)"]:
    base="defrel f(1,1) defrel f(2,1) defrel f(n,x) do n>2 "+use+" x=a+b end "
    assert run(base+"query f(10000,_)","--steps","8") == [f"f(10000, {x})"]
    guard=base.replace("n>2","n>2 n<=12")
    assert run(guard+"query f(12,_) query f(13,_)") == ["f(12, 144)", "no_answer"]
    assert run(guard+"query f(12,_)","--steps","8")==["budget_exhausted"]
# Check bounded enumeration on both sides of the origin. Named and inline
# must agree, including negative intermediate values and repeated roots.
for expr in ["d=x-4 d*d", "(x-4)*(x-4)", "(x-4)**2"]:
    program="defrel roots(x,k) do between(0,9,x) "+expr+"=k end "
    got=run(program+" ".join(f"query all roots(_,{k})" for k in range(27)))
    expected=[]
    for k in range(27):
        expected.extend([f"roots({n}, {k})" for n in range(10) if (n-4)**2==k] or ["no_answer"])
    assert got==expected, (expr,got,expected)
# Constants are interned by numeric value, even when their magnitude is
# stored out of line. Nested scopes must still have fresh variables.
k = 2**300 + 3
body = f"defrel wide(x) do (x+{k})*(x+{k}) = {(k+11)**2} end query wide(_)"
assert run(body) == ["wide(11)"]
assert sum(" := +(" in line for line in run(body, "--anf")) == 1
assert run("defrel test(x) do between(0,2,x) x-1 < 1 end query all test(_)") == ["test(0)","test(1)"]
assert run("defrel r(x) do t=x+1 t*t=9 end query r(_)") == ["r(2)"]
assert run("defrel f(x) do between(2,4,x+1) end query all f(_) query all f(_)") == ["f(1)","f(2)","f(3)"]*2
assert run("defrel test(x) do x+1 end query test(2)",error=True)[0].endswith("undefined relation +/2")
assert "expected a relation" in run("defrel bad(x) do x end query bad(1)",error=True)[0]
# Verify first-use order and distinct query frames with arithmetic in lists.
assert run("query all nth(_, [1+2,2+2,1+2], 3)") == ["nth(1, [3, 4, 3], 3)","nth(3, [3, 4, 3], 3)"]
assert run("defrel p(x) do between(1,3,x+1) between(2,4,x+1) end query all p(_)") == ["p(1)", "p(2)"]
print("ANF: shared IDs, fresh scopes, signed intermediates, inverse calls, callbacks, both recurrence paths: pass")
print(f"PASS: {runs} isolated source runs. Empty cwd, empty home, no other executables on PATH.")

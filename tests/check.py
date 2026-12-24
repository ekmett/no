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
        file=Path(d)/'input.no'
        file.write_text(s)
        result=subprocess.run([binary,*opts,file],text=True,cwd=d,
              env={"PATH":"/nonexistent","HOME":d},capture_output=True,timeout=45)
        assert result.returncode==(2 if error else 0), (s[:120],result.returncode,result.stderr[:400])
        return (result.stderr if error else result.stdout).splitlines()

def source(name):
    return (root/"examples"/(name+".no")).read_text()


assert run("NO-COLUMNS-1 2 1 1 0 0 7 9 x") == ["NO-COLUMNS-1 1 2"]
assert run(source("basics")) == [
    "square 12 144", "no_answer", "plus 3 6 9",
    *[f"pick {i} {10*i}" for i in range(1,5)],
    "total [3, 4, 5] 12", "map [1, 2, 3] (plus 10) [11, 12, 13]",
    "append [] [1, 2, 3] [1, 2, 3]", "append [1] [2, 3] [1, 2, 3]",
    "append [1, 2] [3] [1, 2, 3]", "append [1, 2, 3] [] [1, 2, 3]",
    "fact 10 3628800", "triples 3 4 5", "triples 6 8 10"]
assert run(source("structured")) == [
    "tree [[[0, 0], 0], 0] 3", "red [[[0, 1], 1], 0] 0",
    "rev [1, 2, 3] [3, 2, 1]", "residual 8 50",
    "nth 1 [5, 7, 5] 5", "nth 3 [5, 7, 5] 5",
    "chunk 2 [1, 2, 3, 4] [[1, 2], [3, 4]]",
    "column [[1, 2], [3, 4]] [[1, 3], [2, 4]]",
    *[f"permutation 3 {list(p)}" for p in itertools.permutations([1,2,3])]]
a=1234567890123456789012345678901234567890
b=1234567
assert run(source('inverse')) == ["square 12 144","no_answer","affine 12 43","no_answer",
    f"divide {a} {b} {a//b} {a%b}"]
print("clauses, backtracking, callbacks, lists, trees, SK, arithmetic inversion: pass")
for i,j in [(0,1),(3,5),(4,4)]:
    program=f"""%rule base : foo 0 {i}.
%rule next : foo 1 {j}.
%rule step : ?n > 1 -> foo (?n-1) ?u -> foo (?n-2) ?v -> ?r = ?u + ?v -> foo ?n ?r.
"""
    vals=[i,j]
    for k in range(2,50):
        vals.append(vals[-2]+vals[-1])
    assert run(program+"".join(f"%query foo {k} _.\n" for k in range(50))) == [
        f"foo {k} {v}" for k,v in enumerate(vals)]
    assert run(program.replace("?n > 1","?n > 1 -> ?n < 6")+"%query foo 6 _.") == ["no_answer"]
x,y=0,1
for _ in range(10000):x,y=y,x+y
assert run(source("recurrence")) == ["fib 12 144","no_answer",f"reduced 10000 {x%7919}",f"fib 10000 {x}"]
print(f"recurrences: 150 answers, 3 guarded exceptions, fib(10000) {x.bit_length()} bits & mod 7919: pass")


def number(n):
    return f"({n})" if n < 0 else str(n)


rng=random.Random(824)
program="""%rule calc : ?s=?a+?b -> ?d=?a-?b -> ?m=?a*?b -> ?q=?a/?b -> ?r=?a%?b ->
  ops ?a ?b ?s ?d ?m ?q ?r.
"""
ans=[]
for k in (1,32,64,127,128,254,255,256,257,512,1024):
    for a,b in [(2**k-1,3),(rng.getrandbits(k),1+rng.getrandbits(k)),(-rng.getrandbits(k),13)]:
        program+=f"%query ops {number(a)} {b} _ _ _ _ _.\n"
        ans.append("ops "+" ".join(map(number,[a,b,a+b,a-b,a*b,a//b,a%b])))
assert run(program)==ans
big=2**330+13
assert run(f"%rule sqI : ?y=?x**2 -> sq ?x ?y. %query sq _ {big*big}. %query sq _ {big*big-1}.")==[
    f"sq {big} {big*big}","no_answer"]
print("wide signed arithmetic and exact inverse squares: pass")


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
assert certificate.endswith(" : ("+g+").") and certificate.count("decide")==27
assert run(sig+certificate)[-1]=="ok %check"
assert "type mismatch" in run(sig+certificate.replace("(grid 9 8","(grid 9 9"),error=True)[0]
assert run(sig+"%query row 1 2 3 4 5 6 7 8 _.")==["row 1 2 3 4 5 6 7 8 9"]
assert run(sig+"%query row 1 2 3 4 5 6 7 8 8.")==["no_answer"]
assert run(sig+"%query row 1 2 3 4 5 6 7 ?a ?a.")==["no_answer"]
assert "wrong polarity" in run(sig+"%check decide : Perm9 1 1 3 4 5 6 7 8 9.",error=True)[0]
assert "wrong polarity" in run(sig+"%check decide : Perm9 0 1 2 3 4 5 6 7 8.",error=True)[0]
assert run('%rule go : each [?x] (permutation 3) -> r ?x. %query r [1,_,3].')==['r [1, 2, 3]']
assert run('%query all permutation 3 [?x,?x,_].')==['no_answer']
assert run('%query all between 1 3 _.')==[f'between 1 3 {i}' for i in range(1,4)]
rules=source('grids')
small=run(rules+'%query all sudoku _ 2.')
assert len(small)==len(set(small))==288
for line in small: check_grid(ast.literal_eval(line[7:-2]),2,'')
print("Sudoku: scalar LF proof, invalid rows, contradiction, 288 distinct 4x4 solutions: pass")
assert run("%rule go : ?x=[?x] -> a ?x. %query a _.")==["no_answer"]
assert run("%rule go : a ?x. %query a _.")==["unresolved"]
assert run("%rule go : loop ?x -> loop ?x. %query loop 7.","--steps","32")==["budget_exhausted"]
assert "undefined relation" in run("%query missing 1.",error=True)[0]
assert "expected '.'" in run("%rule go : r 2",error=True)[0]
assert run("%rule go : ?y=?x+1 -> own ?x ?y. %query own 8 _.","--witness")==["own 8 9","  line 1  own 8 9"]
assert run("""%rule go : ?f ?x -> ?y=?x+1 -> ?f=natural -> test ?x ?y.
%query test 4 _.
%query test (-1) _.""")==["test 4 5","no_answer"]
assert run('%query array [?a,?b] [[1,2,3],[4,5,6]].')==['array [2, 3] [[1, 2, 3], [4, 5, 6]]']
assert run('%query array [2,2] [[1,2],[3]].')==['no_answer']
assert run('%query all_distinct [9,3,9].')==['no_answer']
assert run('%query all_distinct [9,3,1].')==['all_distinct [9, 3, 1]']
assert run('%rule go : word "ab". %query word _.')==['word [97, 98]']
assert run('%rule go : ?t=[1,2,3] -> pair ?t. %query pair [1,9,3].')==['no_answer']
assert run("""%rule e0 : even 0. %rule o1 : odd 1.
%rule es : ?n>1 -> odd (?n-1) -> even ?n.
%rule os : ?n>1 -> even (?n-1) -> odd ?n.
%query even 32. %query odd 32.""")==["even 32","no_answer"]
pattern=[[(4*(r%4)+r//4+c)%16+1 for c in range(16)] for r in range(16)]
holes=[row[:] for row in pattern]
for r in range(16): holes[r][r]=None
resp=run(rules+"%query sudoku "+str(holes).replace("None","_")+" 4.")
assert resp==["sudoku "+str(pattern)+" 4"]
print("callbacks, inferred shape, malformed lists, mutual recursion, 16x16 missing diagonal: pass")
assert run(source("inline")) == [
    "shifted 1", "shifted 2", "shifted 3", "square_after_shift 2",
    "two_roots 2", "two_roots 8"
]
sq = "%rule go : (?x+1)*(?x+1) = 9 -> sq ?x. %query sq _."
ir = run(sq, "--anf")
adds = [s for s in ir if " := (+ " in s]
assert len(adds) == 1, ir
temp = adds[0].split()[0]
assert sum(f" := (* {temp} {temp})" in s for s in ir) == 1, ir
assert run(sq) == ["sq 2"]
assert run("%rule go : (?x+1)**2 = 9 -> sq ?x. %query sq _.") == ["sq 2"]
assert run("%rule go : ?y=?x+1 -> ?z=?x+1 -> ?y*?z=9 -> share ?x. %query share _.") == ["share 2"]
assert run("%query all between 2 4 (?x+1).") == [f"between 2 4 {i}" for i in (2,3,4)]
assert run("%rule go : between 2 4 (?x+1) -> dom ?x. %query dom 1. %query dom 4.") == ["dom 1", "no_answer"]
assert run("%rule go : head (?x+1) ?x. %query head 5 _.") == ["head 5 4"]
assert run("%rule yesI : yes 3. %rule go : yes (?x+1) -> test ?x. %query test _.") == ["test 2"]
assert run("%rule go : nth (?x+1) [4,5,6] 5 -> pick ?x. %query pick _.") == ["pick 1"]
assert run("%rule go : permutation 3 [1,?x+1,3] -> sel ?x. %query sel _.") == ["sel 1"]
assert run("%rule go : ?f (?x+1) -> ?f=between 2 4 -> late ?x ?f. %query all late _ _.") == [
    f"late {i} (between 2 4)" for i in [1,2,3]]
assert run("%rule go : ?t=reify (2+2=7) -> r ?t. %query r _.") == ["r 9"]
assert run("%rule go : ?x=0*(_+1) -> z ?x. %query z _.") == ["z 0"]
assert run("%rule go : ?x=1/(?x-?x) -> z ?x. %query z 3.") == ["no_answer"]
assert run("%rule go : between 0 2 ?x -> ?x-1<1 -> signed ?x. %query all signed _.") == ["signed 0","signed 1"]
assert run("%rule go : ?x=(2+3)*(3+2) -> more ?x. %query more _.") == ["more 25"]
raw = "%rule go : ?a=_+1 -> ?b=_+1 -> raw ?a ?b."
assert run(raw+" %query raw 2 3.") == ["raw 2 3"]
assert len([s for s in run(raw,"--anf") if " := (+ " in s]) == 2
assert run("%rule a : f 1. %rule b : f 1. %rule c : f ?x -> f ?x -> t ?x. %query all t _.")==["t 1"]*4
assert run("%rule go : ?y=?x+1 -> inc ?x ?y. %query map [1,3,5] inc _.")==["map [1, 3, 5] inc [2, 4, 6]"]
assert run("%rule u : ?y=?x+1 -> f ?x ?y. %rule v : ?y=?x+1 -> g ?x ?y. %query f 2 _. %query g 3 _.")==["f 2 3", "g 3 4"]
for use in ["f (?n-1) ?a -> f (?n-2) ?b", "?u=?n-1 -> f ?u ?a -> ?v=?n-2 -> f ?v ?b"]:
    base="%rule one : f 1 1. %rule two : f 2 1. %rule go : ?n>2 -> "+use+" -> ?x=?a+?b -> f ?n ?x."
    assert run(base+"%query f 10000 _.","--steps","8") == [f"f 10000 {x}"]
    guard=base.replace("?n>2","?n>2 -> ?n<=12")
    assert run(guard+"%query f 12 _. %query f 13 _.") == ["f 12 144", "no_answer"]
    assert run(guard+"%query f 12 _.","--steps","8")==["budget_exhausted"]
for expr in ["?d=?x-4 -> ?d*?d", "(?x-4)*(?x-4)", "(?x-4)**2"]:
    program="%rule rootsI : between 0 9 ?x -> "+expr+"=?k -> roots ?x ?k."
    got=run(program+" ".join(f"%query all roots _ {k}." for k in range(27)))
    expected=[]
    for k in range(27):
        expected.extend([f"roots {n} {k}" for n in range(10) if (n-4)**2==k] or ["no_answer"])
    assert got==expected, (expr,got,expected)
k = 2**300 + 3
body = f"%rule go : (?x+{k})*(?x+{k}) = {(k+11)**2} -> wide ?x. %query wide _."
assert run(body) == ["wide 11"]
assert sum(" := (+ " in line for line in run(body, "--anf")) == 1
assert run("%rule go : between 0 2 ?x -> ?x-1 < 1 -> test ?x. %query all test _.") == ["test 0","test 1"]
assert run("%rule go : ?t=?x+1 -> ?t*?t=9 -> r ?x. %query r _.") == ["r 2"]
assert run("%rule go : between 2 4 (?x+1) -> f ?x. %query all f _. %query all f _.") == ["f 1","f 2","f 3"]*2
assert run("%rule go : ?x+1 -> test ?x. %query test 2.",error=True)[0].endswith("undefined relation +/2")
assert "expected a relation" in run("%rule go : ?x -> bad ?x. %query bad 1.",error=True)[0]
assert run("%query all nth _ [1+2,2+2,1+2] 3.") == ["nth 1 [3, 4, 3] 3","nth 3 [3, 4, 3] 3"]
assert run("%rule go : between 1 3 (?x+1) -> between 2 4 (?x+1) -> p ?x. %query all p _.") == ["p 1", "p 2"]
print("ANF: sharing, fresh scopes, signed intermediates, inverse calls and guards: pass")
# Replay answers from ordinary typed constructors. The type checker
# re-derives every index, including those computed by the constraint solver.
sq_sig = """square : nat -> nat -> type.
sq : pi (0 n : nat). square n (mul n n).
"""
assert run(sq_sig+"%query square _ 144.", "--proof") == ["%check (sq 12) : (square 12 144)."]
assert run(sq_sig+"%query square (-1) _.") == ["no_answer"]
perm4="""Perm4 : nat -> nat -> nat -> nat -> type = fn a b c d =>
 LT 0 a & LT a 5 & LT 0 b & LT b 5 & LT 0 c & LT c 5 & LT 0 d & LT d 5 &
 NE a b & NE a c & NE a d & NE b c & NE b d & NE c d.
"""
assert run(perm4+"%query Perm4 2 _ 4 1.", "--proof") == ["%check decide : (Perm4 2 3 4 1)."]
assert run("%query LT 4 8.", "--proof") == ["%check decide : (LT 4 8)."]
assert run(perm4+"%check decide : Not (Perm4 1 1 3 4).")[-1] == "ok %check"
assert run("Perm4 : type.") == ["ok Perm4"]
assert "unknown LF name Perm9" in run("%check decide : Perm9 1 2 3 4 5 6 7 8 9.",error=True)[0]
assert "typed LF" in run("%rule f : opaque 1. %query opaque 1.", "--proof",error=True)[0]
assert "type mismatch" in run(sq_sig+"%check sq 10 : square 10 101.",error=True)[0]
assert run("""Vec : nat -> type.
keep : pi (0 n : nat) (w x y : Vec n). Vec n = fn n x y => y.
%check keep : pi (0 n : nat) (w x : Vec n) (w y : Vec n). Vec n.""")[-1]=="ok %check"
assert run("""A : type.
a : A.
p : A -> type.
pa : p a.
q : A -> type.
via : pi (0 x : A). p x -o q x.
%query q _.""", "--proof")==["%check (via a pa) : (q a)."]
vs = source("vector-sudoku")
answer, = run(vs)
rows = ["(digits " + " ".join(map(str, cells[i:i+9])) + ")" for i in range(0,81,9)]
assert answer == "puzzle (board " + " ".join(rows) + ")"
vc, = run(vs, "--proof")
assert vc.count("decide") == 27 and vc.endswith(" : (" + answer + ").")
assert run(vs.split("%query")[0] + vc)[-1] == "ok %check"
assert run(vs.replace("_ _ _ _ _ 3 _ 8 5","_ _ _ _ _ 3 3 8 5")) == ["no_answer"]
print("Vector Sudoku: agrees with the scalar solution, replays all 27 premises")
# Compare all 24 solutions, not just the first path. Check that the
# optimization does not depend on names, ordering or left association.
all4 = "%query all Perm4 _ _ _ _."
expected4 = ["Perm4 " + " ".join(map(str,p)) for p in itertools.permutations(range(1,5))]
assert run(perm4+all4) == expected4
assert run(perm4+all4, "--no-jit") == expected4
assert run(perm4+"%query Perm4 2 _ 4 1.", "--proof", "--no-jit") == [
    "%check decide : (Perm4 2 3 4 1)."]
assert run(perm4+all4,"--anf")[1].startswith("  (permutation ")
assert not any("permutation" in x for x in run(perm4+all4,"--anf","--no-jit"))
for decl in [perm4, perm4.replace("NE a d","NE d a"), perm4.replace("LT 0 a & LT a 5 & LT 0 b","LT 0 b & (LT 0 a & LT a 5)")]:
    decl=decl.replace("Perm4","homes")
    proof="\n".join(run(decl,"--jit-proof"))
    assert proof.startswith("%check") and run(decl+proof)[-1] == "ok %check"
    assert run(decl+all4.replace("Perm4","homes")) == [a.replace("Perm4","homes") for a in expected4]
    assert "type mismatch" in run(decl+proof.replace("LT arg0 5","LT arg0 6",1),error=True)[0]
# Search cannot override a declared LF relation. An explicit extra LF
# assumption still changes the signature and prevents specialization.
for opts in [(), ("--jit-proof",), ("--no-jit",)]:
    assert "cannot conclude LF name Perm4" in run(
        perm4+"%rule extra : Perm4 1 1 1 1."+all4,*opts,error=True)[0]
for weakened in [perm4.replace(" & NE c d",""),perm4.replace("NE c d","NE a b"),
                 perm4.replace("LT c 5","LT c 6"),perm4.replace("NE c d","NE c c"),
                 perm4.replace("NE c d.","NE c d & LT a b."),perm4+"extra : Perm4 1 1 1 1."]:
    assert run(weakened, "--jit-proof")==[]
    assert run(weakened+all4)==run(weakened+all4,"--no-jit")
assert run(perm4.replace(" & NE c d","")+"%query Perm4 1 2 3 3.")==["Perm4 1 2 3 3"]
assert run(sig+"%query Perm9 1 2 3 4 5 6 7 8 _.", "--no-jit")==["Perm9 1 2 3 4 5 6 7 8 9"]
assert run(sig+"\n".join(run(s,"--jit-proof")))[-1]=="ok %check"
print("Permutation plans: both directions, replay, fallback, all 24 solutions, guard mutations passed")
# The LF law identifies satisfying tuples. Enumeration order is operational.
choices = source("choices")
fused = run(choices)
scalar = run(choices, "--no-jit")
assert sorted(fused) == sorted(scalar) == [
    "r 1 2 3 4", "r 2 1 3 4", "r 3 1 2 4", "r 3 2 1 4"]
for flags, answers in [((), fused), (("--no-jit",), scalar)]:
    assert run(choices.replace("%query all", "%query"), *flags) == answers[:1]
ls = source("list-sudoku")
solved, = run(ls)
assert solved.startswith("sudoku ")
grid = ast.literal_eval(solved[7:])
check_grid(grid, 3, clues)
assert list(itertools.chain.from_iterable(grid)) == cells
assert run(ls.replace("_,_,3,  _,8,5", "_,_,3,  3,8,5")) == ["no_answer"]
assert run(ls.replace("_,_,3,  _,8,5", "_,_,3,  _,8")) == ["no_answer"]
print("List Sudoku: 81 matching cells, public clues, contradiction and malformed row passed")
layout = source("layout").split("%query")[0]
def compare_layout(goal, primitive):
    a = run(layout + "%query all " + goal + ".")
    b = run("%query all " + primitive + ".")
    assert [x.split(" ",1)[-1] for x in a] == [x.split(" ",1)[-1] for x in b]
for a in ["[]","[[],[]]","[[1,2,3],[4,5,6]]","[[1,2],[3]]"]:
    compare_layout(f"columns {a} _", f"column {a} _")
for n in (1,2,3):
    k=n*n
    a=[list(range(r*k, (r+1)*k)) for r in range(k)]
    compare_layout(f"blocks {n} {a} _", f"boxes {n} {a} _")
assert run(layout+"%query blocks 2 [[1,2],[3,4]] _.") == ["no_answer"]
# Compare the independent search-only implementation against the
# typed derivation above, using exactly the same public clue pattern.
query = ls[ls.index("%query sudoku"):]
alternative = """%rule board : columns ?rows ?cols -> blocks 3 ?rows ?blocks ->
    each ?rows (permutation 9) -> each ?cols (permutation 9) ->
    each ?blocks (permutation 9) -> sudoku ?rows.
"""
assert run(layout + alternative + query) == [solved]
term, = run(ls,"--proof")
assert term.startswith("%check (board {")
assert term.count("(columnCons ") == 9 and term.count("(boxes3 ") == 1
assert term.count("(bandCons ") == 9 and term.count("(eachCons ") == 27
assert term.count("(perm9 ") == 27 and term.count("decide") == 27
inferred = ls.replace("pi {Rows Cols Blocks}.", "")
assert run(inferred, "--proof")==[term]
assert run(inferred.replace("Rows","?rows").replace("Cols","?cols").replace("Blocks","?blocks"),
           "--proof")==[term]
assert run(ls.split("%query")[0] + term)[-1]=="ok %check"
print("Source-defined columns and blocks: shapes, exact ordering and shared Sudoku cells passed")
print(f"PASS: {runs} isolated source runs")

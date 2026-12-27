"""Cross-check paths with rational arithmetic and with ordinary enumeration."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import itertools
import re
import subprocess
import sys
import tempfile

binary=Path(sys.argv[1]).resolve()
examples=Path(__file__).resolve().parents[1]/"examples"
runs=0


def run(src,*args,error=False):
    global runs
    runs+=1
    file.write_text(src)
    proc=subprocess.run([binary,*args,file],timeout=15,text=True,capture_output=True)
    if error:
        assert proc.returncode==2 and not proc.stdout
        return proc.stderr
    assert proc.returncode==0,(args,proc.stderr)
    return proc.stdout.splitlines()


def interval(s):
    m=re.fullmatch(r"([01]+|-) \[(\d+)/(\d+), (\d+)/(\d+)\) (.+)",s)
    assert m,s
    bits,lo,ld,hi,hd,result=m.groups()
    assert ld==hd and int(hi)==int(lo)+1
    left,right=Fraction(int(lo),int(ld)),Fraction(int(hi),int(hd))
    bits="" if bits=="-" else bits
    a=int(bits or "0",2)
    assert left<=Fraction(a,2**len(bits))<Fraction(a+1,2**len(bits))<=right
    return bits,left,right,result


with tempfile.TemporaryDirectory() as directory:
    file=Path(directory)/"bits.no"
    def endpoint(text):
        if text in ("0b1","0b0"):
            return Fraction(int(text[-1]))
        assert text.startswith("0b0."),text
        bits=text[4:]
        return Fraction(int(bits,2),1<<len(bits))
    def bounded(line):
        m=re.fullmatch(r"([01]+|-) \[([01b.]+), ([01b.]+)\) (.+)",line)
        assert m,line
        bits,left,right,result=m.groups()
        l,r=endpoint(left),endpoint(right)
        n=len(bits) if bits!="-" else 0
        x=int(bits,2) if n else 0
        assert l<=Fraction(x,1<<n)<Fraction(x+1,1<<n)<=r,line
        return bits,l,r,result
    def partition(rows):
        intervals=sorted((l,r) for _,l,r,_ in map(bounded,rows))
        assert intervals[0][0]==0 and intervals[-1][1]==1
        assert all(a[1]==b[0] for a,b in zip(intervals,intervals[1:]))
    # An unknown natural summand cannot reduce a positive offset.
    # A closed alias can hide the offset. Equality and zero remain live.
    for offset in ("9", "nine"):
        sig = ("u : type\np : nat -> type\nnine : nat = 9\n"
               f"shift : nat -> nat = i => add i {offset}\n"
               "step : {0 n : nat} -> (u -o u) -> p (shift n)\n")
        assert run(sig + "%query p 4") == ["no_answer"]
        small = sig + "ok : p 4\n%query all p 4"
        assert [bounded(row)[3] for row in run(small, "--bit-depth", "3")] == ["p 4"]
        assert run(sig + "%query p 9") == ["p 9"]
        assert run(sig + "%query p 11") == ["p 11"]
        assert run(sig.replace(f"add i {offset}", "add 0 i") + "%query p 0") == ["p 0"]

    # The first two choices fail a guard suspended before the call. Rewind
    # their numeric and alias bindings, then check both surviving proofs.
    bookings = """%use lists
offer : nat -> nat -> type
high : offer 4 1
same : offer X X
low : offer 2 5
last : offer 6 9
book : list nat -> nat -> type
select : lt A B -> offer A B -> book [A,B] (add A B)
"""
    all_books = bookings + "%query all book _ _"
    rows = run(all_books, "--witness")
    lines = {line.split()[0]: i for i, line in enumerate(bookings.splitlines(), 1)}
    expected = []
    evidence = Path(directory) / "booking.proof"
    for rule, a, b in [("low", 2, 5), ("last", 6, 9)]:
        goal = f"book [{a}, {b}] {a+b}"
        expected.append([goal, f"  line {lines['select']}  {goal}",
                         f"  line {lines[rule]}  offer {a} {b}"])
        single = bookings + f"%query book _ {a+b}"
        proof, = run(single, "--proof")
        assert proof.endswith(f" : ({goal})")
        evidence.write_text(proof + "\n")
        assert run(single, "--verify-proof", evidence) == ["verified 1 LF obligation"]
    assert sorted(rows[i:i+3] for i in range(0, len(rows), 3)) == sorted(expected)
    # P X is rewritten in place. After the nested alternatives for even,
    # the outer sibling must recover the original callback and argument.
    callbacks = """%use lists
even : nat -> type
two : even 2
four : even 4
odd : nat -> type
three : odd 3
pick : (0 f : nat -> type) -> type
first : pick even
second : pick odd
book : list nat -> type
select : pick P -> P X -> book [X]
%query all book _"""
    assert sorted(run(callbacks)) == ["book [2]", "book [3]", "book [4]"]

    # A delayed contradiction prunes the tied branch of ordinary DFS.
    # Both choices in that subtree still have decoder addresses.
    delayed = """%use constraints
wire : nat -> nat -> type
tied : wire X X
split : wire 0 1
flip : nat -> type
low : flip 0
high : flip 1
plan : nat -> nat -> nat -> type
go : allDifferent [A,B] -o wire A B -o flip C -o plan A B C
%query all plan _ _ _"""
    assert run(delayed) == ["plan 0 1 0", "plan 0 1 1"]
    assert run(delayed, "--bits", "0") == ["0 [0/2, 1/2) need_bit 2"]
    for bits in ("00", "01"):
        assert run(delayed, "--bits", bits)[0].endswith(" no_answer")
    # A live prefix retains the diagnostic from a missing producer.
    live = delayed.replace("low : flip 0\nhigh : flip 1", "").replace("plan _ _ _", "plan 0 1 _")
    assert "undefined relation flip/1" in run(live, error=True)

    # A joint path needs no synthesized prefix. Identically named
    # variables in separate queries still have independent scopes.
    def query_sequence():
        facts = "p : nat -> type\nq : nat -> type\np0 : p 0\np1 : p 1\nq2 : q 2\nq3 : q 3\n"
        pair = facts + "%query p X\n%query q X\n"
        expected = set(itertools.product(("p 0", "p 1"), ("q 2", "q 3")))
        checker = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else binary
        proof = Path(directory) / "pair.proof"
        def verify_pair(src, *flags):
            rows = run(src, *flags)
            starts = rows[::2]
            partition(starts)
            results = []
            for line, second in zip(starts, rows[1::2]):
                address, _, _, first = bounded(line)
                results.append((first, second))
                replay = ("--range", "--bits", address)
                assert run(pair, *replay) == [line, second]
                text = run(pair, *replay, "--proof")
                proof.write_text("\n".join(text) + "\n")
                expected_graph = subprocess.check_output(
                    [checker, "--compile-proof", proof, file], text=True, timeout=15)
                assert run(pair, *replay, "--proof-graph") == expected_graph.splitlines()
                assert run(pair, "--verify-proof", proof) == ["verified 2 LF obligations"]
            assert len(results) == len(expected) and set(results) == expected
        verify_pair(pair, "--bit-depth", "4")
        # A status name can be the answer of two distinct proofs.
        # The bounded walk sees both even without an explicit "all".
        goal = "no_answer : type\na : no_answer\nb : no_answer\n%query no_answer"
        rows = run(goal, "--bit-depth", "1")
        partition(rows)
        assert [bounded(row)[3] for row in rows] == ["no_answer", "no_answer"]
        assert len(run(goal, "--draw")) == 1
        forced = "u : type\ng : u\n%synth permit : u\n"
        filled = run(forced + goal, "--bit-depth", "1")
        assert sorted(row.split()[0] for row in filled[::2]) == sorted(row.split()[0] for row in rows)
        assert filled[1::2] == ["no_answer", "no_answer"]

        verify_pair(pair.replace("%query ", "%query all "), "--draw", "--seed", "4")
        assert "one typed scalar query" in run(pair, "--draw-answers", error=True)
        assert "requires a %synth" in run(pair, "--bits", "-", "--synth-depth", "1", error=True)
        assert "budget_exhausted" in run(pair, "--bits", "01", "--steps", "1", "--proof", error=True)

        # An empty second query discards the first claim, including
        # when there is no synthesis to retry.
        miss = pair.replace("q X", "q 7")
        for flags in [("--draw",), ("--bit-depth", "2")]:
            assert run(miss, *flags) == ["no_answer"]
            assert "no_answer" in run(miss, *flags, "--proof", error=True)

        # The second query keeps its choices after a higher-order proof.
        mixed = (facts + "u : type\ntoken : type\nlift : (u -o u) -> token\nwin : type\n"
                 "join : lt 1 2 -> token -> win\n%query win\n%query p _")
        graph = run(mixed, "--draw", "--seed", "5", "--proof-graph")
        proof.write_text("\n".join(graph) + "\n")
        subprocess.check_call([checker, "--verify-proof", proof, file], stdout=subprocess.DEVNULL,
                              timeout=15)

        # Raw answers remain available when one relation has no LF proof.
        raw = facts + "%rule visit : stop 7\n%query p X\n%query stop Y\n"
        assert run(raw, "--draw")[-1] == "stop 7"
        for flag in ("--proof", "--proof-graph"):
            assert "typed" in run(raw, flag, "--bits", "0", error=True)

    query_sequence()

    program=(examples/"bits.no").read_text()
    assert run(program,"--bits","-")==["- [0/1, 1/1) need_bit 3"]
    assert run(program,"--bits","01")==["01 [0/1, 1/1) need_bit 3"]
    assert run(program,"--bits","011111")==["011 [2/6, 3/6) pick 20"]
    assert run(program,"--bits","100")==["100 [3/6, 4/6) pick 21"]
    assert run(program,"--bit-depth","2")[-1]=="depth_exhausted"
    assert "binary prefix" in run(program,"--bits","012",error=True)
    assert run("%query permissible 4","--bits","0",error=True)
    for n in range(1,18):
        src=f"%query all between 1 {n} _"
        rows=run(src,"--bit-depth","7")
        values=[bounded(x) for x in rows]
        assert sorted((l,r) for _,l,r,_ in values)==[(Fraction(i*2**32//n,2**32),Fraction((i+1)*2**32//n,2**32)) for i in range(n)]
        assert Counter(v[3] for v in values)==Counter(run(src))
    for n,m in [(3,5),(5,2),(7,3),(4,4)]:
        src=(f"%rule pairs : between 1 {n} A -> between 1 {m} B -> pair A B\n"
             "%query all pair _ _")
        leaves=run(src,"--bit-depth","9")
        assert len(leaves)==n*m
        for line in leaves:
            prefix,l,r,result=bounded(line)
            assert abs(r-l-Fraction(1,n*m)) < Fraction(3,2**32)
            assert run(src,"--range","--bits",prefix)==[line]
        assert sorted(bounded(s)[-1] for s in leaves)==sorted(run(src))
    # Branch order is determined by the active domain heuristic.
    filtered="%rule ok : between 1 3 N -> N != 2 -> test N\n%query all test _"
    assert sorted(bounded(s)[-1] for s in run(filtered,"--bit-depth","2"))==["test 1","test 3"]
    first="%rule bad : 1=2 -> pick 0\n%rule good : pick 1\n%query pick _"
    assert run(first,"--bits","0")==["0 [0/2, 1/2) no_answer"]
    assert run(first,"--bit-depth","1")==["1 [0b0.1, 0b1) pick 1"]
    # Rigid constructor clashes can be skipped by DFS. Decoder addresses
    # still include failed clauses, in source order.
    colors = ("color : type\nred : color\nbox : color -> color\n"
              "pick : color -> nat -> type\n")
    hit = "ok : pick (box X) 1\n%query all pick (box red) _"
    miss = "bad : pick red 0\n"
    assert run(colors + miss + hit, "--bits", "0") == ["0 [0/2, 1/2) no_answer"]
    assert run(colors + miss + hit, "--bits", "1") == ["1 [1/2, 2/2) pick (box red) 1"]
    # A rigid clash should cost no more search steps than omitting that clause.
    answer = ["pick (box red) 1"]
    budget = next(str(n) for n in range(1, 100)
                  if run(colors + hit, "--steps", str(n)) == answer)
    assert run(colors + miss + hit, "--steps", budget) == answer
    # This constructor occurs only in a clause. Adding an unrelated
    # query must not teach search how to reject the same impossible head.
    unseen = colors + "blue : color\nbad : pick blue 0\n" + hit
    assert run(unseen, "--steps", budget) == answer
    assert run(unseen + "\n%query pick blue _", "--steps", budget) == answer + ["pick blue 0"]
    # A non-rigid head can reduce to the same value as a differently named one.
    aliases = ("a : nat = 3\nb : nat = add 1 2\np : nat -> type\nq : nat -> type\n"
               "accept : p a\nindirect : p b -> q 1\n%query all q _")
    assert run(aliases) == ["q 1"]
    # Transparent data fields reduce on either side of a choice without
    # moving paid addresses. A failed repeated parameter rolls back.
    named = colors + "alias : color = red\nyes : pick red 1\nalso : pick alias 2\n"
    pinned = named + "%query all pick red _"
    assert run(pinned) == ["pick red 1", "pick red 2"]
    assert run(pinned, "--bits", "0") == ["0 [0/2, 1/2) pick red 1"]
    assert run(pinned, "--bits", "1") == ["1 [1/2, 2/2) pick red 2"]
    assert run(named + "%query all pick _ _") == ["pick red 1", "pick alias 2"]
    pair = (colors + "blue : color\npair : color -> color -> color\n"
            "diag : color -> color = x => pair x x\n"
            "miss : pick (pair blue red) 1\nhit : pick (pair blue blue) 2\n"
            "%query all pick (diag X) _")
    assert run(pair) == ["pick (diag blue) 2"]
    assert run(pair, "--draw") == run(pair, "--draw", "--cold")
    assert run(pair, "--bits", "0") == ["0 [0/2, 1/2) no_answer"]
    assert run(pair, "--bits", "1") == ["1 [1/2, 2/2) pick (diag blue) 2"]
    # The first field fixes the subject of the generated eliminator.
    # Its constructor remains in the same paid position as a plain fact.
    pinned = """%data hue : type where
  hot : hue
  cold : hue
motive : (0 x : hue) -> type = x => hue
methods : hue & hue = <cold,hot>
choice : hue -> hue -> nat -> type
direct : choice cold hot 0
computed : choice X (hue_ind motive X methods) 1
"""
    all_pins = pinned + "%query all choice cold hot _"
    expected = ["choice cold hot 0", "choice cold hot 1"]
    assert run(all_pins) == run(all_pins, "--no-jit") == expected
    drawn = run(all_pins, "--draw")
    assert drawn == run(all_pins, "--draw", "--cold")
    assert sorted(bounded(x)[3] for x in drawn) == expected
    single = pinned + "%query choice cold hot _"
    assert run(single, "--bits", "1") == ["1 [1/2, 2/2) choice cold hot 1"]
    assert run(single.replace("<cold,hot>", "<hot,cold>"), "--bits", "1") == [
        "1 [1/2, 2/2) no_answer"]
    pin_proof = Path(directory) / "calculation.proof"
    for flag in ("--proof", "--proof-graph"):
        pin_proof.write_text("\n".join(run(single, "--bits", "1", flag)) + "\n")
        run(single, "--verify-proof", pin_proof)
        run(single, "--bits", "1", "--steps", "1", flag, error=True)

    # Erased input stays open until a separate coordinate determines it.
    ignore = (colors + "blue : color\nerase : color -> color = x => red\n"
              "p : color -> color -> type\nyes : p (erase blue) red\n")
    assert run(ignore + "%query p (erase X) _") == ["unresolved"]
    assert run(ignore + "%query p (erase X) X") == ["p (erase red) red"]
    assert run(ignore.replace("x => red", "x => x") + "%query p (erase X) X") == ["no_answer"]
    numeric = ("erase : nat -> nat = x => 0\np : nat -> nat -> type\n"
               "yes : p (erase 2) 1\n%query p (erase X) X")
    assert run(numeric) == ["p (erase 1) 1"]
    assert run(numeric, "--proof") == ["%check yes : (p (erase 1) 1)"]
    assert run("x : nat\ny : nat = x\np : nat -> type\nyes : p y\n%query p x") == ["p x"]
    # The same visible alias has two arities after delayed alignment.
    packing = ("box : type\npack : {0 i : nat} -> nat -> box\n"
               "alias : {0 i : nat} -> nat -> box = pack\nmaker : type = nat -> box\n")
    short = (packing + "p : {0 a : type} -> a -> nat -> type\n"
             "left : p {maker} (pack {3}) 1\nright : p {box} (pack {1} 3) 2\n")
    aligned = short + "%query all p (alias 3) _"
    assert run(aligned) == ["p {maker} (alias {3}) 1", "p {box} (alias {1} 3) 2"]
    assert run(aligned, "--draw") == run(aligned, "--draw", "--cold")
    single = short + "%query p (alias 3) _"
    graph = run(single, "--bits", "1", "--proof-graph")
    checked = Path(directory) / "aligned.proof"
    checked.write_text("\n".join(graph) + "\n")
    run(single, "--verify-proof", checked)
    # Alignment resizes the heap. Rebuild the fixed prefix using the
    # slots selected for each branch.
    nested = (packing + "holder : type\nwrap : {0 a : type} -> a -> holder\n"
              "tag : nat -> holder -> nat -> type\nview : holder -> nat -> type = tag 4\n"
              "left : view (wrap {maker} (pack {3})) 1\nright : view (wrap {box} (pack {1} 3)) 2\n")
    query = "%query all view (wrap (alias 3)) _"
    known = ["view (wrap {maker} (alias {3})) 1", "view (wrap {box} (alias {1} 3)) 2"]
    assert run(nested + query) == known
    assert run(nested + query, "--draw") == run(nested + query, "--draw", "--cold")
    # The observed type belongs to the matching declaration, even when
    # it uses the other spelling. An explicit tag still has to match.
    mixed = nested + "other : tag 4 (wrap {box} (pack {2} 3)) 3\n"
    for spelling in ("view", "tag 4"):
        call = mixed + query.replace("view", spelling)
        answers = known + ["view (wrap {box} (alias {2} 3)) 3"]
        assert run(call) == [answer.replace("view", spelling) for answer in answers]
        assert run(call, "--draw") == run(call, "--draw", "--cold")
    assert run(mixed + query.replace("view", "tag 5")) == ["no_answer"]
    # Either repeated field may supply the closed type. Both fields
    # must agree even if the caller has omitted the element type.
    linked = (packing + "holder : type\nwrap : {0 a : type} -> a -> holder\n"
              "pair : holder -> holder -> type\ntwice : holder -> type = x => pair x x\n"
              "clash : pair (wrap {maker} (pack {3})) (wrap {box} (pack {1} 3))\n")
    for args in ("x (wrap {maker} (pack {3}))", "(wrap {maker} (pack {3})) x"):
        call = linked + f"ok : (0 x : holder) -> pair {args}\n%query twice (wrap (alias 3))"
        assert run(call) == ["twice (wrap {maker} (alias {3}))"]
        assert run(call, "--bits", "0")[0].endswith(" no_answer")
        graph = run(call, "--bits", "1", "--proof-graph")
        checked.write_text("\n".join(graph) + "\n")
        run(call, "--verify-proof", checked)
        run(call.replace("(alias 3)", "(alias 2)"), "--verify-proof", checked, error=True)
    # An apparent recursive binding can disappear under a definition.
    # Reverse both the encounter order and the direction of the equations.
    cycle = ("color : type\nred : color\nbox : color -> color\n"
             "erase : color -> color{body}\neq : color -> color -> color -> color -> type\n"
             "ok : eq X X Y Y\n%query eq ")
    for sides in ("X (box (erase X)) red red", "X (box (erase Y)) Y (box X)",
                  "(box X) Y (box (erase Y)) X"):
        source = cycle.replace("{body}", " = x => red") + sides
        assert run(source)[0].startswith("eq ")
        checked.write_text("\n".join(run(source, "--proof-graph")) + "\n")
        run(source, "--verify-proof", checked)
        for definition in ("", " = x => x"):
            assert run(cycle.replace("{body}", definition) + sides) == ["no_answer"]
    select = ("color : type\nred : color\nbox : color -> color\n"
              "last : color -> color -> color = x => y => y\n"
              "same : color -> color -> type\nrefl : same X X\n"
              "%query same R (box (last R red))")
    assert run(select) == ["same (box red) (box (last (box red) red))"]
    pending = ("c : type\nbox : c -> c\nhide : (c -> c) -> c\nf : c -> c = x => hide (y => x)\n"
               "same : c -> c -> type\nok : same X X\n%query same X (box (f X))")
    assert run(pending) == ["unresolved"]
    # An unavailable representation leaves siblings live on a first
    # answer walk. Exact addresses and exhaustive requests cannot skip it.
    large = "(f " * 128 + "x" + ")" * 128
    value = f"b : type\nx : b\nf : b -> b\np : b -> type\ndeep : p {large}\n"
    # A shallow query can instead have a deep proof. No nested term
    # in the claim is responsible for this limit.
    rules = "".join(f"s{i} : type\n" for i in range(129)) + "leaf : s0\n"
    rules += "".join(f"step{i} : s{i-1} -o s{i}\n" for i in range(1,129))
    rules += "p : nat -> type\nhead : s128 -o p 1\n"
    for prefix, result, reason in [(value, "x", "certificate too deep"),
                                   (rules, "2", "derivation too deep")]:
        both = prefix + f"tiny : p {result}\n%query p _"
        witness = [f"%check tiny : (p {result})"]
        assert run(both) == [f"p {result}"]
        rows = run(both, "--bit-depth", "1")
        partition(rows)
        paths = {bounded(row)[3]: bounded(row)[0] for row in rows}
        assert set(paths) == {f"p {result}", "unresolved"}
        good, bad = paths[f"p {result}"], paths["unresolved"]
        forced = "u : type\ng : u\n%synth permit : u\n"
        filled = run(forced + both, "--bit-depth", "1")
        assert f"p {result}" in filled
        assert any(row.startswith(bad + " ") and row.endswith(" unresolved") for row in filled)
        assert run(both, "--bits", good, "--proof") == witness
        for mode in [(), ("--draw",), ("--draw", "--seed", "1"), ("--bit-depth", "1")]:
            assert run(both, *mode, "--proof") == witness
            graph = run(both, *mode, "--proof-graph")
            checked.write_text("\n".join(graph)+"\n")
            assert run(both, "--verify-proof", checked) == ["verified 1 LF obligation"]
        for output in [(), ("--proof",), ("--proof-graph",)]:
            assert reason in run(both, "--bits", bad, *output, error=True)
            assert reason in run(prefix+"%query p _", *output, error=True)
        assert reason in run(both.replace("%query", "%query all"), error=True)
    derivation = rules + "tiny : p 2\n%query p _"
    assert "derivation too deep" in run(derivation, "--draw-answers", error=True)
    mixed = "a : type\nfill : a\n%synth pick : a\n" + derivation
    assert run(mixed, "--proof") == ["pick = fill", "%check tiny : (p 2)"]
    assert "derivation too deep" in run(mixed.replace("%query", "%query all"), error=True)
    assert "derivation too deep" in run(mixed, "--draw-answers", error=True)
    boundary = rules + "%query s128"
    checked.write_text("\n".join(run(boundary, "--proof-graph")) + "\n")
    assert run(boundary, "--verify-proof", checked) == ["verified 1 LF obligation"]
    # Only the internal witness exceeds the display limit. Its answer
    # and partial trace must not appear before the short sibling.
    trace = (f"%rule inner : large {large}\n%rule left : large X -> q 0\n"
             "%rule right : q 1\n%query q _")
    assert run(trace) == ["q 0"]
    answer, step = run(trace, "--witness")
    assert answer == "q 1" and step.endswith("q 1")
    tiny = "%rule ok : q x\n%query q _"
    display = f"%rule bad : q {large}\n" + tiny
    assert run(display) == ["q x"]
    # Even giving each branch the cost of the small answer cannot
    # cover the failed traversal of the large term.
    cheap = next(n for n in range(1, 129) if run(tiny, "--steps", str(n)) == ["q x"])
    assert run(display, "--steps", str(2 * cheap)) == ["budget_exhausted"]
    # A ground answer beyond the output limit must never be counted as
    # a failed or unresolved branch, including during a finite census.
    nested = "(f " * 128 + "1" + ")" * 128
    deep = f"f : nat -> nat = n => n\np : nat -> type\nok : p {nested}\n%query p _"
    for flags in [(), ("--bits", "-"), ("--draw",)]:
        assert "too deep" in run(deep, *flags, error=True)
        assert "certificate too deep" in run(deep, *flags, "--proof", error=True)
    assert "certificate too deep" in run(deep, "--draw-answers", error=True)
    assert "answer too deep" in run(f"%rule ok : p {nested}\n%query p _", error=True)
    partial = f"%rule open : p {nested} X\n%rule done : p 1 2\n%query p _ _"
    assert run(partial) == ["p 1 2"]
    assert run(partial, "--bits", "0") == ["0 [0/2, 1/2) unresolved"]
    duplicated="%rule a : p 1\n%rule b : p 1\n%rule c : p 2\n%query all p _"
    assert Counter(bounded(s)[-1] for s in run(duplicated,"--bit-depth","8"))==Counter(["p 1","p 1","p 2"])
    # Proofs through an alias and through a hidden choice all establish
    # the same scalar judgment. Path sampling still sees every derivation.
    clauses=["a : p alias", "b : (0 i : nat) -> lt i 3 -> p 1",
             "c : p 2", "bad : lt 1 0 -> p 0"]
    def scalar(clauses):
        return "p : nat -> type\nalias = 1\n"+"\n".join(clauses)+"\n%query all p _"
    source=scalar(clauses)
    weighted=["--weight","a=2","--weight","b=4"]
    paths=run(source,"--draw",*weighted)
    assert Counter(bounded(row)[-1] for row in paths)==Counter({"p alias":1,"p 1":3,"p 2":1})
    # Two definitions of the same wide signed value must survive projection
    # rollback and share a key, regardless of constructor order.
    dealias=(f"x : int = sub 0 (add {2**270} 1)\ny : int = int_mul -1 (add 1 {2**270})\n"
             f"z : int = sub 0 {2**270}\np : int -> int -> type\n"
             "a : p x y\nb : p y x\nbad : p x z\n%query all p X X")
    expect=f"(-{2**270+1})"
    for opts in ([],["--cold"]):
        assert len(run(dealias,"--draw",*opts))==2
        assert run(dealias,"--draw-answers",*opts)==[f"p {expect} {expect}"]
    def classes(src,*args):
        file.write_text(src)
        result=subprocess.run([binary,"--draw-answers","--trace-draws",*args,file],
                              timeout=15,text=True,capture_output=True)
        assert result.returncode==0,result.stderr
        counts={v:(int(n),endpoint(m)) for n,m,v in re.findall(
            r"^class paths=(\d+) mass=([01b.]+) (.+)$",result.stderr,re.M)}
        summary=re.search(r"^support=(\d+) failed=(\d+) failed_mass=([01b.]+)$",result.stderr,re.M)
        assert summary and int(summary[1])==len(counts),result.stderr
        assert sum(m for _,m in counts.values())+endpoint(summary[3])==1
        selected=result.stdout.splitlines()
        draws=re.findall(r"^probability=1/(\d+) (.+)$",result.stderr,re.M)
        assert draws==[(str(len(counts)-i),a) for i,a in enumerate(selected) if counts]
        return selected,counts,(int(summary[2]),endpoint(summary[3]))
    # A still-free erased proof argument has the same named choices as
    # an ordinary premise. A pin discharges it before any fresh split.
    token = "token : type\ntick : token\ntock : token\n"
    family = "p : nat -> type\nyes : p 1\n"
    hidden = "hidden : (0 x : token) -> p 2\n%query all p _"
    erased = token + family + hidden
    premise = erased.replace("(0 x : token) ->", "token ->")
    for opts in [(), ("--weight", "tick=3")]:
        paths = run(premise, "--draw", *opts)
        assert paths == run(erased, "--draw", *opts) == run(erased, "--draw", "--cold", *opts)
    assert run(erased, "--witness") == run(premise, "--witness")
    pin = "fixed : token -> type\nonly : fixed tock\n"
    pinned = pin + family + hidden.replace("p 2", "fixed x -> p 2")
    assert run(token + pinned, "--bits", "1") == ["1 [1/2, 2/2) p 2"]
    shared = "same : token -> token -> type\nreflexive : same X X\n"
    two = hidden.replace("x : token", "x y : token")
    separate = token + family + two
    linked = token + shared + family + two.replace("p 2", "same x y -> p 2")
    # A new proof name gets its own address even when it unfolds to tick.
    alias = token + "another : token = tick\n" + family + hidden
    for src, witnesses in [(separate, 4), (linked, 2), (alias, 3)]:
        keys, counts, failed = classes(src, "--weight", "tick=3")
        assert sorted(keys) == ["p 1", "p 2"] and failed == (0, 0)
        assert counts["p 2"] == (witnesses, Fraction(1, 2))
    complete = run(linked, "--draw")
    for fuel in (1, 8, 32, 128, 512):
        rows = run(linked, "--draw", "--steps", str(fuel))
        if rows[-1] == "budget_exhausted":
            assert rows[:-1] == complete[:len(rows)-1]
        else:
            assert rows == complete
    assert "budget_exhausted" in run(linked, "--draw-answers", "--steps", "1", error=True)
    # The erased function admits the identity and both constant functions.
    product = erased.replace("x : token", "x : token -o token")
    assert sorted(run(product)) == ["p 1", "p 2", "p 2", "p 2"]
    assert classes(product)[1]["p 2"][0] == 3
    for src in ["token : type\n" + family + hidden, erased.replace("x : token", "x : nat")]:
        assert run(src) == ["p 1", "unresolved"]
        assert "unresolved" in run(src, "--draw-answers", error=True)
    # X must have one LF type. Each proof still gets its own interval
    # before the type selected by that proof is checked.
    def same_domain(signature, arms, request, answer):
        for order in (arms, arms[::-1]):
            source = signature + "\n".join(order) + "\n%query " + request
            accepted = str(order.index(arms[1]))
            rejected = str(1 - int(accepted))
            for flags in ([], ["--no-jit"]):
                assert run(source, *flags) == [answer]
                assert run(source.replace("query ", "query all "), *flags) == [answer]
            assert interval(run(source, "--bits", accepted)[0])[-1] == answer
            assert interval(run(source, "--bits", rejected)[0])[-1] == "no_answer"
            assert run(source, "--draw") == run(source, "--draw", "--cold")
            for mode in ("--proof", "--proof-graph"):
                proof = Path(directory) / "selected.proof"
                proof.write_text("\n".join(run(source, "--bits", accepted, mode)) + "\n")
                run(source, "--verify-proof", proof)

    ticket = ("%data ticket : type where\n  card : ticket\nother : type\n"
              "read : ticket -> nat = t => case t of\n  card => 7\n")
    same_domain(ticket + "gate : (0 t : type) -> t -> nat -> type\n",
                ["bad : gate other Z 7", "yes : gate ticket Y 7"],
                "gate T X (read X)", "gate ticket card (read card)")
    same_domain(ticket + "gate : {0 t : type} -> t -> nat -> type\n",
                ["bad : gate {other} Z 7", "yes : gate {ticket} Y 7"],
                "gate X (read X)", "gate {ticket} card (read card)")
    wrapped = ("ticket : type\ncard : ticket\nother : type\nout : type\nwrap : ticket -> out\n"
               "chosen : nat -> type = n => ticket\nwrong : nat -> type = n => other\n")
    same_domain(wrapped + "gate : out -> (0 t : type) -> t -> type\n",
                ["bad : gate (wrap card) (wrong 7) Z", "yes : gate (wrap card) (chosen 7) Y"],
                "gate (wrap X) T X", "gate (wrap card) (chosen 7) card")
    same_domain("%use lists\n" + wrapped + "gate : (0 t : type) -> t -> out -> type\n",
                ["bad : gate (list other) [Z] (wrap card)", "yes : gate (list ticket) [Y] (wrap card)"],
                "gate T [X] (wrap X)", "gate (list ticket) [card] (wrap card)")
    same_domain(("tag : nat -> type\nitem : tag 1\nout : type\nbox : tag 1 -> out\n"
                 "gate : (0 t : type) -> t -> out -> type\n"),
                ["bad : gate (tag 2) Z (box item)", "yes : gate (tag 1) Y (box item)"],
                "gate T X (box X)", "gate (tag 1) item (box item)")
    # Neither occurrence has a fixed type at the call site. The
    # certificate must agree on the type as well as the shared value.
    pair = "p : (0 t u : type) -> t -> u -> type\n"
    kinds = "a : type\nb : type\nx : a\ny : b\naa : type = a\n"
    same_domain(pair, ["bad : p nat int 1 1", "yes : p nat nat 1 1"],
                "p T U X X", "p nat nat 1 1")
    same_domain(kinds + pair, ["bad : p a b X Y", "yes : p a aa x x"],
                "p T U X X", "p a aa x x")
    same_domain(kinds + pair, ["bad : p a b X Y", "yes : p a aa x x"],
                "p a U X X", "p a aa x x")
    same_domain(kinds + "p : {0 t u : type} -> t -> u -> type\n",
                ["bad : p {a} {b} X Y", "yes : p {a} {aa} x x"],
                "p X X", "p {a} {aa} x x")
    same_domain("%use lists\n" + kinds + pair,
                ["bad : p (list a) (list (list b)) [X] [[Y]]",
                 "yes : p (list a) (list (list aa)) [x] [[x]]"],
                "p T U [X] [[X]]", "p (list a) (list (list aa)) [x] [[x]]")
    same_domain(kinds + "alias : type -> type = t => t\n"
                "p : (0 t u : type) -> alias t -> alias u -> type\n",
                ["bad : p a b X Y", "yes : p a aa x x"],
                "p T U X X", "p a aa x x")
    same_domain(kinds + "p : (0 t u v : type) -> t -> u -> v -> type\n",
                ["bad : p a aa b X X Y", "yes : p a aa a x x x"],
                "p a aa V X X X", "p a aa a x x x")
    # An occurrence can occupy a whole dependent field, with an open
    # type argument under a constructor, or with a selected value index.
    same_domain("%use lists\n" + kinds + pair,
                ["bad : p (list a) (list b) [X] [Y]",
                 "yes : p (list a) (list aa) [x] [x]"],
                "p (list T) (list U) X X", "p (list a) (list aa) [x] [x]")
    same_domain("%use lists\n" + kinds + "p : (0 t u : type) -> list t -> list u -> type\n",
                ["bad : p a b [X] [Y]", "yes : p a aa [x] [x]"],
                "p T U X X", "p a aa [x] [x]")
    same_domain("tag : nat -> type\nz : tag 1\np : (0 i j : nat) -> tag i -> tag j -> type\n",
                ["bad : p 1 2 X Y", "yes : p 1 1 z z"], "p I J X X", "p 1 1 z z")
    # A clause also selects whether pack is a partial or saturated
    # application. The type check uses that alignment's actual slots.
    same_domain("box : type\nmaker : type = nat -> box\npack : {0 i : nat} -> nat -> box\n"
                "p : (0 t u : type) -> t -> u -> nat -> type\n",
                ["bad : p maker int (pack {3}) 7 7", "yes : p box nat (pack {1} 3) 7 7"],
                "p T U (pack 3) X X", "p box nat (pack {1} 3) 7 7")
    # Incompatible types in one branch do not link independent
    # parameters in the query.
    same_domain(kinds + "p : (0 t u : type) -> t -> u -> a -> b -> type\n",
                ["bad : p a a X Y x y", "yes : p a b x y x y"],
                "p T U X Y X Y", "p a b x y x y")
    # A common syntactic parameter can be erased. The other parameters
    # are independent even though all domains have the same rigid head.
    # Keep the list spine short enough for debug builds.
    dense = ("%use lists\ntag : nat -> type\nx1 : tag 1\nx2 : tag 2\nout : type\n"
             "pick : nat -> nat -> nat = ignored i => i\n"
             "box : (0 j i : nat) -> tag (pick j i) -> out\n"
             "fix1 : tag 1 -> out\nfix2 : tag 2 -> out\np : list (list out) -> type\n")
    def blocks(items):
        return "[" + ", ".join("[" + ", ".join(items[i:i+16]) + "]"
                               for i in range(0, len(items), 16)) + "]"
    for values in [[1] * 512, [1, 2] * 256]:
        fact = "p " + blocks([f"box 0 {n} x{n}, fix{n} x{n}" for n in values])
        ask = "p " + blocks([f"box J I{i} X{i}, fix{n} X{i}" for i, n in enumerate(values)])
        assert run(dense + f"yes : {fact}\n%query {ask}") == [fact]
    # The same selected parameter can occur at distinct rigid indices.
    # Compare the fields before grouping residual open equations.
    tags = "tag : nat -> nat -> type\nx : tag 1 1\ny : tag 2 2\n"
    same_domain(tags + "p : (0 t u : nat) -> tag t 1 -> tag u 2 -> tag 1 1 -> tag 2 2 -> type\n",
                ["bad : p 1 1 X Y x y", "yes : p 1 2 x y x y"],
                "p T U X Y X Y", "p 1 2 x y x y")
    same_domain(tags + "constant : nat -> nat = ignored => 2\n"
                "p : (0 t : nat) -> tag t 1 -> tag (constant t) 2 -> tag 1 1 -> tag 2 2 -> type\n",
                ["bad : p 2 X Y x y", "yes : p 1 x y x y"],
                "p T X Y X Y", "p 1 x y x y")
    many = ("%use lists\ntag : nat -> nat -> type\nval : (0 i : nat) -> tag 1 i\nout : type\n"
            "box : (0 t i : nat) -> tag t i -> out\nfix : (0 i : nat) -> tag 1 i -> out\n"
            "p : list (list out) -> type\n")
    fact = "p " + blocks([f"box 1 {i} (val {i}), fix {i} (val {i})" for i in range(512)])
    ask = "p " + blocks([f"box T {i} X{i}, fix {i} X{i}" for i in range(512)])
    assert run(many + f"yes : {fact}\n%query {ask}") == [fact]
    # A late erased proof choice can close the type before comparison.
    delayed = (wrapped + "%data key : type where\n  left : key\n  right : key\n"
               "same : key -> type = ignored => ticket\n"
               "gate : (0 t : type) -> t -> out -> type\n"
               "bad : gate other X (wrap card)\n"
               "yes : (0 i : key) -> gate (same i) card (wrap card)\n"
               "%query all gate T X (wrap X)")
    assert run(delayed) == [f"gate (same {i}) card (wrap card)" for i in ["left", "right"]]
    assert run(delayed, "--draw") == run(delayed, "--draw", "--cold")
    # Source-fixed incompatibilities still reach the normal type error.
    for fixed in [
        tags + "p : (0 t : nat) -> tag t 1 -> tag t 2 -> tag 1 1 -> tag 2 2 -> type\n"
        "bad : p 1 X Y x y\n%query p T X Y X Y",
        "%use lists\n" + kinds + "p : (0 t : type) -> t -> list t -> a -> list b -> type\n"
        "bad : p a X Y x [y]\n%query p T X Y X Y",
        "tag : nat -> type\nwide : int -> type\nx : tag 1\ny : wide (of_nat 2)\n"
        "p : (0 t : nat) -> tag t -> wide (of_nat t) -> tag 1 -> wide (of_nat 2) -> type\n"
        "bad : p 1 X Y x y\n%query p T X Y X Y",
        "zero : nat = 0\ntag : nat -> nat -> type\nx : tag 0 1\ny : tag 0 2\n"
        "p : (0 i : nat) -> tag 0 i -> tag zero i -> tag 0 1 -> tag 0 2 -> type\n"
        "bad : p 1 X Y x y\n%query p I X Y X Y",
        "tag : nat -> type\nx : tag 1\nerase : nat -> nat = i => 2\n"
        "p : (0 i : nat) -> tag (erase i) -> tag 1 -> type\n"
        "bad : p 0 X x\n%query p I X X",
        kinds + "erase : type -> type = t => b\np : (0 t u w : type) -> t -> u -> w -> type\n"
        "bad : p (erase a) a a Y x x\n%query p (erase T) a T X X x",
        "tag : nat -> type\nx : tag 1\ny : tag 2\n"
        "p : (0 t : nat) -> tag t -> tag t -> tag 1 -> tag 2 -> type\n"
        "bad : p 1 X Y x y\n%query p T X Y X Y",
        "%use lists\n" + kinds + "p : (0 t : type) -> list t -> list t -> a -> b -> type\n"
        "bad : p a [X] [Y] x y\n%query p T [X] [Y] X Y",
        kinds + "erase : type -> type = t => b\np : (0 t : type) -> erase t -> a -> type\n"
        "bad : p b Y x\n%query p T Z Z",
        kinds + "p : (0 t : type) -> t -> t -> a -> b -> type\n"
        "bad : p a X Y x y\n%query p T X Y X Y",
        kinds + "p : (0 t u : type) -> t -> u -> b -> type\nbad : p a b X Y Y\n%query p a U Z Z Z",
        ticket + "g : other -> nat -> type\nbad : g Z 7\n%query g X (read X)",
        ticket + "g : (0 a : type) -> a -> nat -> type\nbad : g other Z 7\n%query g other X (read X)",
    ]:
        assert "type mismatch" in run(fixed, error=True)
    # A computed input is a numeric assignment, not an LF term at the
    # operation's original, pre-promotion sort.
    calc = "p : (0 t : type) -> t -> int -> type\nok : p int 1 2\n%query p T X (add X 1)"
    assert run(calc) == ["p int 1 2"]
    # Validate the shared family graph without expanding its exponentially
    # large proof. A short prefix reaches the first real choice. Building
    # even one complete value needs more than this search allowance.
    tower = "t0 : type\na : t0\nb : t0\n" + "".join(
        f"t{i} : type\nfork{i} : t{i-1} -> t{i-1} -> t{i}\n" for i in range(1, 23))
    tower += "r : nat -> type\nprivate : (0 x : t22) -> r 2\n%query all r _"
    assert run(tower, "--bits", "-", "--steps", "4096")[0].endswith(" need_bit 2")
    assert "budget_exhausted" in run(tower, "--draw-answers", "--steps", "4096", error=True)
    # An unavailable sibling keeps its own paid interval.
    # It blocks a complete census even when the other arms agree on a key.
    for extra in ("a : type\nb : a -> token", "b : nat -> token"):
        mixed = token + extra + "\n" + family + hidden
        assert run(mixed) == ["p 1", "p 2", "p 2", "unresolved"]
        assert "unresolved" in run(mixed, "--draw-answers", error=True)
        assert run(mixed.replace("p _", "p 3"), "--draw-answers") == ["no_answer"]
    # Two rules share the same child family. A suspended arm
    # cannot invalidate that family when the next sibling uses it again.
    mixed = (token + "ticket : type\na : token -> ticket\nb : nat -> ticket\n"
             "c : token -> ticket\np : nat -> type\nh : (0 t : ticket) -> p 1\n%query all p _")
    opts = ("--draw", "--weight", "b=2", "--weight", "tick=3")
    paths = run(mixed, *opts)
    assert paths == run(mixed, *opts, "--cold")
    outcomes = sorted((l, r, v) for _, l, r, v in map(bounded, paths))
    assert outcomes == [(0,Fraction(3,16),"p 1"),(Fraction(3,16),Fraction(1,4),"p 1"),
                        (Fraction(1,4),Fraction(3,4),"unresolved"),
                        (Fraction(3,4),Fraction(15,16),"p 1"),(Fraction(15,16),1,"p 1")]
    # Private evidence can itself contain a pending or recursive sibling.
    # A short valid path survives below wrap. Larger prefixes reach
    # deeper proofs without ever authorizing a closed support table.
    sealed = ("token : type\ntick : token\n{sibling}\n"
              "ticket : type\nwrap : token -> ticket\np : nat -> type\n"
              "h : (0 x : ticket) -> p 2\n%query all p _")
    for rule in ("next : token -> token", "a : type\nnext : a -> token\nback : token -> a"):
        nested = sealed.format(sibling=rule)
        for depth in (1, 2, 5):
            paths = run(nested, "--bit-depth", str(depth))
            assert paths == run(nested, "--bit-depth", str(depth), "--cold")
            assert paths[-1] == "depth_exhausted"
            assert sorted(bounded(r)[0] for r in paths[:-1]) == sorted("1"*i+"0" for i in range(depth))
        assert "unresolved" in run(nested, "--draw-answers", error=True)
    for rule in ("bad : nat -> token", "a : type\nbad : a -> token"):
        nested = sealed.format(sibling=rule)
        assert run(nested) == ["p 2", "unresolved"]
        assert run(nested, "--bits", "1")[0].endswith(" unresolved")
        assert "unresolved" in run(nested, "--draw-answers", error=True)
    # An arbitrary result family can provide more proofs than the
    # checked scalar projection. Keep successful siblings and the gap.
    prefix = "start : type\ngo : start\n%synth pick : start\n"
    magic = "magic : {0 t : type} -> t\n"
    base = prefix + "p : nat -> type\none : p 1\n" + magic
    evidence.write_text("pick = go\n%check magic {p 2} : p 2\n")
    assert run(base + "%query p _", "--verify-proof", evidence)
    request = base + "%query all p _"
    for opts in ((), ("--bits", "-"), ("--bit-depth", "8")):
        rows = run(request, *opts)
        assert rows[-2:] == ["p 1", "unresolved"]
    assert "coverage" in run(request, "--draw-answers", error=True)
    for name in ("unresolved", "no_answer", "budget_exhausted"):
        sig = prefix + f"{name} : type\nproof : {name}\n" + magic
        for opts in ((), ("--bits", "-")):
            assert run(sig + f"%query all {name}", *opts)[-2:] == [name, "unresolved"]
    # A later failure rewinds the earlier choices. Each remaining
    # derivation still has its own address and incomplete coverage.
    later = ("start : type\ngo : start\nnext : start\n%synth pick : start\n"
             "p : nat -> type\none : p 1\nthree : p 3\n"
             "guarded : type -> type\npermit : guarded (p 2)\n"
             "magic : {0 t : type} -> guarded t -> t\n"
             "needed : start -> type\nallowed : needed next\n"
             "%query all p _\n%query needed pick")
    for opts in ((), ("--bit-depth", "8")):
        rows = run(later, *opts)
        assert rows[-1] == "unresolved" and rows.count("needed pick") == 2
        assert rows.count("p 1") == rows.count("p 3") == 1
    # A suspended alternative belongs to its result family even through
    # aliases. A separate proof of the same answer cannot cover its mass.
    for fill in ("", "start : type\ngo : start\n%synth chosen : start\n"):
        sig = ("u : type\n" + fill + "p : nat -> type\none : p 1\nt : type\n"
               "dead : lt 2 1 -> t\ns : type = t\nr : type = s\nb : (u -o u) -> r\n")
        closed = sig + "c : t -> p 2\n%query p 2"
        evidence.write_text("\n".join(run(closed, "--proof")) + "\n")
        assert run(closed, "--verify-proof", evidence)
        for sibling in ("", "plain : t\n"):
            query = sig + sibling + "c : t -> p 2\n%query all p _"
            answers = run(query)
            expected = ["%check one : p 1", "%check c (b (x => x)) : p 2"]
            if sibling:
                expected.append("%check c plain : p 2")
            assert sorted(a for a in answers if a != "unresolved") == ["p 1"] + ["p 2"] * (len(expected) - 1)
            def witness_graph(claim):
                evidence.write_text(("chosen = go\n" if fill else "") + claim + "\n")
                return run(query.replace("%query all", "%query"), "--compile-proof", evidence)
            witnesses = [a.strip() for a in run(query, "--witness") if a.strip().startswith("%check ")]
            assert sorted(map(witness_graph, witnesses)) == sorted(map(witness_graph, expected))
            paths = run(query, "--bit-depth", "12")
            if any(row.endswith(" unresolved") for row in paths):
                message = run(query, "--draw-answers", error=True)
                assert "unresolved" in message or "incomplete" in message
            else:
                selected, counts, _ = classes(query)
                assert set(selected) == {"p 1", "p 2"}
                assert counts["p 2"][0] >= 1 + bool(sibling)
    # The result head can hide its family. A private named function
    # parameter need not have a corresponding first-order premise node.
    for fill in ("", "start : type\ngo : start\n%synth chosen : start\n"):
        for domain, result in [("type = p 2", "s"),
                               ("(0 n : nat) -> nat -> type = n i => p i", "s 9 2")]:
            sig = (fill + "u : type\np : nat -> type\none : p 1\n" +
                   f"s : {domain}\ntwo : (f : u -o u) -> {result}\n")
            closed = sig + "%query p 2"
            evidence.write_text("\n".join(run(closed, "--proof")) + "\n")
            assert run(closed, "--verify-proof", evidence)
            query = sig + "%query all p _"
            answers = run(query)
            assert "p 1" in answers and ("p 2" in answers or "unresolved" in answers)
            paths = run(query, "--bit-depth", "8")
            assert all(any(r == a or r.endswith(") " + a) for r in paths) for a in ("p 1", "p 2"))
    # A stuck case facing a rigid head must see a constructor. A named
    # alias gives another spelling, not another constructor position.
    colors = """%data color : type where
  red : color
  blue : color
alias : color = blue
neutral : color
swap : color -> color = x => case x of
  red => blue
  blue => red
gate : color -> type
"""
    inverted = colors + "ok : gate red\n%query gate (swap X)"
    assert run(inverted, "--bits", "-") == ["- [0/1, 1/1) need_bit 2"]
    assert run(inverted, "--bits", "0") == ["0 [0/2, 1/2) no_answer"]
    assert run(inverted, "--bits", "1") == ["1 [1/2, 2/2) gate (swap blue)"]
    assert run(inverted, "--steps", "1") == ["budget_exhausted"]
    proof = Path(directory) / "case.proof"
    proof.write_text("%check ok : gate (swap alias)")
    run(inverted, "--verify-proof", proof)
    for flags in [(), ("--bits", "1")]:
        proof.write_text("\n".join(run(inverted, "--proof-graph", *flags)) + "\n")
        run(inverted, "--verify-proof", proof)
    # A neutral opponent admits a neutral witness, even though neither
    # constructor works. These two terms share the uncomputed case.
    opaque = colors + "ok : gate (swap neutral)\n%query gate (swap X)"
    proof.write_text("%check ok : gate (swap neutral)")
    run(opaque, "--verify-proof", proof)
    assert run(opaque) == ["unresolved"]
    assert run(opaque, "--bits", "-") == ["- [0/1, 1/1) unresolved"]
    blocked = ("%data c : type where\n  a : c\n  b : nat -> c\n"
               "f : c -> c = x => case x of\n  a => a\n  b n => a\n"
               "g : c -> type\ny : g a\n%query all g (f X)")
    assert run(blocked) == ["unresolved"]
    # Each witnessed proof retains its outer weight. Fresh value choices
    # split their enclosing intervals uniformly, regardless of names.
    dup = colors + "ok : gate red\nalt : gate red\n%query all gate (swap X)"
    opts = ("--weight", "ok=3", "--weight", "red=7")
    rows = sorted(map(bounded, run(dup, "--draw", *opts)))
    assert rows == [("10", Fraction(3,8), Fraction(3,4), "gate (swap blue)"),
                    ("111", Fraction(7,8), 1, "gate (swap blue)")]
    for (bits, _, _, _), rule in zip(rows, ["ok", "alt"]):
        single = dup.replace("query all", "query")
        cert = run(single, "--range", "--bits", bits, "--proof", *opts)
        assert cert == [f"%check {rule} : (gate (swap blue))"]
        proof.write_text(cert[0])
        run(single, "--verify-proof", proof)
    same = colors.replace("red => blue", "red => red")
    pair = (same + "p : color -> color -> type\nboth : p red red\n"
            "%query all p (swap X) (swap Y)")
    expected = [f"p (swap {x}) (swap {y})" for x,y in itertools.product(["red","blue"], repeat=2)]
    assert run(pair) == expected
    assert run(pair.replace("swap Y", "swap X")) == expected[::3]
    assert run(pair, "--bit-depth", "1") == ["depth_exhausted"]
    for depth in (2,4):
        result = run(pair, "--bit-depth", str(depth))
        assert result == run(pair, "--cold", "--bit-depth", str(depth))
        partition(result)
        assert sorted(bounded(row)[3] for row in result) == sorted(expected)
    hidden = same + "ok : gate red\nh : nat -> type\nvia : gate (swap X) -> h 1\n%query all h _"
    assert classes(hidden) == (["h 1"], {"h 1": (2, 1)}, (0, 0))
    # Constructor positions survive an index clash. Each branch refines all
    # occurrences of I together, including a transparent zero.
    indexed = """zero : nat = add 0 0
%data pair : nat -> nat -> type where
  xx : pair 0 zero
  xy : pair 0 1
  yy : pair 1 1
methods : nat & (nat & nat) = <7,<7,7>>
ask : nat -> type
valid : ask 7
"""
    diagonal = indexed + "%query all ask (pair_case {nat} {I} {I} X methods)"
    corners = [f"ask (pair_case {{nat}} {{{i}}} {{{i}}} {c} methods)"
               for i, c in [(0, "xx"), (1, "yy")]]
    assert run(diagonal) == corners
    assert run(diagonal, "--bits", "011") == ["011 [1/3, 2/3) no_answer"]
    assert run(diagonal.replace("{I} {I}", "{I} {J}")) == [
        corners[0], "ask (pair_case {nat} {0} {1} xy methods)", corners[1]]
    assert run(diagonal.replace("{I} {I}", "{1} {zero}")) == ["no_answer"]
    assert run(diagonal.replace("{I} {I}", "{zero} {0}")) == corners[:1]
    assert run(diagonal, "--steps", "1") == ["budget_exhausted"]
    for depth in (6, 12):
        result = run(diagonal, "--bit-depth", str(depth))
        assert result == run(diagonal, "--cold", "--bit-depth", str(depth))
        assert sorted(bounded(row)[3] for row in result) == corners
    single = diagonal.replace("query all", "query")
    for bits in ("00", "11"):
        for mode in ("--proof", "--proof-graph"):
            cert = run(single, "--bits", bits, mode)
            proof.write_text("\n".join(cert) + "\n")
            run(single, "--verify-proof", proof)
            run(single.replace("xx : pair 0 zero", "xx : pair 0 1")
                if bits == "00" else single.replace("yy : pair 1 1", "yy : pair 1 0"),
                "--verify-proof", proof, error=True)
    indexed_read = indexed + (
        "read : (0 i j : nat) -> pair j i -> nat = i j x => pair_case {nat} {j} {i} x methods\n"
        "%query all ask (read I J X)")
    assert run(indexed_read) == ["ask (read 0 0 xx)", "ask (read 1 0 xy)", "ask (read 1 1 yy)"]
    indexed_hidden = indexed + "test : nat -> type\nvia : ask (pair_case {nat} {I} {I} X methods) -> test 1\n%query all test _"
    _, support, failed = classes(indexed_hidden)
    assert support["test 1"][0] == 2 and failed[0] == 1
    # Different inputs to the zero product remain distinct where the
    # second field observes them. An unpinned unused argument stays open.
    zero = "f : nat -> nat = x => mul 0 x\np : nat -> nat -> type\n"
    subset = zero + "yes : lt X 5 -> p (f X) X\n%query all p (f 3) _"
    assert sorted(run(subset)) == [f"p (f 3) {i}" for i in range(5)]
    assert run(subset, "--draw") == run(subset, "--draw", "--cold")
    assert sorted(classes(subset)[0]) == [f"p 0 {i}" for i in range(5)]
    assert run(zero + "yes : p 0 1\n%query p (f X) _") == ["unresolved"]
    # Each ground proof is retained even when both signs share a key.
    square = "f : int -> int = x => int_mul x x\np : int -> type\n"
    for result, count in [(0, 1), (4, 2)]:
        request = square + f"a : p {result}\n%query all p (f X)"
        assert classes(request)[1] == {f"p {result}": (count, 1)}
        assert run(request, "--draw") == run(request, "--draw", "--cold")

    answers,masses,failed=classes(source,*weighted)
    assert sorted(answers)==["p 1","p 2"]
    assert masses=={"p 1":(4,Fraction(3,4)),"p 2":(1,Fraction(1,8))}
    assert failed==(1,Fraction(1,8))
    # A direct call gets one local decision plus every active named
    # proof, even outside the bound. Source order includes earlier facts.
    for definition in ("a", "x => a x", "x => lt x 2"):
        sig = ("a : nat -> type = x => lt x 2\none : a 1\n"
               f"b : nat -> type = {definition}\ntwo : b 5\n")
        query = sig + "%query all b _"
        assert run(query) == ["b 1", "b 0", "b 1", "b 5"]
        assert run(sig + "%query all a _") == ["a 0", "a 1", "a 1", "a 5"]
        _, counts, rejected = classes(query, "--weight", "b=2")
        assert counts == {"b 0": (1, Fraction(1,4)), "b 1": (2, Fraction(1,2)),
                          "b 5": (1, Fraction(1,4))}
        assert rejected == (0, 0)
    # A data-indexed proof can contribute a scalar outside the bound.
    priced = ("%data color : type where\n  red : color\n  blue : color\n"
              "cost : color -> nat = x => case x of\n  red => 2\n  blue => 3\n"
              "p : color -> type = x => lt (cost x) 1\nhit : p red\n"
              "a : nat -> type = x => lt x 1\n%query all a _")
    for opts in ((), ("--cold",)):
        _, counts, rejected = classes(priced, "--weight", "hit=3", *opts)
        assert counts == {"a 0": (1, Fraction(1,4)), "a 2": (1, Fraction(3,4))}
        assert rejected == (0, 0)
    # A calculation can ignore its data parameter. Both the decision
    # and the named constructor prove the same pinned result.
    fixed = ("color : type\nred : color\nblue : color\ncost : color -> nat = x => 2\n"
             "p : color -> type = x => lt (cost x) 3\nhit : p red\n%query all p blue")
    assert run(fixed) == ["p blue", "p blue"]
    # An erased data parameter is still open when nothing pins it.
    unused = "%use lists\np : list nat -> type = xs => lt 2 1\nhit : p [0]\n"
    assert run(unused + "%query all p [1]") == ["p [1]"]
    assert run(unused + "%query all p _") == ["unresolved"]
    # Both projections inherit their common source's weight. A
    # duplicate key has two paths but one distinct answer.
    same = "p : nat -> type = x => lt x 2\nboth : p 3 & p 3\n%query all p _"
    for opts in ((), ("--cold",)):
        answers, counts, rejected = classes(same, "--weight", "p=2", "--weight", "both=3", *opts)
        assert sorted(answers) == ["p 0", "p 1", "p 3"]
        assert counts == {"p 0":(1,Fraction(1,8)), "p 1":(1,Fraction(1,8)), "p 3":(2,Fraction(3,4))}
        assert rejected == (0,0)
    # A positive primitive premise keeps its proof argument. A later
    # assumption can supply the field even if decide rejects that path.
    trust = ("p : nat -> type\nextra : lt 2 1 -> p 9\ngood : p 8\n"
             "bad : lt 2 1\n%query all p _")
    assert run(trust) == ["p 9", "p 8"]
    _, counts, rejected = classes(trust, "--weight", "bad=3")
    assert counts == {"p 9": (1, Fraction(3,8)), "p 8": (1, Fraction(1,2))}
    assert rejected == (1, Fraction(1,8))
    # A query can also meet a constructor written through a transparent
    # family, retaining its proof even when decide has the same result.
    direct = "a : nat -> type = x => lt x 3\nhit : a 1\n%query all lt 1 3"
    assert classes(direct)[1] == {"lt 1 3": (2, 1)}
    assert run(trust.replace("lt 2 1 ->", "(lt 2 1 & lt 1 2) ->")) == ["p 9", "p 8"]
    # Double negation reduces to the same checked judgment. The
    # primitive keeps its decoder label even with a projected proof.
    both = trust.replace("lt 2 1 ->", "not (not (lt 2 1)) ->")
    for extra in ("", "other : lt 2 1 & ne 0 1\n"):
        assert run(extra + both) == run(extra + trust)
        for flags in (("--weight", "lt=3"), ("--cold", "--weight", "bad=3")):
            assert classes(extra + both, *flags) == classes(extra + trust, *flags)
    assert run("bad : lt 2 1\n%rule t : lt 2 1 -> p 1\n%query p 1") == ["no_answer"]
    # An application nested in a raw comparison head leaves the
    # original arithmetic choice and both successful intervals intact.
    direct = "hit : lt (add 1 2) 4\nother : lt 1 4\n%query all lt 1 4"
    computed = "f : nat -> nat = x => x\n" + direct.replace("add 1", "add (f 1)")
    for flags in [(), ("--weight", "hit=2"), ("--cold", "--weight", "other=3")]:
        assert run(computed, "--bit-depth", "8", *flags) == run(direct, "--bit-depth", "8", *flags)
    via = ("f : nat -> nat = x => x\np : nat -> type = n => lt n 4\n"
           "hit : p (add (f 2) 2)\n%query all lt _ 4")
    assert sorted(classes(via)[0]) == [f"lt {n} 4" for n in range(5)]
    # A one-clause census would omit the only named answer.
    sig = "a : nat -> type = x => lt x 2\nb : nat -> type = a\ntwo : b 5\n"
    assert sorted(run(sig + "%query all a _", "--draw-answers")) == ["a 0","a 1","a 5"]
    # A different bound excludes every named fact without enumerating
    # the large domain. The scalar census can still select directly.
    many = "p : nat -> type = x => lt x 10000\n%query p _"
    draw = ("--draw-answers", "--seed", "2", "--steps", "64")
    for prefix in (sig, "fact : lt 5 3\n"):
        assert run(prefix + many, *draw) == run(many, *draw)
    # A hidden input still belongs to the caller. At a fixed input
    # the named proof and the decision are two paths to the same key.
    hidden = sig.replace("lt x 2", "lt (mul 0 x) 2")
    fixed = hidden + "%query all a 6"
    assert run(fixed) == ["a 6", "a 6"]
    assert classes(fixed)[1] == {"a 6": (2, 1)}
    assert run(hidden + "%query all a _")[-1] == "unresolved"
    run(hidden + "%query all a _", "--draw-answers", error=True)
    # A predicate alias changes the matching tuple, never the proof label.
    # Both spellings see the same order, duplicate and failed address.
    gated = ("color : type\nred : color\nblue : color\ngate : color -> nat -> type\n"
             "take : nat -> type = n => gate red n\n"
             "direct : gate red 1\nvia : take 2\nmiss : gate blue 3\nagain : gate red 2\n")
    called = gated + "%query all take _"
    expanded = gated.replace("via : take", "via : gate red") + "%query all gate red _"
    assert run(called) == ["take 1", "take 2", "take 2"]
    for flags in [("--bits", "10"), ("--draw", "--weight", "via=5"), ("--draw", "--cold")]:
        assert run(called, *flags) == [s.replace("gate red", "take") for s in run(expanded, *flags)]
    answers, counts, rejected = classes(called, "--weight", "via=5")
    assert sorted(answers) == ["take 1", "take 2"]
    assert counts == {"take 1": (1, Fraction(1,8)), "take 2": (2, Fraction(3,4))}
    assert rejected == (1, Fraction(1,8))
    diag = ("edge : nat -> nat -> type\ndiag : nat -> type = n => edge n n\n"
            "loop : edge 1 1\nabsent : edge 1 2\nhere : diag 2\n")
    assert run(diag + "%query all diag _") == ["diag 1", "diag 2"]
    assert run(diag + "%query all edge X X") == ["edge 1 1", "edge 2 2"]
    # Numeric views still act on the original argument slots.
    arithmetic = ("double : nat -> nat = n => mul 2 n\npair : nat -> nat -> type\n"
                  "take : nat -> type = pair 3\nhit : pair 3 (double 2)\nanother : take 6\n"
                  "%query all take (double X)")
    assert run(arithmetic) == ["take (double 2)", "take (double 3)"]
    assert sorted(run(arithmetic, "--draw-answers")) == ["take 4", "take 6"]
    assert run(arithmetic, "--draw") == run(arithmetic, "--draw", "--cold")
    # Fully ignored inputs leave open preimages. An existing named fact
    # does not close the rest of that family.
    erased = called.replace("n => gate red n", "n => gate red 1")
    assert "unresolved" in run(erased)
    run(erased, "--bits", "-", error=True)
    # Closed aliases inside a list must agree with their values in either
    # a premise or a fact. Two matching facts give one key with two paths.
    for ty,x,y,lit,bad in (("nat","3","add 2 1","3","4"),
                            ("int","-0","sub 3 3","(-0)","(of_nat 1)")):
        sig=(f"%use lists\ni : {ty} = {x}\nj : {ty} = {y}\nhidden : {ty}\n"
             f"q : list {ty} -> type\na : q [{lit}]\nb : q [j]\n"
             f"c : q [{bad}]\nd : q [hidden]\np : nat -> type\nok : p 0\n")
        for arg in (f"[{lit}]",f"(cons {{{ty}}} i (nil {{{ty}}}))"):
            nested=sig+f"via : q {arg} -> p 1\n%query all p _"
            assert Counter(run(nested))==Counter({"p 0":1,"p 1":2})
            selected,counts,rejected=classes(nested)
            assert sorted(selected)==["p 0","p 1"]
            assert counts=={"p 0":(1,Fraction(1,2)),"p 1":(2,Fraction(1,4))}
            assert rejected==(2,Fraction(1,4))
        pending=sig+"later : q [i] -> not (ne hidden hidden) -> p 1\n"
        assert "unresolved" in run(pending+"%query all p _","--draw-answers",error=True)
        assert run(pending+"%query all p 0","--draw-answers")==["p 0"]
    # A negative arithmetic premise contributes a real clause choice.
    # False comparisons retain their failure mass, independently of replay.
    guarded=scalar(["a : p 1", "b : not (lt 1 0) -> p 2",
                    "c : not (ne 3 3) -> p 2", "bad : not (lt 0 1) -> p 3"])
    assert Counter(run(guarded))==Counter({"p 1":1,"p 2":2})
    selected,counts,rejected=classes(guarded)
    assert sorted(selected)==["p 1","p 2"]
    assert counts=={"p 1":(1,Fraction(1,4)),"p 2":(2,Fraction(1,2))}
    assert rejected==(1,Fraction(1,4))
    # A decision sees the arithmetic body once. A direct premise keeps
    # every available proof, including an additional named constructor.
    aliases=("small : nat -> type = x => lt x 2\nextra : small 0\nyes : type = lt 0 1\n"
             "p : nat -> type\nvia : (small 0 & yes) -> p 0\ndirect : small 0 -> p 1\n"
             "%query all p _")
    assert run(aliases) == ["p 0", "p 0", "p 1", "p 1"]
    assert run(aliases, "--draw") == run(aliases, "--draw", "--cold")
    assert {key: count for key,(count,_) in classes(aliases)[1].items()} == {"p 0":2,"p 1":2}
    # Each answer has one canonical all-decision proof. A named left
    # and right can also be used independently, or together.
    product = ("p : nat -> type = x => lt x 2 & ne x 4\n"
               "left : lt 1 2\nright : ne 1 4\nboth : p 1\n%query all p _")
    # Each side has decide, a direct fact and its projection of both.
    # The canonical decision occupies one of those nine combinations.
    expected = 3 * 3 + 1  # plus the direct proof both
    assert Counter(run(product)) == Counter({"p 0":1,"p 1":expected})
    for opts in ((), ("--weight","pair=3"), ("--cold",)):
        _,counts,_ = classes(product,*opts)
        assert counts["p 0"][0] == 1 and counts["p 1"][0] == expected
    family=("small : nat -> type = x => lt x 2\np : nat -> type = small\n"
            "extra : p 1\n%query all p _")
    assert Counter(run(family))==Counter({"p 0":1,"p 1":2})
    assert classes(family)[1]=={"p 0":(1,Fraction(1,4)),"p 1":(2,Fraction(3,4))}
    # A failed left conjunct cannot discharge a negation with an opaque
    # right child. This is also true under an alias of a nullary predicate.
    for atom in ("hidden : type", "n : nat\nhidden : type = ne n 0"):
        blocked=atom+"\np : nat -> type\nok : p 0\nvia : not (lt 1 0 & hidden) -> p 1"
        assert run(blocked+"\n%query all p _")==["p 0","unresolved"]
        assert "unresolved" in run(blocked+"\n%query p _","--draw-answers",error=True)
        assert run(blocked+"\n%query all p 0","--draw-answers")==["p 0"]
    # The same finite relation is presented by a family and by a
    # constructor with a computed head. Pinning the result selects x=-1.
    defs = "lo : int = sub 1 4\nhi : nat = add 1 1\ndelta : int = int_add 0 1\n"
    bounds = "lt lo x & not (lt (of_nat hi) x)"
    expected = ["p (-2) (-1)", "p (-1) 0", "p 0 1", "p 1 2", "p 2 3"]
    for form in [f"p : int -> int -> type = x y => {bounds} & not (ne y (int_add x delta))",
                 "p : int -> int -> type\n"
                 f"step : (0 x : int) -> ({bounds}) -> p x (int_add x delta)"]:
        for flags in [(), ("--draw-answers",)]:
            assert sorted(run(defs + form + "\n%query all p _ _", *flags)) == sorted(expected)
            assert run(defs + form + "\n%query all p _ 0", *flags) == ["p (-1) 0"]
    # An opaque guard cannot disappear behind a successful constructor.
    # A query ruling out the blocked constructor still has a complete census.
    for guard in ("not (ne hidden hidden)", "lt 0 1 & not (lt (add hidden 1) 3)",
                  "not (lt 1 0 & ne hidden 2)"):
        sig = f"hidden : nat\np : nat -> type\nok : p 1\nblocked : ({guard}) -> p 2"
        assert run(sig + "\n%query all p _") == ["p 1", "unresolved"]
        assert "unresolved" in run(sig + "\n%query p _", "--draw-answers", error=True)
        assert run(sig + "\n%query all p 1", "--draw-answers") == ["p 1"]
    # Both conjuncts fail at 3, but the negation makes just one path.
    # The last comparison supplies the finite domain after suspension.
    guard = "not (lt (add x one) 4 & not (ne x 2)) & not (not (lt x 4))"
    for form in [f"p : nat -> type = x => {guard}",
                 f"p : nat -> type\nstep : (0 x : nat) -> ({guard}) -> p x"]:
        src = "one = 1\n" + form + "\n%query all p _"
        expected = ["p 0", "p 1", "p 3"]
        assert sorted(run(src)) == expected
        selected, counts, _ = classes(src)
        assert sorted(selected) == expected and all(n == 1 for n, _ in counts.values())
    # The whole arithmetic decision has one path. Injection weights
    # choose the side, then the declaration weight chooses its proof.
    offers = ("p : nat -> type = x => lt x 4 & not (lt 0 x & ne x 0)\n"
              "first : not (lt 0 2)\nnext : not (lt 0 1)\nlast : not (ne 3 0)\n"
              "%query all p _")
    assert run(offers) == ["p 0", "p 2", "p 1", "p 3"]
    opts = ("--weight", "inl=3", "--weight", "first=3")
    assert run(offers, "--draw", *opts) == run(offers, "--draw", "--cold", *opts)
    for cold in ((), ("--cold",)):
        selected, counts, rejected = classes(offers, *opts, *cold)
        assert sorted(selected) == ["p 0", "p 1", "p 2", "p 3"]
        assert counts == {"p 0":(1,Fraction(1,8)), "p 1":(1,Fraction(3,32)),
                          "p 2":(1,Fraction(9,32)), "p 3":(1,Fraction(1,8))}
        assert rejected == (3,Fraction(3,8))
    # Two arithmetic refutations do not multiply the decision. The
    # two named arms and an explicit whole proof stay distinct.
    repeated = ("p : nat -> type = x => not (lt 0 x & ne x 0)\n"
                "left : not (lt 0 0)\nright : not (ne 0 0)\nfull : p 0\n"
                "%query all p 0")
    assert classes(repeated)[1] == {"p 0":(4,1)}
    # A first-order census cannot silently skip a higher-order premise
    # or an unsupported index. Other head arguments still constrain it.
    signed="z : type = int\nf : (nat -o nat) -> nat\np : z -> nat -> type\nok : p -1 0\n"
    for blocked, callback in [("(nat -o nat) -> p 0 1", True),
                              ("p 0 (f (x => x))", False),
                              ("(0 h : nat -o nat) -> p 0 1", True)]:
        query=signed+f"later : {blocked}\n%query all p "
        rows = run(query + "_ _")
        if callback:
            # Erasure also permits dropping the argument, so the named
            # callback can have additional proofs of the same result.
            assert rows[:-1].count("p (-1) 0") == 1
            assert {r.replace("(of_nat 0)", "0") for r in rows[:-1]} == {"p (-1) 0", "p 0 1"}
            if blocked.startswith("(nat"):
                assert rows[:-1].count("p 0 1") == 1
            assert rows[-1] in ("unresolved", "budget_exhausted")
        else:
            assert rows == ["p (-1) 0", "unresolved"]
        assert "unresolved" in run(query+"_ _","--draw-answers",error=True)
        assert run(query+"(-1) _","--draw-answers")==["p (-1) 0"]
    dead=signed+"later : (nat -o nat) -> lt 1 0 -> p 0 1\n%query all p _ _"
    assert run(dead,"--draw-answers")==["p (-1) 0"]
    assert "budget_exhausted" in run(dead,"--steps","1","--draw-answers",error=True)
    # The same seed permutes the same support, even when masses, path
    # discovery order and available checkpoints differ.
    single=source.replace("query all","query")
    for seed in ("0","3","73"):
        draw=["--draw-answers","--seed",seed]
        order=run(source,*draw,*weighted)
        assert order==run(scalar(reversed(clauses)),*draw,"--cold","--adaptive")
        assert order==run(scalar(["c : p 2","a : p 1"]),*draw)
        assert run(single,*draw)==order[:1]
        evidence=Path(directory)/"selected.proof"
        proof,=run(single,*draw,"--proof")
        evidence.write_text(proof+"\n")
        concrete=single.replace("%query p _","%query "+order[0])
        assert run(concrete,"--verify-proof",evidence)==["verified 1 LF obligation"]
    # The exact total spans 96 fractional bits even with just four paths.
    nested=("tail : nat -> type\nta : tail 0\ntb : tail 1\n"
            "mid : nat -> type\nma : mid 0\nmb : (0 n : nat) -> tail n -> mid n\n"
            "start : nat -> type\nsa : start 0\nsb : (0 n : nat) -> mid n -> start n\n"
            "%query all start _")
    options=[v for name in ("ta","ma","sa") for v in ("--weight",name+"=4294967295")]
    tiny=Fraction(1,1<<96)
    assert classes(nested,*options)[1]=={"start 0":(3,1-tiny),"start 1":(1,tiny)}
    # Compare every class to independent grouping of the original dyadic
    # paths. Trial-local escaped integers must survive pool rollback by value.
    base=-(1<<270)
    wide_pair=(f"p : int -> int -> type\nbox : (0 i : int) -> "
               f"lt {base-2} i -> lt i {base+2} -> p (int_add i 1) i\n"
               f"same : p {base+1} {base}\n%query all p _ _")
    expected={}
    for _,l,r,v in map(bounded,run(wide_pair,"--draw")):
        n,m=expected.get(v,(0,0))
        expected[v]=(n+1,m+r-l)
    assert set(expected)=={f"p ({v+1}) ({v})" for v in range(base-1,base+2)}
    assert classes(wide_pair)[1]==expected
    # Python's integer tuples give the mathematical order independently
    # of the decoder and the integer pool. Include leading implicit slots.
    wide=[0,1,2,2**32-1,2**32,1+2**32,2**64,1+2**270,2**256-1,
          -1,-2,-2**32,-2**32-1,1-2**256,-2**270]
    mixed=[(n,abs(n),-n) for n in wide]+[(1,0,n) for n in wide]
    mixed.extend((1,n,0) for n in wide if n>1)
    ordered=sorted(mixed)
    def render(x,y,z):
        return f"p {{{x}}} {y} "+(f"({z})" if z<0 else str(z))
    typed="p : {0 n : int} -> nat -> int -> type\n"
    typed+="\n".join(f"c{i} : {render(*row)}" for i,row in enumerate(mixed))
    typed+="\n%query all p _ _"
    ranks=f"r : nat -> type = n => lt n {len(mixed)}\n%query all r _"
    actual,counts,failed=classes(typed,"--seed","5")
    reference=run(ranks,"--draw-answers","--seed","5")
    assert actual==[render(*ordered[int(row.split()[1])]) for row in reference]
    assert list(counts)==[render(*row) for row in ordered] and failed==(0,0)
    selected=typed.replace("query all","query")
    draw=["--draw-answers","--seed","5"]
    assert run(selected,*draw)==actual[:1]
    proof=run(selected,*draw,"--proof")
    assert proof==run(selected,*draw,"--proof","--trace-draws")
    evidence=Path(directory)/"mixed.proof"
    evidence.write_text("\n".join(proof)+"\n")
    goal=selected.replace("%query p _ _","%query "+actual[0])
    assert run(goal,"--verify-proof",evidence)==["verified 1 LF obligation"]
    guards=300
    retry="p : nat -> type\nslow : "+"lt 1 2 -> "*guards+"p 1\nfast : p 2\n%query all p _"
    # One step per premise cannot finish slow and pay for the other half.
    # A completed fast path is visible in the trace but cannot release a key.
    stopped=run(retry,"--draw-answers","--trace-draws","--steps",str(guards),error=True)
    assert "budget_exhausted" in stopped and re.search(r"^draw=.*%check fast\b",stopped,re.M)
    assert "support=" not in stopped and "probability=" not in stopped
    assert classes(retry,"--steps","1024")[1]=={"p 1":(1,Fraction(1,2)),"p 2":(1,Fraction(1,2))}
    assert classes(scalar(clauses[-1:]))==(["no_answer"],{},(1,1))
    # For a single bounded decision, stack exhaustion and complete path
    # mass must give the same seeded answer order and checked certificate.
    for bounded_query in (
        "p : int -> int -> type = x y => lt -9 x & lt x 11 & not (ne (add x y) 0) & ne x 2\n%query all p _ _",
        "p : nat -> nat -> type = x y => lt x 20 & lt y 20 & not (ne (mul x y) 36)\n%query all p _ _",
        "p : nat -> type = x => lt x 1\n%query all p _",
        "p : nat -> type = x => lt x 4 & ne x x\n%query all p _",
    ):
        single_query=bounded_query.replace("query all","query")
        for seed in ("0","13"):
            draw=["--draw-answers","--seed",seed]
            reference=run(bounded_query,*draw,"--trace-draws")
            assert run(bounded_query,*draw)==reference
            assert run(single_query,*draw)==reference[:1]
            if reference != ["no_answer"]:
                assert run(single_query,*draw,"--proof")==run(single_query,*draw,"--proof","--trace-draws")
    # A singleton witness can be returned with its checked key.
    # Path observations and weights still require the original walk.
    limited="p : nat -> type = x => lt x 128\n%query p _"
    assert run(limited,"--draw-answers","--steps","32")==run(limited,"--draw-answers")
    assert "budget_exhausted" in run(limited,"--draw-answers","--steps","1",error=True)
    proof=["--draw-answers","--proof"]
    assert run(limited,*proof,"--steps","32")==run(limited,*proof,"--trace-draws")
    for flags in [("--trace-draws",),("--weight","7=2"),("--adaptive",),("--mutate",)]:
        assert "budget_exhausted" in run(limited,"--draw-answers","--steps","32",*flags,error=True)
    # A successful prefix of an ordinary census still cannot justify
    # a draw. More involved guards also need enough steps for their probes.
    for text in (limited.replace("query p","query all p"),
                 limited.replace("lt x 128","lt x 128 & ne (mul x x) 49")):
        assert "budget_exhausted" in run(text,"--draw-answers","--steps","32",error=True)
    # Hidden signs and holes affect the checked witness but never
    # enlarge the public deck. Compare against the full path control.
    private=("p : nat -> type\nc : (0 h : int, 0 x : nat) -> lt -65536 h -> lt h 3 -> "
             "ne h 2 -> lt x 5 -> p x\n%query all p _")
    visible="p : nat -> type = x => lt x 5\n%query all p _"
    draw=["--draw-answers","--seed","31"]
    assert run(private,*draw,"--steps","64")==run(visible,*draw,"--trace-draws")
    # Two or more private completions retain path-dependent proof choice.
    # Excluding h=2 from the narrower window leaves only h=1.
    many=private.replace("query all","query")
    one=many.replace("lt -65536 h","lt 0 h")
    assert "budget_exhausted" in run(many,*draw,"--proof","--steps","64",error=True)
    assert run(one,*draw,"--proof","--steps","64")==run(one,*draw,"--proof","--trace-draws")
    # A primitive takes precedence over clauses, even if a unique
    # constructor appears to provide finite domains for all arguments.
    for name,ty in (("lt","nat"),("ne","nat"),("int_lt","int"),("int_ne","int")):
        body=f"c : (0 x y : {ty}) -> lt x 8 -> lt y 8 -> "
        if ty=="int":
            body += "lt -1 x -> lt -1 y -> "
        shadow=body+f"{name} x y\n%query {name} _ _"
        assert "unresolved" in run(shadow,"--draw-answers","--seed","2",error=True)
    # A ground sort guard does not create a second waiting obligation.
    guards=[f"not (lt x {-2000-i}) & not (lt {-i-1} x)" for i in range(15)]
    guards.append("not (lt x -1000) & not (lt -1000 x)")
    singleton="p : int -> type = x => "+" & ".join(guards)+"\n%query p _"
    assert run(singleton,"--draw-answers","--steps","90")==["p (-1000)"]
    # Permute the hidden and public binder order. Lexicographic rank
    # still follows the implicit signed slot and then the visible natural.
    # With mixed signs the greatest legal public and private values
    # require a widening. Their raw upper endpoints are both excluded.
    for top in (0,2):
        rect=("p : {0 first : int} -> nat -> type\n"
              "c : (0 b : nat, 0 h a : int) -> lt b 6 -> ne b 1 -> ne b 1 -> "
              f"lt -4 h -> lt h {top} -> ne h 1 -> lt -7 a -> lt a {top} -> "
              "ne a 1 -> ne a -4 -> p {a} b\n%query p _")
        rows=[f"p {{{a}}} {b}" for a in range(-6,top) if a not in (-4,1) for b in range(6) if b!=1]
        ranks=f"r : nat -> type = n => lt n {len(rows)}\n%query all r _"
        for seed in ("0","3","17","27"):
            draw=["--draw-answers","--seed",seed]
            expected=[rows[int(run(ranks,*draw)[0].split()[1])]]
            assert run(rect,*draw,"--steps","64")==expected
            assert run(rect,*draw,"--trace-draws")==expected
            full=rect.replace("query","query all")
            actual=run(full,*draw)
            assert actual[:1]==expected and actual==run(full,*draw,"--trace-draws")
            assert run(rect,*draw,"--proof")==run(rect,*draw,"--proof","--trace-draws")
    # Repetition requires LF equality of both printed occurrences. The
    # signed zero pin closes a guard, and h is entirely private.
    alias=("p : int -> int -> int -> type\nc : (0 y f h : int) -> "
           "lt -3 y -> lt y 2 -> ne f 1 -> lt -4 h -> lt h 4 -> "
           "p y f y\n%query p X (-0) X")
    for seed in ("1","3"):
        draw=["--draw-answers","--seed",seed]
        assert run(alias,*draw,"--steps","64")==run(alias,*draw,"--trace-draws")
    # A single affine class has one complete row per public key.
    # The trace still walks every original path.
    line=("p : int -> int -> type = x y => lt -65 x & lt x 64 & "
          "not (ne (int_add x y) 8) & ne y 2\n%query p _ _")
    draw=["--draw-answers","--seed","13"]
    assert run(line,*draw,"--steps","150")==run(line,*draw,"--trace-draws")
    full=line.replace("query","query all")
    assert run(full,*draw)==run(full,*draw,"--trace-draws")
    assert "budget_exhausted" in run(full,*draw,"--steps","150",error=True)
    assert run(line,*draw,"--proof","--steps","150")==run(line,*draw,"--proof","--trace-draws")
    for flags in (("--trace-draws",),("--adaptive",),("--mutate",),("--weight","p=3")):
        assert "budget_exhausted" in run(line,*draw,"--steps","150",*flags,error=True)
    # Two computed arguments reveal the same root through opposite
    # orientations. The original inputs stay outside the public keys.
    computed=line.replace("_ _", "(sub 1 X) (int_add Y 1)")
    assert run(computed,*draw,"--steps","512")==run(computed,*draw,"--trace-draws")
    complete=computed.replace("query","query all")
    assert run(complete,*draw)==run(complete,*draw,"--trace-draws")
    assert run(computed,*draw,"--proof")==run(computed,*draw,"--proof","--trace-draws")
    # A private square with one surviving sign adds no public digit.
    # The same seed selects the original key and complete signed proof.
    hidden=(examples.parent/"src"/"solver"/"private_spine.no").read_text()
    for source in (hidden,hidden.replace("ne h -3","ne h 3")):
        entire=source.replace("query p","query all p")
        keys=run(entire,*draw,"--trace-draws")
        assert run(entire,*draw)==keys and run(source,*draw)==keys[:1]
        assert run(source,*draw,"--proof")==run(source,*draw,"--proof","--trace-draws")
    wide=hidden.replace("lt 94 x","lt -10000 x").replace("lt x 110","lt x 10000")
    # There are more public keys than steps available for a census.
    short=(*draw,"--steps","2048","--proof")
    witness=run(wide,*short)
    evidence.write_text("\n".join(witness)+"\n")
    assert run(wide,"--verify-proof",evidence)==["verified 1 LF obligation"]
    either=wide.replace("ne h -3 ->","")
    assert "budget_exhausted" in run(either,*short,error=True)
    neither=wide.replace("ne h -3 ->","ne h -3 -> ne h 3 ->")
    assert "no_answer" in run(neither,*short,error=True)
    # Pivot order is a,b despite c,d observing the same roots.
    axes=("p : int -> int -> int -> int -> type = a b c d => "
          "lt -5 a & lt a 4 & lt -5 b & lt b 5 & ne b 1 & "
          "not (ne (int_add a c) 9) & not (ne (sub b d) 4)\n"
          "%query p (sub 1 X) (int_add Y 2) (int_add U 3) (sub 2 V)")
    complete=axes.replace("query","query all")
    expected=run(complete,*draw,"--trace-draws")
    assert run(axes,*draw,"--steps","768")==expected[:1]
    assert run(complete,*draw)==expected
    assert "budget_exhausted" in run(complete,*draw,"--steps","768",error=True)
    empty=complete.replace("lt -5 a & lt a 4","lt -1 a & lt a 2 & ne a 0 & ne a 1")
    assert run(empty,*draw)==["no_answer"]
    # The first equation joins x and y. The second only holds at zero,
    # so failed endpoint certification must leave the full walk available.
    coupled=line.replace("8) & ne y 2", "0) & not (ne (int_add x x) y)")
    assert run(coupled,*draw)==["p 0 0"]
    assert run(coupled.replace("query","query all"),*draw)==["p 0 0"]
    # A successful path alone does not suffice to authorize a draw.
    assert "budget_exhausted" in run(single,"--steps","12","--draw-answers",error=True)
    partial=scalar(["a : p 1","b : (0 x : nat) -> p x"])
    assert "unresolved" in run(partial,"--draw-answers",error=True)
    bad="t : type\nq : t -> type\nb : (0 x : t) -> q x\n%query all q 7"
    assert "type mismatch" in run(bad,"--draw-answers",error=True)
    for invalid in (duplicated,"alpha : type\n%synth id : alpha -o alpha",
                    "t : type\nq : t -> type\na : t\nb : q a\n%query all q _"):
        assert "--draw-answers" in run(invalid,"--draw-answers",error=True)
    computed="p : nat -> type\na : p 2\nb : p 3\nc : p 2\n%query all p (X+1)"
    assert sorted(run(computed,"--draw-answers"))==["p 2","p 3"]
    # A natural result cannot use X = -1 to reach zero. This must only
    # eliminate that preimage, leaving every legal answer reachable.
    for expr in ("X+1", "add 1 X", "(X+1)*2"):
        goal = f"p : nat -> type = n => lt n 4\n%query all p ({expr})"
        expected = ["p 2"] if "*" in expr else ["p 1", "p 2", "p 3"]
        assert sorted(run(goal)) == expected
        assert sorted(run(goal, "--draw-answers")) == expected
    # Both inputs range over naturals. All four preimages certify the
    # same answer, including in the bounded arithmetic witness search.
    sums = "p : nat -> type = n => not (ne n 3)\n%query all p (X+Y)"
    assert classes(sums) == (["p 3"], {"p 3": (4, 1)}, (0, 0))
    # Thirty-five private assignments form five public keys. Biasing
    # traversal changes their mass while the same slots still draw the
    # same distinct keys. Each class retains its full multiplicity.
    paired = ("p : nat -> nat -> type = s c => lt s 5 & lt c 5 & not (ne (add s c) 4)\n"
              "%query all p (X+Y) (J+K)")
    even = classes(paired, "--seed", "3")
    biased = classes(paired, "--weight", "2=3", "--seed", "3")
    expected = {f"p {s} {4-s}": (s+1)*(5-s) for s in range(5)}
    assert even[0] == biased[0] and even[1] != biased[1]
    for _, groups, misses in (even, biased):
        assert {k: n for k, (n, _) in groups.items()} == expected and misses == (0, 0)

    # The selected public rank addresses the first proof for its key.
    # Recompute that first arrival from each traversal's own trace.
    file.write_text(paired.replace("query all", "query"))
    for flags in ((), ("--weight", "2=3")):
        selected = subprocess.run([binary, "--draw-answers", "--trace-draws", "--proof",
            "--seed", "3", *flags, file], timeout=15, text=True, capture_output=True, check=True)
        claims = re.findall(r" (%check [^\n]+\n%inputs [^\n]+\n)", selected.stderr)
        goal = f" : ({even[0][0]})\n"
        assert selected.stdout == next(proof for proof in claims if goal in proof)

    witness, = run(sums.replace("query all", "query"), "--air-witness", "32")
    tag, *values = witness.split()
    assert tag == "$values" and sorted(map(int, values)) in ([0, 3, 3], [1, 2, 3])
    # Opposite hidden inputs establish one observable square. The source
    # keeps both obligations while the draw samples the resulting answer.
    roots="p : int -> type\na : p 4\n%query all p (int_mul X X)"
    assert classes(roots)==(["p 4"],{"p 4":(2,1)},(0,0))
    assert len(run(roots,"--draw"))==2
    # Excluding 1 from X+1 rules out X=0, so a bounded product
    # constrains Y even across zero. Keep all signed preimages.
    factors=("p : int -> int -> type = a z => lt -2 a & lt a 4 & ne a 1 & "
             "lt -4 z & lt z 4\n%query all p (int_add X 1) (int_mul X Y)")
    def arg(x):
        return f"({x})" if x<0 else str(x)
    expected=Counter(f"p {arg(x+1)} {arg(x*y)}"
                     for x in (-2,-1,1,2) for y in range(-3,4) if abs(x*y)<4)
    def replay_inputs(problem, weight, seed):
        weights = ("--weight", weight)
        options = ("--seed", seed, *weights)
        paths = run(problem, "--draw", *options)
        assert paths == run(problem, "--draw", "--cold", *options)
        single = problem.replace("query all", "query")
        recovered, mass = Counter(), Counter()
        certificate = Path(directory) / "factor.proof"
        for bits, left, right, key in map(bounded, paths):
            claim, inputs = run(single, "--range", "--bits", bits, "--proof", *weights)
            certificate.write_text(f"{claim}\n{inputs}\n")
            run(single, "--verify-proof", certificate)
            values = map(int, inputs.removeprefix("%inputs ").split())
            recovered[(key, *values)] += 1
            mass[key] += right-left
        _, groups, _ = classes(problem, *options)
        counts = Counter(row[0] for row in recovered.elements())
        assert groups == {key: (count, mass[key]) for key, count in counts.items()}
        return recovered

    # The same square can have two private signs even when its
    # public result is nonnegative. Only the original input has
    # the selected LF domain. A temporary X-5 may be negative.
    for sort,expression,inputs in [
        ("int", "X*X", [-2, 2]),
        ("int", "X**2", [-2, 2]),
        ("int", "(X+1)*(X+1)", [-3, 1]),
        ("nat", "(X-5)*(X-5)", [3, 7]),
        ("nat", "X*X", [2]),
        ("nat", "(X+1)*(X+1)", [1]),
        ("int", "(of_nat X)*(of_nat X)", [2]),
    ]:
        src=f"p : {sort} -> type\na : p 4\n%query all p ({expression})"
        assert replay_inputs(src, "a=1", "7") == Counter(("p 4", x) for x in inputs)
    assert replay_inputs(roots.replace("p 4", "p 0").replace("int_mul X X", "X*X"),
                         "a=1", "7") == Counter({("p 0", 0): 1})

    # A second public coordinate can rule out the principal root.
    negative = ("p : int -> int -> type\nc : (0 a : int) -> lt a 6 -> p 4 a\n"
                "%query all p (X*X) (X+5)")
    assert run(negative) == run(negative,"--draw-answers") == ["p 4 3"]
    assert replay_inputs(negative, "c=1", "7") == Counter({("p 4 3", -2): 1})

    # The unrelated finite axis still owns the first request, even
    # when the pending computed square will subsequently fail.
    for target in (3,4):
        pending = (f"p : int -> nat -> type\nc : (0 a : nat) -> lt a 3 -> p {target} a\n"
                   "%query all p ((X+1)*(X+1)) _")
        control = pending.replace("((X+1)*(X+1))",str(target))
        request = run(pending, "--bits", "-")
        assert request == run(control, "--bits", "-") and "need_bit" in request[0]

    # Resolving a dependent argument can bound a computed input to
    # naturals, permit both signs, or leave its sort unresolved.
    selected = ("p : {0 t : type} -> t -> type\ni : p {int} 4\nn : p {nat} 4\n"
                "%query all p (X*X)")
    assert sorted(run(selected)) == ["p {int} 4", "p {int} 4", "p {nat} 4"]
    unknown = ("p : (0 t : type) -> t -> type\nc : (0 t : type, 0 x : t) -> p t x\n"
               "%query all p _ (X*X)")
    assert run(unknown) == ["unresolved"]
    assert run(unknown, "--bits", "-")[0].endswith(" unresolved")

    # A constructor may alias the caller's X to a natural field. Both
    # shifted preimages fit, while a bare square admits only positive X.
    alias = ("p : int -> nat -> type\nc : (0 a : nat) -> p 4 a\n"
             "%query all p ((X-5)*(X-5)) X")
    assert sorted(run(alias)) == ["p 4 3", "p 4 7"]
    assert run(alias.replace("(X-5)*(X-5)", "X*X")) == ["p 4 2"]
    # Untyped rules retain their nonnegative enumeration default.
    assert run("%rule a : p 4\n%query all p (X*X)") == ["p 4"]

    # A fixed nonzero product bounds both hidden factors. Replaying
    # each address must recover the original input before translation.
    origin = 2**270 + 3
    product = (f"shift : int = int_add {origin-3} 3\np : int -> type\nneg : p -6\npos : p 4\n"
               "%query all p (int_mul (sub X shift) Y)")
    assert replay_inputs(product, "neg=3", "13") == Counter(
        (f"p {arg(x*y)}", x+origin, y)
        for x in range(-6, 7) for y in range(-6, 7) if x*y in (-6, 4))
    assert "unresolved" in run(product.replace("pos : p 4", "pos : p 0"), "--draw-answers", error=True)

    # Two live descriptions bound xy-x and the guard excludes zero.
    # The larger sibling reuses the local intersection's address for
    # an actual goal after the decoder restores the clause checkpoint.
    branches = """p : int -> int -> type
near : (0 x y : int) ->
  ne (int_mul x y) x ->
  lt -2 (int_mul 3 (sub (int_mul x y) x)) ->
  lt (int_mul 2 (sub (int_mul x y) (int_add x 0))) 10 ->
  p x y
later : (0 x y : int) ->
  lt (int_add (int_mul x x) (int_mul y y)) 5 ->
  lt (int_add (int_mul (int_add x 1) (int_add x 1))
  (int_mul (sub y 1) (sub y 1))) 4 ->
  p x y
%query all p (int_add A 2) (sub 3 B)"""
    near_pairs = [(x, y) for x in range(-4, 5) for y in range(-3, 6) if 0 < x*(y-1) < 5]
    later_pairs = [(x, y) for x in range(-2, 3) for y in range(-2, 3)
              if x*x + y*y < 5 and (x+1)**2 + (y-1)**2 < 4]
    assert replay_inputs(branches, "near=3", "17") == Counter(
        (f"p {arg(x)} {arg(y)}", x-2, 3-y) for x, y in near_pairs + later_pairs)
    unbounded = branches.replace("ne (int_mul x y) x ->", "")
    assert "unresolved" in run(unbounded, "--draw-answers", error=True)

    # Both factors are translated. The sparse choice belongs to the
    # original x coordinate, so its numeric weight travels with it.
    h = 2**270 + 1
    term = f"(int_mul (sub x {origin}) (sub x {origin+h}))"
    bands = f"p : int -> type = x => lt {-2*h-1} {term} & lt {term} {2*h+1}\n%query all p _"
    weights = ("--weight", f"{origin}=9")
    traced = classes(bands, *weights)
    assert traced == classes(bands, *weights, "--cold")
    assert traced[1] == {f"p {origin+x}": (1, Fraction(9 if x==0 else 1,16))
                         for x in (-1, 0, 1, 2, h-2, h-1, h, h+1)}
    # The first visible coordinate fixes the whole polynomial witness.
    # Read the two distant bands in numeric order before shuffling.
    clipped=bands.replace("\n%query",f" & ne {term} 0\n%query")
    ordered=[f"p {origin+x}" for x in (-1, 1, 2, h-2, h-1, h+1)]
    ranks="r : nat -> type = i => lt i 6\n%query all r _"
    draw=["--draw-answers","--seed","13"]
    assert run(clipped,*draw)==[ordered[int(key.split()[1])] for key in run(ranks,*draw)]
    nested=("p : int -> type = x => lt (int_mul (int_add x x) (int_add x 2)) 30\n"
            "%query p _")
    found=run(nested.replace("query","query all"),*draw)
    assert set(found)=={f"p {arg(i)}" for i in range(-10,11) if 2*i*(i+2)<30}
    assert run(nested,*draw)==found[:1]
    # The rank fixes the exact private input of the original source.
    translated=nested.replace("p _","p (sub 1 X)")
    claim,inputs=run(translated,*draw,"--proof")
    selected=int(found[0].split()[1].strip("()"))
    assert inputs==f"%inputs {1-selected}"
    picked=Path(directory)/"ranked.proof"
    picked.write_text(f"{claim}\n{inputs}\n")
    assert run(translated,"--verify-proof",picked)==["verified 1 LF obligation"]
    # Two factors depend on a common pin. Each live root has an
    # exact finite band even though neither has a literal endpoint.
    independent=("p : int -> int -> int -> type = x y k => "
                 "lt (int_mul (int_add x x) (int_add x k)) 30 & "
                 "lt (int_mul (int_add y y) (int_add y k)) 30\n"
                 "%query p (sub 1 X) (int_add Y 2) 2")
    ordered=[f"p {arg(x)} {arg(y)} 2" for x in range(-4,3) for y in range(-4,3)]
    digits=run("r : nat -> type = n => lt n 49\n%query all r _",*draw)
    keys=run(independent.replace("query","query all"),*draw)
    assert keys==[ordered[int(d.split()[1])]for d in digits]
    assert run(independent,*draw)==keys[:1]
    picked.write_text("\n".join(run(independent,*draw,"--proof"))+"\n")
    assert run(independent,"--verify-proof",picked)==["verified 1 LF obligation"]
    # The same finite support must be discoverable through the
    # original signed inputs. X=5 and Y=-6 correspond to x=y=-4.
    complete=independent.replace("query","query all")
    assert Counter(run(complete))==Counter(ordered)
    options=(*draw[1:],"--weight","5=2","--weight","-6=2")
    assert classes(complete,*options)==(keys,{
        f"p {arg(x)} {arg(y)} 2":(1,Fraction((1+(x==-4))*(1+(y==-4)),64))
        for x in range(-4,3) for y in range(-4,3)},(0,0))
    # Both operands of this guard are produced across the two axes.
    # The local bounds supply a choice. Only real search can certify
    # the surviving pairs and their original hidden inputs.
    coupled=complete.replace("\n%query"," & lt (int_add x y) (int_mul x y)\n%query")
    surviving=sorted(f"p {arg(x)} {arg(y)} 2"
                     for x in range(-4,3) for y in range(-4,3) if x+y<x*y)
    assert sorted(run(coupled))==surviving
    selected,counts,_=classes(coupled,*options)
    assert sorted(selected)==surviving and all(n==1 for n,_ in counts.values())
    assert run(coupled,*draw)==selected
    # An empty local preimage refutes this clause. Restoring one point
    # must leave the open or higher-degree peer unresolved.
    band="lt (int_mul (int_add x x) (int_add x 2)) 30"
    cuts=[f"ne x {i}" for i in range(-4,3)]
    cubic="lt (int_mul y (int_mul y y)) 7"
    join="lt (int_mul x y) (int_add x y)"
    for names,args,guards in [
            ("x y","(sub 1 X) (int_add Y 2)",[band,*cuts,"lt 0 y"]),
            ("y x","(int_add Y 2) (sub 1 X)",[cubic,band,*cuts,join])]:
        empty=f"p : int -> int -> type = {names} => {' & '.join(guards)}\n%query all p {args}"
        assert run(empty,*draw)==["no_answer"]
        assert classes(empty)==(["no_answer"],{},(1,1))
        live=empty.replace(" & ne x 2","")
        assert "unresolved" in run(live,*draw,error=True)
    # Neither a negative discriminant nor a false closed comparison
    # needs finite endpoints. Their neighboring live cases stay open.
    for test in [band.replace(" 30"," -2"), "lt -2 -2"]:
        lower=f"p : int -> int -> type = x y => {test} & {cubic}\n%query all p _ _"
        assert run(lower,*draw)==["no_answer"]
        assert "unresolved" in run(lower.replace("-2 &","-1 &"),*draw,error=True)
        assert "budget_exhausted" in run(lower,*draw,"--steps","1",error=True)
    # A failure still occupies its own derivation interval, leaving the
    # other proof and its hidden inputs available for replay.
    premises=" -> ".join([band,*cuts,"lt 0 y"])
    branch=(f"p : int -> int -> type\nbad : (0 x y : int) -> {premises} -> p x y\n"
            "good : p 3 4\n%query all p (sub 1 X) (int_add Y 2)")
    half=Fraction(1,2)
    assert classes(branch)==(["p 3 4"],{"p 3 4":(1,half)},(1,half))
    single=branch.replace("query all","query")
    picked.write_text("\n".join(run(single,*draw,"--proof"))+"\n")
    assert run(single,"--verify-proof",picked)==["verified 1 LF obligation"]
    # Seven constructor arguments times both signed square roots.
    # The display hides both the proof argument and the original input.
    duplicate=("p : int -> type\nc : (0 h : int) -> "
               "lt (int_mul (int_add h h) (int_add h 2)) 30 -> p 4\n"
               "%query all p (int_mul X X)")
    weighted_h=("--weight","-4=2")
    paths=run(duplicate,"--draw",*weighted_h)
    assert paths==run(duplicate,"--draw","--cold",*weighted_h)
    assert classes(duplicate,*weighted_h)==(["p 4"],{"p 4":(14,1)},(0,0))
    seen=Counter()
    for bits,lo,hi,key in map(bounded,paths):
        problem=duplicate.replace("query all","query")
        claim,inputs=run(problem,"--range","--bits",bits,"--proof",*weighted_h)
        picked.write_text(f"{claim}\n{inputs}\n")
        run(problem,"--verify-proof",picked)
        h_value=int(claim.split()[2])
        x=int(inputs.removeprefix("%inputs "))
        assert key=="p 4" and hi-lo==Fraction(1+(h_value==-4),16)
        seen[x,h_value]+=1
    assert seen==Counter(itertools.product((-2,2),range(-4,3)))
    # The difference of the two quadratics is 2*x. Either writer for y
    # leaves the same two legal roots, but expanding y² via x² is quartic.
    linear=("not (ne y (sub (int_mul (int_add x 1) (sub x 1)) "
            "(int_add (int_mul (int_add x 2) (sub x 4)) 7)))")
    square="not (ne y (int_mul x x))"
    rivals=[linear,square,band,"not (lt y x)","not (ne z (int_mul y y))"]
    expected_rivals={"p 0 0 0":(1,Fraction(1,4)), "p 2 4 16":(1,Fraction(3,4))}
    for guards in [rivals,list(reversed(rivals))]:
        body=" & ".join(guards)
        source=f"p : int -> int -> int -> type = x y z => {body}\n%query all p _ _ _"
        assert sorted(run(source))==sorted(run(source,*draw))==sorted(expected_rivals)
        assert classes(source,"--weight","2=3")[1:]==(expected_rivals,(0,0))
    private=("p : int -> type\nc : (0 x y z : int) -> "+" -> ".join(rivals)+
             " -> p 4\n%query all p (int_mul X X)")
    weights=("--weight","2=3")
    assert classes(private,*weights)==(["p 4"],{"p 4":(4,1)},(0,0))
    witnesses={}
    for bits,lo,hi,key in map(bounded,run(private,"--draw",*weights)):
        single=private.replace("query all","query")
        claim,inputs=run(single,"--range","--bits",bits,"--proof",*weights)
        picked.write_text(f"{claim}\n{inputs}\n")
        run(single,"--verify-proof",picked)
        x,y,z=map(int,claim.split()[2:5])
        h=int(inputs.removeprefix("%inputs "))
        assert key=="p 4" and y==x*x and z==y*y
        witnesses[x,h]=hi-lo
    assert witnesses=={(x,h):Fraction((3 if x else 1)*(3 if h>0 else 1),16)
                       for x,h in itertools.product((0,2),(-2,2))}
    # Both writers are quadratic. Their difference permits x=0,2.
    # The original y²=2z requires exact division on both candidate rows.
    rival="not (ne y (sub (int_mul (int_mul 2 x) x) (int_add x x)))"
    tie=(f"p : int -> int -> int -> type = x y z => {band} & {square} & {rival} & "
         "not (ne (int_add z z) (int_mul y y)) & not (lt y x)\n"
         "%query all p (sub 1 X) (int_add Y 3) (sub 4 Z)")
    assert classes(tie,"--weight","-1=3")[1:]==({
        "p 0 0 0":(1,Fraction(1,4)), "p 2 4 8":(1,Fraction(3,4))},(0,0))
    # Move the second root to x=3. The attempted assignment 2z=81
    # fails and retains the mass attached to its original X=-2.
    odd=tie.replace(rival,rival.replace("int_add x x","int_mul 3 x")).replace(" 30 &"," 64 &")
    assert classes(odd,"--weight","-2=3")[1:]==({
        "p 0 0 0":(1,Fraction(1,4))},(1,Fraction(3,4)))
    # The original guard rejects every rank despite agreement of the
    # two different definitions of y on all seven inputs.
    same="not (ne y (int_add (int_mul (int_add x 1) (sub x 1)) 1))"
    quartic=(f"p : int -> int -> int -> type = x y z => {band} & {square} & {same} & "
             "not (ne z (int_mul y y)) & ")
    lose=quartic+"ne (int_mul (int_mul x z) x) (int_mul y z)\n%query all p _ _ _"
    assert classes(lose)==(["no_answer"],{},(7,1))
    # A second quartic writer needs pointwise compatibility at every rank.
    both=quartic+"not (ne z (int_mul (int_mul x y) x))\n%query all p _ _ _"
    assert classes(both,"--weight","-4=2")[1:]==({
        f"p {arg(x)} {x*x} {x**4}":(1,Fraction(1+(x==-4),8)) for x in range(-4,3)},(0,0))
    # With only x=3 left, the inverted interval is empty. Search
    # must still be able to reject the nonintegral quotient.
    assert classes(odd.replace(" => "," => ne x 0 & "))[0]==["no_answer"]
    # Two components share a pin, with their public fields interleaved.
    # Only the second needs point replay for two quartic writers.
    def block(x,y,z):
        return (f"lt (int_mul (int_add {x} {x}) (int_add {x} k)) 64 & "
                f"not (ne {y} (int_mul {x} {x})) & "
                f"not (ne {y} (sub (int_mul (int_mul 2 {x}) {x}) (int_mul 2 {x}))) & "
                f"not (ne {z} (int_mul {y} {y})) & not (lt {y} {x})")
    body=f"{block('x','y','z')} & {block('a','b','c')} & not (ne c (int_mul (int_mul a b) a))"
    joined=("p : "+"int -> "*7+f"type = x a y b z c k => {body}\n"
            "%query all p (sub 1 X) (sub 1 A) _ _ _ _ 2")
    assert classes(joined,"--weight","-1=3")[1:]==({
        f"p {x} {a} {x*x} {a*a} {x**4} {a**4} 2":
        (1,Fraction((3 if x else 1)*(3 if a else 1),16))
        for x,a in itertools.product((0,2),repeat=2)},(0,0))
    cross=joined.replace("\n%query"," & lt c z\n%query")
    assert run(cross)==["p 2 0 4 0 16 0 2"]
    # This equation can write across owners. At y=b=0, w is free.
    open_join=("p : "+"int -> "*8+f"type = x a y b z c k w => {body} & "
               "not (ne b (int_mul y w))\n%query all p (sub 1 X) (sub 1 A) _ _ _ _ 2 _")
    assert "unresolved" in run(open_join,*draw,error=True)
    # The divisor changes sign across the holes. Its nearest magnitude
    # is h² at x=0, and the transformed input X still carries the weight.
    h=2**270+3
    scaled=f"(int_mul {h} x)"
    divisor=f"(sub (int_mul {scaled} {scaled}) (int_mul {h} {h}))"
    invert=(f"p : int -> int -> int -> type = z y x => {band} & {square} & "
            f"ne x (-1) & ne x 1 & not (ne (int_mul z {divisor}) (int_mul {divisor} y))\n"
            f"%query all p _ _ (int_add X {h})")
    wanted={f"p {x*x} {x*x} {arg(x)}":(1,Fraction(4 if x==-4 else 1,8))
            for x in (-4,-3,-2,0,2)}
    assert sorted(run(invert))==sorted(wanted)
    assert classes(invert,"--weight",f"{-h-4}=4")[1:]==(wanted,(0,0))
    for cut in ("ne x (-1) & ","ne x 1 & "):
        assert "unresolved" in run(invert.replace(cut,""),*draw,error=True)
    # Before any address is allocated to x, y=1 forces 0=3.
    # With an existing seven-way split those two addresses remain.
    constraint="not (ne (int_mul z (sub y 1)) (int_add (int_mul y (sub y 1)) 3))"
    poles=f"p : int -> int -> int -> type = x y z => {band} & {square} & {constraint}\n%query all p _ _ _"
    for example,weight,dead in [(poles,4,2),(poles.replace("=>","=> lt -5 x & lt x 3 &"),2,4)]:
        assert classes(example,"--weight",f"0={weight}")[1:]==({
            "p (-2) 4 5":(1,Fraction(1,8)), "p 0 0 (-3)":(1,Fraction(weight,8)),
            "p 2 4 5":(1,Fraction(1,8))},(dead,Fraction(dead,8)))
    assert "unresolved" in run(poles.replace(" 3))"," (int_add x 1)))"),*draw,error=True)
    # The second product is waiting on z. Each conflict follows by
    # temporarily supplying just the corresponding original x.
    chain=(f"p : int -> int -> int -> int -> type = x y z w => {band} & {square} & "
           "not (ne (int_mul z (int_add x 1)) (int_add (int_mul y (int_add x 1)) 3)) & "
           "not (ne (int_mul w (sub x 1)) z)\n%query all p _ _ _ _")
    assert sorted(run(chain))==["p (-4) 16 15 (-3)","p 0 0 3 (-3)","p 2 4 5 5"]
    # A whole refutation after a priced constructor and its two hidden
    # signed roots fails both existing paths without another split.
    bad=constraint.replace("(sub y 1)","(int_mul x (sub x 2))")
    paid=("p : int -> type\nok : p 9\nvia : (0 x y z : int) -> "
          f"{band} -> {square} -> {bad} -> {rival} -> p 4\n%query all p (int_mul X X)")
    assert classes(paid,"--weight","via=3")==(["p 9"],{"p 9":(2,Fraction(1,4))},(2,Fraction(3,4)))
    # The earlier output z depends on a cycle. Substitution leaves
    # y²+y=2. The weight belongs to y, even when y+8 has a lower
    # address than the free cell to which matching has linked y.
    cycle=("p : int -> int -> int -> type = z x y => not (ne z (int_mul 3 x)) & "
           "not (ne x (int_mul 2 y)) & "
           "not (ne y (sub (int_add (int_mul x x) (int_mul 5 y)) 8))\n"
           "%query all p _ _ _")
    expected_cycle={"p (-12) (-4) (-2)":(1,Fraction(1,4)), "p 6 2 1":(1,Fraction(3,4))}
    assert sorted(run(cycle))==sorted(expected_cycle)
    assert classes(cycle,"--weight","1=3")[1:]==(expected_cycle,(0,0))
    # Each H branch fixes W=H-Z. The wide bound forces X+Y=0
    # since H=300000*(X+Y)+Y-X and |X|,|Y| are at most 100001.
    # Only H=±2 remain, with the weight of the original choice.
    guarded = """p : int -> int -> int -> int -> int -> int -> type = h z w v x y =>
  lt (-3) h & lt h 3 & ne h 0 &
  lt (-30000000000) z & lt z 30000000000 &
  not (ne w (sub h z)) & not (ne (int_mul 5 z) v) &
  not (ne z (int_mul 299999 x)) & not (ne w (int_mul 300001 y))
%query all p (sub 1 H) (sub 2 Z) (int_add W 2) (sub 0 V) X Y"""
    private = Path(directory) / "guards.proof"
    single = guarded.replace("%query all","%query")
    wanted = {}
    for bit,y in (("00",-1),("11",1)):
        h,z,w = 2*y,-299999*y,300001*y
        vals = (h,z,w,5*z,-y,y)
        key = "p "+" ".join(map(arg,vals))
        wanted[key] = (1,Fraction(5 if y>0 else 1,8))
        if y>0:
            survives = key
        body,inputs = run(single,"--proof","--range","--bits",bit)
        assert inputs == f"%inputs {1-h} {2-z} {w-2} {-5*z}"
        private.write_text(f"{body}\n{inputs}\n")
        run(single,"--verify-proof",private)
    assert sorted(run(guarded)) == sorted(wanted)
    assert classes(guarded,"--weight","2=5")[1:] == (wanted,(2,Fraction(1,4)))
    # Extra signed views of Z must preserve the interval already paid
    # for H, including the two branches that later fail.
    aliased = guarded.replace("(sub 2 Z)", "(sub 5 (int_add Z 3))")
    assert aliased != guarded
    for prefix in ("000", "001", "010", "1"):
        opts = ("--bits", prefix, "--weight", "2=5")
        assert run(aliased, *opts) == run(guarded, *opts)
    assert run(guarded.replace("ne h 0", "ne h 0 & ne x 1")) == [survives]
    # Only x has independent bounds. 2x=3y fails at five of the
    # seven inputs. The surviving x=-3 gets its weight from X=4.
    dependent=(f"p : int -> int -> int -> type = x y z => {band} & "
               "not (ne (int_mul 2 x) (int_mul 3 y)) & not (ne z (int_mul x y))\n"
               "%query all p (sub 1 X) (int_add Y 2) _")
    assert classes(dependent,"--weight","4=2")[1:]==({
        "p (-3) (-2) 6":(1,Fraction(1,4)), "p 0 0 0":(1,Fraction(1,8))},
        (5,Fraction(5,8)))
    # Here x and z bound the two ends of x*y+x=z. The multiplier
    # vanishes at hidden X=1, while X=0 remains legal.
    recover=(f"p : int -> int -> int -> type = x y z => {band} & {band.replace('x','z')} & "
             "ne x 0 & not (ne (int_add (int_mul x y) x) z)\n"
             "%query all p (sub 1 X) (int_add Y 2) (sub 2 Z)")
    assert sorted(run(recover,*draw))==sorted(
        f"p {arg(x)} {arg(z//x-1)} {arg(z)}"
        for x,z in itertools.product(range(-4,3),repeat=2) if x and not z%x)
    # At x=0 the equation forces z=0, independent of y. A guard on
    # either cube can disprove this case. A guard on y alone cannot.
    for slot in ("x","z"):
        cube=f"(int_mul (int_mul {slot} {slot}) {slot})"
        guarded=recover.replace("ne x 0",f"ne {cube} 0")
        assert sorted(run(guarded,*draw))==sorted(
            f"p {arg(x)} {arg(z//x-1)} {arg(z)}"
            for x,z in itertools.product(range(-4,3),repeat=2)
            if x and not z%x and (slot=="x" or z))
        live=guarded.replace(f"ne {cube} 0",f"ne {cube} 1")
        assert "unresolved" in run(live,*draw,error=True)
    # The quadratic gives a finite seed. Only a ground check of
    # the cubic can filter it and recover the other signed input.
    degree=(f"p : int -> int -> type = x y => {band} & "
            "not (ne y (int_mul x (int_mul x x))) & lt y 2\n"
            "%query all p (sub 1 X) (int_add Y 2)")
    cubes=sorted(f"p {arg(x)} {arg(x**3)}" for x in range(-4,3) if x**3<2)
    assert sorted(run(degree))==sorted(run(degree,*draw))==cubes
    # A cancelled result does not permit unbounded growth on the
    # way to it. The source grows only linearly with the chain.
    powers=["x"]+[f"y{i}" for i in range(16)]
    steps=" -> ".join(f"not (ne {v} (int_mul {u} {u}))" for u,v in zip(powers,powers[1:]))
    huge=(f"p : int -> type\nc : (0 {' '.join(powers)} : int) -> {band} -> {steps} -> "
          f"ne (sub {powers[-1]} {powers[-1]}) 1 -> p x\n%query all p (sub 1 X)")
    # A finite sibling must not turn a genuinely open component
    # or a suspended opaque test into a new decoder choice.
    for blocked in [huge, recover.replace("ne x 0 & ",""), recover.replace("ne x 0","ne y 0"),
                    cycle.replace("(sub (int_add (int_mul x x) (int_mul 5 y)) 8)","(sub x y)"),
                    complete.replace("lt (int_mul (int_add y y) (int_add y k)) 30","lt 0 y"),
                    "hidden : int\n"+complete.replace("30 &","30 & lt hidden x &")]:
        assert run(blocked,"--range","--bits","-")==["- [0b0, 0b1) unresolved"]
    # Shifting the caller toward or away from the polynomial's
    # natural origin must preserve both signed solutions.
    shift,scale=2**270,2**250+3
    product=f"(int_mul (int_mul {scale} x) (int_add x {scale}))"
    narrow=f"lt -1 {product} & lt {product} 30"
    forward=f"p : int -> type = x => {narrow}\n%query all p (int_add X {shift})"
    inverse=f"p : int -> int -> type = y x => {narrow}\n%query all p (int_add X {shift}) X"
    assert set(run(forward,*draw))=={f"p {arg(x)}" for x in (-scale,0)}
    assert set(run(inverse,*draw))=={f"p {x+shift} {arg(x)}" for x in (-scale,0)}
    # Neither factor has an integral zero. Centering between them
    # recovers the two roots with 3*x+shift in {-2,1}.
    f=f"(int_add (int_mul 3 x) {shift})"
    poly=f"(int_mul (int_mul {scale} {f}) (int_add {f} 3))"
    centered=(f"p : int -> type = x => lt {-3*scale} {poly} & lt {poly} {5*scale}\n"
              "%query all p _")
    assert set(run(centered,*draw))=={f"p {arg((x-shift)//3)}" for x in (-2,1)}
    # Rewind wide named values even when the same constructor has
    # multiple private witnesses for each result.
    alias=(f"one : int = int_add -1 {2**270+1}\np : int -> type\n"
           "c : (0 h : nat) -> lt h 3 -> p one\n%query all p _")
    for src,paths in ((sums,{"p 3":4}), (roots,{"p 4":2}),
                      (factors,expected), (alias,{f"p {2**270}":3})):
        selected,counts,_=classes(src,"--seed","13")
        assert {k:n for k,(n,_) in counts.items()}==paths
        draw=["--draw-answers","--seed","13"]
        assert run(src,*draw)==selected
        single=src.replace("query all","query")
        assert run(single,*draw)==selected[:1]
        evidence=run(single,*draw,"--proof")
        assert evidence==run(single,*draw,"--proof","--trace-draws")
        certificate=Path(directory)/"hidden.proof"
        certificate.write_text("\n".join(evidence)+"\n")
        assert run(single,"--verify-proof",certificate)==["verified 1 LF obligation"]
    # A successful prefix cannot authorize a draw after an overrun or
    # when a zero leaves an unbounded private input on a later branch.
    limited="p : nat -> type = n => lt n 32\n%query all p (X+Y)"
    assert "budget_exhausted" in run(limited,"--draw-answers","--steps","128",error=True)
    open_product=factors.replace("ne a 1 & ","")
    assert "unresolved" in run(open_product,"--draw-answers",error=True)
    missing="p : nat -> type\na : p 0\n%query p (X*0)"
    assert "unresolved" in run(missing,"--draw-answers",error=True)
    loop="%rule loop : spin X -> spin X\n%rule l : spin X -> p X\n%rule r : p 7\n%query p _"
    assert run(loop,"--steps","1024")==["p 7"]
    assert run(loop.replace("%query", "%query all"),"--steps","1024")==["p 7", "budget_exhausted"]
    # A slow middle leaf yields to a sibling. Resuming after an answer
    # must preserve its other pending alternatives and their multiplicities.
    delay = "%rule tick : step0\n" + "".join(
        f"%rule tick{i} : step{i} -> step{i} -> step{i+1}\n" for i in range(12))
    nested = (delay + "%rule x : q 1\n%rule z : step12 -> q 2\n%rule w : q 1\n"
              "%rule nested : q X -> p X\n%rule sibling : p 3\n%query all p _")
    partial = run(nested, "--steps", "4096")
    assert "p 1" in partial and "p 3" in partial and partial[-1] == "budget_exhausted"
    assert Counter(run(nested)) == Counter(["p 1", "p 2", "p 1", "p 3"])
    for src in (loop, loop.replace("%query", "%query all")):
        assert run(src, "--bit-depth", "1", "--steps", "1024") == [
            "1 [0b0.1, 0b1) p 7", "budget_exhausted"]
    assert run("%query nth _ [3,5,6] 5","--bits","011")[0].endswith("nth 2 [3, 5, 6] 5")
    typed = "p : nat -> type\na : p 10\nb : p 20\nc : p 30\n%query p _"
    assert run(typed,"--proof","--bits","011")==["%check b : (p 20)"]
    assert run(typed,"--proof","--bits","11")==["%check c : (p 30)"]
    assert "need_bit" in run(typed,"--proof","--bits","0",error=True)
    assert run(typed,"--proof","--bit-depth","3")[0] in [f"%check {name} : (p {n})" for name,n in zip("abc",[10,20,30])]
    assert "depth_exhausted" in run(typed,"--proof","--bit-depth","1",error=True)
    blocked = "p : nat -> type\nspin : nat -> type\nstuck : spin 2 -> spin 2\nfirst : spin 2 -> p 2\nok : p 3\n%query p _"
    assert run(blocked, "--steps", "1024") == ["p 3"]
    assert run(blocked, "--proof", "--steps", "1024") == ["%check ok : (p 3)"]
    graph = Path(directory) / "fair.graph"
    graph.write_text("\n".join(run(blocked, "--proof-graph", "--steps", "1024")) + "\n")
    assert run(blocked, "--verify-proof", graph) == ["verified 1 LF obligation"]
    assert run(blocked,"--proof","--bit-depth","1","--steps","1024")==["%check ok : (p 3)"]
    sudoku=(examples/"sudoku.no").read_text()
    answer=run(sudoku)[0]
    assert run(sudoku,"--bits","-")==["- [0/1, 1/1) "+answer]
    names=" ".join("X"+str(i) for i in range(170))
    body=" -> ".join("between 1 3 "+x for x in names.split())
    wide=f"%rule wide : {body} -> test {names}\n%query test {names}"
    word="1"*300
    answer,=run(wide,"--bits",word)
    prefix,l,r,v=interval(answer)
    assert r==1 and r-l==Fraction(1,3**170) and v.split()[1:]==["3"]*170
    assert len(prefix)==(3**170).bit_length()
    tensor=(examples/"tensor.no").read_text().split("# The negative")[0]
    assert "unpack" in run(tensor,"--luby","512","--proof")[0]
    swap=(examples/"swap.no").read_text()
    assert run(swap,"--proof","--luby","1024")==run(swap,"--proof")
    project="alpha : type\n%synth pick : alpha & alpha -o alpha"
    assert run(project,"--proof","--bits","0","--weight","fst=3")==["pick = x => fst (x)"]
    assert run(project,"--proof","--bits","11","--weight","fst=3")==["pick = x => snd (x)"]
    impossible="alpha : type\nbeta : type\ngamma : type\nuse : alpha -o beta -o gamma\n%synth bad : alpha & beta -o gamma"
    assert run(impossible,"--bit-depth","4")==["no_answer"]
    evidence="five = 5\nfifteen = 15\n%synth large : not ((n : nat) -> lt n 10)"
    assert run(evidence,"--bits","0")==["0 [0/2, 1/2) no_answer"]
    assert run(evidence,"--proof","--weight","fifteen=3","--bits","1")==["large = counter (fifteen) (decide)"]
    assert run("alpha : type\n%synth p : alpha -o alpha + alpha","--bits","0","--weight","inl=3","--proof")==["p = x => inl (x)"]
    assert run("alpha : type\n%synth p : alpha -o alpha + alpha","--bits","11","--weight","inl=3","--proof")==["p = x => inr (x)"]
    assert run("alpha : type\n%synth absent : not alpha","--luby","512")==["no_answer"]
    assert "cases" in run("alpha : type\nbeta : type\n%synth swap : alpha + beta -o beta + alpha","--proof","--bit-depth","5")[0]
    # Replay each syntactically distinct caller at its reported address.
    # The graph must retain the exact number of supplied lambdas.
    def callers(src, *flags, allow_cutoffs=False, address_depth=8, open_literals=False):
        proof = Path(directory) / "caller.proof"
        checker = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else binary
        rows = run(src, *flags, "--bit-depth", str(address_depth))
        if open_literals:
            assert rows.pop() == "depth_exhausted"
        elif allow_cutoffs and rows[-1] == "unresolved":
            rows.pop()
        spans = sorted((l, r) for _, l, r, _ in map(bounded, rows))
        assert all(r <= l for (_, r), (l, _) in zip(spans, spans[1:]))
        reached = {}
        graphs = set()
        for line in rows:
            bits, left, right, text = bounded(line)
            args = (*flags, "--range", "--bits", bits)
            assert run(src, *args) == [line]
            if text == "unresolved":
                assert allow_cutoffs
                for flag in ("--proof", "--proof-graph"):
                    assert run(src, *args, flag, error=True).strip().endswith(" " + line)
                continue
            assert text not in reached
            assert run(src, *args, "--proof") == [text]
            graph = run(src, *args, "--proof-graph")
            proof.write_text(text + "\n")
            assert subprocess.check_output([checker, "--compile-proof", proof, file],
                                           text=True, timeout=15).splitlines() == graph
            graphs.add(tuple(graph))
            reached[text] = (bits, right-left)
        assert len(graphs) == len(reached)

        ordinary = flags if "--synth-depth" in flags else ()
        assert run(src, *ordinary, "--proof")[0] in reached
        return reached

    def scalar_operators():
        checker = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else binary
        proof = Path(directory) / "scalar.proof"

        def checked(src, body):
            file.write_text(src)
            proof.write_text(body + "\n")
            return subprocess.check_output([checker, "--compile-proof", proof, file],
                                           text=True, timeout=15).splitlines()

        # The observation rules out the identity. Both operand orders
        # must traverse the entire path, including the query proof.
        src = "p : nat -> type\nzero : p 0\n%synth f : nat -o nat\n%query p (f 1)\n"
        legal = [checked(src, f"f = i => mul {args}\n%check zero : (p (f 1))")
                 for args in ("i 0", "0 i")]
        assert run(src, "--proof-graph") in legal
        unrelated = "%class action a where\n  act : a -> a\n"
        assert run(unrelated + src, "--proof-graph") in legal
        assert "unresolved" in run(src, "--synth-depth", "0", "--proof", error=True)
        rows = run(src, "--synth-depth", "1", "--bit-depth", "8")
        assert rows[-1] == "unresolved"
        paid = [run(src, "--synth-depth", "1", "--range", "--bits", bounded(r)[0],
                    "--proof-graph") for r in rows if ") f = " in r]
        assert sorted(paid) == sorted(legal)
        assert run(src, "--steps", "1", "--bit-depth", "8") == ["budget_exhausted"]

        # A widened expression can spend two linear inputs in a single
        # premise. Its assignment still keeps the exact application.
        widened = "a : type\nuse : int -o a\n%synth f : nat -o nat -o a"
        legal = [checked(widened, f"f = i j => use (of_nat ({op} {args}))")
                 for op, args in itertools.product(("add", "mul"), ("i j", "j i"))]
        paths = callers(widened, "--synth-depth", "2", allow_cutoffs=True)
        assert sorted(checked(widened, text) for text in paths) == sorted(legal)

        # A numeral in this very goal may supply an argument. The
        # same numeral in an unrelated arrow is not an operand seed.
        prefix = "p : nat -> type\nuse : nat -o p 77\n%synth f : nat -o "
        paths = callers(prefix+"p 77", "--synth-depth", "2", allow_cutoffs=True)
        assert checked(prefix+"p 77", "f = i => use (mul i 77)") in [
            checked(prefix+"p 77", text) for text in paths]
        assert all("77" not in text for text in callers(prefix+"nat", allow_cutoffs=True))

        # Repeating a parameter is legal in an erased callback.
        # The same arrow in a live field must use it exactly once.
        for grade in ("0", "1"):
            sig = f"t : type\nlift : {{{grade} cb : nat -o nat}}. t\n%synth val : t"
            paths = callers(sig, "--synth-depth", "2", allow_cutoffs=True)
            assert any("add" in text for text in paths) == (grade == "0")

    scalar_operators()

    dep=(examples/"dependent.no").read_text()
    assert set(callers(dep)) == {"intro = build", "intro = n => build n",
                                 "intro = n p => build n p", "intro = n p q => build n p q"}
    exists=(examples/"choose.no").read_text()
    assert run(exists,"--bits","0")==["0 [0/2, 1/2) no_answer"]
    assert run(exists,"--proof","--weight","b=3","--bits","1")==["example = mk b pb qb"]
    assert run(exists,"--proof","--luby","64")==run(exists,"--proof")
    exchange=(examples/"exchange.no").read_text()
    assert run(exchange,"--bits","-")==["- [0/1, 1/1) need_bit 2"]
    assert run(exchange,"--bit-depth","0")==["depth_exhausted"]
    orders = callers(exchange)
    direct = "exchange = f => f"
    partial = "exchange = f x => f x"
    swapped = "exchange = f x y => f y x"
    normal = "exchange = f x y => f x y"
    assert set(orders) == {direct, partial, swapped, normal}
    assert orders[swapped][1] == orders[normal][1]
    for text, (bits, _) in orders.items():
        assert run(exchange, "--bits", bits+"111", "--proof") == [text]
    assert run(exchange, "--proof", "--bit-depth", "8")[0] in orders
    assert "need_bit" in run(exchange,"--proof","--bits","-",error=True)
    # A checked continuation restricts the original leaves in place. A
    # failed alias and its declarations must not survive into the next trial.
    prefix="%use foundation\na : type\nx : a\ny : a\n%synth pick : a\n"
    both=run(prefix,"--bit-depth","1")
    suffix_graph=Path(directory)/"suffix.proof"
    for chosen in ("x","y"):
        suffix=f"alias : a = pick\nneeds : eq a alias {chosen} = refl a {chosen}\n"
        src=prefix+suffix
        good,bad=sorted(both,key=lambda line:not line.endswith(" = "+chosen))
        assert run(src,"--bit-depth","1")==[good]
        address,_,_,answer=bounded(good)
        assert run(src,"--bits",address)==run(prefix,"--bits",address)
        assert run(src,"--draw","--proof")==[answer]
        graph=run(src,"--bit-depth","1","--proof-graph")
        suffix_graph.write_text("\n".join(graph)+"\n")
        assert run(src,"--verify-proof",suffix_graph)==["verified 1 LF obligation"]
        wrong=bounded(bad)[0]
        for flag in ([],["--proof"],["--proof-graph"]):
            error=run(src,"--bits",wrong,*flag,error=True)
            assert "type mismatch" in error and wrong+" [" in error
    # Measure each address in isolation. Stopping one step before the
    # successful check still leaves enough to check the preceding alias.
    rejected_leaf,accepted_leaf=map(bounded,both)
    chosen=accepted_leaf[-1].split()[-1]
    alias=prefix+"alias : a = pick\n"
    limited=alias+f"needs : eq a alias {chosen} = refl a {chosen}\n"
    def allowance(bits,reject):
        def fits(steps):
            flags=("--bits",bits,"--steps",str(steps))
            if reject:
                return "type mismatch" in run(limited,*flags,"--proof",error=True)
            return run(limited,*flags)[0].endswith(accepted_leaf[-1])
        lo,hi=0,1
        while not fits(hi):
            lo,hi=hi,2*hi
        while hi-lo>1:
            mid=(lo+hi)//2
            if fits(mid):
                hi=mid
            else:
                lo=mid
        return hi
    denied=allowance(rejected_leaf[0],True)
    accepted=allowance(accepted_leaf[0],False)
    short=("--bits",accepted_leaf[0],"--steps",str(accepted-1))
    assert run(alias,*short)[0].endswith(accepted_leaf[-1])
    assert run(limited,*short)[0].endswith("budget_exhausted")
    shared=str(max(denied,accepted))
    assert run(limited,"--bit-depth","1","--steps",shared)==["budget_exhausted"]
    failed=prefix+"unused : missing"
    assert "missing" in run(failed,"--bit-depth","1",error=True)
    # An unknown name at the start of a signature is an input error,
    # independent of the selected binding. No interval was rejected.
    trace=run(failed,"--draw","--trace-draws","--proof",error=True)
    assert "draw=" not in trace and "unknown LF name missing" in trace
    # The walk can spend more than the fixed LF preparation allowance.
    # Only one first choice works. Each later fill can also reference
    # any earlier binding, even when the visible answer stays the same.
    width = 12
    many = ("a : type\n" + "".join(f"i{i} : a\n" for i in range(width)) +
            f"goal : a -> type\nyes : goal i{width-1}\n"
            "%synth first : a\n%synth second : a\n%synth third : a\n"
            "%query all goal first")
    assert run(many, "--steps", "10000000") == ["goal first"] * ((width+1)*(width+2))

    # Build the oracle from supplied evidence, independently of search.
    # All four candidates for second have the same resource profile.
    # The first choice determines which two have the required type.
    def multiple_fills():
        checker = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else binary
        proof = Path(directory) / "fills.proof"
        family = """%use foundation
a : type
x : a
y : a
p : a -> type
px : p x
ux : p x
py : p y
uy : p y
%synth first : a
alias : a = first
%synth second : p alias
"""
        checked = """needs : eq a alias x = refl a x
seen : eq (p x) second ux = refl (p x) ux
"""
        # Both clauses print the same answer, but the proofs differ.
        query = """q : (0 u : a) -> p u -> type
left : q y uy
right : q y uy
%query q alias second
"""
        prefixes = {}
        pairs = {("x", "px"), ("x", "ux"), ("y", "py"), ("y", "uy")}
        for suffix, accepted in [("", pairs), (checked, {("x", "ux")}), (query, {("y", "uy")})]:
            src = family + suffix
            asking = suffix == query
            file.write_text(src)
            graphs = {}
            for a, b in itertools.product("xy", ("px", "ux", "py", "uy")):
                pair = (f"first = {a}", f"second = {b}")
                valid = (a, b) in accepted
                for rule in (("left", "right") if asking else (None,)):
                    lines = pair + ((f"%check {rule} : (q alias second)",) if rule else ())
                    proof.write_text("\n".join(lines) + "\n")
                    result = subprocess.run([checker, "--compile-proof", proof, file],
                                            capture_output=True, text=True, timeout=15)
                    assert result.returncode == (0 if valid else 2), (lines, result)
                    if valid:
                        graphs[lines] = result.stdout.splitlines()
            assert len(set(map(tuple, graphs.values()))) == len(graphs)

            def certificate(*args):
                lines = tuple(run(src, *args, "--proof"))
                assert lines in graphs, (suffix, args, lines)
                assert run(src, *args, "--proof-graph") == graphs[lines]
                return lines

            certificate()
            certificate("--bit-depth", "8")
            certificate("--draw", "--seed", "13")
            # Enumerate every path. A query proof certifies one answer,
            # so replay each address with the single-answer directive.
            all_src = src.replace("%query ", "%query all ")
            modes = [("--bit-depth", "8")]
            if asking:
                assert run(all_src) == ["q alias second"] * len(graphs)
                modes.append(("--draw", "--seed", "13"))
            for mode in modes:
                width = 3 if asking else 2
                rows = run(all_src, *mode)
                if "--draw" in mode:
                    traced = subprocess.run([binary, *mode, "--trace-draws", file],
                                            check=True, capture_output=True, text=True, timeout=15)
                    assert traced.stdout.splitlines() == rows
                    draws = [match[1] for line in traced.stderr.splitlines()
                             if (match := re.match(r"draw=.*? ([01]+ \[0b.*)", line))]
                    partition(draws)
                    assert Counter(row for row in draws if not row.endswith(" no_answer")) == Counter(rows[::width])
                assert len(rows) == width * len(graphs), rows
                seen = []
                for i in range(0, len(rows), width):
                    bits, lo, hi, first = bounded(rows[i])
                    args = ("--range", "--bits", bits)
                    assert run(all_src, *args) == rows[i:i+width]
                    lines = certificate(*args)
                    assert lines[:2] == (first, rows[i+1])
                    if not suffix:
                        prefixes[lines] = (lo, hi)
                    else:
                        # Suffixes refine the existing addresses in place.
                        start, end = prefixes[lines[:2]]
                        assert start <= lo < hi <= end
                    if asking:
                        assert rows[i+2] == "q alias second"
                    seen.append(lines)
                assert Counter(seen) == Counter(graphs.keys())

            assert run(src, "--bit-depth", "0") == ["depth_exhausted"]
            for flag in ("--proof", "--proof-graph"):
                assert "depth_exhausted" in run(src, "--bit-depth", "0", flag, error=True)
                assert "budget_exhausted" in run(src, "--draw", "--steps", "1", flag, error=True)

        # Both suffixes pass alone. No assignment satisfies them together.
        for flag in ("--proof", "--proof-graph"):
            run(family + checked + query, flag, error=True)

        # A 64-bit address picks every fill except the last. The two
        # extensions must preserve those picks and split the interval.
        wide = "".join(f"a{i} : type\nx{i} : a{i}\ny{i} : a{i}\n%synth t{i} : a{i}\n"
                       for i in range(65))
        prefix = "10" * 32
        pending, = run(wide, "--bits", prefix)
        assert interval(pending)[-1] == "need_bit 2"
        assert "need_bit" in run(wide, "--bits", prefix, "--proof-graph", error=True)
        picks = []
        for bit in "01":
            address = prefix + bit
            lines = run(wide, "--bits", address)
            bits, lo, hi, first = interval(lines[0])
            assert bits == address and hi - lo == Fraction(1, 2**65)
            picks.append([first, *lines[1:]])
            assert run(wide, "--bits", address, "--proof") == picks[-1]
            proof.write_text("\n".join(picks[-1]) + "\n")
            expected = subprocess.check_output([checker, "--compile-proof", proof, file],
                                               text=True, timeout=15)
            assert run(wide, "--range", "--bits", address, "--proof-graph") == expected.splitlines()
        assert picks[0][:-1] == picks[1][:-1]
        assert {p[-1] for p in picks} == {"t64 = x64", "t64 = y64"}

        # A checked function fixes the predicate only after synthesis.
        # Compare each complete path with independently supplied proofs.
        family = """a : type
x : a
y : a
p : a -> type
alias : (a -> a) -> type = f => p (f x)
hit : p y
%synth h : a -> a
"""
        def calls(src, goal, terms, fill="h = z => y"):
            src += "%query " + goal + "\n"
            file.write_text(src)
            expected = []
            for term in terms:
                proof.write_text(f"{fill}\n%check {term} : ({goal})\n")
                expected.append(subprocess.check_output([checker, "--compile-proof", proof, file],
                                                        text=True, timeout=15).splitlines())
            assert run(src) == [goal]
            assert run(src, "--proof-graph") in expected
            proof.write_text("\n".join(run(src, "--proof")) + "\n")
            run(src, "--verify-proof", proof)
            assert goal in run(src, "--witness")
            rows = run(src, "--bit-depth", "12")
            assert "budget_exhausted" not in rows
            marker = fill.split()[0] + " = " if fill else goal
            paths = [bounded(row)[0] for row in rows if ") " + marker in row]
            actual = [run(src, "--range", "--bits", b, "--proof-graph") for b in paths]
            assert sorted(actual) == sorted(expected)
            assert run(src, "--draw", "--seed", "7", "--proof-graph") in expected

        calls(family, "alias h", ["hit"])
        calls(family, "p (h x)", ["hit"])
        fixed = family.replace("%synth h : a -> a", "h : a -> a = z => y")
        assert run(fixed + "%query alias h") == ["alias h"]
        # The same named goal can succeed even with a different spelling
        # of the function. An incompatible projected fact cannot cut hit.
        same = "other : a -> a = z => y\nvia : alias other\n%check hit : alias h\n"
        # A sibling can use a premise that never succeeds.
        calls(family + same + "more : p x -o alias other\n", "alias h", ["hit", "via"])
        calls(family + same.replace("z => y", "z => z"), "alias h", ["hit"])
        # A shared premise is used twice. One producer is a direct fact,
        # the other needs an LF derivation under a binder.
        diamond = """u : type
token : type
base : token
lift : (u -o u) -> token
branch : type
leaf : type
expand : token -> branch
forward : token -> leaf
via : branch -> leaf -> alias h
%check hit : alias h
"""
        # Replacing the direct fact with a comparison still admits
        # both crossed pairs and both homogeneous pairs exactly once.
        mixed = diamond.replace("base : token", "base : lt 1 2 -> token")
        for prefix, token in [(diamond, "base"), (mixed, "(base decide)")]:
            tokens = (token, "(lift (i => i))")
            terms = ["hit"] + [
                f"via (expand {l}) (forward {r})" for l, r in itertools.product(tokens, repeat=2)]
            calls(family + prefix, "alias h", terms)
            calls(fixed + prefix, "alias h", terms, "")
        # A direct family can inherit a higher-order proof through
        # either arm of a shared premise. Each pair has its own graph.
        start = "start : type\ngo : start\n%synth chosen : start\n"
        direct = start + "a : type\ny : a\np : a -> type\nhit : p y\n"
        calls(direct + mixed.replace("alias h", "p y"), "p y", ["hit"] + [
            f"via (expand {l}) (forward {r})"
            for l, r in itertools.product(("(base decide)", "(lift (i => i))"), repeat=2)],
            "chosen = go")
        # Neither projection alone nor deciding the comparison alone
        # suffices. Require a checked application under a binder.
        only = ("u : type\ntoken : type\nlift : (u -o u) -> token\n"
                "win : type\njoin : lt 1 2 -> token -> win\n")
        for scenario in [only, only.replace("token : type", "token : u -> type\ny : u")
                               .replace("-> token", "-> token y").replace("token -> win", "token y -> win")]:
            terms = ["join decide (lift (i => i))"]
            calls(start + scenario, "win", terms, "chosen = go")
            calls(scenario, "win", terms, "")
            src = scenario + "%query win"
            for flags in [(), ("--weight", "lift=3")]:
                bare = run(src, *flags, "--bit-depth", "6")
                joint = run(start + src, *flags, "--bit-depth", "6")
                assert sorted(bare) == sorted("\n".join(joint).replace("chosen = go\n", "").splitlines())

        # A fixed callback result can have no named family head. An
        # unrestricted binder leaves earlier locals and globals available.
        local = "u : type\nv : type\ntoken : type\n"
        neg = local + "nv : not u\nlift : (not u -> not u -> not u) -> token\n"
        calls(neg, "token", ["lift (x y => x)", "lift (x y => y)", "lift (x y => nv)"], "")
        linear = neg.replace("not u -> not u", "not u -o not u", 1)
        calls(start + linear, "token", ["lift (x y => x)"], "chosen = go")
        erased = local + "lift : ((0 x : not u) -> not u) -> token\n%query token"
        for mode in [(), ("--draw",)]:
            run(erased, *mode, "--proof", error=True)

        # Both a local and a global function can consume x. The type
        # alias unfolds before comparing the conclusions.
        pair = local + ("uv : type = u & v\nmake : u -o uv\n"
                        "lift : ((u -o uv) -> u -o (u & v)) -> token\n")
        calls(pair, "token", ["lift (f x => f x)", "lift (f x => make x)",
                              "lift (f => f)", "lift (f => make)"], "")
        # A declaration and a local function can both leave a product
        # after one argument. Check every short and expanded proof.
        partial = local + ("w : type\nmake : w -> u -o v\nitem : w\nf : u -o v\n"
                           "lift : (u -o v) -> token\n")
        calls(partial, "token", ["lift f", "lift (x => f x)",
                                 "lift (make item)", "lift (x => make item x)"], "")
        calls(local + "w : type\nlift : ((w -o u -o v) -o w -o u -o v) -> token\n",
              "token", ["lift (f => f)", "lift (f z => f z)", "lift (f z x => f z x)"], "")
        # The linear goal excludes a function which can duplicate its input.
        calls(local + "f : u -o v\nbad : u -> v\nlift : (u -o v) -> token\n",
              "token", ["lift f", "lift (x => f x)"], "")

        # A braced callback has the grade of its own slot. Only the
        # erased case lets its body drop the linear argument.
        objects = "u : type\nx : u\ntoken : type\n"
        for grade in ("0 ", "1 ", ""):
            sig = objects + f"lift : {{{grade}r : u -o u}} -> token\n"
            terms = ["lift {i => i}"]
            if grade == "0 ":
                terms.append("lift {i => x}")
            calls(sig, "token", terms, "")

        # Projecting a scalar answer must retain the callback choices.
        # Each supplied certificate establishes one answer, so replay
        # whole-file addresses against the single-answer source.
        def callbacks(sig, choices, fill="", ground=False, indices=range(3), extra=()):
            prefix = fill+"\n" if fill else ""
            src = sig+"%query token "+("2" if ground else "_")
            file.write_text(src)
            def checked(lines):
                proof.write_text(lines+"\n")
                return tuple(subprocess.check_output([checker, "--compile-proof", proof, file],
                                                     text=True, timeout=15).splitlines())
            expected = []
            for n in ([2] if ground else indices):
                for rule, body in choices:
                    term = f"{rule} {{{n}}} {{i => {body}}} decide"
                    expected.append((f"token {n}", checked(prefix+f"%check {term} : token {n}")))
            for n, term in extra:
                expected.append((f"token {n}", checked(prefix+f"%check {term} : token {n}")))
            assert len({g for _,g in expected}) == len(expected)
            assert (run(src)[0], tuple(run(src, "--proof-graph"))) in expected
            all_src = src.replace("%query ", "%query all ")
            assert Counter(a for a in run(all_src) if a != "unresolved") == Counter(a for a,_ in expected)
            if extra and not fill:
                lines = run(all_src, "--witness")
                file.write_text(src)
                assert sorted((a, checked(term.strip())) for a,term in zip(lines[::2],lines[1::2])) == sorted(expected)
            for mode in [("--bit-depth", "16"), ("--draw", "--seed", "7")]:
                rows = run(all_src, *mode)
                assert not any("exhausted" in row for row in rows)
                found = []
                for j,row in enumerate(rows):
                    if ") " not in row:
                        continue
                    bits, _, _, visible = bounded(row)
                    args = ("--range", "--bits", bits)
                    if visible in ("unresolved", "no_answer"):
                        run(src, *args, "--proof-graph", error=True)
                        continue
                    if fill:
                        assert visible == fill
                    answer = rows[j+1] if fill else visible
                    assert run(src, *args) == rows[j:j+1+bool(fill)]
                    graph = tuple(run(src, *args, "--proof-graph"))
                    assert graph == checked("\n".join(run(src, *args, "--proof")))
                    found.append((answer,graph))
                assert sorted(found) == sorted(expected)

        header = "u : type\nx : u\ntoken : nat -> type\n"
        lift = "lift : {0 f : u -o u}. lt I 3 -> token I\n"
        live = "once : {1 f : u -o u}. lt I 3 -> token I\nnormal : {f : u -o u}. lt I 3 -> token I\n"
        callbacks(header+lift+live, [("lift","i"), ("lift","x"), ("once","i"), ("normal","i")])
        # The late declaration rejects x. The name pick and its value
        # y can both occur in a callback and have distinct graphs.
        late = (header+lift+"y : u\n%synth pick : u\ngate : u -> type\n"
                "open : gate y\nrequire : gate pick = open\n")
        # Only the last scalar admits an operand. Either projection
        # of the pair works after substituting that value.
        parts = ("v : type\nu : nat -> type\nparts : u 2 & u 2\ntoken : nat -> type\n"
                 "lift : {0 n : nat}, {0 f : v -o u n}. lt n 3 -> token n\n")
        for ground in (True, False):
            callbacks(late, [("lift",body) for body in ("i","x","y","pick")], "pick = y", ground)
            callbacks(parts, [("lift","fst parts"), ("lift","snd parts")], ground=ground, indices=(2,))

        # The scalar class for 1 contains both callbacks and the
        # ordinary projected comparison proof. Each counts once.
        scalar_sibling = header+"lift : {0 f : u -o u}. token 1\nother : lt I 3 -> token I\n%query all token _"
        keys, counts, _ = classes(scalar_sibling)
        assert sorted(keys) == ["token 0","token 1","token 2"]
        assert {key:n for key,(n,_) in counts.items()} == {"token 0":1,"token 1":3,"token 2":1}

        # The identity and two projections also form one answer class.
        component = ("u : type\nparts : u & u\ntoken : type\n"
                     "lift : {0 f : u -o u}. token\n%query token")
        keys, counts, _ = classes(component)
        assert keys == ["token"] and counts["token"][0] == 3

        # The later key determines the prefix before the callback.
        # A nested query and a joint walk must keep both proof graphs.
        prefix = objects + "p : u -> type\nkey : p x\n"
        sig = prefix + "lift : {0 i : u}, {0 r : u -o u}. p i -> token\n"
        terms = ["lift {x} {i => i} key", "lift {x} {i => x} key"]
        calls(sig, "token", terms, "")
        calls(start + sig, "token", terms, "chosen = go")
        nested = sig + "out : type\nuse : token -> out\n"
        calls(nested, "out", [f"use ({term})" for term in terms], "")
        for before in ("", start):
            rows = run(before + sig + "%query all token")
            assert rows.count("token") == len(terms)

        # A suspension at an independent callback slot has a matching
        # owner even without a Pending body node. Both resolvers walk
        # the same proof alternatives, which count only once.
        assert classes(nested + "%query all out")[1]["out"][0] == 2
        dependent = prefix + "y : u\nalt : p y\n"
        dependent += "lift : {0 i : u}, {0 f g : p i -o p i}. p i -> token\n"
        assert classes(dependent + "%query all token")[1]["token"][0] == 8
        scalar = header + lift
        ask = "%query all token _"
        _, counts, _ = classes(scalar + ask)
        assert {k:n for k,(n,_) in counts.items()} == {f"token {i}":2 for i in range(3)}

        # Six original proofs plus four through the explicit field.
        # The live argument must use i even though the braced one may drop it.
        extra = scalar + "other : (cb : u -o u) -> lt I 4 -> token I\n"
        others = [(i, f"other {{{i}}} (i => i) decide") for i in range(4)]
        callbacks(extra, [("lift","i"), ("lift","x")], extra=others)
        _, counts, _ = classes(extra + ask)
        assert {k:n for k,(n,_) in counts.items()} == {f"token {i}":3 if i < 3 else 1 for i in range(4)}
        # An anonymous premise keeps its own proof slot after the
        # dictionary. A missing dictionary cannot be guessed as evidence.
        gate = header + "w : type\nout : w\n%class action t where\n  invoke : t -> w\n"
        inst = "%instance action u where\n  invoke x = out\n"
        rule = "other : {0 n : nat}, [action u]. (u -o u) -> lt n 4 -> token n\n"
        callbacks(gate + inst + rule, [], extra=others)
        callbacks(gate + inst + rule + "%synth pick : u\n", [], "pick = x", extra=others)
        assert run(gate + rule + ask) == ["no_answer"]

        # Supplied evidence and a local assumption can establish a
        # false comparison, even when the primitive decision cannot.
        via = "via : (u -o u) -> lt 1 0 -> token 7\n"
        calls(header + "tick : lt 1 0\n" + via, "token 7", ["via (i => i) tick"], "")
        local_proof = via + "launch : (lt 1 0 -> token 7) -> token 8\n"
        calls(header + local_proof, "token 8",
              ["launch (via (i => i))", "launch (h => via (i => i) h)"], "")
        assert "unresolved" in run(extra + "magic : {0 t : type} -> t\n" + ask,
                                   "--draw-answers", error=True)

        # A finite index does not bound the body, including through
        # aliases, erasure and a linear input spent on a sibling.
        def scalar_body(sig, binder, rhs):
            src = sig + f"other : {binder} lt I 2 -> token I\n"
            proof.write_text(f"%check other {{1}} {rhs} decide : token 1\n")
            run(src+"%query token _", "--verify-proof", proof)
            answers = run(src+ask)
            assert answers[-1] == "unresolved" and sorted(answers[:-1]) == ["token 0", "token 1"]
            assert "unresolved" in run(src+ask, "--draw-answers", error=True)

        scalar_body(header+"n : type = nat\n", "(n -o n) ->", "(i => add i 129)")
        scalar_body(header, "{0 f : int -o int}.", "{i => -129}")
        operand = header+"v : type\nn : nat\nmk : u -o nat -> v\n"
        scalar_body(operand, "(u -o v) ->", "(i => mk i 129)")

        # A free natural in another constructor still has no finite
        # enumeration. Absence of a visible callback body stays open.
        missing = scalar + "other : {0 i : nat}. token 7\n" + ask
        assert "unresolved" in run(missing, "--draw-answers", error=True)
        (Path(directory)/"private.no").write_text("u : type\nx : u\n")
        (Path(directory)/"bridge.no").write_text(
            "%import private\nv : type\ntoken : type\nplain : token\n"
            "via : {0 f : v -o private::u}. token\n")
        hidden = "%import bridge\n%open bridge\n%query all token"
        assert "unresolved" in run(hidden, "--draw-answers", error=True)
        visible = "%import private\n%open private\n" + hidden
        assert classes(visible)[1]["bridge::token"][0] == 2

        ordered = (objects + "y : u\ntag : u -> type\n"
                   "pair : {1 a b : u}. tag x\n")
        calls(ordered, "tag x", [f"pair {{{a}}} {{{b}}}" for a in "xy" for b in "xy"], "")

        # Type arguments share the brace run. Class dictionaries are
        # selected by elaboration and occupy no written position.
        constrained = ("u : type\n%class action t where\n  invoke : t -> t\n"
                       "tag : type -> type\n"
                       "lift : {0 t : type}, [action t], {0 f : t -o t}. tag t\n")
        supplied = constrained + "%instance action u where\n  invoke x = x\n%query tag u"
        proof.write_text("\n".join(run(supplied, "--proof")) + "\n")
        run(supplied, "--verify-proof", proof)
        run(constrained + "%query tag u", "--verify-proof", proof, error=True)

        # The inventory of a free scalar includes each visible fact
        # numeral once. A named natural can also fill a signed slot.
        signature = ("token : type\nu : nat\nj : int\np : nat -> type\n"
                     "ten : p 10\nanother : p 10\nthirty : p 30\n")
        for sort, names in [("nat", ["u"]), ("int", ["u", "j"])]:
            sig = signature + f"lift : {{0 n : {sort}}} -> token\n"
            for request, line in [("%synth t : token", "t = {}"),
                                  ("%query token", "%check {} : token")]:
                src = sig + request
                rows = run(src, "--bit-depth", "8")
                assert "unresolved" in rows
                bits = [r.split()[0] for r in rows if ") " in r and not r.endswith(" unresolved")]
                actual = [run(src, "--range", "--bits", b, "--proof-graph") for b in bits]
                expected = []
                for n in names + ["10", "30"]:
                    proof.write_text(line.format("lift {" + n + "}") + "\n")
                    expected.append(subprocess.check_output([checker, "--compile-proof", proof, file],
                                                            text=True, timeout=15).splitlines())
                assert sorted(actual) == sorted(expected)
            query = sig + "score : nat -> type\nok : token -> score 4\n%query all score _"
            assert "unresolved" in run(query, "--draw-answers", error=True)
        # A handwritten numeral can still work when the inventory is empty.
        empty = "token : type\nlift : {0 n : nat} -> token\n"
        for request, claim in [("%synth t : token", "t = lift {0}"),
                               ("%query token", "%check lift {0} : token")]:
            proof.write_text(claim + "\n")
            run(empty + request, "--verify-proof", proof)
            assert any("unresolved" in r for r in run(empty + request, "--bit-depth", "8"))

        # A trailing implicit still belongs to the required product.
        # Eta expansion can also write that implicit slot explicitly.
        implicit = ("tag : type -> type\nentry : {0 a : type, 0 i : a} -> tag a\n"
                    "token : type\nuse : ((0 i : nat) -> tag nat) -> token\n")
        # At grade zero the index can also be used in both positions
        # of a natural operation, with both braces still present.
        calls(implicit, "token", ["use entry", "use (z => entry {nat} {z})",
                                  "use (z => entry {nat} {add z z})",
                                  "use (z => entry {nat} {mul z z})"], "")

        # The same bare callback can be checked as a short application
        # or after a later argument fixes its type. Its graph occurs once.
        src = local + ("f : u -o v\ntag : type -> type\nkey : tag u\n"
                       "use : {0 a : type} -> (a -o v) -> tag a -> token\n%synth result : token")
        rows = run(src, "--synth-depth", "1", "--bit-depth", "8")
        paths = [bounded(line)[0] for line in rows if ") result = " in line]
        graphs = [run(src, "--range", "--bits", addr, "--proof-graph") for addr in paths]
        for term in ["f", "(x => f x)"]:
            proof.write_text(f"result = use {term} key\n")
            assert graphs.count(run(src, "--compile-proof", proof)) == 1
        # The function's result refers to an older type variable under
        # two function arguments. These indices move before conversion.
        scoped = local + "z : u\nlift : ((0 a : type) -> (u -> u -> a) -o a) -> token\n"
        calls(scoped, "token", ["lift (a f => f z z)"], "")

        # A lambda in an index leaves this fact without a first-order
        # clause. The checked LF owner and any projected peer both count.
        lift_key = "u : type\nt : type\nlift : (u -o u) -> t\n"
        family_key = "accept : t -> type\nok : accept (lift (x => x))\n"
        closed = lift_key + "pick : t = lift (x => x)\n" + family_key
        calls(closed, "accept pick", ["ok"], "")
        calls(closed + "out : type\nuse : accept pick -> out\n", "out", ["use ok"], "")
        before = (lift_key + "bad : t\n%synth pick : t\n" + family_key +
                  "%check ok : accept pick\npeer : accept pick\n")
        calls(before, "accept pick", ["ok", "peer"], "pick = lift (x => x)")
        assert run(before + "%query all accept pick") == ["accept pick"] * 2
        absent = lift_key + "accept : t -> type\narg : t\n%query accept arg"
        assert "undefined relation accept/1" in run(absent, "--bits", "-", error=True)

        wrong = closed + "%query accept pick pick"
        assert "undefined relation accept/2" in run(wrong, "--bits", "-", error=True)

        # Forwarding the same query through an alias can hide the
        # missing fact both with and without a first-order peer.
        view = "view : t -> type = accept\n"
        calls(closed + view, "view pick", ["ok"], "")
        calls(closed + view + "out : type\nuse : view pick -> out\n", "out", ["use ok"], "")
        selected = lift_key + "bad : t\n%synth pick : t\n" + family_key + view + "%check ok : view pick\n"
        calls(selected, "view pick", ["ok"], "pick = lift (x => x)")
        peers = selected + "peer : accept pick\nother : view pick\n"
        calls(peers, "view pick", ["ok", "peer", "other"], "pick = lift (x => x)")
        assert run(peers + "%query all view pick").count("view pick") == 3

        # An open answer retains the lambda binder and the braces of
        # applications inside its body. Replay the actual printed claim.
        indexed = (lift_key + "id : {0 a : type} -> a -o a\naccept : t -> type\n"
                   "ok : accept (lift (x => id {u} x))\n")
        claim = indexed + "%query accept _"
        proof.write_text("\n".join(run(claim, "--proof")) + "\n")
        run(claim, "--verify-proof", proof)
        answers = run(indexed + "%query all accept _")
        assert [a for a in answers if a != "unresolved"] == run(claim)

        # A missing projection of a declared LF premise can yield.
        # The fact fixes an erased type that is not a scalar field.
        facts = local + "tag : type -> type\nkey : tag (not u)\n"
        lift = "lift : (0 a : type) -> (a -o a) -> tag a -> token\n"
        for pre, fill in [(start, "chosen = go"), ("", "")]:
            calls(pre + facts + lift, "token", ["lift (not u) (x => x) key"], fill)
        missing = local + "tag : type -> type\n" + lift + "%query token"
        assert "undefined relation tag/1" in run(missing, "--bit-depth", "4", error=True)
        # An untyped caller has no such paired LF walk.
        raw = facts + "%rule bad : tag u -> ask 1\n%query ask 1"
        assert "undefined relation tag/1" in run(raw, "--bits", "-", error=True)
        # An untyped call of the wrong arity is still an error.
        malformed = ("u : type\ny : u\ntoken : u -> type\nlift : (u -o u) -> token y\n"
                     "%rule bad : token y y -> ask y\n%query ask y")
        assert "undefined relation token/2" in run(malformed, "--bits", "-", error=True)

        # A rigidly incompatible higher-order clause cannot charge a bit
        # to the already forced direct fact.
        one = "u : type\np : nat -> type\nok : p 1\nvia : (u -o u) -> p 2\n%query p 1"
        assert run(one, "--bits", "-", "--proof") == ["%check ok : (p 1)"]
        assert run(start + one, "--bits", "-", "--proof")[-1] == "%check ok : (p 1)"

        # The first callback has a flexible parameter. A later premise
        # determines it, but only one of its two facts admits the callback.
        shape = ("u : type\nv : type\ntoken : type\ntag : type -> type\n"
                 "lift : {0 a : type}. (a -o v) -> tag a -> token\n")
        for facts in ("ku : tag u\nkv : tag v\n", "kv : tag v\nku : tag u\n"):
            calls(shape + facts, "token", ["lift (i => i) kv"], "")

        # The type may have a written position in the proof. Recover
        # it from the conclusion or from later siblings before choosing.
        explicit = shape.replace("{0 a : type}.", "(0 a : type) ->")
        calls(explicit + "ku : tag u\nkv : tag v\n", "token", ["lift v (i => i) kv"], "")
        calls(start + explicit + "kv : tag v\n", "token", ["lift v (i => i) kv"], "chosen = go")
        common = "u : type\nv : type\ntoken : type\ntag : type -> type\n"
        calls(common + "lift : (0 a : type) -> (a -o a) -> tag a\n",
              "tag u", ["lift u (i => i)"], "")
        # One of these projections can reproduce an LF derivation.
        # Count the checked applications, not their different spellings.
        calls(common + "lift : (0 a : type) -> tag a\ncallback : (u -o u) -> tag u\n",
              "tag u", ["lift u", "callback (i => i)"], "")
        hidden = common + ("x : u\np : {0 t : type}. t -> type\nkey : tag (p x)\nready : v\n"
                           "lift : v -> (0 a : type) -> (a -o a) -> tag a -> token\n")
        calls(hidden, "token", ["lift ready (p x) (i => i) key"], "")

        # Free types are choices on the same address as the rest of
        # the proof. Compare concrete checked witnesses within a prefix.
        identity = ("u : type\ntoken : type\n"
                    "lift : (0 a : type) -> (a -o a) -> token\n"
                    "win : type\njoin : lt 1 2 -> token -> win\n%query win\n")
        for pre, fill in [(start, "chosen = go\n"), ("", "")]:
            src = pre + identity
            assert run(src) == ["win"]
            proof.write_text("\n".join(run(src, "--proof")) + "\n")
            run(src, "--verify-proof", proof)
            rows = run(src, "--bit-depth", "9")
            marker = "chosen = go" if pre else "win"
            paths = [bounded(row)[0] for row in rows if ") " + marker in row]
            graphs = [run(src, "--range", "--bits", b, "--proof-graph") for b in paths]
            assert len(graphs) == len(set(map(tuple, graphs)))
            for ty in ("nat", "int", "u", "bot"):
                proof.write_text(fill + f"%check join decide (lift {ty} (i => i)) : win\n")
                graph = subprocess.check_output([checker, "--compile-proof", proof, file],
                                                text=True, timeout=15).splitlines()
                assert graph in graphs
            run(src, "--draw-answers", error=True)
        # Reach the noninitial type u and revisit the earlier fill when
        # the second query rejects the red branch.
        retry = """color : type
red : color
blue : color
u : type
token : type
lift : (0 a : type) -> (a -o u) -> token
win : color -> type
join : lt 1 2 -> token -> win red
another : lt 1 2 -> token -> win blue
%synth pick : color
%query win pick
late : color -> type
later : late blue
%query late pick
"""
        assert run(retry) == ["win pick", "late pick"]
        certificate = run(retry, "--proof-graph")
        proof.write_text("\n".join(certificate) + "\n")
        assert run(retry, "--verify-proof", proof) == ["verified 3 LF obligations"]
        paths = run(retry, "--bit-depth", "10")
        assert any(run(retry, "--range", "--bits", bounded(row)[0], "--proof-graph") == certificate
                   for row in paths if ") pick = blue" in row)

        # An independent named object is a premise. A genuinely
        # erased argument can supply a constant even at a linear type.
        obj = "u : type\nfallback : u\ntoken : type\n"
        for grade in ("", "1 ", "0 "):
            named = obj + f"lift : ({grade}r : u -o u) -> token\n"
            terms = ["lift (v => v)"]
            if grade == "0 ":
                terms.append("lift (v => fallback)")
            for pre, fill in [(start, "chosen = go"), ("", "")]:
                src = pre + named
                calls(src, "token", terms, fill)
                calls(src + "win : type\njoin : lt 1 2 -> token -> win\n", "win",
                      [f"join decide ({term})" for term in terms], fill)
        calls(start + obj + "accept : (v : u) -> token\n", "token", ["accept fallback"], "chosen = go")
        calls(start + obj + "accept : (v : lt 1 2) -> token\n", "token", ["accept decide"], "chosen = go")
        # A later domain really uses r. Preserve its first-order pin.
        dependent = start + obj + ("idfn : u -o u = v => v\np : (u -o u) -> type\nhit : p idfn\n"
                           "lift : (r : u -o u) -> p r -> token\n")
        calls(dependent, "token", ["lift idfn hit"], "chosen = go")
        # An earlier implicit parameter may still occur in the result.
        inferred = start + ("u : type\np : type -> type\n"
                            "lift : {0 t : type}. (r : t -o t) -> p t\n")
        calls(inferred, "p u", ["lift {u} (i => i)"], "chosen = go")

        # Keep every owner, filtering only the ones whose actual
        # conclusions clash with the query.
        owners = ("u : type\np : nat -> type\nok : p 1\n"
                  "via : (r : u -o u) -> p 2\nagain : (r : u -o u) -> p 3\n")
        for pre, fill in [(start, "chosen = go"), ("", "")]:
            assert run(pre + owners + "%query p 1", "--bits", "-", "--proof")[-1] == "%check ok : (p 1)"
            calls(pre + owners, "p 2", ["via (i => i)"], fill)
            calls(pre + owners, "p 3", ["again (i => i)"], fill)

        # An alias hides the producer's telescope behind a cycle.
        # Check a finite witness without exhausting the recursive rule.
        cycle = start + """u : type
token : type
wrapper : type = (u -o u) -> token
lift : wrapper
branch : type
leaf : type
again : leaf -> branch
expand : token -> branch
forward : branch -> leaf
%query leaf
"""
        file.write_text(cycle)
        proof.write_text("chosen = go\n%check forward (expand (lift (i => i))) : leaf\n")
        base = subprocess.check_output([checker, "--compile-proof", proof, file],
                                       text=True, timeout=15).splitlines()
        rows = run(cycle, "--bit-depth", "5")
        assert base in [run(cycle, "--range", "--bits", bounded(row)[0], "--proof-graph")
                        for row in rows if ") chosen = " in row]
        simple = mixed.replace("via : branch -> leaf", "via : token")
        calls(family + simple, "alias h", ["hit", "via (base decide)", "via (lift (i => i))"])
        # A named proof stays available in either polarity. Only a
        # true comparison can contribute the extra anonymous proof.
        named = "fact : lt 1 2\nvia : lt 1 2 -> alias h\n%check hit : alias h\n"
        calls(family + named, "alias h", ["hit", "via fact", "via decide"])
        calls(family + named.replace("1 2", "2 1"), "alias h", ["hit", "via fact"])
        # The erased field is fixed by the written query. Reduction
        # discards it, so this projected proof must remain available.
        hidden = family.replace("(a -> a) -> type = f => p (f x)",
                                "(a -> a) -> a -> type = f z => p (f z)")
        calls(hidden + "other : {0 z : a}. alias h z\n%check hit : alias h x\n",
              "alias h x", ["hit", "other {x}"])
        # When LF can recover that same field, it owns the graph once.
        forced = hidden.replace("p (f z)", "p z")
        calls(forced + "other : {0 z : a}. alias h z\n%check hit : p (h x)\n",
              "alias h y", ["hit", "other {y}"])
        absent = family.replace("hit : p y\n", "") + "%query alias h\n"
        run(absent, "--proof-graph", error=True)
        scalar = (family + "q : (a -> a) -> nat -> type\nview : nat -> type = n => q h n\n"
                           "fact : q h 7\n%query view 7\n")
        assert run(scalar) == ["view 7"]
        assert "incomplete" in run(scalar, "--draw-answers", error=True)

    multiple_fills()
    assert run(exchange,"--steps","1","--bit-depth","4")==["budget_exhausted"]
    # The choice is between first-premise rules, before solving the second.
    route=("alpha : type\nbeta : type\ngamma : type\nepsilon : type\nf : alpha -o beta\ng : gamma -o beta\n"
           "pair : beta -o alpha -o epsilon\n%synth t : (1 c : gamma, 1 a : alpha) -> epsilon")
    assert run(route,"--bits","0")==["0 [0/2, 1/2) no_answer"]
    assert "no_answer" in run(route,"--bits","0","--proof",error=True)
    assert run(route,"--bit-depth","1")==["1 [0b0.1, 0b1) t = c a => pair (g c) a"]
    assert run(route.replace("beta -o alpha -o epsilon","(beta & gamma) -o alpha -o epsilon"),"--proof","--bit-depth","3")==["t = c a => pair <g c, c> a"]
    assert run("alpha : type\n%synth same : alpha & alpha -o alpha & alpha","--proof","--bit-depth","1")==["same = x => x"]
    nested="alpha : type\nbeta : type\nx : alpha\ny : alpha\nz : alpha\npair : alpha -o alpha -o beta\n%synth p : beta"
    leaves=run(nested,"--bit-depth","6")
    assert len(leaves)==9
    partition(leaves)
    assert all(abs(bounded(s)[2]-bounded(s)[1]-Fraction(1,9))<Fraction(3,2**32) for s in leaves)
    for line in leaves:
        bits,lo,hi,proof=bounded(line)
        assert run(nested,"--range","--bits",bits,"--proof")==[proof]
    transpose=(examples/"transpose.no").read_text()
    # At one backward step the index tactic reaches its short premises.
    # Replay every leaf there, then demand a checked answer in the larger tree.
    transposed = callers(transpose, "--synth-depth", "1", allow_cutoffs=True)
    def checked_transpose(*flags):
        chosen = Path(directory) / "transpose.proof"
        chosen.write_text("\n".join(run(transpose, *flags, "--proof")) + "\n")
        assert run(transpose, "--verify-proof", chosen) == ["verified 1 LF obligation"]
    checked_transpose("--bit-depth", "8")
    fold = "transpose = n m a x => fold x (i => vec m (vec i a)) (replicate m nil)"
    assert set(transposed) == {fold + " (k => zipWith cons)", fold + " (k x' => zipWith cons x')"}
    duplicate=transpose[transpose.index("zipWith :"):transpose.index("fold :")].replace("zipWith","alternate")
    tied=transpose.replace("zipWith :",duplicate+"zipWith :")
    assert set(callers(tied, "--synth-depth", "1", allow_cutoffs=True)) == set(transposed) | {
        text.replace("zipWith", "alternate") for text in transposed}
    def implicit_objects():
        shallow = ("--synth-depth", "1")
        checker = Path(sys.argv[2]).resolve() if len(sys.argv)>2 else binary
        proof = Path(directory)/"braced.proof"
        base = "u : type\ntoken : type\n"
        def exact(src, *terms, depth="1"):
            flags = ("--synth-depth", depth)
            paths = callers(base+src, *flags)
            def graph(term):
                proof.write_text("t = "+term+"\n")
                return subprocess.check_output([checker, "--compile-proof", proof, file],
                                               text=True, timeout=15).splitlines()
            assert sorted(run(base+src, *flags, "--range", "--bits", bits, "--proof-graph")
                          for bits, _ in paths.values()) == sorted(map(graph,terms))
            return paths

        # Erasure extends to the body of a braced callback. A live
        # callback has to use its linear parameter even inside braces.
        callback = "x : u\nlift : {0 r : u -o u}. token\n%synth t : token"
        identity = "lift {i => i}"
        exact(callback, identity, "lift {i => x}")
        for grade in ("1 ", ""):
            exact(callback.replace("0 ", grade), identity)
        assert "unresolved" in run(base+callback, "--synth-depth", "0", "--proof", error=True)
        exact("lift : {1 r : u}. token\n%synth t : u -o token", "lift", "i => lift {i}")

        # An inferred prefix occupies its old position, with no second
        # choice for the same graph. Local evidence never takes a brace.
        exact("x : u\np : u -> type\nlift : {0 i : u}, {0 f : u -o u}. p i\n%synth t : p x",
              "lift {x} {i => i}", "lift {x} {i => x}")
        given = ("%class action a where\n  invoke : a -> a\n"
                 "lift : {0 a : type}, [action a], {0 f : a -o a}. token\n")
        exact(given+"%synth t : {0 s : type}, [action s]. token",
              "s => lift {s} {i => i}", "s => lift {s} {i => invoke i}")
        assert "unresolved" in run(base+given+"%synth t : token", *shallow, "--proof", error=True)
        items = "x : u\ny : u\n"
        exact(items+"p : u -> type\nkey : p y\nlift : {0 i : u}. p i -> token\n%synth t : token",
              "lift key")

        # A later operand can be the only constraint on an earlier
        # brace. Keep every matching proof, even for the same index.
        prefix = "x : u\np : u -> type\n"
        delayed = "lift : {0 i : u}, {0 f : u -o u}. p i -> token\n%synth t : token"
        keys = prefix+"y : u\nkx : p x\nky : p y\nalso : p y\n"
        terms = [f"lift {{{i}}} {{a => {v}}} {key}" for i,key in (("x","kx"),("y","ky"),("y","also"))
                 for v in "axy"]
        exact(keys+delayed, *terms)
        selected = keys+delayed+"\nreq : token -> type\nok : req ("+terms[-1]+")\nuse : req t = ok"
        exact(selected, terms[-1])
        assert run(base+selected, "--proof") == run(base+selected, *shallow, "--proof")

        # A local index shadows x. Its proof must be consumed once.
        local = delayed.replace("p i -> token", "p i -o token").replace("t : token", "t : (0 x : u) -> p x -o token")
        exact(prefix+local, *(f"j k => lift {{j}} {{a => {v}}} k" for v in ("a","j","x")))
        inner = prefix+"key : {0 g : u -o u}. p x\n"+delayed
        exact(inner, *(f"lift {{x}} {{a => {v}}} (key {{a => {w}}})" for v in "ax" for w in "ax"), depth="2")

        # A later braced key can fix the same slot. Keep distinct
        # keys and infer the hidden argument of each nested application.
        braced = delayed.replace("p i -> token", "{0 k : p i}. token")
        exact(keys+braced, *(f"lift {{{i}}} {{a => {v}}} {{{key}}}"
                             for i,key in (("x","kx"),("y","ky"),("y","also")) for v in "axy"))
        family = prefix+"q : u -> type\nproof : p x\n"
        via = family+"key : {0 j : u}. p j -> q j\n"
        exact(via+braced.replace("p i", "q i").replace("0 f", "1 f"),
              "lift {x} {a => a} {key proof}", depth="2")
        # Only the key determines i. Once fixed, another field
        # can still use the ordinary pair introduction rule.
        exact(family+"key : q x\n"+braced.replace("p i", "q i").replace("u -o u", "p i & p i"),
              "lift {x} {<proof, proof>} {key}")

        # A polymorphic producer leaves the index free. A valid
        # supplied choice rules out an empty proof space.
        unknown = base+prefix+"key : {0 j : u}. p j\n"+delayed
        proof.write_text("t = lift {x} {a => a} key\n")
        assert run(unknown, "--verify-proof", proof) == ["verified 1 LF obligation"]
        rows = run(unknown, "--synth-depth", "2", "--bit-depth", "8")
        assert any(bounded(row)[3] != "no_answer" for row in rows)

        src = items+"lift : {0 i : u}. token\n%synth t : token"
        paths = exact(src, "lift {x}", "lift {y}")
        for item in "xy":
            term = "lift {"+item+"}"
            later = src+"\nok : token -> type\nkey : ok ("+term+")\nrequire : ok t = key"
            assert exact(later, term) == {"t = "+term: paths["t = "+term]}
            assert run(base+later, "--proof") == ["t = "+term]
    implicit_objects()
    def literal_roots():
        checker = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else binary
        proof = Path(directory) / "literal.proof"

        def replay(src, bits, value, *flags, checks=""):
            graph = run(src, "--range", "--bits", bits, *flags, "--proof-graph")
            proof.write_text(f"n = {value}\n" + checks)
            expected = subprocess.check_output([checker, "--compile-proof", proof, file],
                                               text=True, timeout=15)
            assert graph == expected.splitlines()
            return expected

        # A transparent sort has the same literal roots as its body.
        # Low bits of rank+1 precede the stop bit. A prior fact supplies
        # one existing branch, so the remaining ranks skip that literal.
        wide = 2**300 + 13
        for ty in ("nat", "int"):
            src = f"scalar : type = {ty}\np : {ty} -> type\nseen : p {wide}\n%synth n : scalar"
            prior, stop = run(src, "--bit-depth", "1")
            path, left, right, text = bounded(prior)
            assert (left, right, text) == (0, Fraction(1,2), f"n = {wide}")
            assert stop == "depth_exhausted"
            replay(src, path, wide)
            tail = str(1-int(path)) + ("0" if ty == "int" else "")
            for rank, value in [(wide-1, wide-1), (wide, wide+1)]:
                bits = tail + "".join("1"+b for b in reversed(bin(rank+1)[3:])) + "0"
                assert "need_bit" in run(src, "--range", "--bits", bits[:-1])[0]
                replay(src, bits, value)
                error = run(src, "--range", "--bits", bits, "--steps", "1",
                            "--proof-graph", error=True)
                assert "budget_exhausted" in error

        # Integer zero has two distinct LF graphs. A weighted finite
        # window must not claim both addresses for the same constructor.
        src = "%synth n : int\n"
        guard = "%query int_lt (-3) n\n%query int_lt n 3"
        checks = "%check decide : int_lt (-3) n\n%check decide : int_lt n 3\n"
        graphs = set()
        for flags in [(), ("--weight", "0=4", "--weight", "-1=3")]:
            rows = run(src+guard, "--bit-depth", "12", *flags)
            assert rows.pop() == "depth_exhausted"
            current = set()
            expected = {"-2", "-1", "0", "-0", "1", "2"}
            for bits, _, _, text in map(bounded, (r for r in rows if ") n = " in r)):
                value = text.removeprefix("n = ")
                expected.remove(value)
                current.add(replay(src+guard, bits, value, *flags, checks=checks))
            assert not expected and len(current) == 6
            if graphs:
                assert current == graphs
            graphs = current

        # A paused literal prefix must not leak into the next retained
        # prefix. Surviving draws always have positive proposal mass.
        src += "rem : int -> type\na : rem n\n%query all rem n"
        file.write_text(src)
        for seed in range(12):
            p = subprocess.run([binary, "--luby", "12", "--trace-draws",
                                "--seed", str(seed), file], check=True,
                               text=True, capture_output=True, timeout=15)
            assert p.stdout.endswith("unresolved\n")
            draws = re.findall(r"^draw=.*?keep=(\d+) .*?share=(\S+).*? ([01]+) \[", p.stderr, re.M)
            assert draws
            previous = ""
            for keep, share, bits in draws:
                k = int(keep)
                assert k <= min(len(previous), len(bits)) and bits[:k] == previous[:k]
                assert float(share) > 0
                previous = bits
    literal_roots()

    def inferred_spines():
        # A missing implicit is solved by one or two checked operands.
        # Two acceptable arguments share a single head weight.
        data = "item : type\ntoken : type -> type\nx : token item\ny : token item\nz : item\n"
        read = "read : {0 a : type}. token a -o nat\n"
        known = "known : item -o nat\n"
        ask = "%synth use : nat"
        spine_proof = Path(directory)/"spine.proof"
        for body, order in [(read+known, ["read x", "read y", "known z"]),
                            (known+read, ["known z", "read x", "read y"])]:
            src = data+body+ask
            # A single unit for all remaining literals. The two
            # arguments split the read head's five units equally.
            opts = ("--weight", "read=5", "--weight", "known=2")
            rows = run(src, *opts, "--bit-depth", "4")
            assert rows.pop() == "depth_exhausted"
            choices = sorted(map(bounded, rows), key=lambda row: row[1])
            assert [term for _,_,_,term in choices] == ["use = "+v for v in order+["0"]]
            left = 0
            for bits,l,r,term in choices:
                assert l == left
                left = r
                assert r-l == Fraction(5 if "read " in term else 4 if "known " in term else 1, 16)
                spine_proof.write_text(term)
                assert run(src, *opts, "--range", "--bits", bits, "--proof-graph") == run(
                    src, "--compile-proof", spine_proof)
        # A failed continuation still owns its interval. Equal resource
        # usage cannot replace the argument required by the next premise.
        dep = data+read+"p : nat -> type\nend : type\npass : p (read y)\n" \
            "wrap : (0 n : nat) -> p n -> end\n%synth use : end"
        assert run(dep,"--bits","0") == ["0 [0/2, 1/2) no_answer"]
        assert run(dep,"--bits","1","--proof") == run(dep,"--proof") == ["use = wrap (read y) pass"]
        # One synthesis step permits atomic implicit types. The
        # continuation for larger types must remain unresolved.
        shallow = ("--synth-depth", "1")

        def atomic(src):
            # Ten bits already expose every named branch here. Further
            # bits enumerate more and more unrelated literal ranks.
            scalar = ask in src
            return callers(src, *shallow, allow_cutoffs=True, address_depth=10 if scalar else 16,
                           open_literals=scalar)

        def sole_name(src, name, *flags):
            rows = run(src, *flags, "--bit-depth", "1")
            assert rows.pop() == "depth_exhausted"
            (address, left, right, result), = map(bounded, rows)
            assert (left, right, result) == (0, Fraction(1, 2), name)
            assert run(src, *flags, "--bits", address, "--proof") == [name]

        missing = data+read.replace("0 a :", "0 b a :")+known+ask
        sole_name(missing, "use = known z", "--synth-depth", "0")
        branches = atomic(missing)
        expected = {f"use = read {{{ty}}} {x}" for ty in ("nat", "int", "item") for x in "xy"}
        assert expected | {"use = known z"} <= branches.keys()
        # The first three quarters cover the finite choices, including
        # the cutoff for compound implicit types. Literal ranks follow.
        weight = ("--weight", "known=2")
        rows = run(missing, *shallow, *weight, "--bit-depth", "16")
        assert rows.pop() == "depth_exhausted"
        earlier = sorted((l,r) for _,l,r,_ in map(bounded,rows) if l < Fraction(3,4))
        assert earlier[0][0] == 0 and earlier[-1][1] == Fraction(3,4)
        assert all(a[1] == b[0] for a,b in zip(earlier,earlier[1:]))
        pending = [bits for bits, _, _, term in map(bounded, rows) if term == "unresolved"]
        assert any(" need_bit " in run(missing, *weight, "--synth-depth", "2", "--range", "--bits", bits)[0]
                   for bits in pending)
        larger = "use = read {nat & int} y"
        spine_proof.write_text(larger)
        assert larger not in branches
        assert run(missing, "--verify-proof", spine_proof) == ["verified 1 LF obligation"]

        # The same token admits both types, but only int checks against
        # this later declaration. Reuse the original branch addresses.
        forced = missing + """
requires : nat -> type
ok : requires (read {int} y)
later : requires use = ok
"""
        winner = "use = read {int} y"
        assert atomic(forced) == {winner: branches[winner]}
        assert run(forced, "--proof") == [winner]
        denied = branches["use = read {nat} y"][0]
        for flag in ("--proof", "--proof-graph"):
            assert "type mismatch" in run(forced, *shallow, "--range", "--bits", denied, flag, error=True)

        # The older type binder is still available under a second one.
        scope = """out : type
factory : {0 t : type}. out
%synth chosen : (0 a b : type) -> out
requires : ((0 a b : type) -> out) -> type
ok : requires (a b => factory {a})
later : requires chosen = ok
"""
        assert set(atomic(scope)) == {"chosen = a b => factory {a}"}

        # Prune impossible operand types before attempting a quadratic
        # number of pairs.
        wide = "item : type\ntoken : type -> type\nknown : nat\n" + \
            "".join(f"v{i} : item\n" for i in range(120)) + \
            "dead : {0 a : type}. token a -o token a -o nat\n" + ask
        sole_name(wide, "use = known")
        assert run(wide,"--bit-depth","4","--steps","1") == ["budget_exhausted"]
        no_instance = wide.replace("dead : {0 a : type}. ", "%class select a where\n  dead : ").replace(
            ": item\n", ": token item\n")
        sole_name(no_instance, "use = known")
        # An implicit projection and the same explicit one produce one
        # checked graph. An unconstrained consumer distinguishes all three.
        defs = Path(directory)/"offers.no"
        bundle = "item : type\nfn : type -> type = a => a & (a -o a)\n%apply fn = snd\nbundle : fn item\n"
        caller = "%import offers\n%open offers\n" + ask
        defs.write_text(bundle + "read : {0 a : type}. (a -o a) -o nat\n")
        implicit = "use = offers::read offers::bundle"
        assert {implicit, "use = offers::read {nat} (x => x)",
                "use = offers::read {int} (x => x)"} <= atomic(caller).keys()
        spine_proof.write_text("use = offers::read {offers::item} (snd offers::bundle)")
        explicit = run(caller, "--compile-proof", spine_proof)
        spine_proof.write_text(implicit)
        assert run(caller, "--compile-proof", spine_proof) == explicit
        defs.write_text(bundle + "read : {0 a : type}. a -o nat\n")
        assert {implicit, "use = offers::read fst (offers::bundle)",
                "use = offers::read snd (offers::bundle)"} <= atomic(caller).keys()
    inferred_spines()

    def indexed_types():
        checker = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else binary
        proof = Path(directory) / "indexed.proof"

        def select(src, term, depth):
            # The later declaration singles out a checked assignment.
            # Discover its address in a bounded prefix of the type grammar.
            file.write_text(src)
            proof.write_text("chosen = " + term + "\n")
            expected = subprocess.check_output([checker, "--compile-proof", proof, file],
                                               text=True, timeout=15).splitlines()
            assert run(src, "--proof-graph") == expected
            rows = run(src, "--synth-depth", str(depth), "--bit-depth", "10")
            path, = [bounded(row) for row in rows if "chosen =" in row]
            address = ("--range", "--bits", path[0])
            assert run(src, *address, "--synth-depth", str(depth), "--proof-graph") == expected
            assert run(src, "--bits", path[0], "--synth-depth", str(depth), "--proof-graph") == expected
            shorter = (*address, "--synth-depth", str(depth - 1))
            assert run(src, *shorter)[0].endswith(" unresolved")
            run(src, *shorter, "--proof-graph", error=True)

        def forced(prefix, index, ty="out", binders="", *, explicit=False):
            domain = "(0 t : type) ->" if explicit else "{0 t : type}."
            arg = f"({index})" if explicit else f"{{{index}}}"
            term = f"{binders}rule {arg} (z => z)"
            return prefix + f"""out : type
rule : {domain} (t -o t) -o out
%synth chosen : {ty}
requires : ({ty}) -> type
ok : requires ({term})
later : requires chosen = ok
""", term

        # The same type grammar can fill an explicit erased field.
        # A later check rejects the default choice. Both occurrences
        # of the witness in the following domains must change together.
        explicit = ("u : type\nout : type\n"
                    "lift : (0 a : type) -> (a -o a) -> (a -o a) -> out\n"
                    "%synth chosen : out\n")
        rows = run(explicit, "--synth-depth", "1", "--bit-depth", "9")
        assert any(row.endswith(" unresolved") for row in rows)
        first, = run(explicit, "--synth-depth", "1", "--proof")
        for ty in ("nat", "u"):
            term = f"lift {ty} (x => x) (y => y)"
            suffix = ("needs : out -> type\n" + f"ok : needs ({term})\n"
                      "later : needs chosen = ok\n")
            select(explicit + suffix, term, 1)
            if not first.startswith(f"chosen = lift {ty} "):
                rejected, = [bounded(row)[0] for row in rows if row.endswith(first)]
                run(explicit + suffix, "--range", "--bits", rejected, "--synth-depth", "1",
                    "--proof-graph", error=True)

        # Distinct type slots are paid separately on the same address.
        pair = explicit.replace("(0 a :", "(0 a b :").replace(" -> (a -o a) -> out", " -> (b -o b) -> out")
        term = "lift int u (x => x) (y => y)"
        select(pair + f"needs : out -> type\nok : needs ({term})\nlater : needs chosen = ok\n", term, 1)
        select(*forced("u : type\n", "not s", "(0 s : type) -> out", "s => ", explicit=True), 2)

        # A local family already has a producer. Its omitted parameter
        # and two operands must still lead to one checked application.
        prefix = "u : type\nx : u\ny : u\n"
        ty = "(0 p : {0 a : type}. a -> u -> type) -> out"
        select(*forced(prefix, "p x y", ty, "p => ", explicit=True), 1)
        select(*forced("u : type\np : u -> type\n", "p x", "(0 x : u) -> out",
                       "x => ", explicit=True), 2)
        select(*forced("u : type\nx : u\ntag : {0 t : type}. t -> type\n",
                       "tag {u} x", explicit=True), 3)

        base = "a : type\nx : a\ny : a\np : a -> type\n"
        select(*forced(base, "p y"), 2)
        select(*forced(base + "pair : a -> a -> type\n", "pair x y"), 3)
        # The same checked spine can use a hidden parameter inferred
        # from x or supplied explicitly. The search path is unique.
        hidden = "a : type\nx : a\ntag : {0 t : type}. t -> type\n"
        select(*forced(hidden, "tag x"), 3)
        select(*forced(hidden, "tag {a} x"), 3)
        select(*forced("a : type\nx : a\n", "tag x",
                       "(0 tag : {0 t : type}. t -> type, 0 x : a) -> out", "tag x => "), 3)
        # Keep the atomic index and add a paid call, including in a
        # family whose first parameter is inferred from the call result.
        functions = "a : type\nx : a\nf : a -> a\n"
        tag = "tag : a -> type\n"
        select(*forced(functions + tag, "tag x"), 2)
        select(*forced(functions + tag, "tag (f x)"), 3)
        select(*forced(functions + "tag : {0 t : type}. t -> type\n", "tag (f x)"), 4)
        select(*forced(base, "p (g u)", "(0 g : a -> a, 0 u : a) -> out", "g u => "), 3)
        # The index consumes one step per application, including inside
        # the operand that determines a hidden type parameter.
        select(*forced(functions + "g : a -> a\n" + tag, "tag (f (g x))"), 4)
        select(*forced(functions + "tag : {0 t : type}. t -> type\n",
                       "tag {a} (f (f x))"), 5)
        select(*forced("a : type\nx : a\nf : a -> a -> a -> a\n" + tag, "tag (f x x x)"), 5)

        # Three steps after make and tag admit exactly these indices.
        # The binary function can nest a call on either side. Compare
        # graph multisets so the flat tuple cannot appear twice.
        mixed = """a : type
x : a
f : a -> a -> a
g : a -> a
tag : a -> type
out : type
make : {0 t : type}. out
%synth chosen : out
"""
        rows = run(mixed, "--synth-depth", "5", "--bit-depth", "16", "--steps", "10000000")
        assert "budget_exhausted" not in rows
        wanted = []
        for arg in ("x", "(g x)", "(g (g x))", "(g (g (g x)))", "(f x x)",
                    "(f (g x) x)", "(f x (g x))", "(g (f x x))"):
            proof.write_text(f"chosen = make {{tag {arg}}}\n")
            wanted.append(subprocess.check_output([checker, "--compile-proof", proof, file],
                                                  text=True, timeout=15).splitlines())
        # A top-level tag here has only names and applications, with
        # no type connective outside the index.
        tagged = re.compile(r"\bmake\s*\{[\s(]*tag\b[\w\s()']+\}\s*$")
        reached = [run(mixed, "--synth-depth", "5", "--range", "--bits", bounded(row)[0],
                       "--proof-graph") for row in rows if tagged.search(row)]
        assert sorted(reached) == sorted(wanted)

        # There is no atom of type b. The first operand fixes the
        # second domain and each operand costs one application.
        chain = ("a : type\nx : a\nb : type\nq : a -> type\nv : q x\n"
                 "f : (0 u : a) -> q u -> b\ntag : b -> type\n")
        select(*forced(chain, "tag (f x v)"), 4)
        # The hidden index itself need not have a name in the signature.
        natural = "at : nat -> type\nx : at 0\ntag : {0 n : nat}. at n -> type\n"
        select(*forced(natural, "tag x"), 3)
        # Substituting the first erased operand fixes the second domain.
        dep = base + "l : p x\nr : p y\nf : (0 i : a) -> p i -> type\n"
        select(*forced(dep, "f y r"), 3)
        select(*forced(base, "g x", "(0 g : a -> type, 0 x : a) -> out", "g x => "), 2)

        # A binder hides the global x. Its erased occurrence does not
        # consume the linear argument needed by the same call.
        linear = base + """out : type
rule : {0 t : type}. a -o out
%synth chosen : a -o out
requires : (a -o out) -> type
ok : requires (x => rule {p x} x)
later : requires chosen = ok
"""
        select(linear, "x => rule {p x} x", 2)

        # The family name is visible by import, but discovery can only
        # use the library's object declarations once opened.
        (Path(directory) / "indices.no").write_text(base)
        opened, term = forced("%import indices\n%open indices\n", "indices::p indices::x")
        select(opened, term, 2)
        closed = opened.replace("%open indices\n", "")
        run(closed, "--verify-proof", proof)
        run(closed, "--synth-depth", "2", "--proof", error=True)

        # The selected index gives one answer, but the open size
        # continuation prevents a claim of complete finite support.
        search = base + """out : type
make : {0 t : type}. out
%synth chosen : out
requires : out -> type
ok : requires (make {p x})
later : requires chosen = ok
hit : nat -> type
yes : hit 4
%query all hit _
"""
        assert sorted(run(search, "--synth-depth", "2")) == ["hit 4", "unresolved"]
        assert "unresolved" in run(search, "--synth-depth", "2", "--draw-answers", error=True)

    indexed_types()
    # A weighted constructor selects the middle half. The next choice splits it.
    flags=["--weight","middle=2"]
    four=run(program,*flags,"--bit-depth","2")
    partition(four)
    assert [(b,r-l,t) for b,l,r,t in map(bounded,sorted(four))]==[
        (f"{i:02b}",Fraction(1,4),f"pick {n}") for i,n in enumerate([10,20,21,30])]
    assert run(program,*flags,"--bits","0")==["0 [0b0, 0b1) need_bit 3"]
    # The same paths in a single-answer query now carry checked evidence.
    assert sorted(run(program, "--draw-answers", "--seed", "42")) == sorted(run(program))
    single = program.replace("%query all", "%query")
    pick_proof = Path(directory) / "pick.proof"
    for address, _, _, goal in map(bounded, four):
        claim, = run(single, *flags, "--bits", address, "--proof")
        assert claim.endswith(f" : ({goal})")
        pick_proof.write_text(claim + "\n")
        assert run(single, "--verify-proof", pick_proof) == ["verified 1 LF obligation"]
    for f in ([],["--weight","x=7","--weight","y=3"]):
        rows=run(nested,"--range",*f,"--bit-depth","12")
        partition(rows)
        assert len(rows)==9
        for row in rows:
            b,l,r,t=bounded(row)
            assert run(nested,"--range",*f,"--bits",b,"--proof")==[t]
    assert run(typed,"--weight","b=2","--bits","01","--proof")==["%check b : (p 20)"]
    # Only the final argument order observes the y weight.
    weighted = callers(exchange, "--weight", "y=3")
    assert weighted.keys() == orders.keys()
    assert all(weighted[key] == orders[key] for key in (direct, partial))
    assert weighted[swapped][1] == 3 * weighted[normal][1]
    assert sum(mass for _, mass in weighted.values()) == 1
    prefix = weighted[normal][0][:-1]
    assert run(exchange, "--weight", "y=3", "--bits", prefix)[0].endswith("need_bit 2")
    # Numeric weights address finite domain elements. Tiny choices must
    # survive even if independent rounding would collapse their width.
    domain="%query all between 1 4 _"
    heavy=["--weight","2=4294967295","--weight","3=4294967295"]
    rows=run(domain,*heavy,"--bit-depth","34")
    partition(rows)
    assert len(rows)==4
    assert min(r-l for _,l,r,_ in map(bounded,rows))==Fraction(1,1<<32)
    # Translate the domain and its weights together. Address mass belongs
    # to each actual integer, including when its label exceeds a machine word.
    certificate=Path(directory)/"draw.proof"
    translated=set()
    for sort,middle in [("int",-1), ("int",-2**260), ("int",2**260),
                        ("nat",2**64-1), ("nat",2**260)]:
        family=(f"s : {sort} -> type\nwitness : (0 x : {sort}) -> "
                f"lt {middle-2} x -> lt x {middle+2} -> s x\n")
        src=family+"%query all s _"
        weights=["--weight",f"{middle}=2"]
        options=["--draw","--seed","73",*weights]
        rows=run(src,*options)
        assert rows==run(src,*options,"--cold")
        partition(rows)
        draws=[]
        for bits,left,right,answer in map(bounded,rows):
            assert answer.startswith("s "), (sort, middle, answer)
            offset=int(answer.split()[1].strip("()"))-middle
            draws.append((bits,left,right,offset))
            # The proof at this address must check for this particular result.
            proof,=run(family+"%query s _","--proof","--bits",bits,*weights)
            certificate.write_text(proof+"\n")
            assert run(family+f"%query {answer}","--verify-proof",certificate)==["verified 1 LF obligation"]
        assert {d:r-l for _,l,r,d in draws}=={-1:Fraction(1,4),0:Fraction(1,2),1:Fraction(1,4)},draws
        translated.add(tuple(draws))
    assert len(translated)==1,translated
    for n in ("0","-1","4294967296","NaN"):
        assert "positive" in run(domain,"--weight","2="+n,"--bits","0",error=True)
    for opts in (["--range"],["--weight","2=1"],["--seed","1"],["--luby","0"],
                 ["--luby","5","--bits","1"],["--bits","0","--weight","a=1","--weight","a=2"]):
        run(domain,*opts,error=True)
    # Compare a few hundred successive middle-half shifts to a separate
    # dyadic oracle. The 1:2:1 partition has exact binary boundaries.
    opts=["--weight","2=2"]
    for b in ("01"*200,"10"*200,"1"*400,"0"*400):
        line,=run(wide,*opts,"--bits",b)
        bits,l,r,t=bounded(line)
        x=Fraction(int(b,2),1<<len(b))
        a,c=Fraction(0),Fraction(1)
        expected=[]
        for _ in range(170):
            d=(c-a)/4
            if x<a+d:
                c=a+d
                expected.append("1")
            elif x<c-d:
                a,c=a+d,c-d
                expected.append("2")
            else:
                a=c-d
                expected.append("3")
        assert (l,r)==(a,c) and t.split()[1:]==expected
    rows=run(program,"--luby","1","--seed","1337",*flags)
    assert rows==run(program,"--luby","1","--seed","1337",*flags)
    partition(rows)
    for row in rows:
        assert run(program,*flags,"--bits",bounded(row)[0])==[row]
    assert run(loop,"--luby","8","--steps","2048")[0].endswith(" p 7")
    assert run(exchange,"--luby","2","--steps","10")==["budget_exhausted"]
    checked_transpose("--luby", "512")
    # A restart with a single draw can still finish deterministic work.
    apply=(examples/"apply.no").read_text()
    applications = callers(apply)
    assert set(applications) == {"apply = f => f", "apply = f x => f x"}
    assert run(apply, "--luby", "1", "--proof")[0] in applications
    for seed in range(8):
        opts = ("--luby", "32", "--seed", str(seed), "--weight", "y=3")
        line, = run(exchange, *opts)
        b, l, r, text = bounded(line)
        assert weighted[text][1] == r-l
        assert run(exchange, *opts, "--proof") == [text]
        assert run(exchange, "--weight", "y=3", "--bits", b, "--proof") == [text]
    # Acceptance and rejection remove complete intervals, including when
    # the first leaf claims almost the entire address space.
    many="%query all between 1 19 _"
    for flags in [["--draw"],["--luby","1"],["--draw","--adaptive"],
                  ["--luby","2","--mutate","--adaptive"]]:
        for seed in [0,1,98412]:
            args=flags+["--seed",str(seed),"--weight","1=4294967295"]
            rows=run(many,*args)
            assert len(rows)==19 and len(set(bounded(line)[3] for line in rows))==19
            partition(rows)
            assert run(many,*args)==rows
    assert run(first,"--draw","--weight","bad=4294967295","--steps","64")[0].endswith("pick 1")
    assert len(run(duplicated,"--draw"))==3
    assert run(program,"--draw","--seed","42")!=run(program,"--draw","--seed","43")
    for opts in [[],["--adaptive"],["--mutate"]]:
        rows=run(nested,"--bit-depth","12",*opts)
        partition(rows)
    file.write_text("%query all between 1 8 _")
    inspect=subprocess.run([binary,"--luby","1","--trace-draws",file],capture_output=True,text=True,check=True)
    logs=[s for s in inspect.stderr.splitlines() if s.startswith("draw=")]
    assert len(logs)==8 and "live=0 blocks=0" in logs[-1]
    assert all("keep=0 " in logs[i] for i in (0,1,2,4,5,6))
    assert "keep=0 " not in logs[3],logs
    assert "flips=0" in logs[-1]
    forced="%rule step : between 1 1 A -> between 2 2 B -> p A B\n%query all p _ _"
    file.write_text(forced)
    one=subprocess.run([binary,"--luby","1","--trace-draws",file],capture_output=True,text=True,check=True)
    assert one.stderr.count("draw=")==1 and "flips=0" in one.stderr
    # Compare all observations. Replay uses semantic choices even when
    # the address for a choice changes after interval removal.
    # Both changed wires are read through repeated ports of a saved clause term.
    nested=("%rule a : bit 0\n%rule b : bit 1\n"
            "%rule c : bit X -> bit Y -> X != Y -> p (f X Y X Y X)\n%query all p _")
    # The permutations share B and C. The same exclusion batch can
    # discard 65 for A, but X must still skip it after a restart.
    groups=("%rule r : "+"all_distinct [1,65,A,X] -> "*8+
            "permutation 3 [A,B,C] -> permutation 3 [C,B,D] -> "
            "between 64 66 X -> p A B C D X\n%query all p _ _ _ _ _")
    assert sorted(run(groups))==sorted(f"p {a} {b} {c} {a} {x}"
        for a,b,c in itertools.permutations((1,2,3)) if a!=1 for x in (64,66))
    for src in (program,filtered,duplicated,nested,groups,"%query all nth _ [7,3,8] _",
                "%rule pairs : between 1 5 A -> between 1 7 B -> A != B -> p A B\n%query all p _ _"):
        for mode in (["--draw"],["--luby","2","--adaptive","--mutate"],["--bit-depth","9"]):
            assert run(src,*mode)==run(src,*mode,"--cold")
    assert run(blocked,"--draw","--steps","2048","--proof")==run(blocked,"--cold","--draw","--steps","2048","--proof")
    prefix="%rule det : "+"1 = 1 -> "*160+"between 1 32 A -> pick A\n%query all pick _"
    file.write_text(prefix)
    def stats(cold):
        result=subprocess.run([binary,"--draw","--trace-draws",*cold,file],text=True,capture_output=True,check=True)
        end=result.stderr.strip().splitlines()[-1]
        return result.stdout,dict((key,int(value)) for key,value in re.findall(r"(\w+)=(\d+)",end))
    answers,memo=stats([])
    again,cold=stats(["--cold"])
    assert again==answers and len(answers.splitlines())==32
    assert memo["checkpoints"]==1 and memo["resumed"]==31 and cold["resumed"]==0
    assert memo["solver_steps"] < cold["solver_steps"]//4,(memo,cold)
    print("Checkpoint solver steps",cold["solver_steps"],"to",memo["solver_steps"])
    native = Path(__file__).with_name("fixtures") / "native-grids.no"
    small=native.read_text()+"%query all sudoku _ 2"
    file.write_text(small)
    args=["--adaptive","--steps","3000000"]
    live,hot=stats(args)
    baseline,cold=stats([*args,"--cold"])
    assert live==baseline and len(live.splitlines())==288
    assert hot["support_hits"]>0 and hot["backdated"]>0 and hot["solver_steps"]<cold["solver_steps"]
    assert sorted(bounded(s)[3] for s in live.splitlines())==sorted(run(small))
    print("Sudoku solver steps",cold["solver_steps"],"to",hot["solver_steps"],"backdated",hot["backdated"])
    for n in (2,3,4,5):
        perm=f"%query all permutation {n} ["+",".join("_" for _ in range(n))+"]"
        assert run(perm,"--draw","--seed","7")==run(perm,"--draw","--cold","--seed","7")
print(f"Decoder: {runs} runs, exact coverage, replay, diverging branch and wide mixed-radix intervals")

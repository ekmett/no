"""Check Rust LF graphs relative to an explicitly declared signature."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 4:
    raise SystemExit("usage: relative.py NO NO_CHECK NO_LEAN")
no, check, lean = (Path(arg).resolve() for arg in sys.argv[1:])


def run(tool, *args, reject=False):
    p = subprocess.run([tool, *args], cwd=root, env={"PATH": ""}, stdin=subprocess.DEVNULL,
                       text=True, capture_output=True, timeout=15)
    error = 1 if tool == lean else 2
    assert p.returncode == (error if reject else 0), (p, source.read_bytes()[:500])
    if reject:
        assert p.stderr and not p.stdout, p
    return p.stdout


def verify(text, graph, *, reject=False):
    source.write_text(text)
    dag.write_text(graph)
    run(check, "--verify-proof", dag, source, reject=reject)
    status = run(lean, "--verify-relative", source, dag, reject=reject)
    if not reject:
        assert status == "accept relative LF graph\n", status


def compile_graph(text, body):
    source.write_text(text)
    term.write_text("use = " + body + "\n")
    graph = run(check, "--compile-proof", term, source)
    term.unlink()
    verify(text, graph)
    return graph


def elimination(required, given):
    return f"""idx : type
a : type
token : idx -> type
result : idx -> type
elim : {{0 n : idx}} -> token n -o (0 p : idx -> type) -> {required} -o p n
%synth use : (0 n : idx) -> token n -o {given} -o result n
"""


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source, dag, term = (root / name for name in ("relay.no", "graph.lno", "term"))

    # Both search paths must retain widening, including after an
    # application. The assumed eliminator keeps the claim relative.
    for needed, given in (("int", "nat"), ("int", "(a -o nat) -o a"), ("void", "void")):
        text = elimination(needed, given)
        source.write_text(text)
        for options in ((), ("--bits", "-")):
            graph = run(no, "--proof-graph", *options, source)
            verify(text, graph)
            run(lean, "--verify-closed", source, dag, reject=True)
            assert ("\nconst of_nat " if needed == "int" else "\ndef void ") in graph

    # On a real choice, only one address needs a conversion.
    text = """idx : type
token : idx -> type
result : idx -> type
small : nat
large : int
elim : {0 n : idx} -> token n -o (0 p : idx -> type) -> int -o p n
%synth use : (0 n : idx) -> token n -o result n
"""
    source.write_text(text)
    widened = set()
    for bit in ("0", "1"):
        graph = run(no, "--bits", bit, "--proof-graph", source)
        verify(text, graph)
        widened.add("\nconst of_nat " in graph)
    assert widened == {False, True}

    # Void must carry its canonical body. Test an otherwise valid
    # graph for an opaque sort and a body with the wrong grade.
    caller = "n x y => elim x (i => result i) y"
    text = elimination("void", "void")
    graph = compile_graph(text, caller)
    opaque = "nothing : type\n" + elimination("nothing", "nothing")
    assumed = compile_graph(opaque, caller)
    verify(text, assumed.replace("const nothing ", "const void "), reject=True)
    _, _, _, body = next(line.split() for line in graph.splitlines() if line.startswith("def void "))
    rows = graph.splitlines()
    rows[1 + int(body)] = rows[1 + int(body)].replace("pi 0 ", "pi 1 ")
    verify(text, "\n".join(rows) + "\n", reject=True)

    # A nullary motive is just a type argument.
    compile_graph("answer : type\nchoose : (0 t : type) -> t\n%synth use : answer\n",
                  "choose answer")

    # The two-place motive permutes its arguments and captures q.
    # Capturing the next outer variable n instead changes the result.
    text = """idx : type
tag : type
key : idx -> tag -> type
out : tag -> idx -> idx -> type
take : {0 n : idx, 0 j : tag}. key n j -o (0 m : tag -> idx -> type) -> int -o m j n
%synth use : (0 q n : idx, 0 j : tag) -> key n j -o nat -o out j n q
"""
    graph = compile_graph(text, "q n j x y => take x (a b => out a b q) y")
    verify("extra : type\n" + text.replace("q", "outer"), graph)
    outer = max(int(line.split()[1]) for line in graph.splitlines() if line.startswith("var "))
    verify(text, graph.replace(f"var {outer}\n", f"var {outer-1}\n"), reject=True)
    verify(text.replace("key : idx", "key : tag"), graph, reject=True)
    verify(text.replace("%synth use", "%synth stale"), graph, reject=True)
    label = next(line for line in graph.splitlines() if line.startswith("const take "))
    for bad in (graph.replace(label, label + " constructor 0 1"),
                graph.replace(label, label + "\n" + label),
                graph.replace("bind ", "var 0\nbind "),
                graph.replace("implicit 0 ", "pi 0 ", 1)):
        verify(text, bad, reject=True)

    # Earlier declarations must be well formed even when unused.
    for extra in ("unused : key idx\n", "later : missing\nmissing : type\n", "idx : type\n"):
        verify(text.replace("%synth", extra + "%synth"), graph, reject=True)

    # Rust permits an unused definition. The relative grammar admits
    # only signatures, even when the graph itself stays unchanged.
    source.write_text(text.replace("%synth", "alias : type = idx\n%synth"))
    dag.write_text(graph)
    run(check, "--verify-proof", dag, source)
    run(lean, "--verify-relative", source, dag, reject=True)

    # Source files may be literate. The graph is always raw bytes.
    source = source.with_suffix(".lno")
    bird = "Two indices\n\n" + "".join("> " + line for line in text.splitlines(True))
    verify(bird, graph)
    for file in (source, dag):
        original = file.read_bytes()
        for bad in (b"\xff" + original[1:], original.ljust(256 * 1024 + 1)):
            file.write_bytes(bad)
            run(lean, "--verify-relative", source, dag, reject=True)
        file.write_bytes(original)
    dag.write_text("".join("> " + line for line in graph.splitlines(True)))
    run(lean, "--verify-relative", source, dag, reject=True)
    source = source.with_suffix(".no")

    # Conversion of products alone cannot license a changed binder tag.
    for ty in ("a -o a", "(1 x : a) -> a", "{1 x : a} -> a", "{w x : a} -> a"):
        text = f"a : type\n%synth use : {ty}\n"
        graph = compile_graph(text, "x => x")
        tag = next(line.split()[0] for line in graph.splitlines()
                   if line.startswith(("arrow ", "pi ", "implicit ")))
        other = "pi" if tag == "arrow" else "arrow"
        verify(text, graph.replace(f"\n{tag} ", f"\n{other} "), reject=True)

    # Regrade both source and graph. The only error is how often x
    # occurs in the body, either twice or never.
    for head, result, body in (("join : a -o b -o a -o c\n", "c", "join x y x"),
                               ("", "b", "y")):
        text = "a : type\nb : type\nc : type\n" + head + f"%synth use : a -> b -o {result}\n"
        graph = compile_graph(text, "x y => " + body)
        verify(text.replace("a ->", "a -o"), graph.replace("arrow w ", "arrow 1 "), reject=True)

    # Widening must preserve the use of its operand.
    text = "%synth use : (1 x : nat) -> int\n"
    graph = compile_graph(text, "x => x")
    verify(text.replace("1 x", "0 x"), graph.replace("pi 1 ", "pi 0 "), reject=True)

    # Exchanging variables keeps both use counts and changes their sorts.
    text = "a : type\nb : type\ntake : a -o b -o b\n%synth use : a -o b -o b\n"
    graph = compile_graph(text, "x y => take x y")
    wrong = graph.replace("var 0", "var ?").replace("var 1", "var 0").replace("var ?", "var 1")
    verify(text, wrong, reject=True)

print("Relative LF replay checked motives, visibility, nominal sorts and linear usage")

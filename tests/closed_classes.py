"""Compare source checking of class methods on fresh NO-LF-1 graphs."""
from pathlib import Path
import subprocess
import sys
import tempfile

from lf_graph import inline_body

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("Usage: python3 tests/closed_classes.py NO_CHECK NO_LEAN")
checker, lean = (Path(arg).resolve() for arg in sys.argv[1:])


def run(tool, *args, accept=True):
    result = subprocess.run([tool, *args], cwd=root, timeout=10, text=True, capture_output=True,
                            env={"PATH": "/nonexistent", "HOME": str(root)})
    status = 0 if accept else (1 if tool == lean else 2)
    path = args[-1] if tool == checker else args[-2]
    assert result.returncode == status, (result, path.read_text())
    if not accept:
        assert result.stderr and not result.stdout, result
    return result.stdout


def verify(text, dag, *, accept=True, literate=False):
    path = source
    if literate:
        path = source.with_suffix(".lno")
        text = "Signal colors\n\n" + "".join(">" + line for line in text.splitlines(True))
    path.write_text(text)
    graph.write_text(dag)
    replay = run(checker, "--verify-proof", graph, path, accept=accept)
    if accept:
        assert replay.startswith("verified 1 LF obligation"), replay
    answer = run(lean, "--verify-closed", path, graph, accept=accept)
    if accept:
        assert answer == "accept closed LF graph\n", answer


def compile_graph(text, term):
    source.write_text(text)
    proof.write_text("use = " + term + "\n")
    dag = run(checker, "--compile-proof", proof, source)
    assert dag.startswith("NO-LF-1\n"), dag
    verify(text, dag)
    return dag


data = """%data color : type where
  red : color
  blue : color
"""
methods = """%class action a where
  start : a
  step : a -o a
"""
instance = """%instance action color where
  start = red
  step x = x
"""
goal = "%synth use : color & (color -o color)\n"
program = data + methods + instance + goal

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source, proof, graph = (root / name for name in ("signal.no", "proof", "graph.lno"))
    term = "<start, x => step x>"
    both = compile_graph(program, term)
    verify(program, both, literate=True)

    # Equations match by name. Class order determines which projection is which.
    reversed_body = "%instance action color where\n  step = c => c\n  start = red\n"
    assert compile_graph(data + methods + reversed_body + goal, term) == both
    reordered = data + "%class action a where\n  step : a -o a\n  start : a\n" + instance + goal
    for text, body in [
        (reordered, term),
        (program.replace("action", "switch"), term),
        (program.replace("step", "flip"), "<start, x => flip x>"),
        (program.replace("start = red", "start = blue"), term),
    ]:
        other = compile_graph(text, body)
        assert other != both
        verify(text, both, accept=False)
        verify(program, other, accept=False)

    # Expose one implicit parameter at a time, keeping the edges and grades.
    header, *rows = both.splitlines()
    step = next(row for row in rows if row.startswith("def step "))
    index = int(step.split()[2])
    for grade in ("0", "w"):
        row = rows[index]
        assert row.startswith("implicit " + grade + " "), row
        changed = rows.copy()
        changed[index] = "pi" + row[len("implicit"):]
        verify(program, "\n".join([header, *changed, ""]), accept=False)
        index = int(row.split()[-1])

    # Inlining the instance would expose its private constructor.
    dictionary, = (row.split()[1] for row in rows if row.startswith("def @instance::"))
    verify(program, inline_body(both, dictionary), accept=False)

    # Only step occurs in the proof. Its instance still contains start.
    partial = data + methods + instance + "%synth use : color -o color\n"
    one = compile_graph(partial, "x => step x")
    assert "\ndef step " in one and "\ndef start " not in one
    verify(partial.replace("start = red", "start = blue"), one, accept=False, literate=True)

    for invalid in (data + methods + instance + instance + goal,
                    program.replace("step x = x", "start = blue")):
        verify(invalid, both, accept=False)

    # The same method selects two distinct instances in a single proof.
    flags = "%data flag : type where\n  high : flag\n  low : flag\n"
    second = "%instance action flag where\n  start = high\n  step b = b\n"
    multi = data + flags + methods + instance + second + "%synth use : color & flag\n"
    pair = compile_graph(multi, "<start, start>")
    assert pair.count("\ndef @instance::") == 2
    verify(multi.replace("start = high", "start = low"), pair, accept=False)

    compile_graph(data + """%class initial t where
  home : t
%instance initial color where
  home = blue
%synth use : color
""", "home")
    compile_graph(data + """%class controls t where
  begin : t
  hold : t -o t
  finish : t
%instance controls color where
  finish = blue
  begin = red
  hold c = c
%synth use : color & color
""", "<hold begin, finish>")

    # A case expression is legal in a Rust-checked instance, outside
    # the closed reader's current grammar for method bodies.
    swap = "step x = case x of\n    red => blue\n    blue => red"
    source.write_text(program.replace("step x = x", swap))
    proof.write_text("use = " + term + "\n")
    graph.write_text(run(checker, "--compile-proof", proof, source))
    run(checker, "--verify-proof", graph, source)
    run(lean, "--verify-closed", source, graph, accept=False)

print("Closed classes passed method order, implicit evidence and instance replay checks")

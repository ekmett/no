"""Compare subject-indexed LF dispatch with an exact Lean projection."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 2:
    raise SystemExit("Usage: python3 tests/subjects.py NO_CHECK (without -O)")
check = Path(sys.argv[1]).resolve()
formal = Path(__file__).resolve().parents[1] / "formal"
batch = []


def rust(mode, proof, text, reject=False):
    src.write_text(text)
    cert.write_text(proof)
    result = subprocess.run([check, mode, cert, src], text=True, capture_output=True, timeout=10)
    if reject:
        assert result.returncode == 2 and not result.stdout and result.stderr, result
    else:
        assert result.returncode == 0, (text, proof, result.stderr)
    return result.stdout


def sample(mode, text, body, expected="open"):
    text = " ".join(text.split())
    dag = rust("--compile-proof", f"use = {body}.\n", text)
    rust("--verify-proof", dag, text)
    batch.append((mode, text, dag, expected))
    return dag


def wrong(mode, text, dag):
    text = " ".join(text.split())
    rust("--verify-proof", dag, text, reject=True)
    batch.append((mode, text, dag, "reject"))


def signature(mode, grade="1", hidden=False):
    erased = mode == "ind"
    prefix = "{0 i : nat} -> pi" if hidden else "pi (0 i : nat)"
    call = "step {i} x" if hidden else "step i x"
    ih = ("q i x -o " if grade == "1" else "q i x -> ") if erased else ""
    return f"""
      %data flag : nat -> type where
        yes : flag 0. no : flag 0.
        step : {prefix} ({grade} x : flag i). flag (add i 1).
      %end.
      q : pi (0 i : nat) (0 b : flag i). type.
      al : q 0 yes. br : q 0 no.
      up : pi (0 i : nat) ({'0' if erased else grade} x : flag i). {ih}q (add i 1) ({call}).
      %synth use : """


def corrupt(mode, text, dag):
    header, *body, bind = dag.splitlines()
    rows = [line.split() for line in body]
    names = {r[1]: i for i, r in enumerate(rows) if r[0] == "const"}

    def edit(row, field, value):
        old = row[field]
        assert old != value
        row[field] = value
        wrong(mode, text, "\n".join([header, *(" ".join(r) for r in rows), bind, ""]))
        row[field] = old

    edit(rows[names["flag_" + mode]], -1, "3")       # evaluator arity
    edit(rows[names["yes"]], 4, "1")                 # same index, different tag
    edit(rows[int(rows[names["q"]][2])], 0, "implicit")
    edit(rows[int(rows[names["step"]][2])], 0, "implicit")
    # Change the live subject only. Both constructors occur in the
    # declaration table and the type still demands the original tag.
    result = rows[int(bind.split()[-1])]
    argument = rows[int(result[1])]
    assert argument[0] == "app" and int(argument[2]) == names["yes"]
    edit(argument, 2, str(names["no"]))
    if mode == "ind":
        domain = rows[int(rows[names["up"]][2])]
        child = rows[int(domain[3])]
        hypothesis = rows[int(child[3])]
        edit(child, 1, "1")
        edit(hypothesis, 1, "w")


def flags(mode):
    fn = f"flag_{mode} (j b => q j b)"
    use = fn + " {i} x <al,<br,up>>"
    bind = "pi (0 i : nat) (1 x : flag i). "
    base = signature(mode)
    open_goal = bind + "q i x."
    graph = sample(mode, base + open_goal, "i x => " + use)
    wrong(mode, (base + open_goal).replace("(1 x : flag i). q i x.", "(0 x : flag i). q i x."), graph)
    wrong(mode, base.replace("al : q 0 yes", "al : q 0 no") + open_goal, graph)
    sample(mode, signature(mode, "w", True) + open_goal, "i x => " + use)
    sample(mode, """
      %data flag : nat -> type where yes : flag 0. no : flag 0. %end.
      q : {0 i : nat} -> pi (0 b : flag i). type.
      al : q {0} yes. br : q {0} no.
      %synth use : pi (0 i : nat) (1 x : flag i). q {i} x.
    """, f"i x => flag_{mode} (j b => q {{j}} b) {{i}} x <al,br>")
    sample(mode, base + bind + "q (add i 1) (step i x).",
           f"i x => {fn} {{add i 1}} (step i x) <al,<br,up>>")
    for tag in ("yes", "no"):
        goal = base + f"q 0 {tag}."
        closed = sample(mode, goal, f"{fn} {{0}} {tag} <al,<br,up>>", tag)
        if tag == "yes":
            corrupt(mode, goal, closed)
        nested = f"(step 1 (step 0 {tag}))"
        sample(mode, base + f"q 2 {nested}.", f"{fn} {{2}} {nested} <al,<br,up>>",
               f"step n0=1 c1 step n0=0 c1 {tag}")


def siblings(mode):
    # Both children inhabit the same fiber. The hypothesis order and
    # grades still belong to distinct constructor fields.
    fields = ("(0 x : tree i) (0 y : tree i). q i x -o q i y -> "
              if mode == "ind" else "(1 x : tree i) (w y : tree i). ")
    base = f"""
      shade : type. ink : shade.
      %data tree : nat -> type where
        yes : tree 0. no : tree 0.
        fork : pi (0 i : nat) (1 x : tree i) (w y : tree i). tree (add i 1).
      %end.
      q : pi (0 i : nat) (0 x : tree i). type.
      a : q 0 yes. b : q 0 no.
      combine : pi (0 i : nat) {fields}q (add i 1) (fork i x y).
      %synth use : """
    for a, b in [("yes", "no"), ("no", "yes")]:
        subject = f"(fork 0 {a} {b})"
        text = base + f"q 1 {subject}."
        dag = sample(mode, text, f"tree_{mode} (j x => q j x) {{1}} {subject} <a,<b,combine>>",
                     f"fork n0=0 c1 {a} cw {b}")
        wrong(mode, text.replace(subject, f"(fork 0 {b} {a})"), dag)
        if mode == "ind":
            wrong(mode, text.replace("q i x -o q i y", "q i y -o q i x"), dag)


def other_arities(mode):
    sample(mode, """
      %data bit : type where off : bit. on : bit. %end.
      q : bit -> type. first : q off. second : q on.
      %synth use : pi (1 x : bit). q x.
    """, f"x => bit_{mode} (b => q b) x <first,second>")
    methods = ("pi (0 i j : nat) (0 x : grid i j). q i j x -o "
               if mode == "ind" else "pi (0 i j : nat) (1 x : grid i j). ")
    binary = f"""
      %data grid : nat -> nat -> type where
        start : pi (0 i : nat). grid i 0.
        next : pi (0 i j : nat) (1 x : grid i j). grid i (add j 1).
      %end.
      q : pi (0 i j : nat) (0 x : grid i j). type.
      first : pi (0 i : nat). q i 0 (start i).
      more : {methods}q i (add j 1) (next i j x).
      %synth use : pi (0 i j : nat) (1 x : grid i j). q i j x.
    """
    dag = sample(mode, binary, f"i j x => grid_{mode} (a b c => q a b c) {{i}} {{j}} x <first,more>")
    wrong(mode, binary.replace("q i j x.", "q j i x."), dag)


with tempfile.TemporaryDirectory() as tmp:
    src, cert = Path(tmp) / "source.no", Path(tmp) / "claim"
    for rule in ["caseDep", "ind"]:
        flags(rule)
        other_arities(rule)
        siblings(rule)

cases = "".join(f"{m}\n{source}\n{dag}\n" for m, source, dag, _ in batch)
answers = subprocess.check_output(
    ["lake", "env", "lean", "-DwarningAsError=true", "--run", "SubjectCases.lean"],
    cwd=formal, text=True, input=cases, timeout=60).splitlines()
assert len(answers) == len(batch), answers
for case, result in zip(batch, answers):
    assert case[-1] == result, (case, result)
bad = answers.count("reject")
print(f"Checked {len(batch)-bad} subject-dependent dispatches and {bad} corruptions")

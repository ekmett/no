"""Compare subject-indexed LF dispatch with an exact Lean projection."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) not in (2, 3):
    raise SystemExit("Usage: python3 tests/subjects.py NO_CHECK [NO_LEAN] (without -O)")
check = Path(sys.argv[1]).resolve()
inspect = Path(sys.argv[2]).resolve() if len(sys.argv) == 3 else None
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
    ih = {"0": "pi (0 h : q i x). ", "1": "q i x -o ", "w": "q i x -> "}[grade] if erased else ""
    return f"""
      %data flag : nat -> type where
        yes : flag 0. no : flag 0.
        step : {prefix} ({grade} x : flag i). flag (add i 1).
      %end.
      q : pi (0 i : nat) (0 b : flag i). type.
      al : q 0 yes. br : q 0 no.
      up : pi (0 i : nat) ({'0' if erased else grade} x : flag i). {ih}q (add i 1) ({call}).
      %synth use : """


def mutations(mode, text, dag):
    header, *body, bind = dag.splitlines()
    rows = [line.split() for line in body]
    names = {r[1]: i for i, r in enumerate(rows) if r[0] == "const"}

    def edit(row, field, value):
        old = row[field]
        assert old != value
        row[field] = value
        wrong(mode, text, "\n".join([header, *(" ".join(r) for r in rows), bind, ""]))
        row[field] = old

    return rows, names, bind, edit


def corrupt(mode, text, dag):
    rows, names, bind, edit = mutations(mode, text, dag)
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
    for grade in ["w", "0"]:
        sample(mode, signature(mode, grade, True) + open_goal, "i x => " + use)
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


def select_subject(dag, label):
    header, *body, bind = dag.splitlines()
    rows = [line.split() for line in body]
    index = next(i for i, row in enumerate(rows) if row[:2] == ["const", label])
    call = rows[int(bind.split()[-1])]
    subject = rows[int(call[1])]
    assert call[0] == subject[0] == "app"
    assert rows[int(subject[2])][:2] == ["const", "red"]
    subject[2] = str(index)
    return "\n".join([header, *(" ".join(row) for row in rows), bind, ""])


def tags(mode):
    # Two results inhabit the same index and have the same computed tag.
    # Exchanging them changes a direct predicate, but not this result.
    base = """
      %data hue : type where red : hue. blue : hue. rose : hue. %end.
      p : nat -> type. hot : p 43. cold : p 7. pale : p 43.
      %synth use : """
    op = f"hue_{mode} (x => p (hue_case {{nat}} x <43,<7,43>>))"
    cases = "<hot,<cold,pale>>"
    for name, value in (("red", 43), ("blue", 7), ("rose", 43)):
        text = base + f"p {value}."
        dag = sample(mode, text, f"{op} {name} {cases}", f"tag {value}")
        if name == "red":
            red = dag
            wrong(mode, text, select_subject(dag, "blue"))
            wrong(mode, text.replace("use : p 43", "use : p 7"), dag)
            # Keep the goal and selected branch. The other methods
            # still have to match their own tags.
            wrong(mode, text.replace("cold : p 7", "cold : p 43"), dag)
        if name == "rose":
            assert select_subject(red, name) == dag
    direct = base.split("p : nat")[0] + """
      q : hue -> type. hot : q red. cold : q blue. pale : q rose.
      %synth use : q red."""
    dag = sample(mode, direct, f"hue_{mode} (x => q x) red {cases}", "red")
    wrong(mode, direct, select_subject(dag, "rose"))
    # Erased and unrestricted fields may be ignored by the tag function.
    grid = """
      %data grid : nat -> nat -> type where
        far : pi (0 i j : nat) (w n : nat). grid i j.
        near : pi (0 i j : nat). grid i j.
      %end.
      mark : nat -> type.
      high : pi (0 i j : nat) (w n : nat). mark 23.
      low : pi (0 i j : nat). mark 8.
      %synth use : """
    arms = "<u v z => 23, u v => 8>"
    call = f"grid_{mode} (i j x => mark (grid_case {{nat}} {{i}} {{j}} x {arms})) {{i}} {{j}}"
    sample(mode, grid + "pi (0 i j : nat) (w n : nat). mark 23.",
           f"i j n => {call} (far i j n) <high,low>", "tags 23 8")
    goal = f"pi (0 i j : nat) (1 x : grid i j). mark (grid_case {{nat}} {{i}} {{j}} x {arms})."
    dag = sample(mode, grid + goal, f"i j x => {call} x <high,low>", "tags 23 8")
    wrong(mode, grid + goal.replace("{i} {j}", "{j} {i}"), dag)
    wrong(mode, grid + goal.replace("u v z => 23", "u v z => 8"), dag)
    linear = grid.replace("(w n : nat)", "(1 n : nat)")
    wrong(mode, linear + goal, dag)
    # The selector is erased in the motive. A live method still
    # receives its linear field, and the same live selector cannot drop it.
    sample(mode, linear + goal, f"i j x => {call} x <high,low>", "tags 23 8")
    live = linear + "pi (0 i j : nat) (1 x : grid i j). nat."
    result = f"use = i j x => grid_case {{nat}} {{i}} {{j}} x {arms}.\n"
    rust("--compile-proof", result, live, reject=True)


def tagged_children():
    # The two children occupy one fiber. Their tags may coincide, but
    # the hypotheses are still predictions about different subjects.
    for blue in (14, 23):
        arms = f"<23,<{blue},j x y => 7>>"

        def at(index, child):
            return f"q (tree_case {{nat}} {{{index}}} {child} {arms})"

        left, right = at("i", "x"), at("i", "y")

        def tree(fields, hypotheses):
            return f"""
              %data tree : nat -> type where
                yes : tree 0. no : tree 0.
                fork : {{0 i : nat}} -> pi {fields}. tree (add i 1).
              %end.
              q : nat -> type. ay : q 23. an : q {blue}.
              combine : pi (0 i : nat) (0 x y : tree i). {hypotheses} q 7.
              %synth use : """

        pre = tree("(1 x : tree i) (w y : tree i)", f"{left} -o {right} ->")
        op = f"tree_ind (j b => {at('j', 'b')})"
        sample("ind", pre + f"pi (0 n : nat) (1 v : tree n). {at('n', 'v')}.",
               f"n v => {op} {{n}} v <ay,<an,combine>>", f"tags 23 {blue} 7")
        text = pre + "q 7."
        call = f"{op} {{1}} (fork {{0}} yes no) <ay,<an,combine>>"
        dag = sample("ind", text, call, f"tag 7 1=23 yes w={blue} no")
        sample("ind", text, call.replace("yes no", "no yes"), f"tag 7 1={blue} no w=23 yes")
        swapped = text.replace(f"{left} -o {right}", f"{right} -o {left}")
        wrong("ind", swapped, dag)
        rust("--compile-proof", f"use = {call}.\n", swapped, reject=True)
        if blue == 23:
            # A coincident concrete tag does not justify replacing a
            # hypothesis about an arbitrary child by a fixed result.
            wrong("ind", text.replace(left, "q 23", 1), dag)
            rows, names, _, edit = mutations("ind", text, dag)
            index = rows[int(rows[names["combine"]][2])]
            x = rows[int(index[3])]
            y = rows[int(x[3])]
            first = rows[int(y[3])]
            second = rows[int(first[3])]
            edit(x, 1, "1")
            edit(y, 1, "w")
            edit(first, 1, "w")
            edit(second, 1, "1")
            # Crossing the first hypothesis shifts the younger child.
            # Each selector sees a different child at de Bruijn one.
            for ih, other in ((first, "0"), (second, "2")):
                family = rows[int(ih[2])]
                selector = rows[int(family[2])]
                use = rows[int(selector[1])]
                assert rows[int(use[2])] == ["var", "1"]
                edit(use, 2, str(rows.index(["var", other])))

            # The child and its hypothesis keep independent positions
            # even when neither can be consumed by a live computation.
            erased = tree("(0 x : tree i) (1 y : tree i)", f"pi (0 hx : {left}). {right} -o")
            goal = erased + "q 7."
            graph = sample("ind", goal, call, "tag 7 0=23 yes 1=23 no")
            wrong("ind", goal.replace("(0 hx :", "(1 hx :"), graph)
            wrong("ind", goal.replace(f"{right} -o", f"{right} ->"), graph)
            wrong("ind", goal.replace(left, right, 1), graph)


def erased_tree():
    text = """
      %data tree : nat -> type where
        leaf : tree 0.
        wrap : pi (0 i : nat) (0 child : tree i). tree i.
      %end.
      %synth use : pi (0 i : nat) (1 x : tree i). tree i."""
    start = "use = i x => tree_ind (j b => tree j) {i} x <leaf,j c h => "
    dag = rust("--compile-proof", start + "wrap j h>.\n", text)
    rust("--verify-proof", dag, text)
    # The ordinary event reader still excludes erased object fields.
    rust("--events", dag, text, reject=True)
    for name in ["c", "h"]:
        rust("--compile-proof", start + name + ">.\n", text, reject=True)
    unused = text.split("%synth")[0] + "%synth use : nat -o nat."
    identity = rust("--compile-proof", "use = x => x.", unused)
    rust("--verify-proof", identity, unused)
    rust("--events", identity, unused, reject=True)
    # Full LF accepts this term. The subject fragment requires an
    # erased object field to belong to the data block itself.
    sample("caseDep", """
      a : type.
      %data box : type where wrap : pi (0 x : a). box. %end.
      q : box -> type. method : pi (0 x : a). q (wrap x).
      %synth use : pi (1 b : box). q b.
    """, "b => box_caseDep (v => q v) b method", "reject")


def inspect_pair(mode, computed, sources, graphs):
    if inspect is None:
        return
    src.write_text(" ".join(sources[0].split()))
    for i, dag in enumerate(graphs):
        cert.write_text(dag)
        result = subprocess.run([inspect, "--inspect-subject", cert, src],
                                text=True, capture_output=True, timeout=10)
        if i:
            assert result.returncode == 1 and not result.stdout and result.stderr
            continue
        assert result.returncode == 0 and not result.stderr, result
        lines = result.stdout.splitlines()
        assert lines[0] == f"matched use via tree_{mode}"
        assert lines[1] == ("predicate p via tree_case" if computed else "predicate q")
        for line, ctor, method, tag in zip(lines[2:5], ("yes", "no", "fork"),
                                           ("ay", "an", "combine"), (13, 21, 29), strict=True):
            expected = f"requires {method} for {ctor}"
            assert line == (f"{expected} (tag {tag})" if computed else expected)
        assert "no-check --verify-proof" in lines[-1]
        # Inspecting a source-dependent motive cannot create an event plan.
        old = subprocess.run([inspect, "--event-plan", cert, src], capture_output=True, timeout=10)
        assert old.returncode == 1 and not old.stdout and old.stderr


def hidden_children(mode):
    # Exchange visibility at the same grade. The two applications
    # have the same erased syntax and the same two children.
    for computed in [False, True]:
        def at(i, x):
            if computed:
                return f"p (tree_case {{nat}} {{{i}}} {x} <13,<21,j u v => 29>>)"
            return f"q {i} {x}"

        ih = ""
        if mode == "ind":
            ih = f" (0 hx : {at('i', 'x')}) (0 hy : {at('i', 'y')})"
        sources, graphs = [], []
        for fields, args, children in [
            ("{0 x : tree i} -> pi (0 y : tree i).", "{x} y", "{yes} no"),
            ("pi (0 x : tree i). {0 y : tree i} ->", "x {y}", "yes {no}"),
        ]:
            if computed:
                predicate = "p : nat -> type. ay : p 13. an : p 21."
                result = goal = "p 29"
                expected = "tag 29 0=13 yes 0=21 no" if mode == "ind" else "tag 29"
            else:
                predicate = "q : pi (0 i : nat) (0 b : tree i). type. ay : q 0 yes. an : q 0 no."
                result = f"q (add i 1) (fork {{i}} {args})"
                goal = f"q 1 (fork {{0}} {children})"
                expected = "fork n0=0 c0 yes c0 no"
            text = f"""
              %data tree : nat -> type where yes : tree 0. no : tree 0.
                fork : {{0 i : nat}} -> {fields} tree (add i 1).
              %end.
              {predicate}
              combine : pi (0 i : nat) (0 x y : tree i){ih}. {result}.
              %synth use : {goal}."""
            term = f"tree_{mode} (j v => {at('j', 'v')}) {{1}} (fork {{0}} {children}) <ay,<an,combine>>"
            sources.append(text)
            graphs.append(sample(mode, text, term, expected))
        inspect_pair(mode, computed, sources, graphs)
        wrong(mode, sources[0], graphs[1])
        wrong(mode, sources[1], graphs[0])

    # The inferred index comes before the explicitly hidden child.
    hypothesis = " (0 h : q i x)" if mode == "ind" else ""
    sample(mode, f"""
      %data tree : nat -> type where
        leaf : tree 0.
        wrap : {{0 x : tree I}} -> tree I.
      %end.
      q : pi (0 i : nat) (0 x : tree i). type.
      base : q 0 leaf.
      step : pi (0 i : nat) (0 x : tree i){hypothesis}. q i (wrap {{i}} {{x}}).
      %synth use : pi (0 i : nat) (1 z : tree i). q i z.
    """, f"i z => tree_{mode} (j b => q j b) {{i}} z <base,step>")


def shifted_tag():
    arms = "<j => 14,n x m y => 29>"

    def at(index, child):
        return f"p (tree_case {{nat}} {{{index}}} {child} {arms})"

    base = f"""
      %data tree : nat -> type where
        seed : pi (0 n : nat). tree n.
        fork : {{0 i : nat}} -> pi (1 x : tree i) (0 j : nat) (w y : tree (add j 1)).
          tree (add i j).
      %end.
      p : nat -> type. base : pi (0 i : nat). p 14.
      alg : pi (0 i : nat) (0 x : tree i) (0 j : nat) (0 y : tree (add j 1)).
        {at("i", "x")} -o {at("add j 1", "y")} -> p 29.
      %synth use : """
    op = f"tree_ind (n z => {at('n', 'z')})"
    sample("ind", base + "pi (0 i : nat) (1 x : tree i) (0 j : nat) (w y : tree (add j 1)). p 29.",
           f"i x j y => {op} {{add i j}} (fork {{i}} x j y) <base,alg>", "tags 14 29")
    text = base + "p 29."
    dag = sample("ind", text, f"{op} {{5}} (fork {{2}} (seed 2) 3 (seed 4)) <base,alg>",
                 "tag 29 1=14 seed n0=2 w=14 seed n0=4")
    wrong("ind", text.replace("{add j 1} y", "{i} y"), dag)
    wrong("ind", text.replace("{0 i : nat} ->", "pi (0 i : nat)."), dag)


with tempfile.TemporaryDirectory() as tmp:
    src, cert = Path(tmp) / "source.no", Path(tmp) / "claim"
    for rule in ["caseDep", "ind"]:
        flags(rule)
        other_arities(rule)
        siblings(rule)
        tags(rule)
        hidden_children(rule)
    tagged_children()
    shifted_tag()
    erased_tree()

cases = "".join(f"{m}\n{source}\n{dag}\n" for m, source, dag, _ in batch)
answers = subprocess.check_output(
    ["lake", "env", "lean", "-DwarningAsError=true", "--run", "SubjectCases.lean"],
    cwd=formal, text=True, input=cases, timeout=60).splitlines()
assert len(answers) == len(batch), answers
for case, result in zip(batch, answers):
    assert case[-1] == result, (case, result)
bad = answers.count("reject")
print(f"Checked {len(batch)-bad} subject-dependent dispatches and {bad} rejections")

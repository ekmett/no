"""One indexed schedule must bind every parameter and invert every return."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("Usage: python3 tests/schedule.py NO NO_LEAN")
no, lean = (Path(arg).resolve() for arg in sys.argv[1:])
examples = Path(__file__).resolve().parents[1] / "examples"


def run(tool, *args, reject=False):
    p = subprocess.run([tool, *args], cwd=root, text=True, capture_output=True,
                       timeout=10, env={"PATH": "/nonexistent", "HOME": str(root)})
    expected = (1 if tool == lean else 2) if reject else 0
    assert p.returncode == expected, (args, p.returncode, p.stdout[:160], p.stderr)
    if reject:
        assert not p.stdout and p.stderr, args
    return p.stdout


def validate(text, reject=False):
    plan.write_text(text)
    run(lean, "--schedule", plan, reject=reject)


def project(path, reject=False, family="pres"):
    text = run(no, "--schedule", family, path)
    validate(text, reject)
    return text


def partial(path):
    return tuple(run(no, flag, "pres", path) for flag in ("--coverage", "--output-coverage"))


def replace(text, before, after):
    assert before in text
    return text.replace(before, after, 1)


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source, plan = root / "case.no", root / "schedule"
    for name in ("stlc", "linear-stlc"):
        example = examples / (name + ".no")
        original = example.read_text()
        schedule = project(example)
        inputs, outputs = partial(example)
        for flag, matrix in (("--coverage", inputs), ("--output-coverage", outputs)):
            plan.write_text(matrix)
            run(lean, flag, plan)

        # A literal has type base. Requiring a witness at arrow type in
        # presApp leaves both individual coverage projections *identical*.
        dead = "{0 impossible : of (lit 0) (arr base base)} -> "
        source.write_text(replace(original, "presApp : ", "presApp : " + dead))
        assert partial(source) == (inputs, outputs)
        assert project(source, reject=True) != schedule

        # Parameter declarations can be interleaved with proof arguments.
        interleaved = replace(original,
            "{0 dv : of v a} -> {0 dw : of w b} ->\n"
            "  pres e1 d1 (ofLam db) ->\n  pres e2 d2 dv ->",
            "pres e1 d1 (ofLam db) ->\n  pi (0 dv : of v a). pres e2 d2 dv ->\n"
            "  {0 dw : of w b} ->")
        source.write_text(interleaved)
        assert partial(source) == (inputs, outputs)
        assert project(source) != schedule
        source.write_text(replace(interleaved, "pi (0 dv", dead + "pi (0 dv"))
        assert partial(source) == (inputs, outputs)
        project(source, reject=True)

    # An additional typing for lambdas at base cannot be returned at
    # arrow type. At arrow type the same extra constructor defeats the
    # ofLam inversion even though every input case still has a rule.
    base = (examples / "stlc.no").read_text()
    for arrow in (False, True):
        args = "{0 f : tm -> tm} -> " + ("{0 a b : tp} -> " if arrow else "")
        ty = "(arr a b)" if arrow else "base"
        d = "(extra {f} {a} {b})" if arrow else "(extra {f})"
        extra = f"extra : {args}of (lam f) {ty}.\n"
        rule = f"presExtra : {args}pres (evLam {{f}}) {d} {d}.\n"
        source.write_text(replace(replace(base, "eval :", extra + "eval :"),
                                  "presApp :", rule + "presApp :"))
        plan.write_text(run(no, "--coverage", "pres", source))
        run(lean, "--coverage", plan)
        project(source, reject=arrow)

    # Untrusted schedules cannot read an unreturned variable, use an
    # undeclared level, pick the wrong index for a return or lose descent.
    schedule = project(examples / "stlc.no")
    first, second, third = [line for line in schedule.splitlines() if line.startswith("call ")]
    body, arg, result = [line.split()[-1] for line in schedule.splitlines()
                         if line.startswith("match ")]
    position = first.split()[1]
    for before, after in [
        (third, replace(third, arg, result)),
        (f"match {arg}", f"match v{position}"),
        (f"return {result}", f"return {arg}"),
        (first, replace(first, f"call {position}", "call 0")),
        (f"match {arg}", f"match {body}"),
        (second, " ".join(second.split()[:-2] + second.split()[-2:][::-1])),
        ("end\n", ""),
    ]:
        validate(replace(schedule, before, after), reject=True)

    # Numbering is lexical, independent of the kernel arena. Source
    # lookup is still restricted to the importing module's actual scope.
    source.write_text("noise : type. unused : noise.\n" + base)
    assert project(source) == schedule
    tree = (examples / "tree-fold.no").read_text().split("%query")[0]
    (root / "Tree.no").write_text(tree)
    source.write_text("%import Tree. %open Tree.")
    assert project(source, family="fold") == project(source, family="Tree::fold")
    (root / "Thin.no").write_text("%import Tree.")
    source.write_text("%import Thin.")
    run(no, "--schedule", "Tree::fold", source, reject=True)

print("Indexed schedules: binder coverage, dependent returns, lexical scope and descent")

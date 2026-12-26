"""Only source paths select literate input. Replay still reads ordinary certificates."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("Usage: literate.py NO NO_CHECK")
no, check = (Path(arg).resolve() for arg in sys.argv[1:])


def run(*args, reject=False):
    p = subprocess.run(args, cwd=root, text=True, capture_output=True, timeout=15)
    assert p.returncode == (2 if reject else 0), (args, p)
    if reject:
        assert not p.stdout and p.stderr, p
        return p.stderr
    return p.stdout


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source, cert = root / "example.lno", root / "evidence.lno"

    # The query is indented exactly as far as the declaration. Dropping
    # '>' outright would instead make it part of the preceding body.
    source.write_text(r"""NO-COLUMNS-1 2 1 1 0 0 7 9 x

>pair : nat -> nat -> type = x y =>

The expression continues below.

\begin{code}
   lt x y
 %query pair X Y
\end{code}
""")
    assert run(no, "--air", "16", source) == "NO-NAT-1 16\nv\nv\nlt 0 1\n"

    # Public signature and implementation are both literate inputs.
    signature = root / "api.lno"
    signature.write_text("Public interface\n\n>%synth square : nat -> nat\n")
    source.write_text("Definition\n\\begin{code}\npublic square : nat -> nat = x => mul x x\n"
                      "\\end{code}\n")
    cert.write_text(run(no, "--publish", signature, source))
    assert run(check, "--verify-proof", cert, signature).startswith("verified ")
    for bad in ("Prose\n>%synth square : nat -> nat\n", ">%synth square : nat -> nat\nProse\n"):
        signature.write_text(bad)
        for tool in (no, check):
            problem = run(tool, "--verify-proof", cert, signature, reject=True)
            assert "line 2" in problem and "blank line" in problem, problem

    # From an ordinary entry through a literate module to another
    # ordinary file. A fresh replay must still consult the dependency.
    base, entry = root / "base.no", root / "main.no"
    base.write_text("elem : type\nx : elem\n")
    source.write_text("A module\n\n> %import base\n> ans : base::elem =\n\n"
                      "Its inhabitants\n\n>   base::x\n")
    entry.write_text("%import base\n%import example\n%open example\n%synth get : base::elem\n")
    cert.write_text(run(no, "--proof", entry))
    assert "example::ans" in cert.read_text()
    cert.write_text(run(check, "--compile-proof", cert, entry))
    for tool in (no, check):
        assert run(tool, "--verify-proof", cert, entry).startswith("verified ")
    duplicate = source.with_suffix(".no")
    duplicate.write_text("ans : nat")
    assert "ambiguous" in run(no, entry, reject=True)
    assert "ambiguous" in run(check, "--verify-proof", cert, entry, reject=True)
    duplicate.unlink()

    # The proposed term is checked in the signature's import scope.
    signature.write_text("Public signature\n\n>%import base\n>%open base\n")
    proposal = root / "offer.no"
    proposal.write_text("%rule witness : propose elem x\n%query propose _ _\n")
    assert run(no, "--certify", signature, proposal) == "%check x : elem\n"

    base.write_text("elem : type\nx : nat\n")
    for tool in (no, check):
        run(tool, "--verify-proof", cert, entry, reject=True)

    # The literate provider contributes only a dictionary. No open
    # is needed, and its private carrier alias is not a client name.
    base.write_text("color : type\nred : color\nblue : color\n"
                    "%class action a where\n  start : a\n  step : a -o a\n")
    helper = root / "tones.no"
    helper.write_text("%import base\nhue : type = base::color\nfirst : hue = base::red\n")
    source.write_text("Palette\n\n> %import base\n> %import tones\n"
                      "> %instance base::action tones::hue where\n"
                      ">   start = tones::first\n>   step x = x\n")
    direct = "%import example\n%import base\n"
    goal = "%synth pick : base::color\n"
    entry.write_text(direct + goal)
    cert.write_text("pick = base::step base::red\n")
    graph = run(check, "--compile-proof", cert, entry)
    entry.write_text("%import base\n%open base\n%import example\n" + goal)
    cert.write_text("pick = step red\n")
    assert run(check, "--compile-proof", cert, entry) == graph
    (root / "names.no").write_text("step : nat\n")
    entry.write_text(direct + "%import names\n%open base\n%open names\n" + goal)
    assert "ambiguous open name step" in run(check, "--verify-proof", cert, entry, reject=True)
    entry.write_text(direct + "%open example\n" + goal)
    cert.write_text("pick = tones::first\n")
    run(check, "--verify-proof", cert, entry, reject=True)
    cert.write_text(graph)
    run(check, "--verify-proof", cert, entry)
    helper.write_text(helper.read_text().replace("base::red", "base::blue"))
    for tool in (no, check):
        run(tool, "--verify-proof", cert, entry, reject=True)
    # A second provider cannot shadow the first, even via an alias.
    (root / "other.no").write_text("%import base\n%instance base::action base::color where\n"
                                   "  start = base::red\n  step x = x\n")
    entry.write_text(direct + "%import other\n" + goal)
    assert "duplicate instance" in run(check, "--verify-proof", cert, entry, reject=True)

    # Raw clues also keep their data format regardless of the suffix.
    source.write_text("0" * 81)
    cert.write_text(run(no, "--unique", source))
    assert run(no, "--verify-unique", cert, source) == "verified rival\n"

print("Literate source layout, publication, imports and replay passed")

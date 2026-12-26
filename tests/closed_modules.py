"""Replay Rust LF graphs against an independently resolved sibling tree."""
from pathlib import Path
import subprocess
import sys
import tempfile


if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("Usage: closed_modules.py NO_CHECK NO_LEAN")
rust, lean = (Path(arg).resolve() for arg in sys.argv[1:])


def run(tool, *args, reject=False):
    p = subprocess.run([tool, *args], cwd=root, stdin=subprocess.DEVNULL,
                       env={"PATH": "", "HOME": str(root)}, timeout=10,
                       text=True, capture_output=True)
    status = (1 if tool == lean else 2) if reject else 0
    assert p.returncode == status, p
    if reject:
        assert not p.stdout and p.stderr, p
        return p.stderr
    assert not p.stderr, p
    return p.stdout


def replay(dag, reject=False):
    graph.write_text(dag)
    checked = run(rust, "--verify-proof", graph, entry, reject=reject)
    closed = run(lean, "--verify-closed", entry, graph, reject=reject)
    if not reject:
        assert checked.startswith("verified 1 LF obligation"), checked
        assert closed == "accept closed LF graph\n", closed


def emit_graph(body):
    proof.write_text("use = " + body + "\n")
    dag = run(rust, "--compile-proof", proof, entry)
    proof.unlink()
    assert dag.startswith("NO-LF-1\n"), dag
    return dag


def compile_graph(body):
    dag = emit_graph(body)
    replay(dag)
    return dag


def bird(text):
    return "Notes 🦀\n%import absent\n\n" + "".join("> " + line for line in text.splitlines(True))


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    directory = root / "two flags"
    directory.mkdir()
    proof, graph = root / "proof", root / "graph.lno"
    flags, secret, bridge, entry = (directory / name for name in
                                    ("flags.no", "secret.lno", "bridge.no", "main.no"))
    flags.write_text("%data flag : type where\n  high : flag\n  low : flag\n")
    original = "%import flags\n%open flags\nchosen : flag = high\n"
    indirect = "%import flags\n%import secret\n%open flags\n%open secret\nrelay : flag = chosen\n"
    imports = "%import flags\n%import bridge\n%open flags\n"
    goal = "%synth use : flag\n"
    secret.write_text(bird(original))
    bridge.write_text(indirect)
    entry.write_text(imports + goal)

    # The diamond reaches flags only once. A private definition must
    # be present on its original edge even when its type stays the same.
    high = compile_graph("bridge::relay")
    assert "\ndef secret::chosen " in high and "\ndef bridge::relay " in high
    secret.write_text(bird(original.replace("= high", "= low")))
    replay(high, reject=True)
    low = compile_graph("bridge::relay")
    assert low != high
    secret.write_text(bird(original))
    replay(low, reject=True)

    # Omitted definitions before, between and after the two live ones
    # form their own chain across the same diamond.
    keep = "keep : flag -o flag = x => x\n"
    spare = "spare : flag = keep low\n"
    library = original.replace("chosen :", keep + "chosen :") + spare
    secret.write_text(bird(library))
    bridge.write_text(indirect.replace("relay :", "saved : flag = spare\nrelay :"))
    entry.write_text(imports + "copy : flag = bridge::saved\n" + goal)
    assert compile_graph("bridge::relay") == high
    secret.write_text(bird(library.replace("keep low", "keep chosen")))
    replay(high)
    for bad in (library.replace("keep low", "keep 0"),
                library.replace("x => x", "x => low"),
                library.replace("keep low", "next") + "next : flag = low\n",
                library.replace("= high", "= low")):
        secret.write_text(bird(bad))
        replay(high, reject=True)
    secret.write_text(bird(library))
    entry.write_text(imports + "copy : flag = secret::spare\n" + goal)
    replay(high, reject=True)
    entry.write_text(imports + goal)
    bridge.write_text(indirect)

    # Rust allows postulates. Closed replay rejects even an unused one.
    # A reachable postulate's graph cannot stand in for a definition.
    secret.write_text(bird(original + "assumed : flag\n"))
    graph.write_text(high)
    run(rust, "--verify-proof", graph, entry)
    run(lean, "--verify-closed", entry, graph, reject=True)
    secret.write_text(bird(library.replace(" = high", "")))
    opaque = emit_graph("bridge::relay")
    graph.write_text(opaque)
    run(rust, "--verify-proof", graph, entry)
    secret.write_text(bird(library))
    replay(opaque, reject=True)
    secret.write_text(bird(original))

    # With no imports and no reached definitions the same checks apply.
    standalone = flags.read_text() + keep + spare + goal
    entry.write_text(standalone)
    direct = compile_graph("high")
    assert "\ndef " not in direct
    entry.write_text(standalone.replace("x => x", "x => low"))
    replay(direct, reject=True)
    entry.write_text(imports + goal)

    # A sibling in the process directory cannot repair a missing import.
    secret.rename(root / secret.name)
    replay(high, reject=True)
    secret.mkdir()
    replay(high, reject=True)
    secret.rmdir()
    (root / secret.name).rename(secret)
    alternate = secret.with_suffix(".no")
    alternate.write_text(original)
    replay(high, reject=True)
    alternate.write_bytes(b"\xff")
    assert "ambiguous" in run(lean, "--verify-closed", entry, graph, reject=True)
    alternate.unlink()
    for cycle in ("bridge", "main"):
        secret.write_text(bird(f"%import {cycle}\n" + original))
        replay(high, reject=True)
    secret.write_text(bird(original))

    # Count bytes before unlit, and a shared sibling only once.
    room = 262144 - sum(p.stat().st_size for p in (entry, flags, secret, bridge))
    secret.write_text("x" * room + bird(original))
    replay(high)
    secret.write_text("x" * (room + 1) + bird(original))
    run(rust, "--verify-proof", graph, entry)
    run(lean, "--verify-closed", entry, graph, reject=True)
    secret.write_text(bird(original))

    # Both modules export high. Only opening both creates a collision.
    (directory / "other.no").write_text("%data tone : type where\n  high : tone\n")
    entry.write_text("%import other\n" + imports + goal)
    replay(high)
    entry.write_text("%import other\n" + imports + "%open other\n" + goal)
    replay(high, reject=True)
    entry.write_text(imports + "copy : flag = bridge::relay\n" + goal)
    compile_graph("copy")
    entry.write_text(imports + goal)

    for invalid in (indirect.replace("%open secret\n", ""),
                    indirect.replace("%open flags", "%open flags\n%open flags"),
                    "%import secret\nrelay : flags::flag = secret::chosen\n"):
        bridge.write_text(invalid)
        replay(high, reject=True)

    bridge.write_text("%import secret\n%import flags\nrelay : flags::flag = secret::chosen\n")
    entry.unlink()
    entry = entry.with_suffix(".lno")
    entry.write_text(bird("%import bridge\n%open bridge\n%import flags\n%synth use : flags::flag\n"))
    assert compile_graph("relay") == high

    # Keep both def rows reachable. Only the direct caller edge to
    # secret::chosen loses permission when the import disappears.
    pair = "%synth use : flag & flag\n"
    visible = imports + "%import secret\n"
    entry.write_text(bird(visible + pair))
    exposed = compile_graph("<bridge::relay, secret::chosen>")
    entry.write_text(bird(imports + pair))
    replay(exposed, reject=True)
    compile_graph("<bridge::relay, bridge::relay>")

    # Erasure does not make a private type available to the caller.
    secret.write_text(bird("%import flags\n%open flags\n%data mark : type where\n"
                           "  on : mark\nchosen : flag = high\n"))
    bridge.write_text(indirect.replace("relay : flag = chosen", "relay : 0 a : type. flag = a => chosen"))
    entry.write_text(bird(visible + goal))
    erased = compile_graph("bridge::relay secret::mark")
    entry.write_text(bird(imports + goal))
    replay(erased, reject=True)
    compile_graph("bridge::relay flag")

    # A capitalized module qualifier in a constructor names a global.
    # Check resolution even when the graph omits that constructor.
    flags.rename(directory / "Flags.no")
    lamp = "%import Flags\n%data lamp : type where\n  lit : Flags::flag -o lamp\n"
    entry.write_text(bird(lamp + "chosen : lamp = lit Flags::high\n%synth use : lamp\n"))
    compile_graph("chosen")
    use = "chosen : Flags::flag = Flags::high\n%synth use : Flags::flag\n"
    entry.write_text(bird(lamp + use))
    unused = compile_graph("chosen")
    assert "const lit " not in unused
    for unknown in ("Unknown::flag", "Flags::missing"):
        entry.write_text(bird(lamp.replace("Flags::flag", unknown) + use))
        replay(unused, reject=True)

print("Closed sibling modules passed source replay, private dependency and scope checks")

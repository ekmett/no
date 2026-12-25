"""Compare generated eliminator signatures with the constructor telescope law."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("Usage: python3 tests/eliminators.py NO NO_CHECK (without -O)")
tools = [Path(s).resolve() for s in sys.argv[1:]]
repo = Path(__file__).resolve().parents[1]
formal = repo / "formal"


def run(tool, *args, error=None):
    p = subprocess.run([tool, *args], cwd=root, text=True, timeout=10, capture_output=True)
    if error is None:
        assert p.returncode == 0, (args, p.stderr)
    else:
        assert p.returncode == 2 and not p.stdout and p.stderr, (args, p)
        if isinstance(error, str):
            assert error in p.stderr, (args, p)
    return p.stdout


def bundle(source, family, arguments):
    # Retain all three constants in one canonical dependency closure.
    # The erased observer infers their product type, including the handlers.
    src.write_text(source)
    run(tools[0], src)
    src.write_text(source + "\nhold : {0 a : type} -> pi (0 x : a). nat. %synth use : nat.")
    case = family + "_case {nat}" + "".join(" {" + a + "}" for a in arguments)
    proof.write_text(f"use = hold <{case},<{family}_caseDep,{family}_ind>>.")
    data = run(tools[0], "--compile-proof", proof, src)
    assert data.startswith("NO-LF-1\n")
    assert run(tools[1], "--compile-proof", proof, src) == data
    proof.write_text(data)
    for tool in tools:
        run(tool, "--verify-proof", proof, src)
    graphs.append((family, data, True))
    return data


def reject(family, text):
    proof.write_text(text)
    for tool in tools:
        run(tool, "--verify-proof", proof, src, error=True)
    graphs.append((family, text, False))


def corrupt(data, family, ctor):
    rows = [line.split() for line in data.splitlines()[1:]]
    find = lambda name: next(row for row in rows if row[:2] == ["const", name])
    node = lambda i: rows[int(i)]

    def change(row, i, value):
        old = row[i]
        assert old != value and value is not None, row
        row[i] = value
        text = "NO-LF-1\n" + "".join(" ".join(line) + "\n" for line in rows)
        row[i] = old
        reject(family, text)

    ind = find(family + "_ind")
    change(ind, -1, "1")  # evaluator arity
    p = node(ind[2])
    change(p, 1, "w")     # motive exposed at runtime
    change(p, 2, find(family)[2])  # missing subject in the motive
    subj = p
    for _ in range(int(ind[-1])):
        subj = node(subj[3])
    change(subj, 1, "w")
    handlers = node(subj[3])
    change(handlers, 1, "1")
    change(handlers, 3, "0")  # return the sort itself
    # In the last arm, follow the constructor binders to the first IH.
    arm = node(node(handlers[2])[2])
    field = node(find(ctor)[2])
    while field[0] in ("implicit", "arrow", "pi"):
        field, arm = node(field[3]), node(arm[3])
    assert arm[0] == "arrow"
    change(arm, 1, "1" if arm[1] != "1" else "w")
    child = node(arm[2])
    assert child[0] == "app"
    change(child, 2, child[1])  # child replaced by the partial motive
    arg = node(child[1])
    change(arg, 2, child[2])   # index replaced by the child
    change(node(child[2]), 1, "500")  # de Bruijn escape


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    src, proof = root / "input.no", root / "claim.proof"
    graphs = []
    stock = (repo / "examples/data.no").read_text()
    for name in ["bit", "expr"]:
        bundle(stock, name, [])
    vec = bundle(stock, "vec", ["0", "nat"])
    corrupt(vec, "vec", "cons")
    # A change to the shared field also changes every corresponding arm.
    # Signature equality alone would accept the negative occurrence.
    one = bundle("mask : type. %data one : type where single : (mask -o nat) -o one. %end.",
                 "one", [])
    lines = one.splitlines()[1:]
    mask, family = (lines.index(f"const {name} 0") for name in ["mask", "one"])
    field = next(line for line in lines if line.startswith(f"arrow 1 {mask} "))
    reject("one", one.replace(field, field.replace(f" {mask} ", f" {family} ")))
    reject("one", one.replace(lines[mask], "var 50"))
    reject("one", one.replace(lines[mask], f"def mask 0 {family}"))
    # Weakening under a product shifts a and leaves the local r in place.
    bundle("""%data cont : type -> type where
                step : pi (0 a : type). cont (pi (0 r : type). (a -o r) -o r) -o cont a.
              %end.""", "cont", ["nat"])
    # Indices depend on earlier indices. Child indices see unequal prefixes
    # of a mixed-grade telescope, including an unrelated transparent alias.
    branch = """pi (0 a : type) (w x : a) (w n : nat) (0 ghost : forest a x n)
              (1 left : forest a x (add n 1)) (w m : nat) (w seen : hop m)
              (w right : forest a x (add n m)). forest a x (add m n)"""
    tree = f"""
        hop : nat -> type = n => lt n 10.
        %data forest : pi (0 a : type). a -> nat -> type where
          tip : pi (0 a : type) (w x : a). forest a x 0.
          branch : {branch}.
        %end.
        grow : pi (0 a : type) (w x : a) (w n : nat). forest a x n -o forest a x n =
          a x n t => forest_ind (b y j r => forest b y j) t
            <tip, b y i z l j h r ghost left right => branch b y i ghost left j h right>.
        %norm (a x n ghost left m seen right =>
          grow a x (add m n) (branch a x n ghost left m seen right)) : {branch}.
    """
    forest = bundle(tree, "forest", ["nat", "0", "0"])
    corrupt(forest, "forest", "branch")
    # A direct recursive input is unavailable for the live argument.
    src.write_text(tree.replace("branch b y i ghost left", "branch b y i ghost l"))
    run(tools[0], src, error="erased variable")
    # The positivity pass must see an occurrence inferred in an implicit
    # position and one inside an index, in both source and replay.
    for bad in [
        "tag : {0 a : type} -> a -> type. %data d : type where c : d. roll : tag c -o d. %end.",
        "%data d : type -> type where roll : d (not (d nat)) -o d nat. %end.",
        "%data d : type -> type where roll : d (d nat). %end.",
        "wrap : type -> type = x => x. %data d : type where roll : wrap d -o d. %end.",
    ]:
        src.write_text(bad + " %synth use : nat.")
        proof.write_text("use = 0.")
        reason = "recursive occurrence must be a direct constructor field"
        run(tools[0], src, error=reason)
        for tool in tools:
            run(tool, "--verify-proof", proof, src, error=reason)
    subprocess.run(["lake", "--wfail", "build", "CoreText", "EliminatorScope"],
                   cwd=formal, check=True, stdout=subprocess.DEVNULL)
    cases = "".join(f"{name}\n{text}\n" for name, text, _ in graphs)
    results = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "EliminatorCases.lean"],
        cwd=formal, text=True, input=cases).splitlines()
    assert len(results) == len(graphs), results
    for result, (name, text, ok) in zip(results, graphs):
        assert result == ("accept" if ok else "reject"), (name, ok, result, text)
    print(f"Generated eliminators: {results.count('accept')} families, "
          f"{results.count('reject')} changed signatures and 4 positivity rejections")

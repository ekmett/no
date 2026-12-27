"""The Lean checker gets only the exported syntax, never an LF verdict."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

no, lean = (Path(arg).resolve() for arg in sys.argv[1:])
examples = Path(__file__).resolve().parents[1]/"examples"
accepted = rejected = 0


def core(text, good):
    global accepted, rejected
    graph.write_text(text)
    p = subprocess.run([lean,"--core",graph],capture_output=True,text=True,timeout=10)
    assert p.returncode == (0 if good else 1), (text,p)
    if good:
        assert p.stdout == "accept core\n"
        accepted += 1
    else:
        assert not p.stdout
        rejected += 1


def export(name, path, supported=True):
    text = subprocess.check_output([no,"--core",name,path],text=True,timeout=10)
    assert text.startswith("NO-CORE-1\n") and text.endswith("\n")
    core(text,supported)
    return text


def mutate(text, original, change):
    assert original in text
    core(text.replace(original,change,1),False)


def chu(text, *, accept=False):
    graph.write_text(text)
    p = subprocess.run([lean, "--chu", graph], capture_output=True, text=True, timeout=10)
    assert p.returncode == (0 if accept else 1), p
    if accept:
        assert p.stdout and not p.stderr
    else:
        assert p.stderr and not p.stdout
    return p.stderr


def closed_chain(folder):
    source, proof, graph = (folder / name for name in ("chain.no", "proof", "graph.lno"))
    chain = """%data flag : type where
  high : flag
  low : flag
first : flag = high
relay : flag = first
%synth use : flag
"""

    def emit(code, body):
        source.write_text(code)
        proof.write_text("use = " + body + "\n")
        return subprocess.check_output([no, "--compile-proof", proof, source], timeout=10)

    graph.write_bytes(emit(chain, "relay"))

    def verify(path, good):
        result = subprocess.run([lean, "--verify-closed", path, graph],
                                text=True, capture_output=True, timeout=10)
        assert result.returncode == (0 if good else 1), result
        assert result.stdout == ("accept closed LF graph\n" if good else ""), result

    verify(source, True)
    article = source.with_suffix(".lno")
    article.write_text("Two definitions\n\n" + "".join(">" + line for line in chain.splitlines(True)))
    verify(article, True)
    # Both choices have the declared type. Only one matches the graph.
    source.write_text(chain.replace("= high", "= low"))
    verify(source, False)
    # An unused object assumption is absent from the dependency graph.
    source.write_text(chain.replace("first :", "unused : flag\nfirst :"))
    verify(source, False)

    # A reached definition commits to its written index expression.
    # An omitted one still has to check against the earlier declarations.
    indexed = """%data packet : nat -> type where
  seal : packet 14
carry : {0 i : nat} -> packet i -o packet i = i seal => seal
transfer : packet 14 = carry {mul 2 7} seal
spare : packet 14 = carry {add 6 8} seal
copy : nat -o nat = add => add
%synth use : packet 14 & nat
"""

    body = "<transfer, copy 7>"
    original = emit(indexed, body)
    assert b"def transfer " in original and b"def spare " not in original
    graph.write_bytes(original)
    verify(source, True)
    # The local argument called add shadows the arithmetic primitive.
    for old, new in [("add => add", "x => x"), ("add 6 8", "mul 2 7")]:
        assert emit(indexed.replace(old, new), body) == original
        verify(source, True)
    source.write_text(indexed.replace("add 6 8", "add 7 8"))
    verify(source, False)
    changed = emit(indexed.replace("mul 2 7", "add 6 8"), body)
    assert changed != original
    verify(source, False)
    graph.write_bytes(changed)
    verify(source, True)

    # Both spellings of the empty type admit a relative proof from
    # an assumption. Neither can justify a closed inhabitant.
    def relative_only(text, term):
        dag = emit(text, term)
        graph.write_bytes(dag)
        subprocess.run([lean, "--verify-relative", source, graph], check=True,
                       capture_output=True, timeout=10)
        verify(source, False)
        return dag

    for empty in ["void", "(0 a : type) -> a"]:
        relative_only(f"ghost : {empty}\n%synth use : {empty}\n", "ghost")

    # An implicit empty assumption can be absent from the graph and
    # still prevent the signature from qualifying as closed.
    literal = "%synth use : nat\n"
    good = emit(literal, "7")
    graph.write_bytes(good)
    verify(source, True)
    omitted = relative_only("ghost : {0 a : type} -> a\n" + literal, "7")
    assert omitted == good

    # One bind supplies the caller. Both later equalities must follow
    # from that same definition under the written local telescopes.
    ticket = examples / "ticket.lno"
    graph.write_bytes(subprocess.check_output([no, "--proof-graph", ticket], timeout=10))
    verify(ticket, True)
    article.write_text(ticket.read_text().replace("refl (refund trip) (snd d t)",
                                                  "refl (refund trip) (fst d t)"))
    verify(article, False)

    # The two services have the same type. Only the first meets choose,
    # even though the graph and footprint suffice for either at the goal.
    request = """%use foundation
a : type
option : type = (a -o a) & (a -o a)
%synth use : option -o a -o a
"""
    law = """choose : 0 s : option, 0 x : a. eq a (use s x) (fst s x) =
  g t => refl a (fst g t)
"""
    for projection in ("fst", "snd"):
        graph.write_bytes(emit(request, f"p y => {projection} p y"))
        source.write_text(request + law)
        good = projection == "fst"
        result = subprocess.run([no, "--verify-proof", graph, source],
                                capture_output=True, timeout=10)
        assert result.returncode == (0 if good else 2), result
        verify(source, good)

    # The caller can itself use projection reduction. Compare the type
    # body and the original binder tags even when the caller is unchanged.
    graph.write_bytes(emit(request + law, "p y => fst <fst p, snd p> y"))
    verify(source, True)
    for bad in [request.replace("(a -o a)", "((1 b : a) -> a)") + law,
                request.replace("%synth", "bad : nat -> type\nbad a = a\n%synth") + law,
                request + law.replace("g t => refl a (fst g t)", "g a => refl a (fst g a)"),
                request + law + "postulate : a\n"]:
        source.write_text(bad)
        verify(source, False)

    # The requested relation changes while the caller and linear uses
    # stay fixed. Either projection can be the argument of refl.
    pair = """%use foundation
a : type
b : type
%synth use : 1 f : a -o a -o b, 1 x y : a. b & b
"""
    for first in ("x y", "y x"):
        for second in ("x y", "y x"):
            graph.write_bytes(emit(pair, f"f x y => <f {first}, f {second}>"))
            lhs = "(fst (use f x y))"
            for args in ("x y", "y x"):
                rhs = f"(snd (use f {args}))"
                same = (first == second) == (args == "x y")
                for witness in (lhs, rhs):
                    source.write_text(pair + f"""agree : 0 f : a -o a -o b, 0 x y : a.
  eq b {lhs} {rhs} = f x y => refl b {witness}
""")
                    checked = subprocess.run([no, "--verify-proof", graph, source],
                                             capture_output=True, timeout=10)
                    assert checked.returncode == (0 if same else 2), checked
                    verify(source, same)

    # The caller and both projected calls fit separately. Unfolding
    # under the application spine would exceed the replay depth limit.
    # Reversing the arguments compensates for the second branch's order.
    names = [f"x{i}" for i in range(100)]
    args = " ".join(names)
    reverse = " ".join(reversed(names))
    reader = "a -o " * len(names) + "b"
    wide = f"""%use foundation
a : type
b : type
%synth use : 1 f : {reader}, 1 {args} : a. b & b
"""
    graph.write_bytes(emit(wide, f"f {args} => <f {args}, f {reverse}>"))
    lhs = f"(fst (use f {args}))"
    rhs = f"(snd (use f {reverse}))"
    # Keep the graph and both sides fixed. Switching the witness to the
    # other projection without reversing its operands changes the result.
    for witness, good in [(lhs, True), (f"(snd (use f {args}))", False)]:
        source.write_text(wide + f"""agree : 0 f : {reader}, 0 {args} : a.
  eq b {lhs} {rhs} = f {args} => refl b {witness}
""")
        checked = subprocess.run([no, "--verify-proof", graph, source],
                                 capture_output=True, timeout=10)
        assert checked.returncode == (0 if good else 2), checked
        verify(source, good)

    # All three expressions reduce independently under the binders.
    nested = """%use foundation
a : type
%synth use : a -o a
same : 0 x y : a. eq a (use x) x = x y => refl a (use (use x))
"""
    graph.write_bytes(emit(nested, "u => u"))
    verify(source, True)
    source.write_text(nested.replace("use (use x)", "use (use y)"))
    verify(source, False)


with tempfile.TemporaryDirectory() as tmp:
    closed_chain(Path(tmp))
    graph = Path(tmp)/"claim.core"
    source = Path(tmp)/"term.no"
    stock = {}
    for example,names in [
        ("units",["unit","absurd","contradict","toTop","runBot","pass","keep","through"]),
        ("modal",["identity","compose","inv","iso_id","iso_compose","challenge",
                  "collapse","contra","swap_with","swap_par","parL","parR","iso_prop"]),
        ("modalities",["exchange","swap","unswap","swap_refute","unswap_refute","round_trip","take_arrow","take_lol","take_iso"]),
        ("isomorphism",["par_as_lol","lol_as_par","select_again","project_dual",
                         "project_again","project_offer","one_sided","lossy","supply","run_both","directions"]),
        ("adjunction",["curry","uncurry","tensorCuts","homCuts","applyUnit","through"]),
        ("apply",["apply"]),("exchange",["exchange"]),("swap",["swap"]),
        ("evidence",["merge","reject","apart","exclude"]),("tensor",["exchange"])]:
        for name in names:
            stock[name] = export(name,examples/(example+".no"))
    # A well-typed pair need not give the same cut in both directions.
    # Evaluate each reported disagreement independently in the LF kernel.
    (Path(tmp) / "modal.no").write_text((examples / "modal.no").read_text())
    offers = (examples / "adjunction.no").read_text() + """
oneCorner : parBy reader nat reader nat =
  <y x => mul 0 (mul x y), x y => mul x y>
curved : (nat -> nat -> nat) & (nat -> nat -> nat) =
  <y x => mul (mul x x) y, x y => mul x y>
"""
    source.write_text(offers)

    def offer(name):
        return subprocess.check_output([no, "--core", name, source], text=True, timeout=10)

    for name in ("sum", "mixed"):
        chu(offer(name), accept=True)
    for name in ("fault", "oneCorner"):
        result = chu(offer(name))
        witness = re.search(r"at \((\d+), (\d+)\), left (\d+), right (\d+)", result)
        assert witness, result
        x, y, left, right = witness.groups()
        assert left != right
        source.write_text(offers + f"""
%norm eval {x} (fst {name} {y}) : nat
%norm eval {y} (snd {name} {x}) : nat
""")
        output = subprocess.check_output([no, source], text=True, timeout=10)
        assert output.splitlines()[-2:] == [f"ok %norm = {left}", f"ok %norm = {right}"]
    # x*x*y and x*y agree on all four corners. The unrestricted input
    # type and the forged linear type must both fail before comparison.
    curved = offer("curved")
    assert "pi w " in curved
    for invalid in [curved, curved.replace("pi w ", "pi 1 "), stock["tensorCuts"]]:
        assert "unsupported" in chu(invalid)
    # The open expressions of mixed agree pointwise, though LF conversion
    # alone cannot commute operations at neutral inputs.
    source.write_text(offers + """
byConversion : fieldsAgree nat reader nat reader nat eval eval mixed =
  x y => refl nat (add (mul (add x 2) (add y 5)) 7)
""")
    failed = subprocess.run([no, source], text=True, capture_output=True, timeout=10)
    assert failed.returncode == 2 and "type mismatch" in failed.stderr
    print("Chu reader offers: semantic agreement, evaluated counterexamples and grade checks")

    # The explicit checker sees the projection, not the %apply declaration.
    source.write_text("offer : type = nat & (nat -o nat)\n%apply offer = snd\n"
                      "use : offer -o nat = i => i 7")
    chosen = export("use",source)
    mutate(chosen, "snd ", "fst ")
    # Pass an offer to an arrow consumer with no application at that site.
    # The projected argument must also be present in the evidence graph.
    source.write_text("offer : type = nat & (nat -o nat)\n%apply offer = snd\n"
                      "go : (nat -o nat) -o nat = f => f 5\nuse : offer -o nat = i => go i")
    passed = export("use",source)
    assert passed.count("snd ")==1
    mutate(passed, "snd ", "fst ")
    export("par_chu",examples/"isomorphism.no",False) # dependent equality
    mutate(stock["unit"],"pi 1 ","pi 0 ")
    mutate(stock["unit"],"lam 5","lam 99")
    mutate(stock["unit"],"lam 5","lam 6")
    mutate(stock["unit"],"pi 0 ","pi 1 ")
    mutate(stock["absurd"],"app 6 7","app 6 0")  # type : type
    mutate(stock["absurd"],"var 1\napp","var 0\napp")
    mutate(stock["contradict"],"cut 21 22","cut 21 21")
    mutate(stock["apply"],"atom beta","atom alpha")
    mutate(stock["apply"],"app 5 6","app 6 5")
    mutate(stock["apart"],"counter 7 8","counter 8 7")
    mutate(stock["merge"],"cases 6 8 10","cases 6 8 9")
    core(stock["apply"]+stock["apply"],False)
    # Use a shared raw node beneath two scopes. The live reads are
    # independent even when both point at the same syntax node.
    source.write_text("both : nat -o nat & nat = x => <x,x>")
    export("both",source)
    core("NO-CORE-1\nnat\nwith 0 0\npi 1 0 1\nvar 0\npair 3 3\nlam 4\ncheck 2 5\n",True)
    core("NO-CORE-1\nnat\nwith 0 0\npi 1 0 1\nvar 0\nnum 1\npair 3 4\nlam 5\ncheck 2 6\n",False)
    source.write_text("drop : nat -> nat = x => 0\nonce : nat -> nat = x => x")
    mutate(export("drop",source),"pi w ","pi 1 ")
    mutate(export("once",source),"pi w ","pi 0 ")
    source.write_text("hidden : not ((0 a : type) -> not nat) = counter nat 7\n"
                      "get : nat = unpack hidden (a n => n)")
    export("hidden",source)
    export("get",source)
    source.write_text("fine : lt 1 2 & ne 3 4 = decide")
    mutate(export("fine",source),"num 2","num 1")
    source.write_text("id : (0 a : type) -> a -o a = a x => x\n"
                      "under : (1 x : nat, 0 a : type) -> nat = x a => id nat x")
    export("under",source)
    # Connect the exact checked syntax to the postfix body. A second
    # inhabitant of precisely the same type must not pass this link.
    plan = Path(tmp)/"term.air"
    code = Path(tmp)/"body"
    assignment = Path(tmp)/"witness"
    def link(text, ir, ins, good):
        graph.write_text(text)
        plan.write_text(ir)
        code.write_text(ins)
        proc = subprocess.run([lean,"--link-term",graph,plan,code],text=True,
                              capture_output=True,timeout=10)
        assert proc.returncode == (0 if good else 1),(proc,ir,ins)
        assert proc.stdout == ("accept linked term\n" if good else ""),proc
    for which in ["apply","swap","exchange","tuple"]:
        if which == "tuple":
            # Table positions include arrow nodes between sort declarations.
            source.write_text("alpha : type\nbeta : type\ngamma : type\n"
                              "%synth tuple : (alpha -o beta) -> alpha -> gamma -> beta & gamma")
        else:
            source.write_text((examples/(which+".no")).read_text())
        original = export(which,source)
        ir = subprocess.check_output([no,"--term-air",source],text=True)
        text = subprocess.check_output([no,"--proof",source],text=True)
        assignment.write_text(text)
        body = subprocess.check_output([no,"--term-witness",assignment,source],text=True)
        link(original,ir,body,True)
        link(original,ir,body+"push 1\n",False)
        link(original,ir.replace("sort alpha","sort Fresh"),body,False)
        link(original.replace("atom alpha","atom Fresh"),ir,body,False)
        if which=="exchange":
            other = "exchange = f x y => f x y"
            assignment.write_text(other)
            alternative = subprocess.check_output([no,"--term-witness",assignment,source],text=True)
            assert body!=alternative
            code.write_text(alternative)
            assert subprocess.check_output([lean,plan,code],text=True)=="accept term\n"
            link(original,ir,alternative,False)
            source.write_text(source.read_text().replace("%synth ","").replace(
                ". beta\n",". beta = f x y => f x y\n"))
            second = export(which,source)
            link(second,ir,alternative,True)
            link(second,ir,body,False)
    print("Term link: both layouts, interleaved sort IDs and distinct inhabitants checked")

    # Natural-dependent predicates do not belong to this unindexed reader.
    export("large",examples/"evidence.no",False)
    source.write_text("assumed : void\nbad : void = assumed")
    p = subprocess.run([no,"--core","bad",source],capture_output=True,text=True,timeout=10)
    assert p.returncode == 2 and "unsupported core constant" in p.stderr and not p.stdout,p

print(f"Explicit core: {accepted} graph checks, {rejected} rejections and opaque assumption rejected")

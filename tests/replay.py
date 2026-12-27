"""Treat the proof file as untrusted. The verifier supplies the source file.

Run with NO [NO_CHECK]. Only NO produces examples. If given, the standalone
checker must agree on every replay and reject attempts to ask it for proofs.
"""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) not in (2, 3):
    raise SystemExit("Usage: python3 tests/replay.py NO [NO_CHECK] (without -O)")
binary = Path(sys.argv[1]).resolve()
checker = Path(sys.argv[2]).resolve() if len(sys.argv) == 3 else None
examples = Path(__file__).resolve().parents[1] / "examples"
count = 0


def run(src, *opts, reject=False, tool=binary):
    global count
    count += 1
    claim.write_text(src)
    p = subprocess.run([tool, *opts, claim], cwd=claim.parent, text=True,
                       env={"HOME":str(claim.parent),"PATH":"/nonexistent"},
                       capture_output=True, timeout=20)
    assert p.returncode == (2 if reject else 0), (tool,opts,p.stdout[:160],p.stderr[:220])
    if reject:
        assert not p.stdout
        return p.stderr
    return p.stdout


def verify(src, text, *opts, reject=False):
    proof.write_text(text)
    args = ("--verify-proof", proof, *opts)
    reference = run(src, *args, reject=reject)
    if checker is None:
        return reference
    replay = run(src, *args, reject=reject, tool=checker)
    if not reject:
        assert replay == reference, (replay, reference)
    return replay


with tempfile.TemporaryDirectory() as d:
    claim, proof = Path(d)/"original.no", Path(d)/"evidence.txt"
    # A separate signature fixes the public bindings. The producer may
    # use tactics but must never publish a call site or run private goals.
    signature = Path(d) / "signature.no"
    square = "square : nat -> nat\npublic square x = mul x x\n"
    sig = "%synth square : nat -> nat\n"
    signature.write_text(sig)
    published = run(square, "--publish", signature)
    assert published.startswith("NO-LF-1\n") and "bind square " in published
    assert published == run("public square : nat -> nat = x => mul x x", "--publish", signature)
    assert published == run("public square : nat -> nat\nsquare x = mul x x", "--publish", signature)
    proof.write_text("square = z => mul z z")
    assert published == run(sig, "--compile-proof", proof)
    if checker:
        run(square, "--publish", signature, tool=checker, reject=True)
    run(square, "--publish", signature, "--proof", reject=True)
    run(square, "--publish", signature, "--steps", "0", reject=True)
    for bad in ("square : nat -> nat = x => mul x x", "public square : nat -> nat",
                "public square x = mul x x", "public " + square,
                "public square : nat -> nat = x => square x",
                "public square : nat -o nat = x => mul x x",
                "%synth square : void\n" + square):
        run(bad, "--publish", signature, reject=True)

    # Even a dependency below another public binding must be supplied
    # independently. Late failure leaves no prefix on stdout.
    dep = "private = 8675309\nhelper : nat -> nat = x => add private x\n"
    body = "public fourth : nat -> nat = x => helper (square x)\n"
    both = sig + "%synth fourth : nat -> nat\n"
    for missing in ("", "helper : nat -> nat\n", dep.replace("8675309", "111")):
        signature.write_text(missing + both)
        run(dep + square + body, "--publish", signature, reject=True)
    signature.write_text(dep + both)
    verified = run(dep + square + body, "--publish", signature)
    assert "verified 2" in verify(dep + both, verified)
    verify(both, verified, reject=True)

    # A real indexed tactic supplies a checked implementation alongside
    # the equations. Replay needs no entry, query, tactic log or answer.
    transpose = (examples / "transpose.no").read_text()
    entry = (square + "secret = square 8675309\n"
             "%synth unrelated : void\n"
             "public fourth : nat -> nat = x => square (square x)\n"
             "%query all lt (square 8675309) 0\n" +
             transpose.replace("%synth transpose", "public %synth transpose"))
    signature.write_text(both + transpose)
    graph = run(entry, "--publish", signature)
    assert graph == run(entry.replace("8675309", "123"), "--publish", signature)
    assert re.findall(r"^bind (\w+) ", graph, re.M) == ["square", "fourth", "transpose"]
    assert "const fold " in graph and "def square " in graph
    for hidden in ("8675309", "secret", "unrelated", "query ", "input ", "%synth", "trace "):
        assert hidden not in graph, hidden
    assert "verified 3" in verify(both + transpose, graph)
    verify(both + transpose, graph.replace("bind fourth ", "bind secret "), reject=True)
    verify(both.replace("->", "-o", 1) + transpose, graph, reject=True)

    # The marker is contextual. A binding named public can still have
    # an argument and an ordinary imported implementation remains usable.
    ordinary = "public : nat -> nat\npublic x = x\n%norm public 3 : nat\n"
    assert run(ordinary).endswith("ok %norm = 3\n")
    signature.write_text(sig)
    assert published == run(ordinary + square, "--publish", signature)
    library = Path(d) / "library.no"
    library.write_text(square)
    assert run("%import library\n%norm library::square 3 : nat").endswith("ok %norm = 9\n")
    run("%import library", "--publish", signature, reject=True)
    library.write_text("public %synth square : nat -> nat")
    run("%import library", reject=True)

    # Manual evidence for a solvable goal. Missing terms must never trigger
    # discovery, even when the source or an imported declaration requests it.
    apply = (examples / "apply.no").read_text()
    if checker:
        run(apply, tool=checker, reject=True)
        run(apply, "--proof", tool=checker, reject=True)
    # Every invocation selects exactly one operation, certificate and budget.
    # Reject a conflicting mode even if it would normally exit immediately.
    proof.write_text("apply = f x => f x")
    empty = Path(d)/"empty"
    empty.write_text("")
    for tool in (binary, checker) if checker else (binary,):
        run(apply, "--help", "--verify-proof", empty, tool=tool, reject=True)
        run(apply, "--verify-proof", empty, "--help", tool=tool, reject=True)
        run(apply, "--verify-proof", empty, "--verify-proof", proof, tool=tool, reject=True)
        run(apply, "--steps", "0", "--verify-proof", proof, "--steps", "1000000",
            tool=tool, reject=True)
        assert "verified 1" in run(apply, "--steps", "1000000", "--verify-proof", proof, tool=tool)
    verify(apply, "apply = f x => f x")
    verify(apply, "apply = f x => f x", "--steps", "0", reject=True)
    verify(apply, "", reject=True)
    verify(apply, "apply = f x => _", reject=True)
    # The fiber is constant, so a counter at 0 has the right type. Only
    # the open cut distinguishes it from the required counter at t 0.
    lookup = ("at : nat -> type = i => nat\ntable : type = (0 i : nat) -> at i\n"
              "lookup : (1 t : table) -> at (t 0) = t => t (t 0)\n"
              "wrong : (0 t : table) -> not nat -o not table = t n => counter 0 n\n"
              "%contra dual = lookup")
    verify(lookup, "dual = t n => counter (t 0) n")
    assert "cut equation" in verify(lookup, "dual = wrong", reject=True)
    assert "erased variable" in verify(
        lookup, "dual = t n => counter 0 (contradict (t 0) n)", reject=True)
    assert "natural domain" in verify(
        "%find invalid through 5 : not ((x : ()) -> lt 1 0)",
        "invalid = counter unit decide", reject=True)
    # A valid signed proof answers a widened query only when its argument
    # is the image of a natural. Repeated variables still bind one value.
    source = "%query lt (of_nat X) 3"
    verify(source, "%check decide : int_lt 1 3")
    verify(source, "%check decide : int_lt -1 3", reject=True)
    readings = "reading : int -> type\ncold : reading -1\n%query reading "
    verify(readings + "_", "%check cold : reading -1")
    verify(readings + "(of_nat X)", "%check cold : reading -1", reject=True)
    # The constructor needs a single decision for the whole formula.
    # Changing a leaf reverses its polarity at the same signed input.
    guard = ("p : int -> type\nstep : (0 i : int) -> "
             "not (lt i 3 & not (ne (int_add i 1) 0)) -> p i\n%query p 1")
    answer = run(guard, "--proof")
    verify(guard, answer)
    verify(guard.replace(") 0", ") 2"), answer, reject=True)
    both = "both : nat -> int -> type\nsame : both 1 1\nother : both 1 2\n"
    verify(both + "%query both X (of_nat X)", "%check same : both 1 1")
    verify(both + "%query both X (of_nat X)", "%check other : both 1 2", reject=True)
    verify(both + "%query both X X", "%check same : both 1 1", reject=True)
    # A single source value must justify both arguments, even when the
    # source variable has disappeared from the ground LF goal.
    shared="p : nat -> nat -> type\na : p 3 4\nb : p 3 9\n%query p (X+1) (X*X)"
    example="%check a : p 3 4\n%inputs 2"
    verify(shared,example)
    verify(shared,run(shared,"--proof"))
    verify(shared,run(shared,"--proof","--draw-answers"))
    for bad in (example.split("%inputs")[0],example.replace("%inputs 2","%inputs 3"),example+"\n%inputs 2",
                example.replace("%inputs 2","%inputs 2 2"),"%check b : p 3 9\n%inputs 2"):
        verify(shared,bad,reject=True)
    verify(shared.replace("X*X","X*3"),example,reject=True)
    verify(shared.replace("(X+1) (X*X)","X (X*X)"),example,reject=True)
    verify(shared.replace("(X+1) (X*X)","(_+1) (_+1)"),"%check a : p 3 4\n%inputs 2 3")
    verify(shared.replace("(X+1) (X*X)","(sub 5 2) 4"),"%check a : p 3 4",reject=True)
    # The same computation may supply both a natural and its widening.
    # Each field still has to match that result, even if both LF claims
    # are independently provable.
    pick = ("pick : nat -> int -> type = a b => lt a 2 & lt b 2 & not (lt b 0)\n"
            "%query pick (X+1) (add X 1)")
    same = "%check decide : pick 1 1\n%inputs 0"
    verify(pick, same)
    verify(pick, run(pick, "--proof"))
    for wrong in ("0 1", "1 0"):
        verify(pick, same.replace("1 1", wrong), reject=True)
    verify(pick, "%check decide : pick 0 0\n%inputs -1", reject=True)
    both_int = pick.replace("nat ->", "int ->").replace("(add X 1)", "(of_nat (add X 1))")
    verify(both_int, same)
    verify(both_int, "%check decide : pick 0 0\n%inputs -1", reject=True)
    natural = "p : nat -> type\na : p 0\n%query p (X+1)"
    signed = natural.replace("nat ->", "int ->")
    assert run(natural).strip() == "no_answer"
    negative = run(signed, "--proof")
    assert "%inputs -1" in negative.splitlines()
    verify(signed, negative)
    verify(natural, negative, reject=True)
    for expr in ("int_add X 1", "sub X 0", "int_mul X X", "X+(-0)", "of_nat (X+1)"):
        assert "requires nat" in run(natural.replace("X+1", expr), reject=True)
    for expr in ("of_nat (X+1)", "int_add (of_nat (X+1)) 0"):
        widened = signed.replace("X+1", expr)
        assert run(widened).strip() == "no_answer"
        verify(widened, negative, reject=True)
    # The same omitted type is a natural in one clause and an integer
    # in another. A negative preimage is available only in the latter.
    polymorphic = ("n : type = nat\np : {0 a : type} -> a -> type\n"
                   "bad : p {n} 0\ngood : p {int} 0\n%query p (X+1)")
    assert run(polymorphic).strip() == "p {int} 0"
    verify(polymorphic, run(polymorphic, "--proof"))
    nested = ("box : type\nwrap : {0 a : type} -> a -> box\np : box -> type\n"
              "bad : p (wrap {nat} 0)\ngood : p (wrap {int} 0)\n%query p (wrap (X+1))")
    assert run(nested).strip() == "p (wrap {int} 0)"
    verify(nested, run(nested, "--proof"))
    bounded = "p : nat -> type = n => lt n 4\n%query p (X+1)"
    verify(bounded, run(bounded, "--proof"))
    verify(bounded, run(bounded, "--proof", "--draw-answers"))
    # A shared input is constrained by every use, including through
    # a transparent domain and a wide, named arithmetic operand.
    big = 2**270
    shared = (f"d : type = nat\nw : nat = {big}\np : int -> d -> type\n"
              f"bad : p -{big} 0\ngood : p 0 {big}\n%query p (int_add X 0) (add w X)")
    assert run(shared).strip() == f"p 0 {big}"
    verify(shared, run(shared, "--proof"))
    # The source supplies typed constants. A positive int stays signed,
    # including under a nested operation and at zero.
    named="z : int = 0\np : int -> type\na : p 3\n%query p (z+3)"
    verify(named,run(named,"--proof"))
    verify(named.replace("= 0","= 1"),"%check a : p 3",reject=True)
    verify(named.replace("= 0",""),"%check a : p 3",reject=True)
    for arg in ("z+3","int_add 0 3","int_mul 1 3","3+(sub 4 4)","of_nat 3"):
        verify(named.replace("int ->","nat ->").replace("z+3",arg),"%check a : p 3",reject=True)
    verify(named.replace("int ->","nat ->").replace("z+3","0+3"),"%check a : p 3")
    # Typed nullary names and their values agree in either index position.
    # A pin, repeated coordinate, or computation may demand that value.
    for head,query in [("one","1"),("1","one"),("one","X+1")]:
        alias_source=f"one = 1\np : nat -> type\na : p {head}\n%query p ({query})"
        verify(alias_source,run(alias_source,"--proof"))
    for head in ("one 1","1 one","one uno","uno one"):
        alias_source=f"one = 1\nuno = add 0 1\np : nat -> nat -> type\na : p {head}\n%query p X X"
        verify(alias_source,run(alias_source,"--proof"))
    either="one = 1\np : nat -> int -> type\na : p one 1\n%query p X (of_nat X)"
    verify(either,run(either,"--proof"))
    run(either.replace("(of_nat X)","X"),"--proof",reject=True)
    verify("z : int = 0\np : nat -> type\na : p 0\n%query p z","%check a : p 0",reject=True)
    opaque="x : nat\ny : nat\np : nat -> type\na : p x\n%query p "
    verify(opaque+"x",run(opaque+"x","--proof"))
    assert run(opaque+"y").strip()=="no_answer"
    applied="f : nat -> nat = n => n\np : nat -> type\na : p (f 1)\n%query p (f _)"
    verify(applied,run(applied,"--proof"))
    # Search incompleteness does not affect checking a supplied solution.
    ho="p : nat -> type\nok : p 1\nother : (nat -o nat) -> p 2\n%query p "
    # The identity is only one possible live callback. A literal in
    # arithmetic can vary even though the input must be spent once.
    for body in ("x", "add x 129", "mul x 0"):
        verify(ho+"2", f"%check (other (x => {body})) : p 2")
    verify(ho+"2", "%check other (x => 129) : p 2", reject=True)
    verify(ho+"2",run(ho+"2","--proof"))
    verify(ho+"1",run(ho+"1","--draw-answers","--proof"))
    run(ho+"_","--draw-answers","--proof",reject=True)
    assert "unresolved" in run(ho+"_","--draw-answers","--proof-graph",reject=True)

    # A later call can rule out the identity. A prior literal supplies
    # a working multiplier without closing the arithmetic search.
    later = "p : nat -> type\nhit : p 1\n%synth f : nat -o nat\n%query p (f 1)"
    verify(later, run(later,"--proof"))
    zero = later.replace("hit : p 1", "hit : p 0")
    verify(zero, run(zero, "--proof"))
    verify(zero, "f = i => mul i 0\n%check hit : p (f 1)")
    verify(zero, "f = i => i\n%check hit : p (f 1)", reject=True)
    # A longer hand-written proof checks on the same observation.
    verify(zero, "f = i => mul (add i 0) 0\n%check hit : p (f 1)")
    longer = run(zero, "--compile-proof", proof, tool=checker or binary)
    verify(zero, longer)
    paths = run(zero, "--bit-depth", "8").splitlines()
    assert "unresolved" in paths
    reached = {run(zero, "--range", "--bits", line.split()[0], "--proof-graph")
               for line in paths if ") f = " in line}
    assert run(zero, "--proof-graph") in reached
    assert "unresolved" in run(zero, "--draw-answers", reject=True)
    assert run("one = 1\n%rule a : p one\n%query p 1").strip()=="no_answer"
    collision="pair : nat -> int -> type\nzero : pair 0 0\n%query pair (X+0) (int_add X 0)"
    words=run(collision,"--proof")
    verify(collision,words)
    verify(collision.replace("(X+0) (int_add X 0)","(int_add X 0) (X+0)"),words,reject=True)
    scope="p : nat -> type\na : p 0\n%query p (X*0)"
    verify(scope,"%check a : p 0",reject=True)
    verify(scope,"%check a : p 0\n%inputs 19")
    assert run(scope).strip()=="unresolved"
    # Non-injective arithmetic may have several valid assignments. Their
    # substitutions are local to a query and cannot leak into its successor.
    square="p : int -> type\na : p 4\n%query p (int_mul X X)"
    witnesses=[f"%check a : p 4\n%inputs {n}" for n in (-2,2)]
    two=square+"\n%query p (int_mul X X)"
    verify(two,"\n".join(witnesses))
    verify(two,witnesses[0]+"\n%check a : p 4",reject=True)
    verify(square,witnesses[0].replace("-2","-3"),reject=True)
    for expr,n in [("(-7)/2",-4),("(-7)%2",1),("2**300",2**300),("reify (2=5)",9)]:
        src=f"s : int -> type\na : s {n}\n%query s ({expr})"
        verify(src,run(src,"--proof"))
    for expr in ("0/0","1%0","4**(-1)"):
        verify(scope.replace("X*0",expr),"%check a : p 0",reject=True)
    # Higher-order resolution must recover each literal's LF domain from
    # the instantiated telescope, even if ANF shares its numeric value.
    for signature, indices, args in [("nat -> int -> type", "1 1", "1 1"),
                                     ("(0 a : type) -> a -> type", "z -1", "z (-1)")]:
        src = (f"z : type = int\np : {signature}\n"
               f"c : ((0 n : nat) -> nat -o nat) -> p {indices}\n%query p {args}")
        verify(src, run(src, "--proof"))
    # Both invalid terms would type-check if the linear binder were unrestricted.
    same = "alpha : type\n%synth apply : (alpha -o alpha) -o alpha -o alpha"
    verify(same, "apply = f x => f x")
    verify(same, "apply = f x => x", reject=True)
    verify(same, "apply = f x => f (f x)", reject=True)
    unit = Path(d)/"lib.no"
    goal = "%import lib\n%synth goal : nat"
    unit.write_text("x : nat = 1")
    verify(goal, "goal = lib::x")
    unit.write_text("x : nat -o nat = n => 1")
    verify(goal, "goal = 1", reject=True)
    unit.write_text("%synth x : nat")
    verify(goal, "goal = lib::x", reject=True)
    # Extending a helper disables the closed-world shortcuts. A single
    # literal exclusion can still yield an ordinary constructor proof.
    for family, helper, repeat in (("allDifferent", "apart 1 [1]", "apart 2 [2]"),
                                   ("atMost 1", "limitCopies 1 0 1 [0]", "limitCopies 1 2 1 [2]")):
        open_query = f"%use constraints\nextra : {helper}\n%query {family} [X,2]"
        verify(open_query, run(open_query, "--proof-graph"))
        assert run(open_query.replace("%query ", "%query all ")) == "unresolved\n"

        # The extension can also justify two equal entries. A specialized
        # distinctness or capacity test would incorrectly reject them.
        for indices in ("X,Y,2", "X,2,2"):
            request = f"%query {family} [{indices}]"
            extended = f"%use constraints\nextra : {repeat}\n{request}"
            graph = run(extended, "--proof-graph")
            verify(extended, graph)
            if indices == "X,2,2":
                closed = "%use constraints\n" + request
                assert run(closed) == "no_answer\n"
                verify(closed, graph, reject=True)

    # A conjunction of arithmetic constraints still occupies just one
    # premise. Replay must check both original comparisons at the witness.
    guarded = ("p : nat -> type\nfact : p 2\nresult : nat -> type\n"
               "step : (0 x : nat) -> p x -> (not (lt x 2) & not (ne (mul x x) 4)) -> result x\n"
               "%query result _")
    proof_text = run(guarded, "--proof")
    verify(guarded, proof_text)
    verify(guarded.replace("lt x 2", "lt x 3"), proof_text, reject=True)
    verify(guarded.replace("x x) 4", "x x) 5"), proof_text, reject=True)
    assert "cannot conclude LF name void" in verify(
        "%rule foo : void\n%query void", "%check foo : void", reject=True)
    verify("%synth f : void -o nat", "f = v => absurd v")
    verify("%synth f : not nat -o nat -o nat", "f = n x => contradict x n")
    verify("%synth f : () -o nat", "f = u => u nat 42")
    verify("%synth f : () -o nat", "f = u => 42",reject=True)
    verify("%synth f : nat -o top", "f = x => toTop x")
    verify("%synth f : void", "f = absurd 0",reject=True)
    for body in ["absurd v","absurd {type} v","v type"]:
        bad="use : (0 p : void -o type) -> nat\n%synth goal : nat"
        error=verify(bad,"goal = use (v => "+body+")",reject=True)
        assert "expected type, inferred kind" in error,error
    assert "expected type, inferred kind" in verify(
        "use : (0 p : not nat -o type) -> nat\n%synth goal : nat",
        "goal = use (n => contradict 1 n)", reject=True)
    for name in ["stlc","linear-stlc","pythagoras", "list-sudoku", "transpose", "refute", "contra", "hypothetical", "sudoku", "vector-sudoku", "choose", "dependent", "evidence", "tensor"]:
        src = (examples/(name+".no")).read_text()
        out = run(src,"--proof")
        assert verify(src,out).startswith("verified ")
        verify(src,"",reject=True)
        verify(src,out+out,reject=True)
        verify(src,"lie : nat\n"+out,reject=True)
        verify(src,out+"%synth more : nat",reject=True)
        if name in ["stlc","linear-stlc"]:
            assert "presApp presLam" in out and "evApp evLam" in out
            assert "mode error in evApp" in verify(
                src.replace("%mode eval +M -V", "%mode eval -M +V"), out, reject=True)
            verify(src,out.replace("presLam","presLit",1),reject=True)
            verify(src,out.replace("evApp","evLit",1),reject=True)
            verify(src,out.replace("(ofLit {","(ofLit {9",1),reject=True)
            assert "termination error in evApp" in verify(
                src.replace("%terminates E (pres E _ _)", "%terminates E (eval E _)"),
                out, reject=True)
            assert "world error in ofLam" in verify(
                src.replace("%worlds (bind)", "%worlds ()"), out, reject=True)
            assert "extends frozen family tm" in verify(src+"fresh : tm",out,reject=True)
            # Narrow a clause to a single literal. Even the original
            # successful input cannot bypass checking the whole signature.
            literal = "{0}" if name == "linear-stlc" else "{42}"
            narrowed, edits = re.subn(r"^presLit[ \t]*:.*(?:\n[ \t]+.*)*",
                f"presLit : pres (evLit {literal}) (ofLit {literal}) (ofLit {literal})",
                src, flags=re.M)
            assert edits == 1 and narrowed != src, name
            assert "uncovered input" in verify(narrowed,out,reject=True)
            # Solve the two original queries without any supplied proof.
            isolated=src.split("# Synthesize")[0]+"%query eval input _\n%query of input _"
            answer=run(isolated,"--proof")
            assert "evApp evLam" in answer and "ofApp" in answer
            assert verify(isolated,answer).startswith("verified 2"),answer
        if name=="transpose":
            # Enough fuel to recheck a term, too little for the enumerator.
            assert "budget" in run(src,"--steps","8000",reject=True)
            assert verify(src,out,"--steps","8000").startswith("verified")
            verify(src,out.replace("replicate m","replicate n"),reject=True)
            verify(src.replace("vec m (vec n a)","vec n (vec m a)"),out,reject=True)
            verify(src,out.replace("transpose =","other ="),reject=True)
        if name=="tensor":
            assert "unpack" in out
            verify(src,out.replace("counter (x') (witness)","counter (witness) (x')"),reject=True)
        if name=="evidence":
            verify(src,out.replace("counter (fifteen)", "counter (5)"),reject=True)
            verify(src,out.replace("inl (x)","inr (x)"),reject=True)
            verify(src,out.replace("cut (x') (x)","cut (x) (x)"),reject=True)
        if name=="refute":
            verify(src,out.replace("counter 10","counter 9"),reject=True)
            verify(src,out.replace("counter 10","counter 21"),reject=True)
            # This is proof of a bounded counterexample, not the first one.
            verify(src,out.replace("counter 10","counter 11"))
            # Check the inclusive bound on the computed value. Both witnesses
            # refute the proposition, only one satisfies the source bound.
            verify(src, "bad = counter (add 19 1) decide")
            assert "outside search bound" in verify(
                src, "bad = counter (add 19 2) decide", reject=True)
        if name=="contra":
            # The other table has the same dependent function type.
            wrong = "%contra wrong = pick by t n => inl (inl (counter (snd t) n))"
            assert "cut equation" in verify(src + wrong, out, reject=True)
            assert "cut equation" in verify(src.replace("alpha & beta -o alpha","alpha & alpha -o alpha",1)
                .replace("reject : not alpha -o not alpha + not beta","reject : not alpha -o not alpha + not alpha",1),
                out.replace("inl (negative)","inr (negative)",1),reject=True)
        if name=="sudoku":
            assert "source query" in verify(src.replace("_ _ _ _ _ 3 _ 8 5","_ _ _ _ _ 3 3 8 5"),out,reject=True)
        if name=="pythagoras":
            verify(src,out.replace("7 24","15 20"))
            verify(src,out.replace("7 24","24 7"),reject=True)
            verify(src,out.replace("7 24","8 24"),reject=True)
            assert "source query" in verify(src.replace("_ _ 25", "_ _ 26"),out,reject=True)
        if name=="list-sudoku":
            # Renaming digits preserves solvability but changes the claim.
            prefix, directive, clues = src.partition("%query")
            other = prefix + directive + clues.translate(str.maketrans("12", "21"))
            assert "source query" in verify(other, out, reject=True)
            # No erased grid, predicate or digit arguments in the term.
            short = re.sub(r" \{[^}]*\}", "", out)
            assert "{" not in short and short.count("(perm9_intro decide)") == 27
            assert verify(src,short).startswith("verified ")
            verify(src,short.replace("9, 8", "8, 8", 1),reject=True)
            verify(src,short.replace("perm9_intro decide","perm9_intro 0",1),reject=True)
            assert "source query" in verify(src.replace("_,_,3,  _,8,5","_,_,3,  3,8,5"),out,reject=True)
            verify(src,out.replace("columnCons","columnNil",1),reject=True)
            verify(src,out.replace("bandCons","bandNil",1),reject=True)
            verify(src,out.replace("eachCons","eachNil",1),reject=True)
            verify(src,out.replace("decide","7",1),reject=True)
        if name=="vector-sudoku":
            verify(src.replace("(digits 5 _ _", "(digits 4 _ _"),out,reject=True)
    # An erased argument is still checked. The verifier must reject a
    # function projecting a type out of an impredicative package.
    hidden="gamma : type = not ((0 a : type) -> not nat)\n"
    target="test : (0 f : gamma -> type) -> nat\n%synth t : nat"
    verify(hidden+target,"t = test (c => nat)")
    bad="t = test (c => unpack c (a n => a))"
    assert "expected an object type" in verify(hidden+target,bad,reject=True)
    assert "expected an object type" in verify(target.replace("gamma ->","(nat + nat) ->"),
        "t = test (s => cases s (x => nat) (x => void))",reject=True)
    # Check generated eliminators as well as surface case syntax.
    data="%data box : type where\n  boxIt : (0 a : type) -> nat -o box\n"
    goal=data+target.replace("gamma ->","box ->")
    verify(goal,"t = test (p => nat)")
    for elim in ["case p of\n  boxIt a n => a",
                 "case p return (x => type) of\n  boxIt a n => a",
                 "box_case {type} p (a n => a)",
                 "box_caseDep (x => type) p (a n => a)",
                 "box_ind (x => type) p (a n => a)"]:
        assert "type mismatch" in verify(goal,f"t = test (p => {elim})",reject=True)
    src="p : nat -> nat -> type\na : p 1 1\nb : p 1 2\n%query p X X"
    verify(src,"%check a : p 1 1")
    verify(src,"%check b : p 1 2",reject=True)
    verify(src.replace("%query","%query all"),"%check a : p 1 1",reject=True)
    verify("alpha : type\n%synth id : alpha -o alpha","id = x => x")
    verify("alpha : type\n%synth id : alpha -o alpha","id : alpha -o alpha",reject=True)
    verify("alpha : type\n%synth id : alpha -o alpha","id = id",reject=True)
    mixed="alpha : type\n%synth ident : alpha -o alpha\np : nat -> type\nhere : p 3\n%query p _"
    assert verify(mixed,run(mixed,"--proof")).startswith("verified 2")

    # Alternate higher-order answers with a first-order fact. In the
    # second file a later definition also needs a synthesized binding.
    # Both routes must agree with standalone compilation of the text.
    for declaration in ("id : tm = lam (x => x)",
                        "%synth rename : tm -o tm\nid : tm = lam (x => rename x)"):
        batch = f"""tm : type
zero : tm
lam : (tm -> tm) -> tm
{declaration}
konst : tm = lam (x => zero)
p : tm -> type
intro : p (lam F)
q : tm -> type
fact : q zero
%query p id
%query q zero
%query p konst
"""
        proof.write_text(run(batch, "--proof"))
        graph = run(batch, "--proof-graph")
        assert graph == run(batch, "--compile-proof", proof, tool=checker or binary)
        verify(batch, graph)
        changed = batch.replace("%query p konst", "%query p id")
        verify(changed, graph, reject=True)
        # Changing just the last header cannot retarget its derivation.
        first, _, last = (line for line in graph.splitlines() if line.startswith("query "))
        edited = graph.replace(last, first)
        verify(batch, edited, reject=True)
        verify(changed, edited, reject=True)
        # A failed last query must leave stdout empty.
        run(batch.replace("%query p konst", "%query p zero"), "--proof-graph", reject=True)
print(f"LF replay: {count} runs including search-free replay, changed claims and adversarial input")

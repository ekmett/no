"""Module identities, diamond imports, solver visibility and fresh replay."""
from pathlib import Path
import subprocess
import sys
import tempfile

c=Path(sys.argv[1]).resolve()
runs=0
def run(s,*args,reject=None):
    global runs
    runs+=1
    entry.write_text(s)
    p=subprocess.run([c,*args,entry],cwd=root,text=True,capture_output=True,timeout=10)
    if reject is None:
        assert p.returncode==0,(s,args,p.stderr)
    else:
        assert p.returncode==2 and reject in p.stderr,(s,args,p.stderr)
    return p.stdout

with tempfile.TemporaryDirectory() as path:
    root=Path(path)
    d=root/"units"
    d.mkdir()
    entry=d/"main.no"
    cert=root/"term.proof"
    def put(name,text):
        (d/(name+".no")).write_text(text)
    # Existing mixed-case modules retain their exact qualified names.
    put("Legacy", "item : nat")
    run("%import Legacy\n%check Legacy::item : nat")
    run("%import Legacy\n%check legacy::item : nat", reject="unknown LF name legacy::item")
    put("base","alpha : type\nx : alpha\nid : alpha -o alpha = x => x")
    put("left","%import base\n%open base\nvalue : alpha = id x")
    put("right","%import base\nvalue : base::alpha = base::x")
    h="%import left\n%import right\n"
    run(h+"%import base\n%check left::value : base::alpha\n%check right::value : base::alpha")
    run(h+"%check right::value : base::alpha",reject="unknown LF name base::alpha")
    # A command names a declaration in the entry scope, just like LF source.
    assert run("%import base\n%open base","--core","id")==run("%import base","--core","base::id")
    for mode in ("--core","--coverage","--output-coverage"):
        run(h,mode,"base::id",reject="unknown LF name base::id")
    run(h+"%open right\n%open left",reject="ambiguous open")
    run(h+"%open left\nvalue : nat",reject="duplicate")
    run("%import base\n%check x : base::alpha",reject="unknown LF name x")
    run("%import base\n%synth t : base::alpha",reject="unresolved")
    goal="%import base\n%open base\n%synth t : alpha"
    assert run(goal,"--proof")=="t = base::x\n"
    assert "base::x" in run(goal,"--proof","--bits","00000")
    cert.write_text("t = base::x")
    run(goal,"--verify-proof",cert)
    put("base","alpha : type\nx : nat")
    run(goal,"--verify-proof",cert,reject="type mismatch")
    put("base","alpha : type\nx : alpha")
    assert "base::alpha" in run(goal,"--term-air")
    assert "push 1" in run(goal,"--term-witness",cert)
    # %use installs normal declarations, including generated eliminators.
    # A local declaration or rule label can clash in either order.
    for kit, names in (("foundation", ("eq", "refl", "lift")),
                       ("lists", ("list", "nil", "cons", "list_case", "list_caseDep", "list_ind"))):
        use = f"%use {kit}\n"
        run(use + use)
        for name in names:
            put("kit", f"{name} : nat")
            run("%import kit\n" + use + f"%check kit::{name} : nat")
            run("%import kit\n%open kit\n" + use, reject="duplicate LF name")
            for decl in (f"{name} : nat\n", f"%rule {name} : r\n"):
                run(decl + use, reject="duplicate LF name")
                run(use + decl, reject="duplicate LF name")
    # A bundle is installed once for the entire diamond, but each file
    # must open its own names and notation. Quotient conversion remains
    # attached to the declarations held in a public definition.
    put("common", """%use foundation
%use lists
rel : nat -> nat -> type = a b => eq nat a b
q : type = quot nat rel
five : q = classOf nat rel 5
item : type = list nat
empty : item = []
cert : type = eq nat 0 0
ready : cert = refl nat 0""")
    put("a", """%import common
%use lists
%use foundation
elements : list nat = common::empty
compute : nat = lift nat common::rel nat (x => x) (x y h => h) common::five""")
    put("b", """%import common
%use foundation
%use lists
representative : quot nat common::rel = common::five
copied : list nat = common::empty""")
    for imports in ("%import a\n%import b\n", "%import b\n%import a\n"):
        opened=imports+"%open a\n%open b\n"
        assert "%norm = 5" in run(opened+"%norm compute : nat")
        run(opened+"%use lists\n%use foundation\n%check elements : list nat\n"
            "%check refl (list nat) copied : eq (list nat) [] []")
        run(opened+"%check [] : list nat",reject="require %use lists")
        run(opened+"%check refl nat 0 : eq nat 0 0",reject="unknown LF name refl")
        run(imports+"eq : nat\nlist : nat\nlist_ind : nat")
    put("unrelated","list : nat\nrefl : nat")
    run("%import common\n%import unrelated\n%open unrelated\n%check refl : nat")
    run("%import common\n%import unrelated\n%open unrelated\n%use foundation",
        reject="duplicate LF name")
    run("%import common\n%open common\n%check common::refl : nat",
        reject="unknown LF name common::refl")
    run("%import common\n%use lists", "--core", "@lists::nil", reject="unknown LF name")

    # A declaration underneath a public definition first occurs privately.
    # Opening the same bundle later changes visibility, keeping its graph
    # address. Reusing it as an earlier explicit proof remains forbidden.
    entry_text=("%import common\n%synth first : common::cert\n%use foundation\n"
                "%synth second : common::cert")
    cert.write_text("first = common::ready\nsecond = refl nat 0")
    graph=run(entry_text,"--compile-proof",cert)
    cert.write_text(graph)
    assert run(entry_text,"--compile-proof",cert)==graph
    body=next(row.split()[-1] for row in graph.splitlines() if row.startswith("def common::ready "))
    first,second=[row for row in graph.splitlines() if row.startswith("bind ")]
    assert second.split()[-1]==body
    cert.write_text(graph.replace(first,first.rsplit(" ",1)[0]+" "+body))
    run(entry_text,"--verify-proof",cert,reject="private import")
    put("facts","p : nat -> type\nfact : p 10")
    run("%import facts\n%rule bad : facts::p 11",reject="cannot conclude LF name facts::p")
    run("%import facts\n%open facts\n%rule bad : p 11",reject="cannot conclude LF name facts::p")
    rel="%import facts\n%open facts\n%query p _"
    answer=run(rel,"--proof")
    assert run("%import facts\n%open facts\n%query facts::p X","--proof")==answer
    assert answer=="%check facts::fact : (facts::p 10)\n",answer
    cert.write_text(answer)
    run(rel,"--verify-proof",cert)
    # A later query may propose a number, but opening a module
    # controls which earlier fact already owns the corresponding path.
    put("numbers", "mark : nat -> type\nfound : mark 37")
    late = "%synth n : nat\n%use lists\nlater : list nat -> type\nunused : later [41]\n"
    numeric_proof = root / "numbers.graph"
    for scope in ("", "%open numbers\n"):
        goal = "%import numbers\n" + scope + late + "%query lt 36 n\n%query lt n 38"
        rows = run(goal, "--bit-depth", "4").splitlines()
        assert rows[-1] == "depth_exhausted"
        bits, = [line.split()[0] for line in rows if line.endswith(") n = 37")]
        graph = run(goal, "--range", "--bits", bits, "--proof-graph")
        numeric_proof.write_text(graph)
        run(goal, "--verify-proof", numeric_proof)
        assert run(goal, "--proof").startswith("n = 37\n")
        assert run(goal, "--proof-graph") == graph

        # With no bound on n, only the opened fact contributes a
        # short path for 37. The later list contributes none for 41.
        free = "%import numbers\n" + scope + late + "%query lt 1 2"
        rows = run(free, "--bit-depth", "4").splitlines()
        assert rows[-1] == "depth_exhausted"
        values = [line.split()[-1] for line in rows if ") n = " in line]
        assert "0" in values and "41" not in values
        assert values.count("37") == bool(scope)

    # Qualified names admit explicit proof terms without activating the
    # defining module's search clauses. Only %open does the latter.
    qualified="%import facts\n%query facts::p X"
    run(qualified,"--proof",reject="undefined relation")
    run(qualified,"--verify-proof",cert)
    # A qualified head reads the import scope, even behind a fill.
    # A bare prefix can still stop before the query is reached.
    prefix = "%import facts\n%synth n : nat\n"
    bad = prefix + "%query facts::missing n"
    for flags in [(), ("--no-jit",), ("--proof",)]:
        run(bad, *flags, reject="unknown LF name facts::missing")
    assert "need_bit" in run(bad, "--bits", "-")
    # A nested operand is outside this direct-head diagnostic.
    run(prefix + "%query facts::p facts::missing", "--bits", "0", reject="rejected:")
    run(prefix + "%query facts::p n", "--bits", "0", reject="undefined relation facts::p/1")
    # The alias is visible through a qualified name. Its target's LF
    # fact can participate only after opening the fact's own module.
    put("labels", "u : type\na : type\nlift : (u -o u) -> a\nx : a = lift (i => i)\n"
                  "p : a -> type\nview : a -> type = p")
    put("offers", "%import labels\n%open labels\nhit : p (lift (i => i))")
    imports = "%import labels\n%import offers\n"
    query = "%query labels::view labels::x"
    run(imports + query, "--proof", reject="no ground certificate")
    active = imports + "%open offers\n"
    evidence = run(active + query, "--proof-graph")
    assert evidence == run(active + "%open labels\n%query view x", "--proof-graph")
    cert.write_text(evidence)
    run(active + query, "--verify-proof", cert)

    # Open scalar callback bodies matter only for an active clause.
    # Qualified explicit evidence can still be checked without opening it.
    put("extra","%import facts\nother : (nat -o nat) -> facts::p 20")
    active="%import facts\n%import extra\n%open facts\n"
    assert run(active+"%query all p _","--draw-answers")=="facts::p 10\n"
    run(active+"%open extra\n%query all p _","--draw-answers",reject="unresolved")
    for body in ("x", "add x 129"):
        cert.write_text(f"%check (extra::other (x => {body})) : facts::p 20")
        run(active+"%query p 20","--verify-proof",cert)
    cert.write_text("%import missing\n"+answer)
    run(rel,"--verify-proof",cert,reject="expected '%check'")
    # A transparent definition can conceal both the binder and result
    # family. Only opening its module activates the additional rule.
    put("families", "tm : type\na : tm\nb : tm\np : tm -> type\nfact : p b")
    put("heads", "%import families\nq : type = (families::tm -o families::tm) -> "
                 "families::p families::a\nhit : q")
    scope = "%import families\n%import heads\n%open families\n"
    assert run(scope + "%query p a") == "no_answer\n"
    goal = scope + "%open heads\n%query p a"
    assert run(goal) == "families::p families::a\n"
    cert.write_text(run(goal, "--proof"))
    run(goal, "--verify-proof", cert)
    # The same short names from an unopened sibling are irrelevant.
    put("sibling", "tm : type\na : tm\np : tm -> type\nok : p a")
    assert run("%import sibling\n" + scope + "%query p a") == "no_answer\n"
    put("private", "tm : type\nx : tm")
    put("surface", "%import private\ntm : type = private::tm\na : tm = private::x\n"
                   "p : tm -> type\nfn : type = tm -o tm\nok : fn -> p a")
    surface = "%import surface\n%open surface\n"
    assert run(surface + "%query p _") == "unresolved\n"
    assert run(surface + "%query p a") == "surface::p surface::a\n"

    # Each domain comes from the selected declaration, including hidden
    # functions and implicit arguments. The entry module cannot name either.
    put("family", "h : {0 t : type} -> t -> type\nalias : type -> type = x => x")
    put("outer", "%import family\na : type\nx : a\ny : a\nhold : family::h x\n"
        "p : (0 t u : a) -> family::alias (family::h t) -> family::h u -> type\n"
        "bad : p x y X Y\nyes : p x x hold hold")
    context = "%import outer\n%open outer\nh : type\n"
    goal = context + "%query outer::p T U X X"
    result = "outer::p outer::x outer::x outer::hold outer::hold\n"
    assert run(goal) == result
    assert run(goal.replace("query ", "query all ")) == result
    assert run(goal, "--bits", "0").endswith(" no_answer\n")
    for mode in ("--proof", "--proof-graph"):
        cert.write_text(run(goal, mode, "--bits", "1"))
        run(goal, "--verify-proof", cert)
    run(context + "%check family::h x : type", reject="unknown LF name")

    # A private proof parameter uses the active declarations of its
    # actual sort. A local fact with the same spelling cannot supply it.
    put("tokens", "token : type\ntick : token\ntock : token")
    demand = "p : nat -> type\nuse : (0 t : tokens::token) -> p 1\n%query p _"
    assert run("%import tokens\ntoken : type\ntick : token\n" + demand) == "unresolved\n"
    goal = "%import tokens\n%open tokens\n" + demand
    cert.write_text(run(goal, "--proof", "--bits", "1"))
    assert cert.read_text().strip() == "%check (use tokens::tock) : (p 1)"
    run(goal, "--verify-proof", cert)

    # Only opened declarations supply clauses. A public fixed field can
    # still have a private definition, and a local spelling stays separate.
    put("palette", "color : type\nink : color")
    put("rules", "%import palette\nhot : palette::color = palette::ink\n"
        "gate : palette::color -> nat -> type\ntake : nat -> type = gate hot\n"
        "one : gate hot 1\ntwo : take 2")
    assert run("%import rules\n%query rules::take _") == "unresolved\n"
    own = "%import rules\nlocal : nat -> type = rules::take\n%query local _"
    assert run(own) == "unresolved\n"
    assert not run(own, "--bits", "-", reject="unresolved")
    opened = "%import rules\n%open rules\n"
    assert run(opened + "%query all take _") == "rules::take 1\nrules::take 2\n"
    paths = run(opened + "%query all take _", "--bit-depth", "6")
    assert sorted(row.partition(") ")[2] for row in paths.splitlines()) == ["rules::take 1", "rules::take 2"]
    run(opened + "%query gate palette::ink _", reject="unknown LF name")
    assert run("%import rules\ntake : nat -> type\nlocal : take 9\n"
               "%query all take _") == "take 9\n"

    # A public child can determine a variable while the underlying
    # constant stays private. A premise can compare it to another alias.
    put("pigment", "color : type\nred : color\nblue : color")
    put("paint", "%import pigment\ncolor : type = pigment::color\n"
        "hot : color = pigment::red\nbox : color -> color\nink : color = box hot\n"
        "pick : color -> type\nyes : pick ink\n"
        "test : nat -> type\ndirect : test 0\nvia : pick (box pigment::red) -> test 1")
    put("other", "%import pigment\nhot : pigment::color = pigment::red")
    paint = "%import paint\n%open paint\n%import other\n"
    found = paint + "%query pick (box X)"
    assert run(found) == "paint::pick (paint::box paint::hot)\n"
    assert run(paint + "%query pick (box other::hot)") == "paint::pick (paint::box other::hot)\n"
    run(paint + "%query pick (box pigment::red)", reject="unknown LF name")
    for flags in [(), ("--draw-answers",)]:
        assert sorted(run(paint + "%query all test _", *flags).splitlines()) == ["paint::test 0", "paint::test 1"]
    cert.write_text(run(found, "--proof-graph"))
    run(found, "--verify-proof", cert)
    put("paint", (d / "paint.no").read_text().replace("hot : color = pigment::red",
                                                        "hot : color = pigment::blue"))
    run(found, "--verify-proof", cert, reject="mismatched LF evidence graph")
    assert run(paint + "%query pick (box other::hot)") == "no_answer\n"

    # A checked clause can reduce a private application without making
    # the underlying function, arguments or result available to the caller.
    pigment = ("%data hue : type where\n  red : hue\n  blue : hue\n"
               "swap : hue -> hue = x => case x of\n  red => blue\n  blue => red")
    put("colors", pigment)
    put("lookup", "%import colors\nhot : colors::hue = colors::red\n"
        "gate : colors::hue -> type\nok : gate (colors::swap colors::blue)")
    lookup = "%import lookup\n%open lookup\n"
    goal = lookup + "%query gate hot"
    assert run(goal) == "lookup::gate lookup::hot\n"
    assert run(lookup + "%query gate _") == "unresolved\n"
    run(lookup + "%query gate colors::red", reject="unknown LF name")
    cert.write_text(run(goal, "--proof-graph"))
    run(goal, "--verify-proof", cert)
    put("colors", pigment.replace("blue => red", "blue => blue"))
    run(goal, "--verify-proof", cert, reject="mismatch")
    assert run(goal) == "no_answer\n"

    # A public name for one value does not expose the other constructors.
    # A sibling family with identical short names cannot fill those slots.
    put("colors", pigment)
    put("twin", pigment)
    put("palette_view", "%import colors\ntone : type = colors::hue\n"
        "cold : tone = colors::blue\nturn : tone -> tone = colors::swap\n"
        "pick : tone -> type\nok : pick colors::red")
    query = "%import palette_view\n%open palette_view\n%query pick (turn X)"
    cert.write_text("%check palette_view::ok : palette_view::pick (palette_view::turn palette_view::cold)")
    run(query, "--verify-proof", cert)
    assert run(query) == "unresolved\n"
    assert run("%import twin\n%open twin\n" + query) == "unresolved\n"
    assert run("%import colors\n%open colors\n" + query) == (
        "palette_view::pick (palette_view::turn colors::blue)\n")

    # A visible typed alias of a particular index does not expose
    # the underlying constructors until their module is opened.
    put("shades", "%data shade : nat -> type where\n  red : shade 0\n  blue : shade 1\n"
        "methods : nat & nat = <1,1>")
    put("shade_view", "%import shades\ntint : type = shades::shade 1\ncold : tint = shades::blue\n"
        "read : tint -> nat = x => shades::shade_case {nat} {1} x shades::methods\n"
        "gate : nat -> type\nok : gate 1")
    query = "%import shade_view\n%open shade_view\n%query gate (read X)"
    cert.write_text("%check shade_view::ok : shade_view::gate (shade_view::read shade_view::cold)")
    run(query, "--verify-proof", cert)
    assert run(query) == "unresolved\n"
    opened = "%import shades\n%open shades\n" + query
    assert run(opened, "--bits", "0") == "0 [0/2, 1/2) no_answer\n"
    assert run(opened, "--bits", "1") == "1 [1/2, 2/2) shade_view::gate (shade_view::read shades::blue)\n"
    cert.write_text(run(opened, "--proof-graph"))
    run(opened, "--verify-proof", cert)

    # Both orders of equal private and public coordinates can supply
    # the same visible witness without adding a second value choice.
    put("dyes", "color : type\nred : color")
    put("mix", "%import dyes\ncolor : type = dyes::color\nhot : color = dyes::red\n"
        "%data pair : color -> color -> type where\n"
        "  first : pair dyes::red hot\n  second : pair hot dyes::red\n"
        "methods : nat & nat = <1,1>\ngate : nat -> type\nok : gate 1")
    query = "%import mix\n%open mix\n%query gate (pair_case {nat} {I} {I} X methods)"
    for bit, name in [(0, "first"), (1, "second")]:
        bits = ("--bits", str(bit))
        assert run(query, *bits) == (
            f"{bit} [{bit}/2, {bit+1}/2) mix::gate "
            f"(mix::pair_case {{nat}} {{mix::hot}} {{mix::hot}} mix::{name} mix::methods)\n")
        cert.write_text(run(query, *bits, "--proof-graph"))
        run(query, "--verify-proof", cert)

    # A public fact can carry a private scalar inside a constructor.
    # Matching the scalar grants no permission to use its private name.
    put("keys","secret : nat = add 3 4")
    put("boxes","%import keys\nbox : type\nwrap : nat -> box\nq : box -> type\n"
        "fact : q (wrap keys::secret)\np : nat -> type\nok : p 0\nvia : q (wrap 7) -> p 1")
    active="%import boxes\n%open boxes\n"
    all_keys=active+"%query all p _"
    assert sorted(run(all_keys,"--draw-answers").splitlines())==["boxes::p 0","boxes::p 1"]
    pinned=active+"%query p 1"
    cert.write_text(run(pinned,"--proof"))
    run(pinned,"--verify-proof",cert)
    run(active+"%query p keys::secret",reject="unknown LF name keys::secret")
    put("keys","secret : nat = 8")
    run(pinned,"--verify-proof",cert,reject="type mismatch")
    assert run(all_keys,"--draw-answers").splitlines()==["boxes::p 0"]
    # A nested caller alias adds a graph dependency of its own.
    put("keys","secret : nat = 7")
    put("aliases","n : nat = 7")
    scoped=active+"%import aliases\n"
    qualified=scoped+"%query boxes::q (boxes::wrap aliases::n)"
    opened=scoped+"%open aliases\n%query q (wrap n)"
    cert.write_text(run(qualified,"--proof"))
    graph=run(qualified,"--compile-proof",cert)
    cert.write_text(run(opened,"--proof"))
    assert run(opened,"--compile-proof",cert)==graph
    run(scoped+"%query q (wrap keys::secret)",reject="unknown LF name keys::secret")
    put("aliases","n : nat = add 3 4")
    run(opened,"--verify-proof",cert)
    cert.write_text(graph)
    run(opened,"--verify-proof",cert,reject="mismatched")
    put("aliases","n : int = 7")
    run(qualified,reject="nat")
    put("one","%import two")
    put("two","%import one")
    run("%import one",reject="import cycle")
    run("%import main",reject="import cycle")
    run("%import nothing",reject="cannot read module")
    run("%import base\n%import base",reject="duplicate module")
    run("%open base",reject="before opening")
    put("bad", "# header\n%import base # first\n\n%import base")
    run("%import bad",reject="bad: line 4: duplicate module")
    put("bad", "%import base\n# body\n\nbad : nat -o nat = x => 0")
    run("%import bad",reject="bad line 4")
    put("bad","%query p 1")
    run("%import bad",reject="imported files")
    put("bad","bad : nat -o nat = x => 0")
    run("%import bad",reject="bad line 1")
    put("modes","r : nat -> nat -> type\n%mode r +X -Y\nsame : r X X")
    run("%import modes\n%open modes\nother : r X Y",reject="mode error in other")
    run("%import modes\n%open modes\n%query r 1 _")
    put("down","p : nat -> type\n%mode p +N\n%terminates N (p N)")
    run("%import down\n%open down\nloop : p X -> p X",reject="does not decrease")
    put("ctx","a : type\np : type\n%block b : block {1 x : a}\n%worlds (b) (p)")
    run("%import ctx\n%open ctx\nok : (a -o p) -> p")
    run("%import ctx\n%open ctx\nbad : (a -> p) -> p",reject="inadmissible context")
    run("%import ctx\nq : type\n%worlds (ctx::b) (q)\nok : (ctx::a -o q) -> q")
    put("closed","p : type\nhere : p\n%freeze p")
    run("%import closed\n%open closed\ncopy : p = here")
    run("%import closed\nother : closed::p",reject="extends frozen family closed::p")
    put("bit","%data bit : type where\n  off : bit\n  on : bit")
    assert run("%import bit\n%norm (case bit::off of\n  bit::on => 1\n  bit::off => 0) : nat").endswith("= 0\n")
    assert run("%import bit\n%open bit\n%norm (case on of\n  on => 1\n  off => 0) : nat").endswith("= 1\n")
    examples=Path(__file__).resolve().parents[1]/"examples"
    put("modal",(examples/"modal.no").read_text())
    demo=(examples/"modalities.no").read_text()
    answer=run(demo)
    assert answer.count("ok %norm = 42\n")==4 and "ok dualDup" in answer,answer
    run(demo.replace("a r p x agree => agree", "a r p x agree => refl r (snd p (ur x) r x)"),
        reject="type mismatch")
    modal="%import modal\n%open modal\n"
    assert all(f"ok %norm = {n}\n" in answer for n in [40,41,43,44])
    assert "ok apart_l" in answer and "ok apart_r" in answer
    cert.write_text(run(demo,"--proof"))
    assert run(demo,"--verify-proof",cert).startswith("verified 2")
    # Preserving the three cuts does not identify the alternatives
    # offered by a raw map. A neutral map has no such conversion.
    adjunction=(examples/"adjunction.no").read_text()
    cuts=run(adjunction+"""
%check refl nat 43 : eq nat output 43
%norm eval 1 (fst fault 2) : nat
%norm eval 2 (snd fault 1) : nat
    """)
    assert "ok %norm = 42\n" in cuts
    assert cuts.splitlines()[-2:] == ["ok %norm = 3","ok %norm = 2"]
    run(adjunction+"%check plusOK : fieldsAgree nat reader nat reader nat eval eval fault",
        reject="type mismatch")
    # A constructor view gives a proof for this package. Conversion
    # alone still cannot restore an arbitrary neutral input.
    run(adjunction+"""
eta : (0 a b : type, 0 p : tensor a b) ->
  eq (tensor a b) (unpack p (x y => tensorI x y)) p =
  a b p => refl (tensor a b) p
    """,reject="type mismatch")
    run(adjunction+"""
bad : (0 a b c : type, 0 f : uncurried a b c,
  0 x : a, 0 y : b, 0 n : not c) ->
  eq void (fst (snd (tensorCuts a b c f x y n)))
          (snd (snd (tensorCuts a b c f x y n))) =
  a b c f x y n => refl void (fst (snd (tensorCuts a b c f x y n)))
    """,reject="type mismatch")
    laws=(examples/"isomorphism.no").read_text()
    verified=run(laws)
    assert all("ok "+name+"\n" in verified for name in
               ["chu","par_chu","par_as_lol","lol_as_par","compose_laws","checked_inv","positive","lossy_fails","negative_fails"])
    assert "ok %norm = 45\n" in verified and "ok %norm = 1\n" in verified
    cert.write_text(run(laws,"--proof"))
    assert run(laws,"--verify-proof",cert).startswith("verified 5")
    run(laws.replace("lt (snd p) 2","lt (fst p) 2"),reject="wrong polarity")
    run(laws.replace("inl (inr (counter <1, 2>", "inl (inl (counter <1, 2>"),reject="projection")
    run(laws+"bad = certify pair pair lossy (id_laws pair)",reject="type mismatch")
    assert "ok %norm = 46\n" in verified and "ok %norm = 47\n" in verified
    for name in ["remember","swap_laws","transpose_twice","project_twice","no_inverse"]:
        assert "ok "+name+"\n" in verified
    assert "ok %norm = 48\n" in verified
    run(laws.replace("left_law g -> void","left_law g -o void"),reject="unavailable")
    run(modal+"bad : (0 i : iso nat nat) -> nat = i => i 0",reject="erased variable in live term")
    run(modal+"%use foundation\nbad : (0 i : iso nat ()) -> type = i => eq nat (inv i (i unit)) 1",
        reject="expected nat, inferred ()")
    run(modal+"bad : iso nat nat -o nat -o nat = i x => inv i (i x)",reject="unavailable")
    run(modal+"bad : lol nat nat -o lol nat nat -o iso nat nat = f g => <g, f>",
        reject="additive branches leave different resources")
    run(modal+"bad : iso nat nat -o bang (iso nat nat) = i => ur i",reject="unavailable")
    run(modal+"bad : iso nat nat -o nat = i => add (i 1) (inv i 2)", reject="unavailable")
    run(modal+"take : (nat -o nat) -o nat\nok : iso nat nat -o nat = i => take i")
    run(modal+"take : (nat -o nat) -> nat\nbad : iso nat nat -o nat = i => take i", reject="unavailable")
    run(modal+"bad : (nat -o nat) -o lol nat nat = f => f",reject="type mismatch")
    run(modal+"bad : lol nat nat -o iso nat nat = f => f",reject="type mismatch")
    run(modal+"bad : iso nat () -o (() -o nat) = i => i",reject="type mismatch")
    assert all(f"ok %norm = {n}\n" in answer for n in [51,52,53])
    run(modal+"bad : ((nat -o nat) & (nat -o nat)) -o nat = f => f 1", reject="application expects")
    run(modal+"%apply iso = fst fst",reject="requires a local family")
    run("%import modal\n%norm modal::iso_id nat 8 : nat")
    run(modal+"bad : nat -o bang nat = x => ur x",reject="unavailable")
    run(modal+"bad : whyNot nat -o not nat -o nat = q n => q nat n",reject="unavailable")
    run(modal+"bad : whyNot nat -o not nat -> nat = q n => add (q nat n) (q nat n)",
        reject="unavailable")
    run(modal+"bad : parBy (whyNotBy nat) (bang nat) (whyNotBy nat) (bang nat) -o "
        "((0 r : type) -> nat -o r) = p r n => snd p (ur n) r n",reject="unavailable")
    run(modal+"bad : whyNot nat -o type = q => q type",reject="expected type, inferred kind")
    run(modal+"bad : nat -o par (not nat) nat = x => <n => n, y => add x y>",
        reject="additive branches leave different resources")
    run(modal+"bad : whyNot nat -o not (bang (not nat)) = q => q",reject="type mismatch")
print(f"Modules: {runs} runs, scopes, imports, visibility, cycles and replay passed")

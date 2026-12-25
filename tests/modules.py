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
    entry=d/"Main.no"
    cert=root/"term.proof"
    def put(name,text):
        (d/(name+".no")).write_text(text)
    put("Base","alpha : type. x : alpha. id : alpha -o alpha = x => x.")
    put("Left","%import Base. %open Base. value : alpha = id x.")
    put("Right","%import Base. value : Base::alpha = Base::x.")
    h="%import Left. %import Right. "
    run(h+"%import Base. %check Left::value : Base::alpha. %check Right::value : Base::alpha.")
    run(h+"%check Right::value : Base::alpha.",reject="unknown LF name Base::alpha")
    # A command names a declaration in the entry scope, just like LF source.
    assert run("%import Base. %open Base.","--core","id")==run("%import Base.","--core","Base::id")
    for mode in ("--core","--coverage","--output-coverage"):
        run(h,mode,"Base::id",reject="unknown LF name Base::id")
    run(h+"%open Right. %open Left.",reject="ambiguous open")
    run(h+"%open Left. value : nat.",reject="duplicate")
    run("%import Base. %check x : Base::alpha.",reject="unknown LF name x")
    run("%import Base. %synth t : Base::alpha.",reject="unresolved")
    goal="%import Base. %open Base. %synth t : alpha."
    assert run(goal,"--proof")=="t = Base::x.\n"
    assert "Base::x" in run(goal,"--proof","--bits","00000")
    cert.write_text("t = Base::x.")
    run(goal,"--verify-proof",cert)
    put("Base","alpha : type. x : nat.")
    run(goal,"--verify-proof",cert,reject="type mismatch")
    put("Base","alpha : type. x : alpha.")
    assert "Base::alpha" in run(goal,"--term-air")
    assert "push 1" in run(goal,"--term-witness",cert)
    # %use installs normal declarations, including generated eliminators.
    # A local declaration or rule label can clash in either order.
    for kit, names in (("foundation", ("eq", "refl", "lift")),
                       ("lists", ("list", "nil", "cons", "list_case", "list_caseDep", "list_ind"))):
        use = f"%use {kit}. "
        run(use + use)
        for name in names:
            put("Kit", f"{name} : nat.")
            run("%import Kit. " + use + f"%check Kit::{name} : nat.")
            run("%import Kit. %open Kit. " + use, reject="duplicate LF name")
            for decl in (f"{name} : nat. ", f"%rule {name} : r. "):
                run(decl + use, reject="duplicate LF name")
                run(use + decl, reject="duplicate LF name")
    # A bundle is installed once for the entire diamond, but each file
    # must open its own names and notation. Quotient conversion remains
    # attached to the declarations held in a public definition.
    put("Common", """%use foundation. %use lists.
        rel : nat -> nat -> type = a b => eq nat a b.
        q : type = quot nat rel.
        five : q = classOf nat rel 5.
        item : type = list nat.
        empty : item = [].
        cert : type = eq nat 0 0.
        ready : cert = refl nat 0.""")
    put("A", """%import Common. %use lists. %use foundation.
        elements : list nat = Common::empty.
        compute : nat = lift nat Common::rel nat (x => x) (x y h => h) Common::five.""")
    put("B", """%import Common. %use foundation. %use lists.
        representative : quot nat Common::rel = Common::five.
        copied : list nat = Common::empty.""")
    for imports in ("%import A. %import B. ", "%import B. %import A. "):
        opened=imports+"%open A. %open B. "
        assert "%norm = 5" in run(opened+"%norm compute : nat.")
        run(opened+"%use lists. %use foundation. %check elements : list nat. "
            "%check refl (list nat) copied : eq (list nat) [] [].")
        run(opened+"%check [] : list nat.",reject="require %use lists")
        run(opened+"%check refl nat 0 : eq nat 0 0.",reject="unknown LF name refl")
        run(imports+"eq : nat. list : nat. list_ind : nat.")
    put("Unrelated","list : nat. refl : nat.")
    run("%import Common. %import Unrelated. %open Unrelated. %check refl : nat.")
    run("%import Common. %import Unrelated. %open Unrelated. %use foundation.",
        reject="duplicate LF name")
    run("%import Common. %open Common. %check Common::refl : nat.",
        reject="unknown LF name Common::refl")
    run("%import Common. %use lists.", "--core", "@lists::nil", reject="unknown LF name")

    # A declaration underneath a public definition first occurs privately.
    # Opening the same bundle later changes visibility, keeping its graph
    # address. Reusing it as an earlier explicit proof remains forbidden.
    entry_text=("%import Common. %synth first : Common::cert. %use foundation. "
                "%synth second : Common::cert.")
    cert.write_text("first = Common::ready. second = refl nat 0.")
    graph=run(entry_text,"--compile-proof",cert)
    cert.write_text(graph)
    assert run(entry_text,"--compile-proof",cert)==graph
    body=next(row.split()[-1] for row in graph.splitlines() if row.startswith("def Common::ready "))
    first,second=[row for row in graph.splitlines() if row.startswith("bind ")]
    assert second.split()[-1]==body
    cert.write_text(graph.replace(first,first.rsplit(" ",1)[0]+" "+body))
    run(entry_text,"--verify-proof",cert,reject="private import")
    put("Facts","p : nat -> type. fact : p 10.")
    run("%import Facts. %rule bad : Facts::p 11.",reject="cannot conclude LF name Facts::p")
    run("%import Facts. %open Facts. %rule bad : p 11.",reject="cannot conclude LF name Facts::p")
    rel="%import Facts. %open Facts. %query p _."
    answer=run(rel,"--proof")
    assert run("%import Facts. %open Facts. %query Facts::p X.","--proof")==answer
    assert answer=="%check Facts::fact : (Facts::p 10).\n",answer
    cert.write_text(answer)
    run(rel,"--verify-proof",cert)
    # Qualified names admit explicit proof terms without activating the
    # defining module's search clauses. Only %open does the latter.
    qualified="%import Facts. %query Facts::p X."
    run(qualified,"--proof",reject="undefined relation")
    run(qualified,"--verify-proof",cert)
    # A missing search projection matters only for an active clause.
    # Qualified explicit evidence can still be checked without opening it.
    put("Extra","%import Facts. other : (nat -o nat) -> Facts::p 20.")
    active="%import Facts. %import Extra. %open Facts. "
    assert run(active+"%query all p _.","--draw-answers")=="Facts::p 10\n"
    run(active+"%open Extra. %query all p _.","--draw-answers",reject="unresolved")
    cert.write_text("%check (Extra::other (x => x)) : Facts::p 20.")
    run(active+"%query p 20.","--verify-proof",cert)
    cert.write_text("%import Missing. "+answer)
    run(rel,"--verify-proof",cert,reject="expected '%check'")
    # A transparent definition can conceal both the binder and result
    # family. Only opening its module activates the additional rule.
    put("Families", "tm : type. a : tm. b : tm. p : tm -> type. fact : p b.")
    put("Heads", "%import Families. q : type = (Families::tm -o Families::tm) -> "
                 "Families::p Families::a. hit : q.")
    scope = "%import Families. %import Heads. %open Families. "
    assert run(scope + "%query p a.") == "no_answer\n"
    goal = scope + "%open Heads. %query p a."
    assert run(goal) == "Families::p Families::a\n"
    cert.write_text(run(goal, "--proof"))
    run(goal, "--verify-proof", cert)
    # The same short names from an unopened sibling are irrelevant.
    put("Sibling", "tm : type. a : tm. p : tm -> type. ok : p a.")
    assert run("%import Sibling. " + scope + "%query p a.") == "no_answer\n"
    put("Private", "tm : type. x : tm.")
    put("Surface", "%import Private. tm : type = Private::tm. a : tm = Private::x. "
                   "p : tm -> type. fn : type = tm -o tm. ok : fn -> p a.")
    surface = "%import Surface. %open Surface. "
    assert run(surface + "%query p _.") == "unresolved\n"
    assert run(surface + "%query p a.") == "Surface::p Surface::a\n"

    # Each domain comes from the selected declaration, including hidden
    # functions and implicit arguments. The entry module cannot name either.
    put("Family", "h : {0 t : type} -> t -> type. alias : type -> type = x => x.")
    put("Outer", "%import Family. a : type. x : a. y : a. hold : Family::h x. "
        "p : pi (0 t u : a). Family::alias (Family::h t) -> Family::h u -> type. "
        "bad : p x y X Y. yes : p x x hold hold.")
    context = "%import Outer. %open Outer. h : type. "
    goal = context + "%query Outer::p T U X X."
    result = "Outer::p Outer::x Outer::x Outer::hold Outer::hold\n"
    assert run(goal) == result
    assert run(goal.replace("query ", "query all ")) == result
    assert run(goal, "--bits", "0").endswith(" no_answer\n")
    for mode in ("--proof", "--proof-graph"):
        cert.write_text(run(goal, mode, "--bits", "1"))
        run(goal, "--verify-proof", cert)
    run(context + "%check Family::h x : type.", reject="unknown LF name")

    # A private proof parameter uses the active declarations of its
    # actual sort. A local fact with the same spelling cannot supply it.
    put("Tokens", "token : type. tick : token. tock : token.")
    demand = "p : nat -> type. use : pi (0 t : Tokens::token). p 1. %query p _."
    assert run("%import Tokens. token : type. tick : token. " + demand) == "unresolved\n"
    goal = "%import Tokens. %open Tokens. " + demand
    cert.write_text(run(goal, "--proof", "--bits", "1"))
    assert cert.read_text().strip() == "%check (use Tokens::tock) : (p 1)."
    run(goal, "--verify-proof", cert)

    # Only opened declarations supply clauses. A public fixed field can
    # still have a private definition, and a local spelling stays separate.
    put("Palette", "color : type. ink : color.")
    put("Rules", "%import Palette. hot : Palette::color = Palette::ink. "
        "gate : Palette::color -> nat -> type. take : nat -> type = gate hot. "
        "one : gate hot 1. two : take 2.")
    assert run("%import Rules. %query Rules::take _.") == "unresolved\n"
    own = "%import Rules. local : nat -> type = Rules::take. %query local _."
    assert run(own) == "unresolved\n"
    run(own, "--bits", "-", reject="higher-order")
    opened = "%import Rules. %open Rules. "
    assert run(opened + "%query all take _.") == "Rules::take 1\nRules::take 2\n"
    run(opened + "%query gate Palette::ink _.", reject="unknown LF name")
    assert run("%import Rules. take : nat -> type. local : take 9. "
               "%query all take _.") == "take 9\n"

    # A public child can determine a variable while the underlying
    # constant stays private. A premise can compare it to another alias.
    put("Pigment", "color : type. red : color. blue : color.")
    put("Paint", "%import Pigment. color : type = Pigment::color. "
        "hot : color = Pigment::red. box : color -> color. ink : color = box hot. "
        "pick : color -> type. yes : pick ink. "
        "test : nat -> type. direct : test 0. via : pick (box Pigment::red) -> test 1.")
    put("Other", "%import Pigment. hot : Pigment::color = Pigment::red.")
    paint = "%import Paint. %open Paint. %import Other. "
    found = paint + "%query pick (box X)."
    assert run(found) == "Paint::pick (Paint::box Paint::hot)\n"
    assert run(paint + "%query pick (box Other::hot).") == "Paint::pick (Paint::box Other::hot)\n"
    run(paint + "%query pick (box Pigment::red).", reject="unknown LF name")
    for flags in [(), ("--draw-answers",)]:
        assert sorted(run(paint + "%query all test _.", *flags).splitlines()) == ["Paint::test 0", "Paint::test 1"]
    cert.write_text(run(found, "--proof-graph"))
    run(found, "--verify-proof", cert)
    put("Paint", (d / "Paint.no").read_text().replace("hot : color = Pigment::red",
                                                        "hot : color = Pigment::blue"))
    run(found, "--verify-proof", cert, reject="mismatched LF evidence graph")
    assert run(paint + "%query pick (box Other::hot).") == "no_answer\n"

    # A checked clause can reduce a private application without making
    # the underlying function, arguments or result available to the caller.
    pigment = ("%data hue : type where red : hue. blue : hue. %end. "
               "swap : hue -> hue = x => case x of red => blue | blue => red end.")
    put("Colors", pigment)
    put("Lookup", "%import Colors. hot : Colors::hue = Colors::red. "
        "gate : Colors::hue -> type. ok : gate (Colors::swap Colors::blue).")
    lookup = "%import Lookup. %open Lookup. "
    goal = lookup + "%query gate hot."
    assert run(goal) == "Lookup::gate Lookup::hot\n"
    assert run(lookup + "%query gate _.") == "unresolved\n"
    run(lookup + "%query gate Colors::red.", reject="unknown LF name")
    cert.write_text(run(goal, "--proof-graph"))
    run(goal, "--verify-proof", cert)
    put("Colors", pigment.replace("blue => red", "blue => blue"))
    run(goal, "--verify-proof", cert, reject="mismatch")
    assert run(goal) == "no_answer\n"

    # A public name for one value does not expose the other constructors.
    # A sibling family with identical short names cannot fill those slots.
    put("Colors", pigment)
    put("Twin", pigment)
    put("PaletteView", "%import Colors. tone : type = Colors::hue. "
        "cold : tone = Colors::blue. turn : tone -> tone = Colors::swap. "
        "pick : tone -> type. ok : pick Colors::red.")
    query = "%import PaletteView. %open PaletteView. %query pick (turn X)."
    cert.write_text("%check PaletteView::ok : PaletteView::pick (PaletteView::turn PaletteView::cold).")
    run(query, "--verify-proof", cert)
    assert run(query) == "unresolved\n"
    assert run("%import Twin. %open Twin. " + query) == "unresolved\n"
    assert run("%import Colors. %open Colors. " + query) == (
        "PaletteView::pick (PaletteView::turn Colors::blue)\n")

    # A visible typed alias of a particular index does not expose
    # the underlying constructors until their module is opened.
    put("Shades", "%data shade : nat -> type where red : shade 0. blue : shade 1. %end. "
        "methods : nat & nat = <1,1>.")
    put("ShadeView", "%import Shades. tint : type = Shades::shade 1. cold : tint = Shades::blue. "
        "read : tint -> nat = x => Shades::shade_case {nat} {1} x Shades::methods. "
        "gate : nat -> type. ok : gate 1.")
    query = "%import ShadeView. %open ShadeView. %query gate (read X)."
    cert.write_text("%check ShadeView::ok : ShadeView::gate (ShadeView::read ShadeView::cold).")
    run(query, "--verify-proof", cert)
    assert run(query) == "unresolved\n"
    opened = "%import Shades. %open Shades. " + query
    assert run(opened, "--bits", "0") == "0 [0/2, 1/2) no_answer\n"
    assert run(opened, "--bits", "1") == "1 [1/2, 2/2) ShadeView::gate (ShadeView::read Shades::blue)\n"
    cert.write_text(run(opened, "--proof-graph"))
    run(opened, "--verify-proof", cert)

    # Both orders of equal private and public coordinates can supply
    # the same visible witness without adding a second value choice.
    put("Dyes", "color : type. red : color.")
    put("Mix", "%import Dyes. color : type = Dyes::color. hot : color = Dyes::red. "
        "%data pair : color -> color -> type where "
        "first : pair Dyes::red hot. second : pair hot Dyes::red. %end. "
        "methods : nat & nat = <1,1>. gate : nat -> type. ok : gate 1.")
    query = "%import Mix. %open Mix. %query gate (pair_case {nat} {I} {I} X methods)."
    for bit, name in [(0, "first"), (1, "second")]:
        bits = ("--bits", str(bit))
        assert run(query, *bits) == (
            f"{bit} [{bit}/2, {bit+1}/2) Mix::gate "
            f"(Mix::pair_case {{nat}} {{Mix::hot}} {{Mix::hot}} Mix::{name} Mix::methods)\n")
        cert.write_text(run(query, *bits, "--proof-graph"))
        run(query, "--verify-proof", cert)

    # A public fact can carry a private scalar inside a constructor.
    # Matching the scalar grants no permission to use its private name.
    put("Keys","secret : nat = add 3 4.")
    put("Boxes","%import Keys. box : type. wrap : nat -> box. q : box -> type. "
        "fact : q (wrap Keys::secret). p : nat -> type. ok : p 0. via : q (wrap 7) -> p 1.")
    active="%import Boxes. %open Boxes. "
    all_keys=active+"%query all p _."
    assert sorted(run(all_keys,"--draw-answers").splitlines())==["Boxes::p 0","Boxes::p 1"]
    pinned=active+"%query p 1."
    cert.write_text(run(pinned,"--proof"))
    run(pinned,"--verify-proof",cert)
    run(active+"%query p Keys::secret.",reject="unknown LF name Keys::secret")
    put("Keys","secret : nat = 8.")
    run(pinned,"--verify-proof",cert,reject="type mismatch")
    assert run(all_keys,"--draw-answers").splitlines()==["Boxes::p 0"]
    # A nested caller alias adds a graph dependency of its own.
    put("Keys","secret : nat = 7.")
    put("Aliases","n : nat = 7.")
    scoped=active+"%import Aliases. "
    qualified=scoped+"%query Boxes::q (Boxes::wrap Aliases::n)."
    opened=scoped+"%open Aliases. %query q (wrap n)."
    cert.write_text(run(qualified,"--proof"))
    graph=run(qualified,"--compile-proof",cert)
    cert.write_text(run(opened,"--proof"))
    assert run(opened,"--compile-proof",cert)==graph
    run(scoped+"%query q (wrap Keys::secret).",reject="unknown LF name Keys::secret")
    put("Aliases","n : nat = add 3 4.")
    run(opened,"--verify-proof",cert)
    cert.write_text(graph)
    run(opened,"--verify-proof",cert,reject="mismatched")
    put("Aliases","n : int = 7.")
    run(qualified,reject="nat")
    put("One","%import Two.")
    put("Two","%import One.")
    run("%import One.",reject="import cycle")
    run("%import Main.",reject="import cycle")
    run("%import Nothing.",reject="cannot read module")
    run("%import Base. %import Base.",reject="duplicate module")
    run("%open Base.",reject="before opening")
    put("Bad","%query p 1.")
    run("%import Bad.",reject="imported files")
    put("Bad","bad : nat -o nat = x => 0.")
    run("%import Bad.",reject="Bad line 1")
    put("Modes","r : nat -> nat -> type. %mode r +X -Y. same : r X X.")
    run("%import Modes. %open Modes. other : r X Y.",reject="mode error in other")
    run("%import Modes. %open Modes. %query r 1 _.")
    put("Down","p : nat -> type. %mode p +N. %terminates N (p N).")
    run("%import Down. %open Down. loop : p X -> p X.",reject="does not decrease")
    put("Ctx","a : type. p : type. %block b : block {1 x : a}. %worlds (b) (p).")
    run("%import Ctx. %open Ctx. ok : (a -o p) -> p.")
    run("%import Ctx. %open Ctx. bad : (a -> p) -> p.",reject="inadmissible context")
    run("%import Ctx. q : type. %worlds (Ctx::b) (q). ok : (Ctx::a -o q) -> q.")
    put("Closed","p : type. here : p. %freeze p.")
    run("%import Closed. %open Closed. copy : p = here.")
    run("%import Closed. other : Closed::p.",reject="extends frozen family Closed::p")
    put("Bit","%data bit : type where off : bit. on : bit. %end.")
    assert run("%import Bit. %norm case Bit::off of Bit::on => 1 | Bit::off => 0 end : nat.").endswith("= 0\n")
    assert run("%import Bit. %open Bit. %norm case on of on => 1 | off => 0 end : nat.").endswith("= 1\n")
    examples=Path(__file__).resolve().parents[1]/"examples"
    put("Modal",(examples/"Modal.no").read_text())
    demo=(examples/"modalities.no").read_text()
    answer=run(demo)
    assert answer.count("ok %norm = 42\n")==4 and "ok dualDup" in answer,answer
    run(demo.replace("a r p x agree => agree.", "a r p x agree => refl r (snd p (ur x) r x)."),
        reject="type mismatch")
    modal="%import Modal. %open Modal. "
    assert all(f"ok %norm = {n}\n" in answer for n in [40,41,43,44])
    assert "ok apart_l" in answer and "ok apart_r" in answer
    cert.write_text(run(demo,"--proof"))
    assert run(demo,"--verify-proof",cert).startswith("verified 2")
    # Preserving the three cuts does not identify the alternatives
    # offered by a raw map. A neutral map has no such conversion.
    adjunction=(examples/"adjunction.no").read_text()
    cuts=run(adjunction+"""
        %check refl nat 43 : eq nat output 43.
        %norm eval 1 (fst fault 2) : nat.
        %norm eval 2 (snd fault 1) : nat.
    """)
    assert "ok %norm = 42\n" in cuts
    assert cuts.splitlines()[-2:] == ["ok %norm = 3","ok %norm = 2"]
    run(adjunction+"%check plusOK : fieldsAgree nat reader nat reader nat eval eval fault.",
        reject="type mismatch")
    # A constructor view gives a proof for this package. Conversion
    # alone still cannot restore an arbitrary neutral input.
    run(adjunction+"""
        eta : pi (0 a b : type) (0 p : tensor a b).
          eq (tensor a b) (unpack p (x y => tensorI x y)) p =
          a b p => refl (tensor a b) p.
    """,reject="type mismatch")
    run(adjunction+"""
        bad : pi (0 a b c : type) (0 f : uncurried a b c)
          (0 x : a) (0 y : b) (0 n : not c).
          eq void (fst (snd (tensorCuts a b c f x y n)))
                  (snd (snd (tensorCuts a b c f x y n))) =
          a b c f x y n => refl void (fst (snd (tensorCuts a b c f x y n))).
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
    run(laws+"bad = certify pair pair lossy (id_laws pair).",reject="type mismatch")
    assert "ok %norm = 46\n" in verified and "ok %norm = 47\n" in verified
    for name in ["remember","swap_laws","transpose_twice","project_twice","no_inverse"]:
        assert "ok "+name+"\n" in verified
    assert "ok %norm = 48\n" in verified
    run(laws.replace("left_law g -> void","left_law g -o void"),reject="unavailable")
    run(modal+"bad : pi (0 i : iso nat nat). nat = i => i 0.",reject="erased variable in live term")
    run(modal+"%use foundation. bad : pi (0 i : iso nat ()). type = i => eq nat (inv i (i unit)) 1.",
        reject="expected nat, inferred ()")
    run(modal+"bad : iso nat nat -o nat -o nat = i x => inv i (i x).",reject="unavailable")
    run(modal+"bad : lol nat nat -o lol nat nat -o iso nat nat = f g => <g, f>.",
        reject="additive branches leave different resources")
    run(modal+"bad : iso nat nat -o bang (iso nat nat) = i => ur i.",reject="unavailable")
    run(modal+"bad : iso nat nat -o nat = i => add (i 1) (inv i 2).", reject="unavailable")
    run(modal+"take : (nat -o nat) -o nat. ok : iso nat nat -o nat = i => take i.")
    run(modal+"take : (nat -o nat) -> nat. bad : iso nat nat -o nat = i => take i.", reject="unavailable")
    run(modal+"bad : (nat -o nat) -o lol nat nat = f => f.",reject="type mismatch")
    run(modal+"bad : lol nat nat -o iso nat nat = f => f.",reject="type mismatch")
    run(modal+"bad : iso nat () -o (() -o nat) = i => i.",reject="type mismatch")
    assert all(f"ok %norm = {n}\n" in answer for n in [51,52,53])
    run(modal+"bad : ((nat -o nat) & (nat -o nat)) -o nat = f => f 1.", reject="application expects")
    run(modal+"%apply iso = fst fst.",reject="requires a local family")
    run("%import Modal. %norm Modal::iso_id nat 8 : nat.")
    run(modal+"bad : nat -o bang nat = x => ur x.",reject="unavailable")
    run(modal+"bad : whyNot nat -o not nat -o nat = q n => q nat n.",reject="unavailable")
    run(modal+"bad : whyNot nat -o not nat -> nat = q n => add (q nat n) (q nat n).",
        reject="unavailable")
    run(modal+"bad : parBy (whyNotBy nat) (bang nat) (whyNotBy nat) (bang nat) -o "
        "(pi (0 r : type). nat -o r) = p r n => snd p (ur n) r n.",reject="unavailable")
    run(modal+"bad : whyNot nat -o type = q => q type.",reject="expected type, inferred kind")
    run(modal+"bad : nat -o par (not nat) nat = x => <n => n, y => add x y>.",
        reject="additive branches leave different resources")
    run(modal+"bad : whyNot nat -o not (bang (not nat)) = q => q.",reject="type mismatch")
print(f"Modules: {runs} runs, scopes, imports, visibility, cycles and replay passed")

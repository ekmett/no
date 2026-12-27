"""A wire-level client. Disk imports live in a private temporary directory."""
from pathlib import Path
import json
import os
import select
import subprocess
import sys
import tempfile

examples=Path(__file__).resolve().parents[1]/"examples"
binary=Path(sys.argv[1]).resolve()
uri="untitled:No-λ-🦀"
td={"uri":uri}
checks=0
incoming=bytearray()

def pos(line,col):
    return {"line":line,"character":col}


def span(line,start,stop):
    return {"start":pos(line,start),"end":pos(line,stop)}


def frame(raw):
    head=f"Content-Length: {len(raw)}\r\nContent-Type: application/vscode-jsonrpc; charset=utf-8\r\n\r\n"
    server.stdin.write(head.encode("ascii")+raw)
    server.stdin.flush()


def send(method,params,ident=None,escaped=False):
    msg={"jsonrpc":"2.0","method":method,"params":params}
    if ident is not None:
        msg["id"]=ident
    frame(json.dumps(msg,ensure_ascii=escaped).encode("utf-8"))


def receive():
    global checks
    checks+=1
    # A single write can make several diagnostics available together.
    # Poll only if the explicit buffer does not already hold a full frame.
    def more():
        assert select.select([server.stdout],[],[],10)[0],("LSP timeout",checks)
        chunk=os.read(server.stdout.fileno(),65536)
        assert chunk,("unexpected EOF",checks,server.poll())
        incoming.extend(chunk)
    while b"\r\n\r\n" not in incoming:
        more()
    offset=incoming.index(b"\r\n\r\n")
    header=incoming[:offset]
    assert header.startswith(b"Content-Length: "),(header,server.poll())
    length=int(header.split(b":",1)[1])
    start=offset+4
    while len(incoming)<start+length:
        more()
    data=incoming[start:start+length]
    del incoming[:start+length]
    msg=json.loads(data)
    assert msg["jsonrpc"]=="2.0"
    return msg


def request(method,params,err=None):
    key=f'id"{checks}\\λ' if checks%2 else checks
    send(method,params,key,escaped=True)
    result=receive()
    assert result["id"]==key, result
    if err is not None:
        assert result["error"]["code"]==err, result
        return
    assert "result" in result,result
    return result["result"]


def doc(method,**kwargs):
    return request("textDocument/"+method,{"textDocument":td,**kwargs})


def diagnostics(version):
    msg=receive()
    assert msg["method"]=="textDocument/publishDiagnostics",msg
    p=msg["params"]
    assert p["uri"]==uri and p["version"]==version
    return p["diagnostics"]


def open_doc(s,v=1):
    send("textDocument/didOpen",{"textDocument":{**td,"version":v,"text":s,"languageId":"no"}},escaped=True)
    return diagnostics(v)


def change(v,changes):
    send("textDocument/didChange",{"textDocument":{**td,"version":v},"contentChanges":changes})
    return diagnostics(v)


def replace(v,s):
    return change(v,[{"text":s}])


def close(v):
    send("textDocument/didClose",{"textDocument":td})
    assert diagnostics(v)==[]


def continuation():
    prefix = ("%use foundation\na : type\nx : a\ny : a\n"
              "p : a -> type\npx : p x\npy : p y\n%synth first : a\n"
              "alias : a = first\n%synth second : p alias\n")
    def law(name):
        return f"needs : eq a alias {name} = refl a {name}\n"

    def selected(version, name):
        for line, value in [(7, name), (9, "p" + name)]:
            action, = doc("codeAction", range=span(line, 0, 3), context={"diagnostics": []})
            edit, = action["edit"]["documentChanges"]
            assert edit["textDocument"] == {**td, "version": version}
            replacement, = edit["edits"]
            assert replacement["newText"].endswith(" = " + value), replacement
        assert doc("definition", position=pos(8, 13)) == [{"uri": uri, "range": span(7, 7, 12)}]

    # Only the last declaration changes. Earlier generated definitions
    # must remain open to its constraints, including after an undo.
    assert open_doc(prefix + law("x")) == []
    selected(1, "x")
    assert replace(2, prefix + law("y")) == []
    selected(2, "y")
    assert replace(3, prefix + law("x")) == []
    selected(3, "x")
    conflict, = replace(4, prefix + law("y") + law("x").replace("needs", "also"))
    assert conflict["range"]["start"]["line"] == 11 and "type mismatch" in conflict["message"]
    assert replace(5, prefix + law("y")) == []
    selected(5, "y")
    close(5)
    assert open_doc(prefix + law("y")) == []
    selected(1, "y")
    assert replace(2, prefix) == []
    selected(2, "x")
    close(2)


def layout():
    # Both case closures and the declaration boundary share the last
    # physical name's end at EOF. Navigation must still land on that name.
    source=("%data bit : type where\n"
            "  off : bit\n"
            "  on : bit\n"
            "pick : bit -> bit -> bit = a b => case a of\n"
            "  off => off\n"
            "  on => case b of\n"
            "    off => on\n"
            "    on => off")
    assert open_doc(source)==[]
    lines=source.splitlines()
    last=len(lines[-1])
    cursor=pos(7,last)
    symbol=next(s for s in doc("documentSymbol") if s["name"]=="pick")
    assert symbol["range"]=={"start":pos(3,0),"end":cursor}
    assert doc("definition",position=cursor)==[{"uri":uri,"range":span(1,2,5)}]
    assert doc("prepareRename",position=cursor)==span(7,last-3,last)
    edits=doc("rename",position=cursor,newName="unlit")["documentChanges"][0]["edits"]
    assert all(lines[e["range"]["start"]["line"]][e["range"]["start"]["character"]:
               e["range"]["end"]["character"]]=="off" for e in edits)
    assert span(7,last-3,last) in [e["range"] for e in edits]
    tokens=doc("semanticTokens/full")["data"]
    line=col=0
    for i in range(0,len(tokens),5):
        dl,dc,n=tokens[i:i+3]
        line+=dl
        col=dc if dl else col+dc
        assert n>0 and col+n<=len(lines[line])
    assert doc("formatting",options={"tabSize":2,"insertSpaces":True})==[]
    assert change(2,[{"range":e["range"],"text":e["newText"]} for e in reversed(edits)])==[]
    assert doc("definition",position=pos(7,last+2))[0]["range"]==span(1,2,7)
    # Whitespace-only indentation changes can merge declarations. Changing
    # back must restore the checked suffix and its binding identities.
    assert replace(3,"a = 1\nb = a")==[]
    assert change(4,[{"range":span(1,0,0),"text":"  "}])
    assert change(5,[{"range":span(1,0,2),"text":""}])==[]
    assert doc("definition",position=pos(1,5))[0]["range"]==span(0,0,1)
    # A physical period must not reuse a matching virtual boundary.
    bad=change(6,[{"range":span(0,5,5),"text":"."}])
    assert bad[0]["range"]==span(0,5,6),bad
    assert change(7,[{"range":span(0,5,6),"text":""}])==[]
    assert doc("documentSymbol")[-1]["range"]==span(1,0,5)
    # An unfinished declaration ends at an insertion point, never inside
    # the following name or past EOF. A valid suffix remains navigable.
    assert replace(8,"a =")[0]["range"]==span(0,3,3)
    assert replace(9,"a =\r\nb = 2")[0]["range"]==span(0,3,3)
    assert [s["name"] for s in doc("documentSymbol")]==["b"]
    # Recovery skips the rest of a broken data block. An indented
    # constructor cannot become an independent top-level declaration.
    errors=replace(10,"%data bit : type where\n  bad : missing\n  tail : nat\nnext = 1")
    assert len(errors)==1 and "missing" in errors[0]["message"],errors
    assert [s["name"] for s in doc("documentSymbol")]==["next"]
    close(10)


def equations():
    # Extending a checked signature must rewind that signature, including
    # its inferred binders. A signature and its equation form one symbol.
    sig="copy : A -o A"
    equation="copy x = x"
    source=sig+"\n"+equation
    assert open_doc(sig)==[]
    assert change(2,[{"range":span(0,len(sig),len(sig)),"text":"\n"+equation}])==[]
    sym,=doc("documentSymbol")
    assert sym["range"]=={"start":pos(0,0),"end":pos(1,len(equation))}
    assert doc("hover",position=pos(1,0))["contents"]["value"]=="copy : {0 A : type}. A ⊸ A"
    assert doc("definition",position=pos(1,1))[0]["range"]==span(0,0,4)
    assert doc("definition",position=pos(1,len(equation)))[0]["range"]==span(1,5,6)
    action,=doc("codeAction",range=span(1,0,4),context={"diagnostics":[]})
    edits=action["edit"]["documentChanges"][0]["edits"]
    assert change(3,[{"range":e["range"],"text":e["newText"]} for e in edits])==[]
    assert doc("definition",position=pos(1,len("copy A x = x")))[0]["range"]==span(1,7,8)
    assert replace(4,sig)==[]
    assert replace(5,source+"\nuse = copy 3")==[]
    edits=doc("rename",position=pos(1,1),newName="identity")["documentChanges"][0]["edits"]
    assert [e["range"] for e in edits]==[span(0,0,4),span(1,0,4),span(2,6,10)]
    # A rejected signature cannot leave its equation as a fresh definition.
    assert replace(6,"bad : missing\nbad = 1\nok = 2")
    assert [s["name"] for s in doc("documentSymbol")]==["ok"]
    ds=replace(7,"same : nat -o nat\nsame x = _")
    assert ds[0]["range"]==span(1,9,10)
    fix,=doc("codeAction",range=ds[0]["range"],context={"diagnostics":ds})
    edit,=fix["edit"]["documentChanges"][0]["edits"]
    assert edit=={"range":span(1,9,10),"newText":"x"}
    assert change(8,[{"range":edit["range"],"text":"x"}])==[]
    close(8)


def public_bindings():
    # A modifier is never the declaration name. A checked rewrite of
    # a tactic result should keep its publication marker.
    sig = "square : nat -> nat"
    assert open_doc(sig) == []
    body = "\npublic square x = mul x x\npublic %synth ident : A -o A"
    assert change(2, [{"range": span(0, len(sig), len(sig)), "text": body}]) == []
    assert [s["name"] for s in doc("documentSymbol")] == ["square", "ident"]
    assert doc("definition", position=pos(1, 8))[0]["range"] == span(0, 0, 6)
    assert doc("prepareRename", position=pos(1, 1)) is None
    actions = doc("codeAction", range=span(2, 0, 7), context={"diagnostics": []})
    edits = [action["edit"]["documentChanges"][0]["edits"] for action in actions]
    assert any(len(es) == 1 and es[0]["newText"].startswith("public ident : {0 A : type}. A ⊸ A = ") for es in edits), edits
    assert replace(3, "public : nat -> nat\npublic x = x\na = public 1") == []
    assert doc("definition", position=pos(2, 5))[0]["range"] == span(0, 0, 6)
    close(3)


def local_bindings():
    # A local definition shadows a global. Renaming it to x would still
    # typecheck but capture the use of the equation argument.
    body="f x = let y = 2 in add x y"
    text="y = 0\nf : nat -> nat\n"+body+"\nz = y"
    assert open_doc(text)==[]
    local=body.index("y")
    last=body.rindex("y")
    assert doc("definition",position=pos(2,last))[0]["range"]==span(2,local,local+1)
    assert doc("definition",position=pos(3,5))[0]["range"]==span(0,0,1)
    assert len(doc("documentHighlight",position=pos(2,2)))==2
    request("textDocument/rename",{"textDocument":td,"position":pos(2,local),"newName":"x"},-32602)
    edits=doc("rename",position=pos(2,last),newName="step")["documentChanges"][0]["edits"]
    assert [e["range"] for e in edits]==[span(2,i,i+1) for i in (local,last)]
    assert change(2,[{"range":e["range"],"text":e["newText"]} for e in reversed(edits)])==[]
    assert [s["name"] for s in doc("documentSymbol")]==["y","f","z"]
    # The where group sees the equation parameter a and the global x.
    # The lambda's x is private to the right-hand side.
    scoped=("x = 7\ng : nat -> nat -> nat\n"
            "g a = x => add x saved\n"
            "  where\n"
            "    saved = plus x\n"
            "    plus : nat -> nat\n"
            "    plus b = add a b")
    assert replace(3,scoped)==[]
    assert doc("definition",position=pos(2,15))[0]["range"]==span(2,6,7)
    assert doc("definition",position=pos(4,17))[0]["range"]==span(0,0,1)
    assert doc("definition",position=pos(6,17))[0]["range"]==span(2,2,3)
    assert doc("definition",position=pos(6,20))[0]["range"]==span(6,9,10)
    assert doc("definition",position=pos(2,18))[0]["range"]==span(4,4,9)
    assert doc("definition",position=pos(4,12))[0]["range"]==span(5,4,8)
    edits=doc("rename",position=pos(6,5),newName="increase")["documentChanges"][0]["edits"]
    assert [e["range"] for e in edits]==[span(4,12,16),span(5,4,8),span(6,4,8)]
    assert change(4,[{"range":e["range"],"text":e["newText"]} for e in reversed(edits)])==[]
    assert doc("definition",position=pos(6,21))[0]["range"]==span(2,2,3)
    broken=scoped.split("\n",1)[1]+"\nlater = 0"
    ds=replace(5,broken)
    assert len(ds)==1 and "unknown LF name x" in ds[0]["message"],ds
    assert ds[0]["range"]==span(3,17,18)
    assert [s["name"] for s in doc("documentSymbol")]==["later"]
    assert replace(6,scoped)==[]
    assert doc("definition",position=pos(4,17))[0]["range"]==span(0,0,1)
    ds=replace(7,scoped+"\n    saved = 3")
    assert ds[0]["range"]==span(7,4,9),ds
    sig="f : let t = nat in t -> t"
    assert replace(8,sig+"\nf b = q\n  where\n    q = b")==[]
    assert doc("hover",position=pos(1,0))["contents"]["value"]==sig
    for word in ["let","in","where"]:
        request("textDocument/rename",{"textDocument":td,"position":pos(1,2),"newName":word},-32602)
    # Only the second 'of' introduces the arms. Renaming the first must
    # preserve it, and a mode label may still spell a reserved word.
    case="pick : bit = case of of"
    src=("%data bit : type where\n  off : bit\n  on : bit\nof = off\n"
         +case+"\n  off => of\n  on => off\nrel : nat -> nat -> type\n%mode rel +in -out")
    assert replace(9,src)==[]
    assert doc("definition",position=pos(4,case.index("of")))[0]["range"]==span(3,0,2)
    assert doc("prepareRename",position=pos(4,case.rindex("of"))) is None
    # The +in label remains a parameter in semantic highlighting.
    assert doc("semanticTokens/range",range=span(8,11,13))["data"][3]==2
    edits=doc("rename",position=pos(3,0),newName="chosen")["documentChanges"][0]["edits"]
    assert len(edits)==3
    assert change(10,[{"range":e["range"],"text":e["newText"]} for e in reversed(edits)])==[]
    close(10)


def classes():
    global uri, td
    previous = uri, td
    base = ("color : type\nred : color\nblue : color\nflip : color -o color\n"
            "%class action a where\n  start : a\n  step : a -o a\n"
            "%instance action color where\n  start = red\n  step step = flip step")
    live = (base + "\ncurrent : color = step start\n"
            "expected : color -> type\ngiven : expected red\nchecked : expected start = given")
    for bird in (False, True):
        uri = "file:///private/action." + ("lno" if bird else "no")
        td = {"uri": uri}
        def code(s):
            if not bird:
                return s
            return "start in prose 🦀\n\n" + "\n".join("> " + row for row in s.splitlines())

        def point(line, col):
            return pos(line + 2*bird, col + 2*bird)

        def where(line, a, b):
            return {"start": point(line, a), "end": point(line, b)}

        assert open_doc(code(live)) == []
        syms = doc("documentSymbol")
        assert [(e["name"], e["kind"]) for e in syms[4:7]] == [
            ("action", 5), ("start", 6), ("step", 6)]
        assert [e["name"] for e in syms[7:]] == ["current", "expected", "given", "checked"]
        assert doc("definition", position=point(7, 11)) == [{"uri": uri, "range": where(4,7,13)}]
        assert doc("definition", position=point(9, 4))[0]["range"] == where(6,2,6)
        assert doc("definition", position=point(9, 20))[0]["range"] == where(9,7,11)
        assert doc("definition", position=point(6, 14))[0]["range"] == where(4,14,15)
        assert doc("hover", position=point(5,10))["contents"]["value"] == "a : type"
        assert doc("hover", position=point(8,3))["contents"]["value"] == "start : a"
        assert doc("semanticTokens/range", range=where(6,2,6))["data"][-2:] == [4,1]
        assert doc("semanticTokens/range", range=where(9,2,6))["data"][-2:] == [4,0]
        methods = doc("completion", position=point(9,3))
        assert {(m["label"], m["kind"]) for m in methods} == {("start",2),("step",2)}
        labels = [item["label"] for item in doc("completion", position=point(10,0))]
        assert set(labels) >= {"%class", "%instance", "action", "start", "step"}
        assert not any(label.startswith("@") for label in labels)
        assert len(doc("documentHighlight", position=point(9, 2))) == 3
        edits, = doc("rename", position=point(9, 2), newName="advance")["documentChanges"]
        assert [e["range"] for e in edits["edits"]] == [where(6,2,6),where(9,2,6),where(10,18,22)]
        family, = doc("rename", position=point(7,12), newName="move")["documentChanges"]
        assert [e["range"] for e in family["edits"]] == [where(4,7,13),where(7,10,16)]
        carrier, = doc("rename", position=point(5,10), newName="t")["documentChanges"]
        assert [e["range"] for e in carrier["edits"]] == [
            where(4,14,15), where(5,10,11), where(6,9,10), where(6,14,15)]
        request("textDocument/rename", {"textDocument":td, "position":point(9,3),
                                       "newName":"flip"}, -32602)
        # Changing only the selected dictionary must recheck the unchanged
        # dependent declaration, including after an earlier failed check.
        ds = change(2, [{"range": where(8,10,13), "text":"blue"}])
        assert len(ds) == 1 and "type mismatch" in ds[0]["message"], ds
        assert ds[0]["range"]["start"]["line"] == point(13,0)["line"]
        assert "checked" not in {s["name"] for s in doc("documentSymbol")}
        assert change(3, [{"range": where(8,10,14), "text":"red"}]) == []
        assert doc("definition", position=point(10,19))[0]["range"] == where(6,2,6)
        for v,(bad,message,site) in enumerate([
                (base.replace("step : a", "start : a"), "duplicate LF name", where(6,2,7)),
                (base.replace("start = red", "start = 3"), "type mismatch", where(8,2,7)),
                (base.replace("  start = red\n", ""), "missing instance method", where(7,10,16)),
                (base.replace("start = red", "red = red"), "unknown instance method", where(8,2,5)),
                (base.replace("step step = flip step", "start = blue"), "duplicate instance method", where(9,2,7))], 4):
            ds = replace(v, code(bad + "\nsuffix = 1"))
            assert any(message in e["message"] and e["range"] == site for e in ds), (v,ds)
            assert doc("documentSymbol")[-1]["name"] == "suffix"
            if message == "unknown instance method":
                assert doc("definition", position=point(8,3)) is None
                assert doc("completion", position=point(8,3)) == methods
        assert replace(v+1, code(live)) == []
        # Exercise a compact arrow between names in both file formats.
        sig = "copy : A⊸A"
        assert replace(v+2, code(sig)) == []
        data = doc("semanticTokens/range", range=where(0,8,10))["data"]
        arrow = point(0,8)
        assert data == [arrow["line"],arrow["character"],1,7,0, 0,1,1,3,0], data
        assert doc("definition", position=point(0,9))[0]["range"] == where(0,7,8)
        edits = doc("rename", position=point(0,9), newName="Element")["documentChanges"][0]
        assert [e["range"] for e in edits["edits"]] == [where(0,i,i+1) for i in (7,9)]
        assert change(v+3, [{"range":where(0,8,9), "text":"-o"}]) == []
        assert doc("prepareRename", position=point(0,10)) == where(0,10,11)
        assert doc("hover", position=point(0,1))["contents"]["value"] == "copy : {0 A : type}. A⊸A"
        assert change(v+4, [{"range":where(0,8,10), "text":"⊸"}]) == []
        assert doc("prepareRename", position=point(0,9)) == where(0,9,10)
        spaces = doc("rangeFormatting", range=where(0,7,10),
                     options={"tabSize":2,"insertSpaces":True})
        assert spaces == [{"range":where(0,i,i), "newText":" "} for i in (8,9)]
        # Only the inferred carrier gets a new lambda. The class names
        # resolve at their written sites, even beside a literal list.
        constrained = (base + "\ntwice : [action A]. A ⊸ A\ntwice x = step (step x)\n"
                       "once : {A} -> [action A]. A ⊸ A = x => step x\n"
                       "order : {w d : nat}. lt w d -> lt w d\n"
                       "%class show a where\n  display : a ⊸ nat\n"
                       "mixed : {0 a : type}, [action a, show a]. a ⊸ nat\n"
                       "mixed a x = display (step x)\n%use lists\n"
                       "many : [action A]. A -> list A = x => [step x, step x]\n"
                       "call : color = twice red")
        ds = replace(v+5, code(constrained))
        assert ds == [], ds
        detail = "twice : {0 A : type}. [action A]. A ⊸ A"
        assert doc("hover", position=point(11,1))["contents"]["value"] == detail
        assert doc("hover", position=point(20,15))["contents"]["value"] == detail
        assert doc("definition", position=point(10,9))[0]["range"] == where(4,7,13)
        assert doc("definition", position=point(11,21))[0]["range"] == where(11,6,7)
        assert doc("prepareRename", position=point(10,8)) is None
        assert doc("definition", position=point(13,24))[0]["range"] == where(13,9,10)
        assert doc("definition", position=point(13,26))[0]["range"] == where(13,11,12)
        assert doc("definition", position=point(16,33))[0]["range"] == where(14,7,11)
        assert doc("definition", position=point(16,38))[0]["range"] == where(16,11,12)
        assert doc("definition", position=point(19,52))[0]["range"] == where(19,33,34)
        steps = doc("references", position=point(11,16), context={"includeDeclaration":True})
        assert len(steps) == 8 and all(r["uri"] == uri for r in steps), steps
        refs = doc("rename", position=point(10,24), newName="Element")["documentChanges"][0]
        assert [e["range"] for e in refs["edits"]] == [where(10,i,i+1) for i in (16,20,24)]
        completions = doc("completion", position=point(13,0))
        assert next(i for i in completions if i["label"]=="twice")["detail"] == detail
        assert not any(i["label"].startswith("@") for i in completions)
        for version, row, text, prefix in [(v+6,10," A","{0 A : type}. "),
                                           (v+7,12,"A => ","{0 A : type}.")]:
            action, = doc("codeAction", range=where(row,0,2), context={"diagnostics":[]})
            edits = action["edit"]["documentChanges"][0]["edits"]
            assert [e["newText"] for e in edits] == [text, prefix]
            assert change(version, [{"range":e["range"], "text":e["newText"]} for e in edits]) == []
        prefixed = "relay : Πx : A. A = λx => x # λx Πx"
        ds = replace(v+8, code(prefixed))
        assert ds == [], ds
        for i in (8,20):
            keyword = point(0,i)
            data = doc("semanticTokens/range", range=where(0,i,i+2))["data"]
            assert data == [keyword["line"],keyword["character"],1,0,0, 0,1,1,2,1], data
            assert doc("prepareRename", position=keyword) is None
        assert doc("semanticTokens/range", range=where(0,28,len(prefixed)))["data"] == []
        assert doc("definition", position=point(0,26))[0]["range"] == where(0,21,22)
        refs = doc("rename", position=point(0,21), newName="arg")["documentChanges"][0]
        assert [e["range"] for e in refs["edits"]] == [where(0,i,i+1) for i in (21,26)]
        assert doc("formatting", options={"tabSize":2,"insertSpaces":True}) == []
        synthesis = "%class make a where\n  seed : a\n%synth give : [make A]. A"
        assert replace(v+9, code(synthesis)) == []
        actions = doc("codeAction", range=where(2,0,6), context={"diagnostics":[]})
        definition, = [a for a in actions if "checked definition" in a["title"]]
        edit, = definition["edit"]["documentChanges"][0]["edits"]
        assert edit["newText"] == "give : {0 A : type}. [make A]. A = x => seed", edit
        assert change(v+10, [{"range":edit["range"], "text":edit["newText"]}]) == []
        close(v+10)
    uri, td = previous


def literate():
    global uri, td
    previous = uri, td
    uri = "file:///private/literate.lno?revision=7#test"
    td = {"uri": uri}

    def apply(version, edits):
        edits = list(edits)
        # No edit may touch a marker, a fence or an intervening line.
        assert all(e["range"]["start"]["line"] == e["range"]["end"]["line"] for e in edits)
        changes = [{"range": e["range"], "text": e["newText"]} for e in edits]
        assert change(version, changes) == []

    def action(line, start, stop):
        item, = doc("codeAction", range=span(line, start, stop), context={"diagnostics": []})
        patch, = item["edit"]["documentChanges"]
        assert patch["textDocument"]["uri"] == uri
        return patch["edits"]

    # The declaration spans two Bird blocks. Hover and refactoring
    # must preserve the intermediate discussion and both leading >s.
    text = ("🦀 %import forged\r\n\r\n> alpha : type\r\n> %synth ident :\r\n\r\n"
            "ident = missing\r\n\r\n>   alpha -o alpha\r\n> use : alpha -o alpha = ident\r\n>")
    assert open_doc(text) == []
    assert [s["name"] for s in doc("documentSymbol")] == ["alpha", "ident", "use"]
    assert doc("completion", position=pos(0, 1)) == []  # Inside a prose surrogate pair.
    assert doc("completion", position=pos(5, 3)) == []
    assert doc("completion", position=pos(2, 0)) == []
    assert any(t["label"] == "ident" for t in doc("completion", position=pos(9, 1)))
    assert doc("hover", position=pos(5, 2)) is None
    assert doc("prepareRename", position=pos(5, 0)) is None
    assert doc("codeAction", range=span(5, 0, 4), context={"diagnostics": []}) == []
    assert doc("semanticTokens/range", range=span(5, 0, 16))["data"] == []
    assert doc("semanticTokens/range", range=span(2, 0, 14))["data"][:3] == [2, 2, 5]
    hover = doc("hover", position=pos(8, 26))["contents"]["value"]
    assert "ident : alpha ⊸ alpha" in hover and "missing" not in hover, hover
    assert doc("definition", position=pos(8, 26))[0]["range"] == span(3, 9, 14)
    edits = action(3, 2, 8)
    assert len(edits) == 2 and all(e["range"]["start"]["character"] > 0 for e in edits)
    apply(2, edits)
    assert doc("definition", position=pos(8, 26))[0]["range"] == span(3, 2, 7)
    rename, = doc("rename", position=pos(3, 3), newName="copy")["documentChanges"]
    assert [e["range"] for e in rename["edits"]] == [span(3, 2, 7), span(8, 25, 30)]
    apply(3, reversed(rename["edits"]))
    # The first edit spans one Unicode scalar but two UTF-16 units.
    assert change(4, [{"range": span(0, 0, 2), "text": "🦀🦀\nA second line."}]) == []
    assert doc("definition", position=pos(9, 26))[0]["range"] == span(4, 2, 6)

    ds = replace(5, "Prose\n\n> copy : A -o A = _")
    assert ds[0]["range"] == span(2, 18, 19), ds
    apply(6, action(2, 18, 19))
    assert doc("documentSymbol")[0]["name"] == "copy"
    assert replace(7, "Only 🦀 prose\n%import missing") == []
    assert doc("completion", position=pos(1, 4)) == [] and doc("documentSymbol") == []

    # A LaTeX block keeps its actual columns. Formatting and inferred
    # binder edits must ignore the prose and both delimiter lines.
    latex = ("x : void = _\n\\begin{code}\nid : A -o A\nid x = x\n"
             "a:nat=1\n\\end{code}\n%query missing")
    assert replace(8, latex) == []
    assert not doc("completion", position=pos(1, 5))
    assert not doc("completion", position=pos(5, 2))
    assert doc("definition", position=pos(3, 7))[0]["range"] == span(3, 3, 4)
    edits = doc("formatting", options={"tabSize": 2, "insertSpaces": True})
    assert edits and all(e["range"]["start"]["line"] == 4 for e in edits)
    apply(9, reversed(edits))
    apply(10, action(2, 0, 2))
    assert doc("definition", position=pos(3, 9))[0]["range"] == span(3, 5, 6)
    ds = change(11, [{"range": span(5, 0, 10), "text": ""}])
    assert ds and ds[0]["range"]["start"]["line"] == 1, ds
    assert change(12, [{"range": span(5, 0, 0), "text": "\\end{code}"}]) == []
    # The heading itself may straddle prose. A rewrite replaces only
    # written tokens on the two code lines.
    assert replace(13, "> %synth\n\n🦀 Prose\n\n>   ident : nat -o nat") == []
    edits = action(0, 2, 8)
    assert {e["range"]["start"]["line"] for e in edits} == {0, 4}
    assert all(e["range"]["start"]["character"] >= 2 for e in edits)
    apply(14, edits)
    assert doc("documentSymbol")[0]["name"] == "ident"
    assert change(15, [{"range": span(2, 3, 8), "text": "Still prose"}]) == []
    close(15)

    # The same deep refinement must work as a synthesis directive and
    # as a hole. Recheck the edit after undo and on a cold open.
    relays = (examples / "relays.lno").read_text()
    row = next(i for i, line in enumerate(relays.splitlines()) if line.startswith("> %synth relays"))
    assert open_doc(relays) == []
    apply(2, action(row, 2, 8))
    hole = relays.replace("%synth relays", "relays").replace("b4)\n", "b4) = _\n")

    def quickfix(version, ds):
        missing, = ds
        assert "Missing body of relays" in missing["message"]
        fix, = doc("codeAction", range=missing["range"], context={"only": ["quickfix"], "diagnostics": ds})
        edit, = fix["edit"]["documentChanges"]
        assert edit["textDocument"] == {**td, "version": version}
        apply(version + 1, edit["edits"])

    quickfix(3, replace(3, hole))
    quickfix(5, replace(5, hole))
    close(6)
    quickfix(7, open_doc(hole, 7))
    close(8)
    uri, td = previous


def disk_overlay():
    # Opening an unchanged dependency preserves its bindings. Moving its
    # literate source changes only the positions and the version in edits.
    root = Path(cwd) / "overlay"
    root.mkdir()
    api, lib, main = ((root / name).as_uri() for name in ("api.no", "lib.lno", "main.no"))
    (root / "api.no").write_text("%class action a where\n  step : a -o a\n")
    text = ("step in prose 🦀\n\n> %import api\n> color : type\n> step : color -o color\n"
            "> %instance api::action color where\n>   step x = step x\n> id : A -o A\n> id x = x\n"
            "> hue : color -> type\n> witness : hue C\n")
    (root / "lib.lno").write_text(text)
    opening(main, "%import lib\n%import api\n%open lib\ncall : color -o color\ncall f = id (api::step f)\n")
    assert message(main, 1) == []

    def check(row, version):
        assert at(lib, "hover", row, 5)["contents"]["value"] == "api::step : a ⊸ a"
        assert at(lib, "hover", row, 14)["contents"]["value"] == "step : color ⊸ color"
        assert at(lib, "hover", row+4, 16)["contents"]["value"] == "C : color (inferred, quantity 0)"
        assert at(main, "hover", 4, 10)["contents"]["value"] == "lib::id : {0 A : type}. A ⊸ A"
        refs = at(main, "references", 4, 20, context={"includeDeclaration": True})
        sites = {api: span(1, 2, 6), lib: span(row, 4, 8), main: span(4, 13, 22)}
        assert len(refs) == 3 and {r["uri"]: r["range"] for r in refs} == sites, refs
        patches = at(lib, "rename", row, 5, newName="advance")["documentChanges"]
        local, = [p for p in patches if p["textDocument"]["uri"] == lib]
        assert local["textDocument"]["version"] == version
        assert local["edits"] == [{"range": sites[lib], "newText": "advance"}]
        # Renaming id to f would capture its use in the importer.
        request("textDocument/rename", {"textDocument": {"uri": lib},
                 "position": pos(row+1, 3), "newName": "f"}, -32602)

    check(6, None)
    opening(lib, text)
    assert message(lib, 1) == []
    check(6, 1)
    assert edited(lib, 2, "More prose\n" + text) == []
    check(7, 2)
    send("textDocument/didClose", {"textDocument": {"uri": lib}})
    assert message(lib, 2) == []
    check(6, None)
    send("textDocument/didClose", {"textDocument": {"uri": main}})
    assert message(main, 1) == []


def opening(path,text):
    send("textDocument/didOpen",{"textDocument":{"uri":path,"version":1,"languageId":"no","text":text}})


def message(path,expected_version):
    msg = receive()
    assert msg.get("method") == "textDocument/publishDiagnostics", msg
    event = msg["params"]
    assert event["uri"]==path and event["version"]==expected_version,event
    return event["diagnostics"]


def at(path,method,line,col,**opts):
    return request("textDocument/"+method,{"textDocument":{"uri":path},"position":pos(line,col),**opts})


def edited(path,version,body):
    send("textDocument/didChange",{"textDocument":{"uri":path,"version":version},
                                   "contentChanges":[{"text":body}]})
    return message(path,version)


def class_holes():
    root = Path(cwd) / "class_holes"
    root.mkdir()
    path = (root / "main.no").as_uri()
    (root / "colors.no").write_text("color : type\nred : color\n")
    (root / "methods.no").write_text("%class action a where\n  start : a\n  step : a -o a\n")
    (root / "paint.no").write_text("""%import colors
%import methods
%instance methods::action colors::color where
  start = colors::red
  step x = x
""")
    (root / "wrapper.no").write_text("%import paint\n")
    text = """%import colors
%import methods
%open methods
%import paint
sample : colors::color = step _
"""

    def fixes(ds):
        return request("textDocument/codeAction", {"textDocument": {"uri": path},
                       "range": ds[0]["range"], "context": {"only": ["quickfix"], "diagnostics": ds}})

    opening(path, text)
    diagnostics = message(path, 1)
    fix, = fixes(diagnostics)
    edit, = fix["edit"]["documentChanges"][0]["edits"]
    assert edit["newText"] == "methods::start", edit
    assert edited(path, 2, text.replace("_", edit["newText"])) == []
    blocked = edited(path, 3, text.replace("%import paint", "%import wrapper"))
    assert fixes(blocked) == []
    send("textDocument/didClose", {"textDocument": {"uri": path}})
    assert message(path, 3) == []


def disk_modules():
    root = Path(cwd) / "local 🦀 λ"
    root.mkdir()
    book = root / "book.lno"
    plain = root / "book.no"
    bridge = root / "bridge.no"
    main = (root / "main.no").as_uri()
    leaf, mid = book.as_uri(), bridge.as_uri()
    text = "seed in prose 🦀\n\n> seed : nat = 13\n"
    link = "%import book\nresult : nat = book::seed\n"
    client = "%import bridge\n%import book\n%open book\nx = add bridge::result seed\n"
    book.write_text(text)
    bridge.write_text(link)
    (root / "unrelated.no").write_text("seed = 99\n")

    def module_start(path):
        return [{"uri": path, "range": span(0, 0, 0)}]

    def definition(path, row, start):
        assert at(mid, "definition", 0, 8) == module_start(path)
        assert at(mid, "definition", 1, 22) == [{"uri": path, "range": span(row, start, start + 4)}]

    def watched(path, event):
        send("workspace/didChangeWatchedFiles", {"changes": [{"uri": path.as_uri(), "type": event}]})

    def refreshed(issue):
        # The open importer keeps its version. Its dependency on disk
        # has none. Await both before any request can refresh them.
        reports = {}
        for _ in range(2):
            msg = receive()
            assert msg.get("method") == "textDocument/publishDiagnostics", msg
            p = msg["params"]
            if p["uri"] == mid:
                assert "version" not in p, msg
            key = (p["uri"], p.get("version"))
            assert key not in reports, msg
            reports[key] = p["diagnostics"]
        assert set(reports) == {(main, 2), (mid, None)}, reports
        for ds in reports.values():
            if issue:
                assert any(issue in d["message"] for d in ds), ds
            else:
                assert ds == []

    # Only the importer is open. Both dependencies participate in the
    # same reference set, including the qualified use in a closed file.
    opening(main, client)
    assert message(main, 1) == []
    definition(leaf, 2, 2)
    assert at(main, "definition", 0, 9) == module_start(mid)
    for line, col in [(1, 9), (2, 7)]:  # %import book and %open book
        assert at(main, "definition", line, col) == module_start(leaf)
        assert at(main, "prepareRename", line, col) is None
        assert at(main, "references", line, col, context={"includeDeclaration": True}) == []
        assert at(main, "documentHighlight", line, col) == []
    request("textDocument/rename", {"textDocument": {"uri": main}, "position": pos(1, 9),
                                    "newName": "other"}, -32602)
    assert at(main, "definition", 2, 2) is None  # directive itself
    assert at(main, "definition", 3, 24) == [{"uri": leaf, "range": span(2, 2, 6)}]
    assert at(main, "hover", 3, 24)["contents"]["value"] == "book::seed : nat"
    refs = at(main, "references", 3, 24, context={"includeDeclaration": True})
    locations = {leaf: span(2, 2, 6), mid: span(1, 15, 25), main: span(3, 23, 27)}
    assert len(refs) == 3 and {r["uri"]: r["range"] for r in refs} == locations, refs
    symbol, = request("workspace/symbol", {"query": "seed"})
    assert symbol["location"] == {"uri": leaf, "range": locations[leaf]}
    changes = at(main, "rename", 3, 24, newName="key")["documentChanges"]
    assert len(changes) == 3 and {p["textDocument"]["uri"] for p in changes} == set(locations)
    for p in changes:
        path = p["textDocument"]["uri"]
        assert p["textDocument"]["version"] == (1 if path == main else None)
        name = "book::key" if path == mid else "key"
        assert p["edits"] == [{"range": locations[path], "newText": name}], p
    assert book.read_text() == text and bridge.read_text() == link

    # Leave only the transitive path open. A local URI alias overlays
    # the disk file, and closing it reveals the latest disk revision.
    assert edited(main, 2, "%import bridge\nx = bridge::result\n") == []
    overlay = leaf.replace("file:///", "file://localhost/")
    opening(overlay, "Overlay\n" + text)
    assert message(overlay, 1) == []
    definition(overlay, 3, 2)
    book.write_text("Disk\nrevision\n" + text)
    watched(book, 2)
    definition(overlay, 3, 2)
    send("textDocument/didClose", {"textDocument": {"uri": overlay}})
    assert message(overlay, 1) == []
    definition(leaf, 4, 2)
    # A query alone also notices the change in size.
    book.write_text(text)
    definition(leaf, 2, 2)

    # Equal-length replacements can have the same modification time.
    # Watch and save notifications must still invalidate both importers.
    stamp = book.stat()
    book.write_text(text.replace("nat = 13", "int = -1"))
    os.utime(book, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
    watched(book, 2)
    refreshed("type mismatch")
    book.write_text(text)
    os.utime(book, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
    send("textDocument/didSave", {"textDocument": {"uri": main}})
    refreshed(None)

    # An unsaved alternative is still a second spelling of the module.
    opening(plain.as_uri(), "seed = 5")
    assert message(plain.as_uri(), 1) == []
    refreshed("ambiguous")
    assert at(mid, "definition", 0, 8) is None
    assert at(main, "definition", 0, 8) == module_start(mid)
    send("textDocument/didClose", {"textDocument": {"uri": plain.as_uri()}})
    assert message(plain.as_uri(), 1) == []
    refreshed(None)

    book.unlink()
    watched(book, 3)
    refreshed("book")
    assert at(mid, "definition", 0, 8) is None
    plain.write_text("seed : nat = 21\n")
    watched(plain, 1)
    refreshed(None)
    definition(plain.as_uri(), 0, 0)
    book.write_text(text)
    watched(book, 1)
    refreshed("ambiguous")
    plain.unlink()
    send("textDocument/didSave", {"textDocument": {"uri": main}})
    refreshed(None)
    definition(leaf, 2, 2)
    send("textDocument/didClose", {"textDocument": {"uri": main}})
    assert message(main, 2) == []
    assert request("workspace/symbol", {"query": "seed"}) == []

    # The same path under a non-file scheme cannot inherit the real
    # file. Only a sibling buffer can satisfy the import.
    virtual = main.replace("file:", "untitled:")
    buffer = leaf.replace("file:", "untitled:")
    opening(virtual, "%import book\nx = book::seed")
    assert "book" in message(virtual, 1)[0]["message"]
    opening(buffer, text)
    assert message(buffer, 1) == [] and message(virtual, 1) == []
    assert at(virtual, "definition", 0, 8) == module_start(buffer)
    assert at(virtual, "definition", 1, 11) == [{"uri": buffer, "range": span(2, 2, 6)}]
    for path in (virtual, buffer):
        send("textDocument/didClose", {"textDocument": {"uri": path}})
        assert message(path, 1) == []


def run():
    request("workspace/symbol",{},-32002)
    frame(b'{"jsonrpc":"2.0",}')
    assert receive()["error"]["code"]==-32700
    init=request("initialize",{"capabilities":{"workspace":{"workspaceEdit":{"documentChanges":True}}},"trace":"off","processId":None})
    assert init["capabilities"]["textDocumentSync"]["change"]==2
    assert init["capabilities"]["textDocumentSync"]["save"] is True
    assert init["capabilities"]["codeActionProvider"]["workDoneProgress"]
    send("initialized",{})
    request("initialize",{},-32600)
    request("future/newMethod",{},-32601)
    assert open_doc("")==[]
    source="u : type\r\nid : u -o u = x => x\r\n%check id : u -o u\r\n"
    assert replace(2,source)==[]
    for token in [0,'work"λ']:
        params={"textDocument":td,"range":span(0,0,1),"context":{"diagnostics":[]},"workDoneToken":token}
        send("textDocument/codeAction",params,"work")
        for kind in ("begin","end"):
            status=receive()
            assert status["method"]=="$/progress" and status["params"]["token"]==token,status
            assert status["params"]["value"]["kind"]==kind,status
        assert receive()=={"jsonrpc":"2.0","id":"work","result":[]}
        # A cancellation after retirement cannot affect the next use of an id.
        send("$/cancelRequest",{"id":"work"})
    syms=doc("documentSymbol")
    assert [x["name"] for x in syms]==["u","id"]
    assert syms[1]["selectionRange"]==span(1,0,2)
    assert doc("hover",position=pos(2,8))["contents"]["value"]=="id : u ⊸ u"
    assert doc("definition",position=pos(2,8))==[{"uri":uri,"range":span(1,0,2)}]
    refs=doc("references",position=pos(0,0),context={"includeDeclaration":True})
    assert len(refs)==5,refs
    assert doc("definition",position=pos(1,19))[0]["range"]==span(1,14,15)
    labels={e["label"] for e in doc("completion",position=pos(3,0))}
    assert labels>={"u","id","%check","let","in","where","Π","λ"}
    assert labels.isdisjoint({"end","%end"})
    ds=change(3,[{"range":span(1,19,20),"text":"bad"}])
    assert len(ds)==1 and "unknown LF name bad" in ds[0]["message"],ds
    assert ds[0]["range"]==span(1,19,22),ds
    send("textDocument/didChange",{"textDocument":{**td,"version":2},"contentChanges":[{"text":"bad"}]})
    assert change(4,[{"range":span(1,19,22),"text":"x"}])==[]
    renamed=doc("rename",position=pos(2,8),newName="fn")["documentChanges"][0]
    assert len(renamed["edits"])==2 and all(e["newText"]=="fn" for e in renamed["edits"])
    assert replace(5,'# 🦀 λ\r\nu : type\r\n')==[]
    assert change(6,[{"range":span(0,2,4),"text":"🌟🌟"},{"range":span(0,8,8),"text":"!"}])==[]
    assert doc("documentSymbol")[0]["range"]["start"]==pos(1,0)
    assert replace(7,"id : nat -o nat = x => 0")[0]["range"]==span(0,18,19)
    # Automatic checks parse search syntax but must leave nonterminating queries alone.
    assert replace(8,"%rule loop : forever X -> forever X\n%query forever 0")==[]
    assert replace(9,"u : type\nf : u -> u -> u = x x => x")==[]
    assert len(doc("references",position=pos(1,18),context={"includeDeclaration":True}))==1
    assert doc("prepareRename",position=pos(1,18)) == span(1,18,19)
    renamed=doc("rename",position=pos(1,20),newName="y")["documentChanges"][0]
    assert len(renamed["edits"])==2 and renamed["textDocument"]["version"]==9
    assert len(doc("documentHighlight",position=pos(1,20)))==2
    assert replace(10,"u : type\nf : u -> u -> u = x y => x")==[]
    # The candidate would still typecheck after capturing x. Binding identity must survive.
    request("textDocument/rename",{"textDocument":td,"position":pos(1,18),"newName":"y"},-32602)
    assert replace(11,"%rule base : path 1\n%rule again : path X -> path X\n%query path _")==[]
    assert doc("definition",position=pos(2,8))[0]["range"]==span(0,13,17)
    assert len(doc("references",position=pos(2,8),context={"includeDeclaration":True}))==4
    refs=doc("rename",position=pos(1,19),newName="Y")["documentChanges"][0]["edits"]
    assert len(refs)==2 and all(e["newText"]=="Y" for e in refs)
    request("textDocument/rename",{"textDocument":td,"position":pos(1,19),"newName":"lower"},-32602)
    assert replace(12,'%rule word : chars "🌟" 5\n%query chars _ _')==[]
    data=doc("semanticTokens/full")["data"]
    assert len(data)%5==0
    tokens=[]
    line=col=0
    for i in range(0,len(data),5):
        dl,dc,n,kind,mod=data[i:i+5]
        line+=dl
        col=dc if dl else col+dc
        tokens.append((line,col,n,kind))
    assert (0,19,4,6) in tokens and (0,24,1,5) in tokens,tokens
    assert doc("semanticTokens/range",range=span(1,0,6))["data"][:4]==[1,0,6,8]
    close(12)
    continuation()
    layout()
    equations()
    public_bindings()
    classes()
    local_bindings()
    disk_overlay()
    class_holes()
    literate()
    transpose=(examples/"transpose.no").read_text()
    assert open_doc(transpose)==[]
    row=next(i for i,line in enumerate(transpose.splitlines()) if "%synth" in line)
    results=request("workspace/symbol",{"query":"TRANS"})
    assert len(results)==1 and results[0]["name"]=="transpose"
    assert any(f["startLine"]==row for f in doc("foldingRange"))
    actions=doc("codeAction",range=span(row,0,3),context={"diagnostics":[]})
    assert len(actions)==1,actions
    action=actions[0]["edit"]["documentChanges"][0]
    assert action["textDocument"]=={**td,"version":1}
    edit,=action["edits"]
    assert "zipWith cons" in edit["newText"] and "replicate m nil" in edit["newText"]
    assert change(2,[{"range":edit["range"],"text":edit["newText"]}])==[]
    assert doc("codeAction",range=span(row,0,2),context={"diagnostics":[]})==[]
    assert replace(3,(examples/"refute.no").read_text())==[]
    assert replace(4,(examples/"sudoku.no").read_text())==[]
    hole=transpose.replace("%synth transpose","transpose").rstrip()+" = _"
    ds=replace(5,hole)
    assert "Missing body of transpose" in ds[0]["message"],ds
    where=ds[0]["range"]
    assert doc("codeAction",range=where,context={"only":["refactor"],"diagnostics":ds})==[]
    fix,=doc("codeAction",range=where,context={"only":["quickfix"],"diagnostics":ds})
    patch,=fix["edit"]["documentChanges"][0]["edits"]
    assert patch["range"]==where and "zipWith cons" in patch["newText"]
    assert change(6,[{"range":where,"text":patch["newText"]}])==[]
    missing=replace(7,"u : type\nv : type\nimpossible : u -o v = _")
    assert doc("codeAction",range=missing[0]["range"],context={"diagnostics":missing})==[]
    messy='a:nat=add   3  4 # keep this comment'
    assert replace(8,messy)==[]
    opts={"tabSize":2,"insertSpaces":True}
    edits=doc("formatting",options=opts)
    assert edits
    for edit in reversed(edits):
        start,end=edit["range"]["start"]["character"],edit["range"]["end"]["character"]
        messy=messy[:start]+edit["newText"]+messy[end:]
    assert messy=='a : nat = add 3 4 # keep this comment',messy
    assert replace(9,messy)==[]
    assert doc("formatting",options=opts)==[]
    assert replace(10,"a:nat=0\nb:nat=1")==[]
    scoped=doc("rangeFormatting",range=span(1,0,8),options=opts)
    assert scoped and all(e["range"]["start"]["line"]==1 for e in scoped)
    close(10)
    for body,proposed in [
        ("%class make a where\n  seed : a\nuse : [make A]. A = _","seed"),
        ("%class make a where\n  seed : a\nuse : [make A]. B = _",None),
        ("%class make a where\n  seed : a\nuse : [make A, make A]. A = _",None),
        ("%class make a where\n  seed : a\nuse : [make A]. nat -> A = seed => _",None),
        ("%class make a where\n  seed : a\nlate : 1 x : A, [make A]. A = x => _","x"),
        ("first : {d : nat}. nat = d => _","d"),
        ("id : nat -o nat = x => _","x"),
        ("f : nat -o nat\nf a = let v : nat = _ in v","a"),
        ("use : (1 a b c d e f g h : nat) -> nat = a b c d e f g h => add (add (add a b) (add c d)) (add (add e f) (add g _))","h"),
        ("p : nat -> nat\nb : nat -o nat = x => p _",None),
        ("p : (0 n : nat) -> nat\nok : nat -o nat = x => add x (p _)","x"),
        ("both : nat -o nat & nat = a => <a,add a _>",None),
        ("plus : nat -o nat -o nat = x y => add x _","y"),
        ("plus : nat -o nat -o nat = x y => add _ y","x"),
        ("both : nat -o nat & nat = a => <a,_>","a"),
        ("use : (nat -o nat) -o nat -o nat = f n => _","(f n)"),
        ("u : type\nv : type\nbad : u -o v = x => _",None),
        ("bad : nat -o nat = x => add x _",None),
        ("bad : (0 n : nat) -> nat = n => _",None),
        ("family : nat -> type\nid : (0 n : nat) -> family n -o family n = n v => _","v"),
    ]:
        ds=open_doc(body)
        where=ds[0]["range"]
        offers=doc("codeAction",range=where,context={"only":["quickfix"],"diagnostics":ds})
        if proposed is None:
            assert offers==[], (body, offers)
            close(1)
        else:
            assert len(offers)==1,(body,offers)
            fix=offers[0]["edit"]["documentChanges"][0]["edits"][0]
            assert fix["newText"]==proposed,(body,fix)
            assert change(2,[{"range":fix["range"],"text":proposed}])==[]
            close(2)
    for body,expected in [
        ("plus : nat -o nat -o nat = x y => add _ _",["y","x"]),
        ("use : (1 a b c d e f g h : nat) -> nat = a b c d e f g h => "
         "add (add (add _ _) (add _ _)) (add (add _ _) (add _ _))",list("hgfedcba")),
        ("both : nat -o nat -o nat & nat = x y => <add _ _,add _ _>",["y","x","y","x"]),
        ("both : nat -o nat & nat = x => <_,_>",["x","x"]),
        ("bad : nat -o nat = x => add _ _",None),
        ("u : type\nv : type\ngamma : type\nepsilon : type\nf : u -o v\ng : gamma -o v\n"
         "pair : v -o u -o epsilon\ntest : gamma -o u -o epsilon = c a => pair _ _",["(g c)","a"]),
        ("u : type\na : u\nb : u\npred_p : u -> type\nepsilon : type\npb : pred_p b\n"
         "pack : (1 x : u) -> pred_p x -o epsilon\nresult : epsilon = pack _ _",["b","pb"]),
        ("plus : nat -o nat -o nat = x y => add (add _ _) _",None),
        ("plus : nat -o nat -o nat -o nat = x y z => add (add _ _) _",["z","y","x"]),
    ]:
        ds=open_doc(body)
        offers=doc("codeAction",range=ds[0]["range"],context={"only":["quickfix"],"diagnostics":ds})
        if expected is None:
            assert offers==[],(body,offers)
            close(1)
        else:
            assert len(offers)==1,(body,offers)
            patch,=offers[0]["edit"]["documentChanges"]
            assert patch["textDocument"]=={**td,"version":1}
            edits=patch["edits"]
            assert [e["newText"] for e in edits]==expected,(body,edits)
            assert change(2,[{"range":e["range"],"text":e["newText"]} for e in reversed(edits)])==[]
            close(2)
    # Several replacements can share a whole data block or a single
    # declaration. An incomplete definition has only the preceding prefix.
    batch = ("%data vec : nat -> type -> type where\n  nil : vec 0 A\n"
             "  cons : A -o vec N A -o vec (add N 1) A\n"
             "%synth same : A -o A\ncopy : A -o A = _")
    for v,body in [(1,batch),(2,"# 🦀 λ\r\n"+batch)]:
        ds=open_doc(body) if v==1 else replace(v,body)
        assert len(ds)==1,ds
        offers=doc("codeAction",range={"start":pos(v-1,0),"end":pos(v+3,20)},context={"diagnostics":ds})
        assert [x["kind"] for x in offers]==["quickfix"]+4*["refactor.rewrite"], offers
        assert "nil" in offers[1]["title"] and "cons" in offers[2]["title"]
        assert "explicit" in offers[3]["title"] and "definition" in offers[4]["title"]
        for item,row in zip(offers,[4,1,2,3,3],strict=True):
            edit,=item["edit"]["documentChanges"]
            assert edit["textDocument"]=={**td,"version":v}
            assert all(e["range"]["start"]["line"]==v-1+row for e in edit["edits"])
    close(2)
    # Replayed lexical prefixes preserve binders and account for moved
    # source locations. Deleting a suffix must discard its entire signature.
    hdr = "u : type\nid : u -o u = a => a\n"
    assert open_doc(hdr+"v : type\nb : v")==[]
    assert replace(2,"# 🦀\n"+hdr+"%check id : u -o u")==[]
    identity=hdr.splitlines()[1]
    assert doc("definition",position=pos(2,identity.index("=>")+3))[0]["range"]==span(2,identity.index("a =>"),identity.index("a =>")+1)
    assert "unknown LF name v" in replace(3,hdr+"%check 0 : v")[0]["message"]
    assert replace(4,hdr+"v : type\nb : v")==[]
    assert replace(5,hdr+"v : type\nb : v\n%synth pick : v")==[]
    assert "unresolved" in replace(6,hdr+"v : type\n%synth pick : v")[0]["message"]
    assert replace(7,hdr+"%use foundation\n%check refl nat 0 : eq nat 0 0")==[]
    assert "unknown LF name refl" in replace(8,hdr+"%check refl nat 0 : nat")[0]["message"]
    assert replace(9,hdr+"%use foundation\n%check refl nat 1 : eq nat 1 1")==[]
    assert replace(10,hdr+"%rule alt : p 1\n%query p _")==[]
    assert "duplicate" in replace(11,hdr+"%rule alt : p 1\n%rule alt : p 2")[0]["message"]
    assert replace(12,hdr+"%rule new : p 1\n%rule alt : p 2")==[]
    big=2**397
    for v in range(13,30):
        body=hdr+f"n = {big}\nm = {big+v}\n%check decide : lt n m"
        assert replace(v,body)==[]
    assert "wrong polarity" in replace(30,hdr+f"n = {big}\nm = {big-1}\n%check decide : lt n m")[0]["message"]
    close(30)
    # Recovery keeps valid declarations after an error, without leaking
    # failed local binders, declarations or partially loaded foundations.
    errors=("u : type\nbad : u = missing\n%check bad : u\n"
            "ok : u -o u = x => x\ndup : nat -o nat = n => add n n\n"
            "%check ok : u -o u\nv : type")
    ds=open_doc(errors)
    assert len(ds)==2 and [e["range"]["start"]["line"] for e in ds]==[1,4],ds
    assert [d["name"] for d in doc("documentSymbol")]==["u","ok","v"]
    assert doc("definition",position=pos(5,8))[0]["range"]==span(3,0,2)
    assert replace(2,errors.replace("bad : u = missing","bad : u").replace("add n n","n"))==[]
    assert len(replace(3,errors))==2
    ds=replace(4,"u : type\nbroken : u -> u = x => missing\nbad = x\nok : u")
    assert len(ds)==2 and "unknown LF name x" in ds[1]["message"],ds
    assert [d["name"] for d in doc("documentSymbol")]==["u","ok"]
    ds=replace(5,"u : type\nbroken : (1 n : unknown) -> u\nok : u\nb : nat = type")
    assert len(ds)==2,ds
    assert [d["name"] for d in doc("documentSymbol")]==["u","ok"]
    ds=replace(6,"u : type\n%rule r :\n%rule r : p 1\n%query p _\n%check type : type")
    assert len(ds)==2,ds
    assert [d["name"] for d in doc("documentSymbol")]==["u","r"]
    ds=replace(7,"u : type\nvalue : type\n%use foundation\neq : type\nlast : eq")
    assert len(ds)==1 and "duplicate" in ds[0]["message"],ds
    assert [d["name"] for d in doc("documentSymbol")]==["u","value","eq","last"]
    assert replace(8,"u : type\n%use foundation\n%check refl nat 1 : eq nat 1 1")==[]
    assert len(replace(9,"u : type\n"+"%check type : type\n"*90))==64
    close(9)
    # Free uppercase identifiers are declaration-local implicit binders.
    generalized="vec : nat -> type -> type\ncons : A -o vec N A -o vec (add N 1) A\nid : A -o A = x => x\nuse = id 3"
    assert open_doc(generalized)==[]
    assert doc("hover",position=pos(1,1))["contents"]["value"]=="cons : {0 A : type, 0 N : nat}. A ⊸ vec N A ⊸ vec (add N 1) A"
    assert "N : nat" in doc("hover",position=pos(1,16))["contents"]["value"]
    assert doc("hover",position=pos(3,7))["contents"]["value"]=="id : {0 A : type}. A ⊸ A"
    assert len(doc("documentHighlight",position=pos(1,7)))==3
    refs=doc("references",position=pos(1,18),context={"includeDeclaration":True})
    assert len(refs)==3 and all(r["range"]["start"]["line"]==1 for r in refs)
    assert doc("definition",position=pos(1,18))[0]["range"]==span(1,7,8)
    assert len(doc("rename",position=pos(1,18),newName="Element")["documentChanges"][0]["edits"])==3
    request("textDocument/rename",{"textDocument":td,"position":pos(1,18),"newName":"N"},-32602)
    fix,=doc("codeAction",range=span(2,0,2),context={"diagnostics":[]})
    edits=fix["edit"]["documentChanges"][0]["edits"]
    assert [e["newText"] for e in edits]==["A => ","{0 A : type}. "]
    assert change(2,[{"range":e["range"],"text":e["newText"]} for e in edits])==[]
    assert doc("hover",position=pos(1,16))["contents"]["value"].startswith("N : nat")
    assert doc("codeAction",range=span(2,0,2),context={"diagnostics":[]})==[]
    close(2)
    families=(examples/"generalize.no").read_text()
    assert open_doc(families)==[]
    row=next(i for i,line in enumerate(families.splitlines()) if line.startswith("applyAt :"))
    view=doc("hover",position=pos(row,2))["contents"]["value"]
    assert "{0 H : (arg0 : tm. (of arg0))}" in view,view
    action,=doc("codeAction",range=span(row,0,2),context={"diagnostics":[]})
    patches=action["edit"]["documentChanges"][0]["edits"]
    assert len(patches)==1
    assert change(2,[{"range":e["range"],"text":e["newText"]} for e in patches])==[]
    close(2)
    data=(examples/"data.no").read_text()
    assert open_doc(data)==[]
    syms={s["name"]:s["detail"] for s in doc("documentSymbol")}
    assert syms["bit"]=="bit : type" and syms["off"]=="off : bit",syms
    assert syms["cons"].startswith("cons : {0 A : type, 0 N : nat}."),syms
    lines=data.splitlines()
    arm=next(i for i,line in enumerate(lines) if line.strip()=="off => on")
    lhs,rhs=lines[arm].index("off"),lines[arm].index("on")
    assert doc("definition",position=pos(arm,lhs))[0]["range"]==span(1,2,5)
    assert doc("definition",position=pos(arm,rhs))[0]["range"]==span(2,2,4)
    assert len(doc("rename",position=pos(arm,lhs),newName="zero")["documentChanges"][0]["edits"])==4
    assert replace(2,"# shifted\n"+data)==[]
    assert doc("definition",position=pos(arm+1,lhs))[0]["range"]==span(2,2,5)
    assert replace(3,data.replace(lines[arm+1]+"\n","",1))[0]["message"].endswith("non-exhaustive case")
    assert replace(4,data)==[]
    close(4)
    explicit="p : nat -> nat -> type\nr : {Y X} -> p X Y"
    assert open_doc(explicit)==[]
    assert doc("hover",position=pos(1,0))["contents"]["value"]=="r : {0 Y X : nat}. p X Y"
    assert doc("definition",position=pos(1,17))[0]["range"]==span(1,5,6)
    assert len(doc("rename",position=pos(1,5),newName="Second")["documentChanges"][0]["edits"])==2
    fix,=doc("codeAction",range=span(1,0,1),context={"diagnostics":[]})
    patches=fix["edit"]["documentChanges"][0]["edits"]
    assert len(patches)==1 and patches[0]["range"]==span(1,4,12),patches
    assert change(2,[{"range":e["range"],"text":e["newText"]} for e in patches])==[]
    assert replace(3,explicit)==[]
    assert replace(4,explicit+"\n%check r {2} {3} : p 3 2")==[]
    close(4)
    board=(examples/"list-sudoku.no").read_text()
    assert open_doc(board)==[]
    row=next(i for i,line in enumerate(board.splitlines()) if line.startswith("board :"))
    inferred=doc("hover",position=pos(row,1))["contents"]["value"]
    assert inferred.startswith("board : {0 Rows Cols Blocks : grid}. column Rows Cols"),inferred
    fix,=doc("codeAction",range=span(row,0,4),context={"diagnostics":[]})
    patch,=fix["edit"]["documentChanges"][0]["edits"]
    assert patch["newText"]=="{0 Rows Cols Blocks : grid}."
    assert change(2,[{"range":patch["range"],"text":patch["newText"]}])==[]
    close(2)
    lists="%use lists\nclaim : list nat -> type\nkeep : claim Xs -> claim Xs"
    assert open_doc(lists)==[]
    assert doc("hover",position=pos(2,1))["contents"]["value"]=="keep : {0 Xs : (list nat)}. claim Xs -> claim Xs"
    assert doc("definition",position=pos(2,25))==[{"uri":uri,"range":span(2,13,15)}]
    assert replace(2,lists+"\nfact : claim [1, 2]")==[]
    assert replace(3,lists.replace("%use lists", ""))[0]["message"]
    assert replace(4,lists)==[]
    close(4)
    # The registration is scoped to the checked prefix, including after a rewind.
    base="offer : type = nat & (nat -o nat)\nx : offer\n"
    call="y : nat = x 7"
    rule="%apply offer = snd\n"
    assert open_doc(base+rule+call)==[]
    assert doc("definition",position=pos(2,9))[0]["range"]==span(0,0,5)
    assert "application expects" in replace(2,base+call)[0]["message"]
    assert replace(3,base+rule+call)==[]
    assert "must project" in replace(4,base+rule.replace("snd","fst")+call)[0]["message"]
    assert replace(5,base+rule+call)==[]
    close(5)
    # Reuse of a checked %rule prefix must retain its reserved predicate.
    rule="%rule foo : pick 10\n"
    assert open_doc(rule)==[]
    assert "already has a search-only %rule" in replace(2,rule+"pick : nat -> type")[0]["message"]
    assert replace(3,rule+"%query pick _")==[]
    assert "cannot conclude LF name void" in replace(4,"%rule foo : void")[0]["message"]
    close(4)
    relation="rel : nat -> nat -> type\n"
    modes="%mode rel +X -Y\n"
    assert open_doc(relation+modes+"good : rel X X")==[]
    assert doc("definition",position=pos(1,7))[0]["range"]==span(0,0,3)
    assert "mode error in bad" in replace(2,relation+modes+"bad : rel X Y")[0]["message"]
    assert replace(3,relation+"%mode rel +X *Y\nbad : rel X Y")==[]
    assert replace(4,relation+"bad : rel X Y")==[]
    close(4)
    order="%terminates X (rel X _)\n"
    assert open_doc(relation+modes+order)==[]
    assert doc("definition",position=pos(2,16))[0]["range"]==span(0,0,3)
    assert "does not decrease" in replace(2,relation+modes+order+"loop : rel X Y -> rel X Y")[0]["message"]
    assert replace(3,relation+modes+"loop : rel X Y -> rel X Y")==[]
    close(3)
    # A group is one incremental declaration. Rewinding it releases
    # every member, and navigation resolves each parenthesized family.
    pair=relation+modes+"next : nat -> nat -> type\n%mode next +X -Y\n"
    group="%terminates X (rel X _) (next X _)\n"
    cross="cross : rel X Y -> next X Y"
    assert open_doc(pair+group)==[]
    assert doc("definition",position=pos(4,group.index("next")))[0]["range"]==span(2,0,4)
    assert "does not decrease" in replace(2,pair+group+cross)[0]["message"]
    assert replace(3,pair+order+cross)==[]
    assert replace(4,pair+group)==[]
    close(4)
    # A measure label binds its own references, separate from the
    # predicate. Swapping just the labels must invalidate the clause.
    lex="tm : type\ns : tm -> tm\nrel : tm -> tm -> tm -> type\n%mode rel +A +B -C\n"
    measure="%terminates {X Y} (rel X Y _)\n"
    step="step : rel X (s Y) Z -> rel (s X) Y Z"
    assert open_doc(lex+measure+step)==[]
    key=measure.index("Y")
    assert doc("definition",position=pos(4,measure.rindex("Y")))[0]["range"]==span(4,key,key+1)
    assert doc("definition",position=pos(4,measure.index("rel")))[0]["range"]==span(2,0,3)
    changed=measure.replace("{X Y}","{Y X}")
    assert "does not decrease" in replace(2,lex+changed+step)[0]["message"]
    assert replace(3,lex+measure+step)==[]
    close(3)
    blocks="a : type\np : type\n%block local : block {1 u : a}\n%worlds (local) (p)\n"
    use="under : (a -o p) -> p"
    assert open_doc(blocks+use)==[]
    assert doc("definition",position=pos(3,10))[0]["range"]==span(2,7,12)
    assert "inadmissible context" in replace(2,blocks.replace("1 u","u")+use)[0]["message"]
    assert replace(3,blocks+use)==[]
    close(3)
    frozen="p : type\n%freeze p\n"
    assert open_doc(frozen)==[]
    assert doc("definition",position=pos(1,8))[0]["range"]==span(0,0,1)
    assert "extends frozen family" in replace(2,frozen+"late : p")[0]["message"]
    assert replace(3,"p : type\nlate : p")==[]
    close(3)
    cover="color : type\nred : color\nblue : color\np : color -> type\n%mode p +C\n%worlds () (p _)\n"
    cases="r : p red\nb : p blue\n"
    test="%freeze color p\n%covers p +C"
    assert open_doc(cover+cases+test)==[]
    assert doc("definition",position=pos(9,8))[0]["range"]==span(3,0,1)
    assert "uncovered input of p: blue" in replace(2,cover+"r : p red\n"+test)[0]["message"]
    assert replace(3,cover+cases+test)==[]
    close(3)
    # All imported text comes from unsaved sibling buffers.
    buffers = Path(cwd).as_uri()
    lib = buffers + "/lib.no"
    client = buffers + "/main.no"
    consumer=("%import lib\n%open lib\na = lib::id 1\nb = id 2\nc : nat -o nat = id => id\n"
              "d : nat = let id = 0 in id\nitem : nat -> type\n%mode item +id")
    opening(client,consumer)
    assert "cannot find lib.no" in message(client,1)[0]["message"]
    opening(lib,"id : A -o A\nid x = x")
    assert message(lib,1)==[]
    assert message(client,1)==[]
    assert at(client,"definition",2,9)==[{"uri":lib,"range":span(0,0,2)}]
    assert at(client,"definition",3,4)==[{"uri":lib,"range":span(0,0,2)}]
    assert at(client,"hover",2,8)["contents"]["value"]=="lib::id : {0 A : type}. A ⊸ A"
    assert len(at(client,"documentHighlight",3,4))==2
    assert at(client,"definition",5,26)==[{"uri":client,"range":span(5,14,16)}]
    assert at(client,"prepareRename",7,12) is None
    refs=at(lib,"references",0,0,context={"includeDeclaration":True})
    assert len(refs)==4,refs
    edits=at(client,"rename",3,4,newName="identity")["documentChanges"]
    assert len(edits)==2 and all(e["textDocument"]["version"]==1 for e in edits)
    assert sorted(e["newText"] for patch in edits for e in patch["edits"])==["identity","identity","identity","lib::identity"]
    for word in ["a","let","in","where"]:
        request("textDocument/rename",{"textDocument":{"uri":lib},"position":pos(0,0),"newName":word},-32602)
    # An unchanged imported signature can move. The cached uses must
    # still point at the current document, range and rename version.
    send("textDocument/didChange",{"textDocument":{"uri":lib,"version":2},"contentChanges":[{"text":"# 🦀\n  id : A -o A\n  id x = x"}]})
    assert message(lib,2)==[]
    assert at(client,"definition",2,9)==[{"uri":lib,"range":span(1,2,4)}]
    edits=at(client,"rename",3,4,newName="identity")["documentChanges"]
    owner,=[patch for patch in edits if patch["textDocument"]["uri"]==lib]
    assert owner["textDocument"]["version"]==2
    assert owner["edits"]==[{"range":span(i,2,4),"newText":"identity"} for i in [1,2]]
    send("textDocument/didChange",{"textDocument":{"uri":lib,"version":3},"contentChanges":[{"text":"id : type"}]})
    assert message(lib,3)==[]
    assert message(client,1)
    send("textDocument/didChange",{"textDocument":{"uri":lib,"version":4},"contentChanges":[{"text":"id : nat -o nat = x => x"}]})
    assert message(lib,4)==[] and message(client,1)==[]
    send("textDocument/didClose",{"textDocument":{"uri":lib}})
    assert message(lib,4)==[] and "cannot find lib.no" in message(client,1)[0]["message"]
    send("textDocument/didClose",{"textDocument":{"uri":client}})
    assert message(client,1)==[]
    # A bundled signature is shared, but its names are local to each
    # file. Rewind a failed installation in the client, then edit the
    # provider without touching the client's text.
    rows="%use lists\nrow : list nat = [7]"
    header="%import lib\n%open lib\n"
    checked=header+"%use lists\n%check row : list nat"
    opening(lib,rows)
    assert message(lib,1)==[]
    opening(client,checked)
    assert message(client,1)==[]
    assert "unknown LF name list" in edited(client,2,header+"%check row : list nat")[0]["message"]
    assert "duplicate" in edited(client,3,header+"nil : nat\n%use lists")[0]["message"]
    assert edited(client,4,checked)==[]
    assert edited(lib,2,rows.replace("list nat","list int").replace("[7]","[-7]"))==[]
    assert "type mismatch" in message(client,4)[0]["message"]
    assert edited(lib,3,rows)==[]
    assert message(client,4)==[]
    send("textDocument/didClose",{"textDocument":{"uri":client}})
    assert message(client,4)==[]
    send("textDocument/didClose",{"textDocument":{"uri":lib}})
    assert message(lib,3)==[]
    # A qualified class head owns the bare implementation labels. Names
    # on the right of '=' still resolve in the implementing module.
    book = buffers + "/lib.lno"
    provider = ("Methods 🦀\n\n> %class action a where\n>   start : a\n>   step : a -o a")
    opening(book, provider)
    assert message(book, 1) == []
    implementation = ("%import lib\ncolor : type\nstart : color\nstep : color -o color\n"
                      "%instance lib::action color where\n  start = start\n  step x = step x\n"
                      "use : color = lib::step lib::start")
    opening(client, implementation)
    assert message(client, 1) == []
    assert at(client,"definition",5,4) == [{"uri":book,"range":span(3,4,9)}]
    assert at(client,"definition",5,11) == [{"uri":client,"range":span(2,0,5)}]
    assert at(client,"hover",4,15)["contents"]["value"] == "%class lib::action a"
    assert at(client,"hover",6,4)["contents"]["value"] == "lib::step : a ⊸ a"
    assert {m["label"] for m in at(client,"completion",5,4)} == {"start","step"}
    assert len(at(client,"references",6,4,context={"includeDeclaration":True})) == 3
    assert edited(client,2,implementation+"\nmore = 3") == []
    patches = at(client,"rename",6,4,newName="advance")["documentChanges"]
    owner, = [p for p in patches if p["textDocument"]["uri"] == book]
    caller, = [p for p in patches if p["textDocument"]["uri"] == client]
    assert owner["edits"] == [{"range":span(4,4,8),"newText":"advance"}]
    assert caller["edits"] == [{"range":span(6,2,6),"newText":"advance"},
                               {"range":span(7,14,23),"newText":"lib::advance"}], caller
    assert edited(book, 2, "New prose\n" + provider) == []
    assert at(client,"definition",6,4) == [{"uri":book,"range":span(5,4,8)}]
    send("textDocument/didClose",{"textDocument":{"uri":client}})
    assert message(client,2) == []
    send("textDocument/didClose",{"textDocument":{"uri":book}})
    assert message(book,2) == []

    # An instance-only import has no named export. Its body can still
    # affect conversion in an unchanged client.
    instances = buffers + "/instances.lno"
    signature = ("color : type\nred : color\nblue : color\nexpected : color -> type\n"
                 "given : expected red\n%class action a where\n  start : a\n  step : a -o a")
    chosen = ("> %import lib\n> %instance lib::action lib::color where\n"
              ">   start = lib::red\n>   step x = x")
    dependent = "%import lib\n%import instances\nchecked : lib::expected lib::start = lib::given"
    for path,body in [(lib,signature),(instances,chosen),(client,dependent)]:
        opening(path, body)
        assert message(path,1) == []
    assert request("textDocument/documentSymbol",{"textDocument":{"uri":instances}}) == []
    assert edited(instances,2,chosen.replace("red","blue")) == []
    ds = message(client,1)
    assert len(ds) == 1 and "type mismatch" in ds[0]["message"],ds
    assert edited(instances,3,chosen) == []
    assert message(client,1) == []
    for path,v in [(client,1),(instances,3),(lib,1)]:
        send("textDocument/didClose",{"textDocument":{"uri":path}})
        assert message(path,v) == []

    # A literate provider and an ordinary consumer share the same
    # stem-based namespace. Both extensions remain dependencies.
    book = buffers + "/lib.lno"
    provider = "id in prose 🦀\n\n> id : A -o A\n> id x = x"
    opening(book, provider)
    assert message(book, 1) == []
    opening(client, consumer)
    assert message(client, 1) == []
    assert at(client, "definition", 2, 9) == [{"uri": book, "range": span(2, 2, 4)}]
    edits = at(client, "rename", 2, 9, newName="copy")["documentChanges"]
    owner, = [patch for patch in edits if patch["textDocument"]["uri"] == book]
    assert owner["edits"] == [{"range": span(i, 2, 4), "newText": "copy"} for i in (2, 3)]
    assert edited(book, 2, "Another paragraph\n" + provider) == []
    assert at(client, "definition", 2, 9) == [{"uri": book, "range": span(3, 2, 4)}]

    opening(lib, "id : A -o A = x => x")
    assert message(lib, 1) == []
    ambiguous, = message(client, 1)
    assert "ambiguous" in ambiguous["message"] and "lib.lno" in ambiguous["message"], ambiguous
    assert at(client, "definition", 2, 9) is None
    send("textDocument/didClose", {"textDocument": {"uri": book}})
    assert message(book, 2) == [] and message(client, 1) == []
    assert at(client, "definition", 2, 9) == [{"uri": lib, "range": span(0, 0, 2)}]
    send("textDocument/didClose", {"textDocument": {"uri": client}})
    assert message(client, 1) == []

    # The opposite import direction, including a literate buffer
    # with a fake directive in prose and a local shadow of id.
    article = buffers + "/main.lno"
    opening(article, "%import nonexistent\n\n> %import lib\n> %open lib\n"
                     "> y = lib::id 2\n> z = let id = 3 in id")
    assert message(article, 1) == []
    assert at(article, "definition", 0, 9) is None
    assert at(article, "definition", 3, 9) == [{"uri": lib, "range": span(0, 0, 0)}]
    assert at(article, "definition", 4, 11) == [{"uri": lib, "range": span(0, 0, 2)}]
    patches = at(lib, "rename", 0, 1, newName="newId")["documentChanges"]
    use, = [p for p in patches if p["textDocument"]["uri"] == article]
    assert use["edits"] == [{"range": span(4, 6, 13), "newText": "lib::newId"}], use
    for filename in (article, lib):
        send("textDocument/didClose", {"textDocument": {"uri": filename}})
        assert message(filename, 1) == []
    disk_modules()
    assert request("shutdown",None) is None
    request("textDocument/hover",{},-32600)
    send("exit",None)
    assert server.wait(timeout=4)==0
    print(f"LSP: {checks} replies, UTF-16 edits, disk imports, shadowing, diagnostics and checked code actions passed")


with tempfile.TemporaryDirectory() as cwd:
    with subprocess.Popen([binary,"--lsp"],cwd=cwd,stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                          env={"HOME":cwd,"PATH":"/nonexistent"}) as server:
        try:
            run()
        finally:
            if server.poll() is None:
                server.terminate()

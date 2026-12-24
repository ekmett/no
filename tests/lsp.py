"""A wire-level client. Never touches the buffer's URI on disk."""
from pathlib import Path
import json
import select
import subprocess
import sys
import tempfile

examples=Path(__file__).resolve().parents[1]/"examples"
binary=Path(sys.argv[1]).resolve()
uri="untitled:Clank-λ-🦀"
td={"uri":uri}
checks=0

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
    assert select.select([server.stdout],[],[],10)[0],("LSP timeout",checks)
    header=server.stdout.readline()
    assert header.startswith(b"Content-Length: "), (header,server.poll())
    length=int(header.split(b":")[1])
    assert server.stdout.readline()==b"\r\n"
    data=server.stdout.read(length)
    assert len(data)==length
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
    send("textDocument/didOpen",{"textDocument":{**td,"version":v,"text":s,"languageId":"clank"}},escaped=True)
    return diagnostics(v)


def change(v,changes):
    send("textDocument/didChange",{"textDocument":{**td,"version":v},"contentChanges":changes})
    return diagnostics(v)


def replace(v,s):
    return change(v,[{"text":s}])


def close(v):
    send("textDocument/didClose",{"textDocument":td})
    assert diagnostics(v)==[]


def run():
    request("workspace/symbol",{},-32002)
    frame(b'{"jsonrpc":"2.0",}')
    assert receive()["error"]["code"]==-32700
    init=request("initialize",{"capabilities":{"workspace":{"workspaceEdit":{"documentChanges":True}}},"trace":"off","processId":None})
    assert init["capabilities"]["textDocumentSync"]["change"]==2
    send("initialized",{})
    request("initialize",{},-32600)
    request("future/newMethod",{},-32601)
    assert open_doc("")==[]
    source="A : type.\r\nid : A -o A = fn x => x.\r\n%check id : A -o A.\r\n"
    assert replace(2,source)==[]
    syms=doc("documentSymbol")
    assert [x["name"] for x in syms]==["A","id"]
    assert syms[1]["selectionRange"]==span(1,0,2)
    assert doc("hover",position=pos(2,8))["contents"]["value"]=="id : A -o A"
    assert doc("definition",position=pos(2,8))==[{"uri":uri,"range":span(1,0,2)}]
    refs=doc("references",position=pos(0,0),context={"includeDeclaration":True})
    assert len(refs)==5,refs
    assert doc("definition",position=pos(1,22))[0]["range"]==span(1,17,18)
    assert {e["label"] for e in doc("completion",position=pos(3,0))}>={"A","id","%check"}
    ds=change(3,[{"range":span(1,22,23),"text":"bad"}])
    assert len(ds)==1 and "unknown LF name bad" in ds[0]["message"],ds
    assert ds[0]["range"]==span(1,22,25),ds
    send("textDocument/didChange",{"textDocument":{**td,"version":2},"contentChanges":[{"text":"bad"}]})
    assert change(4,[{"range":span(1,22,25),"text":"x"}])==[]
    assert replace(5,'# 🦀 λ\r\nA : type.\r\n')==[]
    assert change(6,[{"range":span(0,2,4),"text":"🌟🌟"},{"range":span(0,8,8),"text":"!"}])==[]
    assert doc("documentSymbol")[0]["range"]["start"]==pos(1,0)
    assert replace(7,"id : Nat -o Nat = fn x => 0.")[0]["range"]==span(0,21,22)
    # Automatic checks parse search syntax but must leave nonterminating queries alone.
    assert replace(8,"%rule loop : forever ?x -> forever ?x. %query forever 0.")==[]
    assert replace(9,"A : type. f : A -> A -> A = fn x x => x.")==[]
    assert len(doc("references",position=pos(0,31),context={"includeDeclaration":True}))==1
    close(9)
    transpose=(examples/"transpose.clank").read_text()
    assert open_doc(transpose)==[]
    row=next(i for i,line in enumerate(transpose.splitlines()) if "%synth" in line)
    actions=doc("codeAction",range=span(row,0,3),context={"diagnostics":[]})
    assert len(actions)==1,actions
    action=actions[0]["edit"]["documentChanges"][0]
    assert action["textDocument"]=={**td,"version":1}
    edit,=action["edits"]
    assert "zipWith cons" in edit["newText"] and "replicate m nil" in edit["newText"]
    assert change(2,[{"range":edit["range"],"text":edit["newText"]}])==[]
    assert doc("codeAction",range=span(row,0,2),context={"diagnostics":[]})==[]
    assert replace(3,(examples/"refute.clank").read_text())==[]
    assert replace(4,(examples/"sudoku.clank").read_text())==[]
    close(4)
    assert request("shutdown",None) is None
    request("textDocument/hover",{},-32600)
    send("exit",None)
    assert server.wait(timeout=4)==0
    print(f"LSP: {checks} replies, UTF-16 edits, shadowing, diagnostics and checked code actions passed")


with tempfile.TemporaryDirectory() as cwd:
    with subprocess.Popen([binary,"--lsp"],cwd=cwd,stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                          env={"HOME":cwd,"PATH":"/nonexistent"}) as server:
        try:
            run()
        finally:
            if server.poll() is None:
                server.terminate()

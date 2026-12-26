"""Count long normal forms independently by ordered context partitioning."""
from itertools import product
from math import prod
from functools import lru_cache
from pathlib import Path
import random
import subprocess
import sys
import tempfile

c=Path(sys.argv[1]).resolve()
examples=Path(__file__).resolve().parents[1]/"examples"


@lru_cache(None)
def count(goal, context):
    if isinstance(goal,tuple):
        domain,body=goal
        return count(body,context+(domain,))
    answer=0
    for i,head in enumerate(context):
        args=[]
        while isinstance(head,tuple):
            a,head=head
            args.append(a)
        if head!=goal:
            continue
        others=context[:i]+context[i+1:]
        for allocation in product(range(len(args)),repeat=len(others)):
            sub=[[] for _ in args]
            for where,item in zip(allocation,others):
                sub[where].append(item)
            answer+=prod(count(a,tuple(ctx)) for a,ctx in zip(args,sub))
            if answer>=2:
                return 2
    return answer


def types(size):
    if size==1:
        yield from "uv"
    for left in range(1,size):
        yield from product(types(left),types(size-left))


def render(t):
    if isinstance(t,str):
        return t
    return f"({render(t[0])} -o {render(t[1])})"


def run(*args,reject=False):
    r=subprocess.run([c,*args],capture_output=True,text=True,timeout=8)
    if reject:
        assert r.returncode==2 and not r.stdout,(args,r.stdout,r.stderr)
    else:
        assert r.returncode==0,(args,r.stderr)
    return r.stdout


with tempfile.TemporaryDirectory() as d:
    src=Path(d)/"goal.no"
    cert=Path(d)/"tree"
    hits=[0,0,0]
    rng=random.Random(113)
    for size in range(1,8):
        candidates=list(types(size))
        if size==6:
            # Include every inhabited six-leaf type. Uniform samples skew
            # strongly toward impossible sequents.
            candidates=[t for t in candidates if count(t,())]+rng.sample(
                [t for t in candidates if count(t,())==0],40)
        elif size>=5:
            candidates=rng.sample(candidates,50)
        for t in candidates:
            expected=count(t,())
            src.write_text("u : type\nv : type\n%synth f : "+render(t))
            answer=run("--unique-term",src)
            kind=["empty","unique","rival"][expected]
            assert answer.startswith(kind+" "),(t,expected,answer)
            hits[expected]+=1
            cert.write_text(answer)
            assert run("--verify-unique-term",cert,src)=="verified "+kind+"\n"
            for term in answer.splitlines()[1:]:
                cert.write_text(term)
                run("--verify-proof",cert,src)
    assert min(hits)>0
    for example in ("apply","exchange"):
        p=examples/(example+".no")
        result=run("--unique-term",p)
        if example=="apply":
            assert result.startswith("unique force")
            bad=[result.replace("force","split",1),result.replace("force 1","force 3"),result.replace("f x\n","x f\n")]
        else:
            assert result.startswith("rival ")
            bad=[result.replace("at 2","at 1"),result.replace("1 4 5 at","1 5 4 at"),result.replace("f x y\n","f y x\n")]
        assert all(t != result for t in bad)
        for t in bad+[result+"unused\n","",result[:-6]]:
            cert.write_text(t)
            run("--verify-unique-term",cert,p,reject=True)
    for goal in ["u : type\n%synth f : u -> u",
                 "u : type\na : u\n%synth f : u",
                 "%synth f : nat -o nat",
                 "u : type\n%synth f : u -o u & u"]:
        src.write_text(goal)
        run("--unique-term",src,reject=True)
    src.write_text("u : type\n%synth f : (u -o u) -o u -o u")
    tree=run("--unique-term",src)
    assert tree.startswith("unique split") and "unused" in tree
    cert.write_text(tree.replace("unused","done"))
    run("--verify-unique-term",cert,src,reject=True)
    run("--unique-term","--steps","1",src,reject=True)
print(f"Linear arrows: {sum(hits)} types, {hits[0]} empty, {hits[1]} unique, {hits[2]} multiple; all exported inhabitants checked")

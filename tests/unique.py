"""Independent test of explicit unique, empty and rival certificates."""
from collections import Counter
from pathlib import Path
import subprocess
import sys
import tempfile

clank=Path(sys.argv[1]).resolve()
examples=Path(__file__).resolve().parents[1]/"examples"
problem="".join((examples/"sudoku.clues").read_text().split())
solved="".join(subprocess.check_output([clank,examples/"sudoku.clank"],text=True).split()[1:])
checks=0


def run(*args,reject=False):
    global checks
    checks+=1
    p=subprocess.run([clank,*args],capture_output=True,text=True,timeout=10)
    if reject:
        assert p.returncode==2 and not p.stdout,(args,p.stdout,p.stderr)
        return p.stderr
    assert p.returncode==0,(args,p.stderr)
    return p.stdout


def create(clues):
    puzzle.write_text(clues)
    return run("--unique",puzzle)


def replay(clues,proof,reject=False):
    puzzle.write_text(clues)
    cert.write_text(proof)
    return run("--verify-unique",cert,puzzle,reject=reject)


with tempfile.TemporaryDirectory() as work:
    puzzle=Path(work)/"puzzle"
    cert=Path(work)/"proof"
    run(examples/"unique.clank")
    trace=create(problem)
    lines=trace.splitlines()
    assert lines[0]=="unique "+solved and lines[-1]=="done"
    assert len(lines)==66 and all(s.startswith("force ") for s in lines[1:-1])
    kinds=Counter(int(s.split()[1])//81 for s in lines[1:-1])
    assert kinds=={0:40,1:19,2:5}
    assert replay(problem,trace)=="verified unique\n"
    for bad in [trace.replace(solved,"0"*81),trace.replace("force","split",1),
                trace.replace("force","closed",1),trace.replace(lines[1],"force 324",1),
                trace.replace(lines[1],lines[2],1),trace+"done\n",trace[:-5]]:
        replay(problem,bad,True)
    assert create(solved)=="unique "+solved+"\ndone\n"
    altered=problem[:2]+"8"+problem[3:]
    unsat=create(altered)
    assert replay(altered,unsat)=="verified empty\n"
    replay(altered,trace,True)
    replay(problem,unsat,True)
    puzzle.write_text("11"+"0"*79)
    run("--unique",puzzle,reject=True)
    # A different thinning of the filled grid needs branching.
    branch="000004320200100080051020000000007600004892050700001032000000403072009508000040000"
    tree=create(branch)
    assert "split" in tree and tree.startswith("unique "+solved)
    assert replay(branch,tree)=="verified unique\n"
    replay(branch,tree.replace("split","force",1),True)
    replay(branch,tree.replace("closed","done",1),True)
    blank="0"*81
    two=create(blank)
    label,a,b,i=two.split()
    assert label=="rival" and a[int(i)]!=b[int(i)]
    assert replay(blank,two)=="verified rival\n"
    replay(blank,two.replace(b,a),True)
    replay(blank,f"rival {a} {b} 0",True)
    replay(blank,trace,True)
    run("--unique","--steps","1",puzzle,reject=True)
print(f"Uniqueness: {checks} checks, {len(trace)} byte single-path proof, {tree.count('split')} splits on alternate clues, and constructive rivals")

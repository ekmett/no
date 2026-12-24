"""Cross-check paths with rational arithmetic and with ordinary enumeration."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import itertools
import re
import subprocess
import sys
import tempfile

binary=Path(sys.argv[1]).resolve()
examples=Path(__file__).resolve().parents[1]/"examples"
runs=0


def run(src,*args,error=False):
    global runs
    runs+=1
    file.write_text(src)
    proc=subprocess.run([binary,*args,file],timeout=15,text=True,capture_output=True)
    if error:
        assert proc.returncode==2 and not proc.stdout
        return proc.stderr
    assert proc.returncode==0,(args,proc.stderr)
    return proc.stdout.splitlines()


def interval(s):
    m=re.fullmatch(r"([01]+|-) \[(\d+)/(\d+), (\d+)/(\d+)\) (.+)",s)
    assert m,s
    bits,lo,ld,hi,hd,result=m.groups()
    assert ld==hd and int(hi)==int(lo)+1
    left,right=Fraction(int(lo),int(ld)),Fraction(int(hi),int(hd))
    bits="" if bits=="-" else bits
    a=int(bits or "0",2)
    assert left<=Fraction(a,2**len(bits))<Fraction(a+1,2**len(bits))<=right
    return bits,left,right,result


with tempfile.TemporaryDirectory() as directory:
    file=Path(directory)/"bits.clank"
    program=(examples/"bits.clank").read_text()
    assert run(program,"--bits","-")==["- [0/1, 1/1) need_bit 3"]
    assert run(program,"--bits","01")==["01 [0/1, 1/1) need_bit 3"]
    assert run(program,"--bits","011111")==["011 [2/6, 3/6) pick 20"]
    assert run(program,"--bits","100")==["100 [3/6, 4/6) pick 21"]
    assert run(program,"--bit-depth","2")[-1]=="depth_exhausted"
    assert "binary prefix" in run(program,"--bits","012",error=True)
    assert "one query" in run(program+"%query pick _.","--bits","00",error=True)
    assert run("%query Permissible 4.","--bits","0",error=True)
    for n in range(1,18):
        src=f"%query all between 1 {n} _."
        rows=run(src,"--bit-depth","7")
        values=[interval(x) for x in rows]
        assert sorted((l,r) for _,l,r,_ in values)==[(Fraction(i,n),Fraction(i+1,n)) for i in range(n)]
        assert Counter(v[3] for v in values)==Counter(run(src))
    for n,m in [(3,5),(5,2),(7,3),(4,4)]:
        src=(f"%rule pairs : between 1 {n} ?a -> between 1 {m} ?b -> pair ?a ?b."
             "%query all pair _ _.")
        leaves=run(src,"--bit-depth","9")
        assert len(leaves)==n*m
        for line in leaves:
            prefix,l,r,result=interval(line)
            assert r-l==Fraction(1,n*m)
            assert run(src,"--bits",prefix)==[line]
        assert sorted(interval(s)[-1] for s in leaves)==sorted(run(src))
    # Branch order is determined by the active domain heuristic.
    filtered="%rule ok : between 1 3 ?n -> ?n != 2 -> test ?n. %query all test _."
    assert [interval(s)[-1] for s in run(filtered,"--bit-depth","2")]==["test 1","test 3"]
    first="%rule bad : 1=2 -> pick 0. %rule good : pick 1. %query pick _."
    assert run(first,"--bits","0")==["0 [0/2, 1/2) no_answer"]
    assert run(first,"--bit-depth","1")==["1 [1/2, 2/2) pick 1"]
    duplicated="%rule a : p 1. %rule b : p 1. %rule c : p 2. %query all p _."
    assert Counter(interval(s)[-1] for s in run(duplicated,"--bit-depth","8"))==Counter(["p 1","p 1","p 2"])
    loop="%rule loop : spin ?x -> spin ?x. %rule l : spin ?x -> p ?x. %rule r : p 7. %query p _."
    assert run(loop,"--steps","1024")==["budget_exhausted"]
    assert run(loop,"--bit-depth","1","--steps","1024")==["1 [1/2, 2/2) p 7"]
    assert run("%query nth _ [3,5,6] 5.","--bits","011")[0].endswith("nth 2 [3, 5, 6] 5")
    typed = "p : Nat -> type. a : p 10. b : p 20. c : p 30. %query p _."
    assert run(typed,"--proof","--bits","011")==["%check b : (p 20)."]
    assert run(typed,"--proof","--bits","11")==["%check c : (p 30)."]
    assert "need_bit" in run(typed,"--proof","--bits","0",error=True)
    assert run(typed,"--proof","--bit-depth","3")==["%check a : (p 10)."]
    assert "depth_exhausted" in run(typed,"--proof","--bit-depth","1",error=True)
    blocked = "p : Nat -> type. spin : Nat -> type. stuck : spin 2 -> spin 2. first : spin 2 -> p 2. ok : p 3. %query p _."
    assert run(blocked,"--proof","--bit-depth","1","--steps","1024")==["%check ok : (p 3)."]
    sudoku=(examples/"sudoku.clank").read_text()
    answer=run(sudoku)[0]
    assert run(sudoku,"--bits","-")==["- [0/1, 1/1) "+answer]
    names=" ".join("?x"+str(i) for i in range(170))
    body=" -> ".join("between 1 3 "+x for x in names.split())
    wide=f"%rule wide : {body} -> test {names}. %query test {names}."
    word="1"*300
    answer,=run(wide,"--bits",word)
    prefix,l,r,v=interval(answer)
    assert r==1 and r-l==Fraction(1,3**170) and v.split()[1:]==["3"]*170
    assert len(prefix)==(3**170).bit_length()
    exchange=(examples/"exchange.clank").read_text()
    assert run(exchange,"--bits","-")==["- [0/1, 1/1) need_bit 2"]
    assert run(exchange,"--bit-depth","0")==["depth_exhausted"]
    leaves=run(exchange,"--bit-depth","1")
    assert [interval(line)[-1].split(" => ")[-1] for line in leaves]==["f y x.","f x y."]
    for i,line in enumerate(leaves):
        assert run(exchange,"--bits",str(i)+"111")==[line]
        assert run(exchange,"--proof","--bits",str(i))==[interval(line)[-1]]
    assert run(exchange,"--proof","--bit-depth","1")==[interval(leaves[0])[-1]]
    assert "need_bit" in run(exchange,"--proof","--bits","-",error=True)
    assert "single final" in run(exchange+"%synth extra : A.","--bits","0",error=True)
    assert run(exchange,"--steps","1","--bit-depth","4")==["budget_exhausted"]
    # The choice is between first-premise rules, before solving the second.
    route=("A : type. B : type. C : type. E : type. f : A -o B. g : C -o B. "
           "pair : B -o A -o E. %synth t : pi (1 c : C) (1 a : A). E.")
    assert run(route,"--bits","0")==["0 [0/2, 1/2) no_answer"]
    assert "no_answer" in run(route,"--bits","0","--proof",error=True)
    assert run(route,"--bit-depth","1")==["1 [1/2, 2/2) t = fn c => fn a => pair (g c) a."]
    assert run(route.replace("B -o A -o E","(B & C) -o A -o E"),"--proof","--bit-depth","3")==["t = fn c => fn a => pair <g c, c> a."]
    assert run("A : type. %synth same : A & A -o A & A.","--proof","--bit-depth","1")==["same = fn x => x."]
    nested="A : type. B : type. x : A. y : A. z : A. pair : A -o A -o B. %synth p : B."
    leaves=run(nested,"--bit-depth","6")
    assert len(leaves)==9
    assert sorted(interval(s)[1] for s in leaves)==[Fraction(i,9) for i in range(9)]
    for line in leaves:
        bits,lo,hi,proof=interval(line)
        assert run(nested,"--bits",bits,"--proof")==[proof]
    transpose=(examples/"transpose.clank").read_text()
    assert "fold x" in run(transpose,"--proof","--bit-depth","0")[0]
    duplicate=transpose[transpose.index("zipWith :"):transpose.index("fold :")].replace("zipWith","alternate")
    tied=transpose.replace("zipWith :",duplicate+"zipWith :")
    assert "alternate cons" in run(tied,"--proof","--bits","0")[0]
    assert "zipWith cons" in run(tied,"--proof","--bits","1")[0]
print(f"Decoder: {runs} runs, exact coverage, replay, diverging branch and wide mixed-radix intervals")

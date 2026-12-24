"""End-to-end process timings for No's 256-bit Pythagorean example."""
from pathlib import Path
from statistics import median
from subprocess import run
from tempfile import TemporaryDirectory
from time import perf_counter
import os
import sys

no,proof=(Path(x).resolve() for x in sys.argv[1:])
example=Path(__file__).resolve().parents[2]/"examples"/"pythagoras.no"

with TemporaryDirectory() as tmp:
    root=Path(tmp)
    plan=root/"triangle.air"
    record=root/"triangle.txt"
    bundle=root/"triangle.tiles"
    plan.write_bytes(run([no,"--air","256",example],capture_output=True,check=True).stdout)
    witness=run([no,"--air-witness","256",example],capture_output=True,check=True).stdout
    record.write_bytes(witness)
    print("workers,replay_ms,prove_and_check_ms,verify_ms,bytes")
    previous=None
    for jobs in (1,2,4,8):
        env={**os.environ,"NO_JOBS":str(jobs)}
        def time_one(command,dest,data=b""):
            t=perf_counter()
            run([proof,command,plan,dest],input=data,capture_output=True,env=env,check=True)
            return (perf_counter()-t)*1000
        samples=[]
        for _ in range(7):
            samples.append((time_one("replay-air",record),
                            time_one("prove-tiles",bundle,witness),
                            time_one("verify-tiles",bundle)))
        current=bundle.read_bytes()
        if previous is not None and current!=previous:
            raise ValueError("worker count changed the proof")
        previous=current
        row=[f"{median(s):.3f}" for s in zip(*samples)]
        print(jobs,*row,len(current),sep=",")

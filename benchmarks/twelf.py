"""Optional reference measurements against an installed Twelf server."""
from hashlib import sha256
import os
from pathlib import Path
import re
from select import select
import shutil
from statistics import median
import subprocess
from time import perf_counter_ns

from cases import corpus

OK = b"%% OK %%\n"


def query(case):
    """Share the No inputs and oracle. Twelf prints only the substitution."""
    if case.answers == ("no_answer",):
        goal = re.fullmatch(r"%query ([^.\n]+)\n", case.query)
        if not goal or "_" in goal[1]:
            raise ValueError("expected a ground failure control")
        declaration = f"%query 0 1 {goal[1]}."
        return f"readDecl\n{declaration}\n".encode(), declaration.encode()
    goal = re.fullmatch(r"%query (.+) _\n", case.query)
    if not goal:
        raise ValueError(f"expected one trailing output in {case.query!r}")
    inputs = goal[1]
    answer, = case.answers
    term = answer.removeprefix(inputs + " ")
    if term == answer or not term.startswith("(") or not term.endswith(")"):
        raise ValueError(f"expected a ground application in {answer!r}")
    declaration = f"%query 1 1 {inputs} R."
    solution = f"---------- Solution 1 ---------- R = {term[1:-1]}."
    return f"readDecl\n{declaration}\n".encode(), f"{declaration} {solution}".encode()


def reply(server, deadline, command=b""):
    # Only one request outstanding, so output from adjacent queries cannot
    # arrive in the same read and distort the warm timings.
    if command:
        server.stdin.write(command)
        server.stdin.flush()
    data = bytearray()
    while not data.endswith(OK):
        wait = (deadline - perf_counter_ns()) / 1e9
        if wait <= 0 or not select([server.stdout], [], [], wait)[0]:
            raise TimeoutError("Twelf server did not finish in time")
        chunk = os.read(server.stdout.fileno(), 8192)
        data.extend(chunk)
        if not chunk or b"%% ABORT %%" in data:
            raise RuntimeError(f"Twelf command failed: {data[-500:]!r}")
    return bytes(data[:-len(OK)])


def observe(binary, load, command, expected, count, timeout):
    # Twelf may wrap after an opening parenthesis. Preserve every LF token.
    tokens = re.compile(rb"\w+|[^\w\s]").findall
    start = perf_counter_ns()
    deadline = start + timeout * 1e9
    with subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT) as server:
        try:
            version = reply(server, deadline)
            ready = perf_counter_ns()
            reply(server, deadline, load)
            loaded = perf_counter_ns()
            elapsed = []
            for i in range(count):
                before = perf_counter_ns()
                data = reply(server, before + timeout * 1e9, command)
                end = perf_counter_ns()
                elapsed.append((end - before) / 1e6)
                if i == 0:
                    first = end
                if tokens(data.rstrip(b"_ \n")) != tokens(expected):
                    raise ValueError(f"unexpected Twelf answer: {data[-500:]!r}")
            server.stdin.close()
            if server.wait(timeout=timeout):
                raise RuntimeError("Twelf server exited with an error")
        finally:
            server.kill()
    return version.decode().strip(), {
        "startup_ms": (ready - start) / 1e6,
        "setup_ms": (loaded - start) / 1e6,
        "first_ms": (first - start) / 1e6,
    }, elapsed


def phases(binary, load, command, batch, timeout):
    # Exclude pretty printing from Twelf's Solving timer. The query bounds
    # still enforce success or failure. Check every acknowledgement.
    script = load + b"set chatter 0\nTimers.reset\n" + command * batch + b"Timers.show\n"
    data = subprocess.run([binary], input=script, stdout=subprocess.PIPE,
                          check=True, timeout=timeout).stdout
    if data.count(OK) != batch + 5 or b"%% ABORT %%" in data:
        raise RuntimeError(f"Twelf timer batch failed: {data[-500:]!r}")
    times = {}
    for name in ("Parsing", "Reconstruction", "Compiling", "Solving"):
        found = re.search(rf"^{name}\s*: Real =\s*([\d.]+),", data.decode(), re.M)
        if not found:
            raise ValueError(f"missing Twelf timer for {name}")
        times[name] = float(found[1]) * 1000 / batch
    return times


def run(cases, *, samples, warmups, timeout):
    binary = shutil.which(os.environ.get("TWELF_SERVER", "twelf-server"))
    if not binary:
        raise FileNotFoundError("set TWELF_SERVER to an executable twelf-server")
    metadata = {
        "binary": binary,
        "sha256": sha256(Path(binary).read_bytes()).hexdigest(),
        "programs": {},
        "startup_ms": "spawn through initial server greeting",
        "setup_ms": "spawn through signature load",
        "first_ms": "spawn through first %query acknowledgement including answer or failure",
        "warm_ms": "consecutive readDecl replies on a separate persistent server per case "
                   "after warmups, including query parsing, solving, printing and pipe round trip",
        "phase_ms": "separate Twelf Timers.show Real means over phase_batch silent queries "
                    "after load. Solving includes the success continuation. "
                    "Aggregate times rounded to 1 ms.",
    }
    results = {}
    inputs = corpus(extended=True)
    for key in cases:
        case = inputs[key]
        if case.twelf is None:
            continue
        metadata["programs"][case.twelf.name] = sha256(case.twelf.read_bytes()).hexdigest()
        load = f"loadFile {case.twelf}\n".encode()
        if case.control:
            observe(binary, load, *query(case.control), 1, timeout)
        command, expected = query(case)
        row = results[key] = {"program": case.twelf.name}
        # Sample cold starts independently. Taking just the same numbered
        # reply from each fresh server can repeatedly time the same GC.
        version, _, stream = observe(binary, load, command, expected, warmups + samples, timeout)
        if metadata.setdefault("version", version) != version:
            raise RuntimeError("Twelf version changed during measurement")
        row["warm_ms"] = stream[warmups:]
        for i in range(warmups + samples):
            version, times, _ = observe(binary, load, command, expected, 1, timeout)
            if metadata["version"] != version:
                raise RuntimeError("Twelf version changed during measurement")
            if i >= warmups:
                for name, value in times.items():
                    row.setdefault(name, []).append(value)
        # Aim for a few hundred milliseconds total to amortize clock rounding.
        row["phase_batch"] = min(2048, max(1, round(250 / median(row["warm_ms"]))))
        row["phase_ms"] = phases(binary, load, command, row["phase_batch"], timeout)
    return {"backend": "twelf", "metadata": metadata, "cases": results}

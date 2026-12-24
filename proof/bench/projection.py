"""Functional reference for choosing an FFT prime after freezing a No tape.
This reads every integer and is neither a PCS nor a succinct proof.
"""
from hashlib import sha256, shake_256
from struct import pack
from sys import stdin


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def run(ops, cols, q=None):
    result = cols[:2]
    for op, i, j in ops:
        require(op in ("add", "mul") and 0 <= i < len(result) and 0 <= j < len(result), "bad gate")
        pairs = zip(result[i], result[j], strict=True)
        z = [x + y for x, y in pairs] if op == "add" else [x * y for x, y in pairs]
        result.append(z if q is None else [x % q for x in z])
    return result


def prime(root, bits, repetition):
    # q = k*2^t+1, k odd, 0<k<2^t. A Proth witness also gives a
    # primitive 2^t-th root. This restricted distribution is for tests.
    t = 32 if bits == 64 else 128
    width = bits - t
    tag = b"No/Proth-test/1" + root + pack("<III", bits, t, repetition)
    for attempt in range(100000):
        raw = shake_256(tag + pack("<I", attempt)).digest(64)
        k = (int.from_bytes(raw[:32], "little") & ((1 << width) - 1)) | (1 << (width-1)) | 1
        q = (k << t) + 1
        a = 2 + int.from_bytes(raw[32:], "little") % (q - 3)
        if pow(a, (q-1)//2, q) == q-1:
            require(k < 1 << t and q.bit_length() == bits, "bad prime shape")
            return q, pow(a, k, q), t, attempt + 1
    raise ValueError("prime sampling exhausted")


def fft(xs, w, q):
    v = list(xs)
    n = len(v)
    require(n >= 2 and n & (n-1) == 0 and pow(w, n//2, q) == q-1, "wrong FFT domain")
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            v[i], v[j] = v[j], v[i]
    size = 2
    while size <= n:
        half = size//2
        step = pow(w, n//size, q)
        twiddle = 1
        for j in range(half):
            for i in range(j, n, size):
                x, y = v[i], v[i+half]*twiddle % q
                v[i], v[i+half] = (x+y) % q, (x-y) % q
            twiddle = twiddle*step % q
        size *= 2
    return v


def check(raw):
    lines = raw.decode("ascii").splitlines()
    version, rows, count = lines[0].split()
    n, m = int(rows), int(count)
    require(version == "NO-TAPE-1" and n == 256 and m == 8, "unexpected fixture shape")
    ops = [(op, int(x), int(y)) for op, x, y in map(str.split, lines[1:m+1])]
    cols = [list(map(int, row.split())) for row in lines[m+1:]]
    require(len(cols) == 2+m and all(len(x) == n for x in cols), "wrong column length")
    require(all(0 <= x < 1 << 1024 for col in cols for x in col), "non-natural or oversized")
    require(run(ops, cols) == cols, "incorrect integer evaluation")
    # Canonical fixed-width byte commitment, including operation order and shape.
    h = sha256(b"No/frozen-test/1" + pack("<IIII", n, m, 1024, 32))
    for op, x, y in ops:
        h.update(pack("<BII", int(op == "mul"), x, y))
    for col in cols:
        for x in col:
            h.update(x.to_bytes(128, "little"))
    print("tape", h.hexdigest(), "max_bits", max(x.bit_length() for c in cols for x in c))
    seen = set()
    for bits in (64, 254):
        for rep in range(2):
            q, generator, t, tries = prime(h.digest(), bits, rep)
            require(q not in seen, "repeated test modulus")
            seen.add(q)
            reduced = [[x % q for x in c] for c in cols]
            field = run(ops, reduced[:2], q)
            require(field == reduced, "replay and direct reduction disagree")
            size = 32*n
            g = pow(generator, (1 << t)//size, q)
            w = pow(g, 32, q)
            inv_n = pow(n, -1, q)
            for col in field:
                coeff = [x*inv_n % q for x in fft(col, pow(w, -1, q), q)]
                require(fft(coeff, w, q) == col, "inverse FFT mismatch")
            # Check the output extension against Horner at independent positions.
            shift = 2
            while pow(shift, size, q) == 1:
                shift += 1
            scaled = [x * pow(shift, i, q) % q for i, x in enumerate(coeff)]
            lde = fft(scaled + [0]*(size-n), g, q)
            for i in (0, 1, 63, 321, 2345, size-1):
                point = shift * pow(g, i, q) % q
                v = 0
                for c in reversed(coeff):
                    v = (v*point+c) % q
                require(v == lde[i], "coset evaluation mismatch")
            print(f"{bits} bits, sample {rep}, {tries} attempts, q={q}, replay + FFT + LDE ok")


if __name__ == "__main__":
    check(stdin.buffer.read())

#!/usr/bin/env python3
"""Checks every file listed in claims.csv. Python 3.9+, standard library only.

It checks the stated properties of the files and nothing else. It does not compare them with any table,
so passing says nothing about whether a code is, or ever was, the best known."""
import csv, hashlib, itertools, os, sys
from fractions import Fraction
here = os.path.dirname(os.path.abspath(__file__))

def constant_weight(lines, n, d, w, size):
    words = [s for s in (l.strip() for l in lines) if len(s) == n and set(s) <= {"0", "1"}]
    if len(words) != size or len(set(words)) != size: return "wrong number of distinct words"
    if any(s.count("1") != w for s in words): return "wrong weight"
    # distance >= d  <=>  two words share at most w - d/2 ones  <=>  no (w - d/2 + 1)-subset occurs twice
    k = w - d // 2 + 1; seen = set()
    for s in words:
        m = [1 << i for i, c in enumerate(s) if c == "1"]
        for sub in itertools.combinations(m, k):
            x = sum(sub)
            if x in seen: return "two words are too close"
            seen.add(x)

def spherical(lines, dim, size, cosine):
    P = [tuple(map(int, l.split())) for l in lines if l.strip()]
    if len(P) != size or any(len(p) != dim or not any(p) for p in P): return "wrong shape"
    b = Fraction(cosine) ** 2; N = [sum(x * x for x in p) for p in P]
    for i, j in itertools.combinations(range(size), 2):
        q = sum(x * y for x, y in zip(P[i], P[j]))
        if q > 0 and q * q * b.denominator > b.numerator * N[i] * N[j]: return f"rows {i+1} and {j+1} are too close"

bad = 0; rows = list(csv.DictReader(open(os.path.join(here, "claims.csv"))))
for r in rows:
    data = open(os.path.join(here, r["file"]), "rb").read(); lines = data.decode().splitlines()
    n, size = int(r["dimension_or_length"]), int(r["size"])
    err = "file differs from the one submitted" if hashlib.sha256(data).hexdigest() != r["sha256"] else \
        constant_weight(lines, n, int(r["min_distance"]), int(r["weight"]), size) if r["type"] == "constant_weight" else \
        spherical(lines, n, size, r["max_cosine"])
    bad += err is not None
    print(("FAIL  " if err else "ok    ") + r["file"] + (": " + err if err else ""), flush=True)
print(f"{len(rows) - bad} of {len(rows)} files have the stated properties")
sys.exit(bool(bad))

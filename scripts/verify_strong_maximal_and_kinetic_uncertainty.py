"""Floating-point and exact tests of the statements of the paper.  They are not part of any proof.

Usage: python3 scripts/verify_strong_maximal_and_kinetic_uncertainty.py
Writes scripts/strong_maximal_and_kinetic_uncertainty_verification.json; the exit code is 1 if a test fails.
"""
import itertools
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

OUT = Path(__file__).with_name("strong_maximal_and_kinetic_uncertainty_verification.json")
rng = np.random.default_rng(20261222)
results = {}


def record(name, ok, **data):
    results[name] = {"pass": bool(ok), **data}


def cumulative(theta, D, n):
    """The table S(r), 0 <= r_i <= D, from the rule m(0) = 1, m(r) = theta S(r)."""
    S = np.zeros((D + 1,) * n, dtype=object if isinstance(theta, Fraction) else float)
    for r in itertools.product(range(D + 1), repeat=n):
        if not any(r):
            S[r] = Fraction(1) if isinstance(theta, Fraction) else 1.0
            continue
        # sum of the masses strictly below r, by inclusion and exclusion
        s = 0
        for e in itertools.product((0, 1), repeat=n):
            if any(e) and all(a >= b for a, b in zip(r, e)):
                s += (-1) ** (sum(e) + 1) * S[tuple(a - b for a, b in zip(r, e))]
        S[r] = s / (1 - theta)
    return S


def series(theta, r, terms=400):
    return (1 - theta) * math.fsum(
        theta ** k * math.prod(math.comb(a + k, k) for a in r) for k in range(terms))


# 1. the generating series, including the boundary cases
worst = 0.0
for n in (1, 2, 3, 4):
    for theta in (Fraction(1, 7), Fraction(1, 40)):
        S = cumulative(theta, 3, n)
        for r in itertools.product(range(4), repeat=n):
            worst = max(worst, abs(series(float(theta), r) / float(S[r]) - 1))
record("mass_series", worst < 1e-10, max_relative_error=worst)

# 2. step ratio and hyperbolic region, theta = 2^-(n+1) D^-(n-1)
rows, ok = [], True
for n, D in ((2, 4), (2, 32), (2, 128), (3, 4), (3, 20), (4, 6)):
    theta = 2.0 ** (-(n + 1)) * D ** (-(n - 1.0))
    S = cumulative(theta, D, n)
    step = max(float((np.take(S, range(1, D + 1), axis=a) / np.take(S, range(D), axis=a)).max()) for a in range(n))
    hyp = max(float(S[r]) for r in itertools.product(range(1, D + 1), repeat=n) if math.prod(r) <= D ** (n - 1))
    ok &= step <= 1.5 and hyp <= 2
    rows.append({"n": n, "D": D, "max_step_ratio": step, "max_on_hyperbolic_region": hyp})
record("step_ratio_and_hyperbolic_region", ok, rows=rows)

# 3. lattice points
rows, ok = [], True
for m, L in ((1, 2), (1, 50), (1, 400), (2, 2), (2, 4), (2, 8), (3, 2), (3, 3)):
    D, M = L ** m, L ** (m * m)

    def count(k, bound):
        if k == 1:
            return min(D, bound)
        return sum(count(k - 1, bound // t) for t in range(1, min(D, bound) + 1))

    c, low = count(m + 1, M), M / 2 * math.log(L) ** m
    ok &= c >= low
    rows.append({"n": m + 1, "L": L, "count": c, "bound": low})
record("lattice_points", ok, rows=rows)


# 4. comparison of intervals with anchored intervals
def index_measures(a, b, D):
    """Measure of {t in [a,b] : idx(t) = u} for u = 0..D, exactly up to rounding."""
    pts = [0.0] + [2.0 ** (u - D) for u in range(D + 1)]
    out = np.zeros(D + 1)
    for k in range(math.floor(a / 2) - 1, math.ceil(b / 2) + 2):
        for u in range(D + 1):
            for lo, hi in ((pts[u], pts[u + 1]), (-pts[u + 1], -pts[u])):
                out[u] += max(0.0, min(b, 2 * k + hi) - max(a, 2 * k + lo))
    return out


def anchored(r, D):
    ln = [1.0] + [2.0 ** (u - 1) for u in range(1, D + 1)]
    return np.array([ln[u] / 2 ** r if u <= r else 0.0 for u in range(D + 1)])


def random_interval(D):
    length = 2.0 ** rng.uniform(-D - 3, 3)
    c = rng.choice([rng.uniform(-3, 3), 2 * rng.integers(-1, 2) + 2.0 ** rng.uniform(-D - 2, 0) * rng.choice([-1, 1]),
                    rng.uniform(-1, 1) * length])
    return c - length * rng.uniform(0, 1), length


worst = 0.0
for _ in range(20000):
    D = int(rng.integers(1, 12))
    a, length = random_interval(D)
    q = index_measures(a, a + length, D) / length
    r = max(u for u in range(D + 1) if q[u] > 1e-12)
    worst = max(worst, float(max(q[u] / anchored(r, D)[u] for u in range(r + 1))))
record("interval_comparison", worst <= 8, max_ratio=worst, bound=8)

# 5. the characteristic: random boxes against the bounds of the paper
rows, ok = [], True
for n, D, p in ((2, 8, 1.5), (2, 8, 2.0), (2, 8, 3.0), (2, 24, 2.0), (3, 5, 1.5), (3, 5, 2.0), (3, 5, 3.0)):
    theta = 2.0 ** (-(n + 1)) * D ** (-(n - 1.0))
    S = cumulative(theta, D, n).astype(float)
    m = theta * S
    m[(0,) * n] = 1.0
    ln = np.array([1.0] + [2.0 ** (u - 1) for u in range(1, D + 1)])
    vol = ln
    for _ in range(n - 1):
        vol = np.multiply.outer(vol, ln)
    sigma = m / vol
    w = sigma ** (-(p - 1))

    def product(qs):
        A, B = w, sigma
        for q in qs:
            A, B = np.tensordot(q, A, axes=(0, 0)), np.tensordot(q, B, axes=(0, 0))
        return float(A) * float(B) ** (p - 1)

    best = 0.0
    for r in itertools.product(range(D + 1), repeat=n):
        best = max(best, product([anchored(a, D) for a in r]))
    anchored_best = best
    for _ in range(3000):
        qs = []
        for _ in range(n):
            a, length = random_interval(D)
            qs.append(index_measures(a, a + length, D) / length)
        best = max(best, product(qs))
    low, up = 4.0 ** (-p) * theta ** (-(p - 1)), 8.0 ** (n * p) * 2 ** n * theta ** (-(p - 1))
    ok &= low <= best <= up and anchored_best <= 2 ** n * theta ** (-(p - 1))
    rows.append({"n": n, "D": D, "p": p, "largest_value_times_theta_power": best * theta ** (p - 1),
                 "anchored_value_times_theta_power": anchored_best * theta ** (p - 1)})
record("characteristic", ok, rows=rows)

# 6. the additive inequality on the line: lowest eigenvalue of |D|^(2 alpha) + |t|^(2 beta)
N, R = 1024, 24.0
t = (np.arange(N) - N // 2) * (2 * R / N)
om = 2 * np.pi * np.fft.fftfreq(N, d=2 * R / N)
F = np.fft.fft(np.eye(N), axis=0)
rows, ok = [], True
for al, be in ((0.5, 1.0), (1.0, 1.0), (1.0, 2.0), (2.0, 1.0), (2.0, 2.0), (0.5, 2.0), (1.5, 0.75)):
    K = np.real(np.fft.ifft((np.abs(om) ** (2 * al))[:, None] * F, axis=0))
    H = (K + K.T) / 2 + np.diag(np.abs(t) ** (2 * be))
    low = float(np.linalg.eigvalsh(H)[0])
    kap2 = lambda s: (8 / math.pi) ** s
    proved = 1 / (4 * (kap2(al) + kap2(be)))
    Ks = lambda s: 2 * math.exp(1 / s) * math.gamma(1 + 1 / s) * s ** (1 / s)
    a, b = al / (al + be), be / (al + be)
    M2 = (Ks(2 * al) * Ks(2 * be) / (math.pi * math.e)) ** (2 * al * be / (al + be))
    entropic = 1 / (M2 * a ** a * b ** b)
    ok &= proved <= low * (1 + 1e-6) and entropic <= low * (1 + 1e-6)
    if al == be == 1:
        ok &= abs(low - 1) < 1e-6 and abs(entropic - 1) < 1e-12
    rows.append({"alpha": al, "beta": be, "lowest_eigenvalue": low, "from_the_elementary_constant": proved,
                 "from_the_entropic_constant": entropic})
record("uncertainty_on_the_line", ok, rows=rows)

# 7. the exponent of the dilation: lambda^(2a) X + lambda^(-2b) Y is proportional to X + |phi|^(2b) Y
worst = 0.0
for _ in range(200):
    al, be, phi = rng.uniform(0.2, 3), rng.uniform(0.2, 3), rng.uniform(0.1, 10)
    lam = phi ** (-be / (al + be))
    worst = max(worst, abs(lam ** (-2 * be) / lam ** (2 * al) / phi ** (2 * be) - 1),
                abs(lam ** (-2 * al) / phi ** (2 * al * be / (al + be)) - 1))
record("dilation_exponent", worst < 1e-9, max_relative_error=worst)

results["all_pass"] = all(v["pass"] for v in results.values())
OUT.write_text(json.dumps(results, indent=1) + "\n")
print(json.dumps({k: (v if isinstance(v, bool) else v["pass"]) for k, v in results.items()}))
sys.exit(0 if results["all_pass"] else 1)

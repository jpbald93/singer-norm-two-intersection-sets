"""Shared data for the independent checks.

One primitive element w of E = F_{s^6}; the generator of K* = F_{s^3}* is u = w^(s^3+1), so that
nu(i) = i mod n (n = s^2+s+1) on points w^i of PG(2,s^2), and Theorem 1.1 holds with a = 1 for
l1 = {i : Tr_{E/L}(w^i) = 0}.  B = {j : Tr_{K/F}(u^j) = 0} is the line of PG(2,s) used throughout.

Field arithmetic: a log table of w built from a primitive polynomial (galois.primitive_poly) for
s^6 <= 11^6, and the galois library directly for larger fields.
"""
import numpy as np
import galois


def exp_table(p, d):
    """Rows T[i] = coefficients (low to high) of x^i modulo a primitive polynomial of degree d over F_p."""
    f = galois.primitive_poly(p, d)
    co = np.array([int(c) for c in f.coeffs[::-1]][:d], dtype=np.int64)   # monic, low -> high
    Q = p ** d
    T = np.zeros((Q - 1, d), dtype=np.int16)
    v = np.zeros(d, dtype=np.int64); v[0] = 1
    for i in range(Q - 1):
        T[i] = v
        top = v[-1]
        v = np.roll(v, 1); v[0] = 0
        if top:
            v = (v - top * co) % p
    assert (v == np.eye(d, dtype=np.int64)[0]).all(), "x is not primitive"
    return T


def nu_l1_and_B(p, e):
    """Return s, n, nu(l1) as a multiplicity vector on Z_n, and B as a sorted array."""
    s = p ** e; d = 6 * e; QQ = s ** 6 - 1
    N2 = QQ // (s * s - 1); n = s * s + s + 1
    i = np.arange(N2, dtype=np.int64); j = np.arange(n, dtype=np.int64); g = s ** 3 + 1
    if s ** 6 <= 11 ** 6:
        T = exp_table(p, d)
        tr = (T[i] + T[(i * s ** 2) % QQ] + T[(i * s ** 4) % QQ]) % p
        l1 = i[~tr.any(axis=1)]
        trK = (T[(j * g) % QQ] + T[(j * g * s) % QQ] + T[(j * g * s * s) % QQ]) % p
        B = j[~trK.any(axis=1)]
    else:
        GF = galois.GF(p ** d); w = GF.primitive_element
        x = w ** i
        l1 = i[(x + x ** (s ** 2) + x ** (s ** 4)) == 0]
        y = (w ** g) ** j
        B = j[(y + y ** s + y ** (s * s)) == 0]
    assert len(l1) == s * s + 1 and len(B) == s + 1
    nu = np.bincount(l1 % n, minlength=n)
    return s, n, nu, np.sort(B)


def product(B, n):
    """B.B as a multiplicity vector on Z_n (additive notation for the cyclic group A)."""
    return np.bincount(((B[:, None] + B[None, :]) % n).ravel(), minlength=n)

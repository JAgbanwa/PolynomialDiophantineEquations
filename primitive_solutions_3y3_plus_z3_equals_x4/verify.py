"""Finite checks for the primitive solutions of 3y^3+z^3=x^4.

Run python3 verify.py, with assertions enabled. Python 3.9+.
All arithmetic uses integers, rational numbers and finite rings.
"""
from fractions import Fraction
from itertools import product
from math import gcd

import descent
from descent import add, mul, sq, one, alpha, eta, pi

if not __debug__:
    raise RuntimeError("Run without -O so the assertions are checked.")

p, modulus, M = 7, 49, 344
ZERO = (0, 0, 0)
UNITS = (one, eta)
BASIS = (
    (((12, 0, 0), (36, 0, 0)), ((3, 3, 1), (3, 9, 3))),
    (((0, -3, 3), (-18, 9, 3)), ((0, 6, 0), (0, 0, 12)),
     ((6, 6, -6), (0, 36, -24))),
)
EXTRA = (((-9, 9, 0), (-36, -9, 27)), ((-6, 0, 6), (-36, 36, 0)),
         ((3, -3, 3), (-9, 9, 3)))


def scale(k, x):
    return tuple(k*a for a in x)


def norm(x):
    a, b, c = x
    return a**3 + 3*b**3 + 9*c**3 - 9*a*b*c


def form(i, u, v):
    if i == 0:
        return (u*u, 2*u*v, -2*v*v)
    return (4*u*u-2*u*v-2*v*v, 2*u*u-2*v*v, 2*u*u-v*v)


def elementary():
    assert norm(eta) == 1 and norm(pi) == 2 and norm(descent.rho) == 4
    for i, expected in enumerate([{one, alpha}, {alpha}, set(), set()]):
        unit = one
        for _ in range(i):
            unit = mul(unit, eta)
        S = set()
        for g in product(range(8), repeat=3):
            z, y, c = mul(unit, sq(sq(g)))
            if c % 8 == 0 and (z % 2 or y % 2):
                S.add(tuple(b % 2 for b in g))
        assert S == expected
        print("Exponent", i, "possible gamma mod 2:", sorted(S))

    for i, u, v, factor, g in [(0, 1, 0, 1, one), (0, 0, 1, -2, alpha),
                                (1, 1, 1, 1, alpha), (1, -5, 3, 1, (10, 1, 2))]:
        assert form(i, u, v) == scale(factor, sq(g))
        z, y, c = mul(UNITS[i], sq(sq(g)))
        x = norm(g)
        assert c == 0 and x**4 == 3*y**3 + z**3
        assert (x, y, z) == {(0, 1, 0): (1, 0, 1), (0, 0, 1): (3, 3, 0),
                             (1, 1, 1): (3, -6, 9), (1, -5, 3): (895, 6202, -4199)}[i, u, v]
        print("Reconstruction", (x, y, z), "gcd =", gcd(x, y, z))


# Arithmetic in (Z/49)[alpha]/(alpha^3-3).
def rep(x):
    return (x, 0, 0) if isinstance(x, int) else x


def reduce49(x):
    return tuple(a % modulus for a in rep(x))


def plus(*terms):
    return reduce49(tuple(map(sum, zip(*map(rep, terms)))))


def times(*terms):
    out = one
    for v in terms:
        out = reduce49(mul(out, rep(v)))
    return out


def power(x, n):
    out = one
    while n:
        if n & 1:
            out = times(out, x)
        x = times(x, x)
        n //= 2
    return out


def inverse(x):
    a, b, c = rep(x)
    u = (a*a-3*b*c, 3*c*c-a*b, b*b-a*c)
    v = times(u, pow(norm(rep(x)), -1, modulus))
    assert times(x, v) == one
    return v


def sqrt_unit(x):
    # First modulo 7 (343 = 3 mod 4), then one Newton step.
    y = power(x, 86)
    z = times(25, plus(y, times(x, inverse(y))))
    assert times(z, z) == x
    return z


def over7(x):
    assert all(t % 7 == 0 for t in x)
    return tuple(t//7 % 7 for t in x)


def log_unit(x):
    return over7(plus(1, times(-1, power(x, 342))))


def chi(x):
    _, b, c = log_unit(x)
    _, r, s = log_unit(eta)
    return (b*s - c*r) % 7


def check_field():
    assert all((u**3-3) % 7 for u in range(7))
    assert log_unit(eta) == (0, 2, 0) and chi(pi) == 6
    field = list(product(range(7), repeat=3))

    def mod7(x):
        return tuple(v % 7 for v in x)

    squares = {mod7(sq(x)) for x in field}
    for unit in UNITS:
        count = 1
        for x in field:
            r = mod7(mul(x, add(sq(x), scale(-36, unit))))
            count += (1 if r == ZERO else 2 if r in squares else 0)
        assert count == M


def local(i, X, Y, Z=one):
    """Return log([M]P)/7 and chi(F_M(Z*X,Z)), both modulo 7."""
    X, Y, Z = map(reduce49, (X, Y, Z))
    A = times(-36, UNITS[i])
    assert times(Y, Y) == times(X, plus(times(X, X), A))
    inv2Y = inverse(times(2, Y))
    cache = {0: ZERO, 1: one, 2: times(2, Y),
             3: plus(times(3, power(X, 4)), times(6, A, X, X), times(-1, A, A)),
             4: times(4, Y, plus(power(X, 6), times(5, A, power(X, 4)),
                                times(-5, A, A, X, X), times(-1, A, A, A)))}

    def diff(j):
        return plus(times(psi(j+2), power(psi(j-1), 2)),
                    times(-1, psi(j-2), power(psi(j+1), 2)))

    def psi(n):
        if n in cache:
            return cache[n]
        j = n//2
        if n % 2:
            t = plus(times(psi(j+2), power(psi(j), 3)),
                     times(-1, psi(j-1), power(psi(j+1), 3)))
        else:
            t = times(psi(j), inv2Y, diff(j))
        cache[n] = t
        return t

    F = plus(times(X, psi(M), psi(M)), times(-1, psi(M-1), psi(M+1)))
    W = times(25, inv2Y, diff(M))
    assert all(a % 7 == 0 for a in psi(M))
    assert power(W, 2) == power(F, 3)
    # Independent check of the Kummer coordinates using the biquadratic
    # addition identity and duplication (no division polynomials here).
    def kummer(n):
        if n == 1:
            return X, one
        x, z = kummer(n//2)
        if n % 2 == 0:
            return (power(plus(times(x, x), times(-1, A, z, z)), 2),
                    times(4, x, z, plus(times(x, x), times(A, z, z))))
        y, w = kummer(n//2+1)
        return (times(inverse(X), power(plus(times(x, y), times(-1, A, z, w)), 2)),
                power(plus(times(x, w), times(-1, y, z)), 2))

    assert kummer(M) == (F, ZERO)
    t = times(-1, F, psi(M), inverse(W))
    return over7(t), (chi(F) + M*M*chi(Z)) % 7


def dyadic(X, degree):
    # Truncate valuations at 4. 11 is the simple root modulo 16.
    def val(x):
        a, b, c = x
        if degree == 1:
            n = gcd(16, a+11*b+121*c)
        else:
            n = gcd(16, a-121*c, b-11*c)
        return n.bit_length()-1
    k = val(X)
    if k == 0:
        return 0
    if k >= 2:
        return 1
    # For k=1, v(X^2-a) = 2+b.
    w = val(add(sq(X), scale(36, eta)))
    return {2: 1, 3: Fraction(3, 2), 4: Fraction(7, 4)}[w]


def solve(rows, rhs):
    """Elimination over F_7 with full column rank and a consistent RHS."""
    n = len(rows[0])
    R = [list(r)+[b] for r, b in zip(rows, rhs)]
    for j in range(n):
        k = next(k for k in range(j, len(R)) if R[k][j] % 7)
        R[k], R[j] = R[j], R[k]
        inv = pow(R[j][j], -1, 7)
        R[j] = [a*inv % 7 for a in R[j]]
        for k in range(len(R)):
            if k != j:
                R[k] = [(a-R[k][j]*b) % 7 for a, b in zip(R[k], R[j])]
    assert all(not any(row) for row in R[n:])
    return tuple(row[-1] for row in R[:n])


def mon(v):
    return tuple(v[i]*v[j] % 7 for i in range(3) for j in range(i, 3))


def calibrate():
    rows, values = [], []
    for i, points in enumerate((BASIS[0], BASIS[1]+EXTRA)):
        for X, Y in points:
            assert sq(Y) == mul(X, add(sq(X), scale(-36, UNITS[i])))
            L, H = local(i, X, Y)
            if i == 0:
                print("E0", X, "log", L)
                continue
            d1, d2 = dyadic(X, 1), dyadic(X, 2)
            correction = d1 - d2
            c = correction.numerator*pow(correction.denominator, -1, 7)
            h = (H-M*M*c*chi(pi)) % 7
            print("E1", X, "log", L, "chi(F)", H, "dyadic", d1, d2, "height", h)
            rows.append(mon(L))
            values.append(h)
    coeff = solve(rows, values)
    assert coeff == (3, 2, 1, 6, 1, 3)
    return coeff


def disks(i, coeff):
    logs = [local(i, X, Y)[0] for X, Y in BASIS[i]]
    mat = list(zip(*logs))
    assert solve(mat, ZERO) == (0,)*(2+i)
    if not i:
        assert all(w[1] == w[2] for w in logs)
    candidates = []
    for r in range(8):
        u, v = (r, 1) if r < 7 else (1, 0)
        delta = form(i, u, v)
        assert norm(delta) % 7
        if i and pow(norm(delta), 3, 7) != 1:
            continue
        vals, vectors = [], []
        for s in range(7):
            U, V = u+7*s*v, v+7*s*(1-v)
            d = form(i, U, V)
            Z = times(UNITS[i], d, d)
            X = times(12, norm(d), inverse(times(Z, d)))
            Y = sqrt_unit(times(X, plus(times(X, X), times(-36, UNITS[i]))))
            L, H = local(i, X, Y, Z)
            if i:
                val = H-sum(a*b for a, b in zip(coeff, mon(L)))
            else:
                val = L[2]-L[1]
            vals.append(val % 7)
            if val % 7 == 0:
                w = solve(mat, L)
                vectors.append((s, w))
                candidates.append(((U, V), w))
        c = vals[0]
        a = (vals[2]-2*vals[1]+c)*4 % 7
        b = (vals[1]-c-a) % 7
        assert i or a == 0
        assert vals == [(a*s*s+b*s+c) % 7 for s in range(7)]
        assert all((2*a*s+b) % 7 for s, w in vectors)
        print("disk", (u, v), "polynomial (a,b,c)", (a, b, c), "roots", vectors)
    expected = [
        [((0, 1), (1, 0)), ((22, 1), (5, 1)), ((37, 1), (6, 4)),
         ((45, 1), (2, 2)), ((39, 1), (1, 2)), ((41, 1), (5, 5)), ((1, 0), (1, 0))],
        [((1, 1), (6, 0, 1)), ((36, 1), (0, 1, 5)), ((31, 1), (1, 3, 3)),
         ((1, 7), (4, 1, 0)), ((1, 35), (3, 5, 6))],
    ]
    assert candidates == expected[i]
    return candidates


if __name__ == "__main__":
    elementary()
    descent.run()
    check_field()
    coeff = calibrate()
    from sieve import filter_candidates
    for i in (0, 1):
        cand = disks(i, coeff)
        survivors = filter_candidates(i, BASIS[i], cand, form)
        assert survivors == ([(0, 1), (1, 0)] if not i else [(1, 1), (31, 1)])
    print("All finite checks passed.")

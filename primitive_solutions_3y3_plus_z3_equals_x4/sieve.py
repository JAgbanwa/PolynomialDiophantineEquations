"""Finite-field certificate for the auxiliary sieve. Invoked by verify.py under Python 3.9+."""
from itertools import product


def add(P, Q, A, p):
    """Addition on y^2=x^3+A*x over F_p. None is the origin."""
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u:
        if y != v or y == 0:
            return None
        slope = (3*x*x + A) * pow(2*y, -1, p) % p
    else:
        slope = (v-y) * pow(u-x, -1, p) % p
    z = (slope*slope - x - u) % p
    return z, (slope*(x-z) - y) % p


def mul(n, P, A, p):
    Q = None
    while n:
        if n % 2:
            Q = add(P, Q, A, p)
        n //= 2
        P = add(P, P, A, p)
    return Q


def table(i, roots, p, ell, squares, basis):
    """Invert reduction of generator combinations after multiplying by (p+1)/ell."""
    assert (p+1) % ell == 0
    k = (p+1)//ell
    maps = []
    for r in roots:
        A = -36*(r*r-2)**i % p
        assert A != 0
        count = 1 + sum(len(squares[(x**3+A*x) % p]) for x in range(p))
        assert count == p+1
        G = []
        for P in basis:
            x, y = ((a+b*r+c*r*r) % p for a, b, c in P)
            assert (y*y - x**3 - A*x) % p == 0
            G.append(mul(k, (x, y), A, p))
        M = {}
        for v in product(range(ell), repeat=len(basis)):
            Q = None
            for coeff, R in zip(v, G):
                Q = add(Q, mul(coeff, R, A, p), A, p)
            M[v] = Q
        maps.append(M)
    inv = {tuple(M[v] for M in maps): v for v in maps[0]}
    assert len(inv) == ell**len(basis)  # injectivity, also certifies saturation at ell
    return inv


def images(i, roots, p, squares, form):
    """Enumerate local triples allowing all signs independently."""
    if i == 0:
        assert squares[-2 % p]  # possible rational factor -1/2 is a square
    for u, v in [(t, 1) for t in range(p)] + [(1, 0)]:
        a, b, c = form(i, u, v)
        d = [(a + b*r + c*r*r) % p for r in roots]
        H = d[0]*d[1]*d[2] % p
        if not H:
            # At such a point all projected coordinates are zero for ell=7,13.
            assert d.count(0) == 1
            yield (None, None, None)
            continue
        if any(not squares[t] for t in d):
            continue
        coords = []
        for r, t in zip(roots, d):
            unit = pow(r*r-2, i, p)
            A = -36*unit % p
            x = 12*H*pow(unit*t**3, -1, p) % p
            coords.append([(x, y) for y in squares[(x**3 + A*x) % p]])
        yield from product(*coords)


def profiles(i, basis, p, primes, form):
    assert all(p % j for j in range(2, p))
    roots = [r for r in range(p) if (r**3-3) % p == 0]
    assert len(roots) == 3 and p % 4 == 3
    squares = [[] for _ in range(p)]
    for y in range(p):
        squares[y*y % p].append(y)
    tables = [table(i, roots, p, ell, squares, basis) for ell in primes]
    out = set()
    for points in images(i, roots, p, squares, form):
        v = []
        for ell, inv in zip(primes, tables):
            key = tuple(mul((p+1)//ell, P, -36*(r*r-2)**i % p, p)
                        for P, r in zip(points, roots))
            if key not in inv:
                break  # impossible for a global point
            v.append(inv[key])
        else:
            out.add(tuple(v))
    assert len(out) == {307: 14, 643: 26, 103: 97, 727: 717}[p]
    print("q =", p, "roots =", roots, "profiles =", len(out))
    return out


def filter_candidates(i, basis, candidates, form):
    if i == 0:
        S, T = [{v for (v,) in profiles(0, basis, q, (7,), form)}
                for q in (307, 643)]
        for t, v in candidates:
            print(t, v, "permitted at 307, 643:", v in S, v in T)
        possible = S & T
    else:
        W = {v for (v,) in profiles(1, basis, 103, (13,), form)}
        pairs = profiles(1, basis, 727, (7, 13), form)
        for t, v in candidates:
            rows = {b for a, b in pairs if a == v}
            print(t, v, "gives", sorted(rows), "intersection", sorted(rows & W))
        possible = {a for a, b in pairs if b in W}
    assert all(tuple(-x % 7 for x in v) in possible for v in possible)
    return [t for t, v in candidates if v in possible]

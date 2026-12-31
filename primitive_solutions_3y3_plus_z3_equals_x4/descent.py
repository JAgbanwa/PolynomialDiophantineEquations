"""Finite local tests for the two 2-isogeny descents. Run with Python 3."""
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so that all assertions are checked.")


def mul(u, v):
    a, b, c = u
    x, y, z = v
    return (a*x + 3*b*z + 3*c*y,
            b*x + a*y + 3*c*z, c*x + b*y + a*z)


def sq(u):
    return mul(u, u)


def add(u, v):
    return tuple(x+y for x, y in zip(u, v))


def div(u, v):
    a, b, c = v
    n = a**3 + 3*b**3 + 9*c**3 - 9*a*b*c
    t = mul(u, (a*a-3*b*c, 3*c*c-a*b, b*b-a*c))
    assert all(x % n == 0 for x in t)
    return tuple(x//n for x in t)


one, alpha = (1, 0, 0), (0, 1, 0)
minus, eta = (-1, 0, 0), (-2, 0, 1)
pi, rho = (-1, 1, 0), (1, 1, 1)


def soluble(d, e, r):
    # 11^3 = 3 (mod 16).  Test at pi for r=1, rho for r=2.
    def red(v):
        a, b, c = v
        if r == 1:
            return ((a + 11*b + 121*c) % 16, 0, 0)
        return ((a-121*c) % 16, (b-11*c) % 16, 0)
    ring = [(a, b, 0) for a in range(16)
            for b in range(1 if r == 1 else 16)]
    squares = {red(sq(v)) for v in ring}
    fourths = {red(sq(v)) for v in squares}
    return any(red(add(d, mul(e, v))) in squares or
               red(add(e, mul(d, v))) in squares for v in fourths)


def run():
    assert 11**3 % 16 == 3
    for i, unit in enumerate((one, eta)):
        C = mul(sq(alpha), unit)
        B = mul((-4, 0, 0), C)
        result = set()
        for bits in product(range(2), repeat=5):
            d = one
            for bit, factor in zip(bits, (minus, eta, alpha, pi, rho)):
                if bit:
                    d = mul(d, factor)
            if soluble(d, div(B, d), 2-i):
                result.add(bits)
        assert result == {bits for bits in product(range(2), repeat=5)
                          if (sum(bits[:3]) % 2 if i else bits[1]) == 0}
        assert len(result) == 16
        dual = [d for d in (one, eta) if soluble(d, div(C, d), 1)]
        assert dual == ([one, eta] if i else [one])
        print('Unit exponent', i, 'image sizes at most', len(result),
              len(dual), 'rank at most', 2+i)


if __name__ == '__main__':
    run()

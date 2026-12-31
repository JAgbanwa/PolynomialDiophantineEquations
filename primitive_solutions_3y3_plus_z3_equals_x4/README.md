# Primitive solutions of 3y³ + z³ = x⁴

The complete list, in the order $(x,y,z)$ and with $\gcd(x,y,z)=1$, is

$$
(\pm1,0,1),\qquad (\pm895,6202,-4199).
$$

Primitivity matters. For example, $(t^3,0,t^4)$ solves the equation for every integer $t$.

[Read the proof (PDF)](primitive_solutions.pdf) · [LaTeX source](primitive_solutions.tex)

## Why the list is exhaustive

The descent keeps the fourth power in $\mathbb Q(\sqrt[3]{3})$. A calculation modulo 8 leaves two unit classes. Each yields a rational parameter and a point on an elliptic curve over the cubic field.

| Unit exponent | Rank | Equation used at 7 | Auxiliary primes | Surviving parameters $[U:V]$ |
| --- | ---: | --- | --- | --- |
| 0 | 2 | Linear relation among elliptic logarithms | 307, 643 | $[0:1]$, $[1:0]$ |
| 1 | 3 | Quadratic height in logarithm coordinates | 103, 727 | $[1:1]$, $[-5:3]$ |

Every surviving root is simple in its local coordinate, so each residue class contains at most one parameter. The four exact parameters account for all four classes. Two give triples of gcd 3. The other two give the primitive solutions above, with either sign of $x$.

## Reproduce the finite calculations

Run this command from this directory with Python 3.9 or later and assertions enabled. The scripts use only the standard library.

```sh
python3 verify.py
```

The last line of a successful run is `All finite checks passed.`

- [verify.py](verify.py) checks the initial congruences, elliptic points, logarithms, height coefficients, residue polynomials, simple roots and reconstruction. It runs both helper modules.
- [descent.py](descent.py) computes the local restrictions for the two isogeny descents.
- [sieve.py](sieve.py) enumerates projective parameters over four finite fields and compares the resulting reductions with the global coefficient vectors.

The programs check the finite arithmetic. The manuscript proves the rank bounds, height identities, precision estimates and the implication from simple roots to global completeness. No search bound on the integer variables is used.

To rebuild the PDF, run the following command twice.

```sh
pdflatex -halt-on-error primitive_solutions.tex
```

## Provenance

This revision builds on Jamal Agbanwa’s original cubic field descent. ChatGPT generated the revised proof and verification code. The argument bypasses the earlier manuscript’s unsupported genus-two point classifications. The previous Lean file concerned a different equation. This is a computer-assisted mathematical proof without Lean formalization or external peer review.

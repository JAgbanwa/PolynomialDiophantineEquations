## 📢 New paper: *On the polynomial values represented by binary quadratic forms* 

My joint paper with Dr. Bogdan Grechuk, **"On the polynomial values represented by binary quadratic forms"** (B. Grechuk and J. Agbanwa), has been published in the *International Journal of Number Theory* (World Scientific) and is now available online.

- 📄 **Paper:** [doi.org/10.1142/S1793042126501460](https://doi.org/10.1142/S1793042126501460) ([PDF](https://www.worldscientific.com/doi/pdf/10.1142/S1793042126501460))
- 🗂️ **Proof snapshot:** [`sumsquares_revision` @ `85b3903`](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/85b3903f4af4424be7939ff9eaee3b6c0dd2c7ab/sumsquares_revision), the complete Lean 4 project at a fixed commit
- 🧾 **Proof file:** [`RequestProject/Main.lean`](https://github.com/JAgbanwa/PolynomialDiophantineEquations/blob/85b3903f4af4424be7939ff9eaee3b6c0dd2c7ab/sumsquares_revision/RequestProject/Main.lean), the full formalisation in a single file

The Lean development (Lean 4.35.0, Mathlib v4.35.0) proves the paper's 42 main statements with no `sorry` and no axioms beyond `propext`, `Quot.sound` and `Classical.choice`. The statements are checked against an independent restatement (`Challenge.lean`) using the official comparator. Among them: Corollary 3.1 (the equation $y^2 + x^3 y + z^2 + 1 = 0$ has infinitely many integer solutions), Corollary 3.2, and Propositions 2.1–2.2 and 4.1–4.3 along with Algorithms 2.1 and 4.1. See the snapshot's README for the full verification report.

---

## Polynomial Diophantine equations

This index brings together work begun in my [earlier repository](https://github.com/JAgbanwa/miscellaneousmathproblems/tree/main) on problems from Bogdan Grechuk’s [*A systematic approach to Diophantine equations: open problems*](https://arxiv.org/abs/2404.08518). I started with [version 7](https://arxiv.org/pdf/2404.08518v7). All section and equation references below refer to [version 13](https://arxiv.org/pdf/2404.08518v13), unless otherwise indicated.

The headings describe my progress in this repository. The references give the status of each mathematical question in the survey. Each link in the **Repository** column opens the corresponding project folder.

### Solved — results recorded in the survey

| Equation | Result | Attribution and reference | Repository |
| --- | --- | --- | --- |
| $y^2+x^3y+z^2+1=0$ | Infinitely many integer solutions | B. Grechuk and J. Agbanwa, [Corollary 3.1](https://doi.org/10.1142/S1793042126501460) · §8.7 | [Proof](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_infinitely_many_solutions_polished) |
| $z^2+y^2z+2x^3+1=0$ | Infinitely many integer solutions parametrised by odd integers | J. Agbanwa with ChatGPT 5.6 Sol Ultra · §8.8 | [Polynomial family](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_z2_y2z_2x3_plus1) |
| $x^3+x^2y^2+z^2+1=0$ | Infinitely many integer solutions via a Pell-type equation | J. Agbanwa with ChatGPT 5.6 Sol Ultra · §8.8 | [Pell construction](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_x3_x2y2_z2_plus1) |
| $x^2y+xy^2+xz^2+2x^2-z^2+3=0$ | An explicit integer solution | J. Agbanwa with Claude Opus 5.5 · §8.10 | [Solution and code](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/x2y_code%20) |

### Independent work on previously settled problems

I obtained independent solutions for most of the problems below with assistance from ChatGPT 5.5 and 5.6. In cases also solved by Eugene Go, I had not sent my work to Bogdan Grechuk before Go obtained his results. I make no claim of priority.

The label **(Already solved)** refers to the status of the question in the literature. For **Problem 2**, it suffices to find solutions for which $\min(|x|,|y|,|z|)$ is arbitrarily large. This is stronger than infinitude alone and does not require a classification of every integer solution.

| Equation | Result in the literature | Survey reference | Repository |
| --- | --- | --- | --- |
| $y^2+x^2y+xz^2+1=0$ | Arbitrarily large coordinates | §8.7, Problem 2 | [Infinitude](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/pellian_infinite_family_diophantine) · [Problem 2](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/integer_solutions_y2_x2y_xz2_plus1) |
| $y^2+x^2y+xz^2+2=0$ | Arbitrarily large coordinates | §8.7, Problem 2 | [Construction](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/integer_solutions_y2_x2y_xz2_plus2) |
| $z^2-xy^2-x^3+2=0$ | Arbitrarily large coordinates | §8.7, Problem 2 | [Construction](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/integer_solutions_z2_minus_xy2_equals_x3_minus_2) |
| $y(x^3-z^2)=z+1$ | Arbitrarily large coordinates | §8.7, Problem 2 | [Construction](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_y_x3_z2_z_plus_1) |
| $y(x^3-z^2)=x-1$ | Arbitrarily large coordinates | §8.7, Problem 2 | [Construction](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_y_x3_minus_z2_equals_x_minus_1) |
| $y^2+x^2y+xz^2-2=0$ | Arbitrarily large coordinates | Eugene Go, §8.8, Problem 2 | [Construction](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_y2_x2y_xz2_minus2_solution) |
| $z^2-xy^2-x^3-2=0$ | Arbitrarily large coordinates | Eugene Go, §8.8, Problem 2 | [Construction](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/integral_solutions_z2_minus_xy2_equals_x3_plus_2) |
| $y^3+y^2+xy=x^4+1$ | No integer solutions | Eugene Go, §8.9, [v9, Table 9](https://arxiv.org/pdf/2404.08518v9) | [Argument](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_obstruction) |
| $y^3+xy=x^4+x+3$ | No integer solutions | Eugene Go, §8.9, [v9, Table 9](https://arxiv.org/pdf/2404.08518v9) | [Argument](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_y3_xy_x4_x_3) |

### Work in progress

These projects remain unfinished here. For the four parametrisation problems, the goal is to cover **all** integer solutions by finitely many polynomial families with integer coefficients (Problem 1, §2). See also [Grechuk’s paper on polynomial parametrisations](https://hexagonmath.org/2610.00569).

| Equation | Project goal | Status in the survey | Repository |
| --- | --- | --- | --- |
| $z^2+y^2z+x^3-2=0$ | Prove that infinitely many integer solutions exist | **Open** · §3, equation (4) | [Infinitude](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_z2_y2z_x3_minus2_solution) |
| $y^2-x^2y+z^2+1=0$ | Describe the rational and integral points | Eugene Go describes the rational points (§8.10). The integral points remain a separate project here. | [Rational and integral points](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/rational_points_y2_minus_x2y_plus_z2_plus_1) |
| $y(x^3-z^2)=x$ | Exclude solutions with $x,y,z>0$ | Eugene Go classified all integer solutions. None is strictly positive in every coordinate (§8.12). | [Positive solutions](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/yx3_z2_eq_x_no_positive_solutions) |
| $xyz+ts+1=0$ | Polynomial parametrisation | Solved · §8.9 | [Parametrisation](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/polynomial_parametrization_xyz_ts_plus_1) |
| $xyz+t^2-1=0$ | Polynomial parametrisation | Solved · §8.9 | [Parametrisation](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/polynomial_parametrization_xyz_t2_minus_1) |
| $xyz+t^2+1=0$ | Polynomial parametrisation | Solved · §8.11 | [Parametrisation](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/polynomial_parametrization_xyz_t2_plus_1) |
| $x^3+yz+1=0$ | Polynomial parametrisation | Solved · §8.11 | [Parametrisation](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/polynomial_parametrization_x3_yz_plus_1) |

For the problems marked (Already solved), see the latest version of Dr. Grechuk's (aforementioned) [paper](https://arxiv.org/pdf/2404.08518). I used GPT-Codex to build a simple website to track the progress of solved equations in the aforementioned paper [here](https://jagbanwa.github.io/OpenDiophantineTracker/). This is its GitHub [repo](https://github.com/JAgbanwa/OpenDiophantineTracker).


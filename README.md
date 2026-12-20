## 📢 New paper: *On the polynomial values represented by binary quadratic forms* 

My joint paper with Dr. Bogdan Grechuk, **"On the polynomial values represented by binary quadratic forms"** (B. Grechuk and J. Agbanwa), has been published in the *International Journal of Number Theory* (World Scientific) and is now available online.

- 📄 **Paper:** [doi.org/10.1142/S1793042126501460](https://doi.org/10.1142/S1793042126501460) ([PDF](https://www.worldscientific.com/doi/pdf/10.1142/S1793042126501460))
- 🗂️ **Proof snapshot:** [`sumsquares_revision` @ `85b3903`](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/85b3903f4af4424be7939ff9eaee3b6c0dd2c7ab/sumsquares_revision), the complete Lean 4 project at a fixed commit
- 🧾 **Proof file:** [`RequestProject/Main.lean`](https://github.com/JAgbanwa/PolynomialDiophantineEquations/blob/85b3903f4af4424be7939ff9eaee3b6c0dd2c7ab/sumsquares_revision/RequestProject/Main.lean), the full formalisation in a single file

The Lean development (Lean 4.35.0, Mathlib v4.35.0) proves the paper's 42 main statements with no `sorry` and no axioms beyond `propext`, `Quot.sound` and `Classical.choice`. The statements are checked against an independent restatement (`Challenge.lean`) using the official comparator. Among them: Corollary 3.1 (the equation $y^2 + x^3 y + z^2 + 1 = 0$ has infinitely many integer solutions), Corollary 3.2, and Propositions 2.1–2.2 and 4.1–4.3 along with Algorithms 2.1 and 4.1. See the snapshot's README for the full verification report.

---

 Migrating to this repo because this [repository](https://github.com/JAgbanwa/miscellaneousmathproblems/tree/main) is very crowded and messy with many files and folders. This repo aims to store/contain 
attempts (solutions at best) to this catalogue of open polynomial diophantine problems from Version 7 of this [paper](https://arxiv.org/pdf/2404.08518). Every folder contains a (potential) solution to an open problem from the aforementioned paper. Efforts to verify the correctness of this paper include Lean formalisations with no ``sorry``'s (with Aristotle) found in every folder and I will soon include in each folder links leading to three different windows of ChatGPT 5.5 Pro where I stress-test the correctness of these results as an extra layer of verification.

| Folder | Goal | Progress |
|--------|------|----------|
| [\[1\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_infinitely_many_solutions_polished) | Prove the infinitude of integer solutions for the equation:  $y^2 + x^3 \cdot y + z^2 + 1 = 0$ (Table 13, Problem 4). |  ✅ Success! |
| [\[2\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_z2_y2z_2x3_plus1) | Prove the infinitude of integer solutions for the equation:  $z^2 + y^2 \cdot z+2x^3 + 1=0$ (Table 13, Problem 4). | ✅ Success!  |
| [\[3\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/x2y_code%20) | Determine whether $x^2 \cdot y + x \cdot y^2 + xz^2 + 2x^2 - z^2 + 3 = 0$ has an integer solution. |  ✅ Success! |
| [\[4\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_x3_x2y2_z2_plus1) | Prove that the equation: $x^3 + x^2 \cdot y^2+z^2 + 1=0$ has infinitely many integer solutions (Table 12). |  ✅ Success! |


The following table below document (independent) solutions to a number of problems.

| Folder | Goal | Progress |
|--------|------|----------|
| [\[6\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/pellian_infinite_family_diophantine) | Prove that the equation: $y^2 + x^2 \cdot y + z^2 \cdot x + 1 = 0$ has infinitely many integer solutions (Table 13, Problem 4). | (Already solved) |
| [\[7\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_y_x3_z2_z_plus_1) | Prove that the equation: $y(x³ − z²) = z + 1$ has infinitely many integer solutions (Table 13, Problem 4).| (Already solved) |
| [\[8\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_y_x3_minus_z2_equals_x_minus_1) | Prove that the equation: $y(x³ − z²) = x - 1$ has infinitely many integer solutions (Table 13, Problem 4).| (Already solved) |
| [\[9\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_y2_x2y_xz2_minus2_solution) | Describe all integer solutions of the equation: $y^2+x^2y+xz^2-2=0$ (Table 5, Problem 2). | (Already solved) |
| [\[10\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/integral_solutions_z2_minus_xy2_equals_x3_plus_2) | Describe all integer solutions of the equation: $z^2-xy^2-x^3-2=0$ (Table 5, Problem 2). | (Already solved) |
| [\[11\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/integer_solutions_z2_minus_xy2_equals_x3_minus_2) | Describe all integer solutions of the equation: $z^2-xy^2-x^3+2=0$ (Table 5, Problem 2). | (Already solved)|
| [\[12\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/integer_solutions_y2_x2y_xz2_plus2) | Describe all integer solutions of the equation: $y^2+x^2y+xz^2+2=0$ (Table 5, Problem 2). | (Already solved) |
| [\[13\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/integer_solutions_y2_x2y_xz2_plus1) | Describe all integer solutions of the equation: $y^2 + x^2 \cdot y + z^2 \cdot x + 1 = 0$ (Table 5, Problem 2). | (Already solved) |


| Folder | Goal | Progress |
|--------|------|----------|
| [\[16\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/rational_points_y2_minus_x2y_plus_z2_plus_1) | Describe all rational/integer solutions to the equation: $y^2 - x^2 \cdot y + z^2 + 1 = 0$. | 🔴 Still needs working on |
| [\[17\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/polynomial_parametrization_xyz_ts_plus_1) | Provide a polynomial parametrisation to the equation: $xyz + ts + 1 = 0$. | 🔴 Still needs working on  |
| [\[18\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/polynomial_parametrization_xyz_t2_plus_1) | Provide a polynomial parametrisation to the equation: $xyz + t^2 + 1 = 0$. | 🔴 Still needs working on  |
| [\[19\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/polynomial_parametrization_xyz_t2_minus_1) | Provide a polynomial parametrisation to the equation: $xyz + t^2 - 1 = 0$. | 🔴 Still needs working on  |
| [\[20\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/polynomial_parametrization_x3_yz_plus_1) | Provide a polynomial parametrisation to the equation: $x^3 + yz + 1 = 0$. | 🔴 Still needs working on  |
| [\[5\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/yx3_z2_eq_x_no_positive_solutions) | Prove that the equation: $y(x^3-z^2)=x$ has no positive integer solutions (Problem 7).| 🔴 Still needs working on |
| [\[6\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_z2_y2z_x3_minus2_solution) | Prove that the equation: $z^2 + y^2 \cdot z + x^3 - 2 = 0$ has infinitely many integer solutions (Table 13, Problem 4).| 🔴 Still needs working on|

Since Version 9 (the latest) of this [paper](https://arxiv.org/pdf/2404.08518), these problem(s) have been solved:

| Folder | Goal | Progress | 
|--------|------|----------|
| [\[21\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_obstruction) | Prove that the equation:  $y^3+y^2+xy=x^4+1$ has no integer solutions (Table 9). |  (Already solved) |
| [\[22\]](https://github.com/JAgbanwa/PolynomialDiophantineEquations/tree/main/diophantine_y3_xy_x4_x_3) |  Prove that the equation:  $y^3+xy=x^4+x+3$ has no integer solutions (Table 9). |  (Already solved) |



For the problems marked (Already solved), see the latest version of Dr. Grechuk's (aforementioned) [paper](https://arxiv.org/pdf/2404.08518). I used GPT-Codex to build a simple website to track the progress of solved equations in the aforementioned paper [here](https://jagbanwa.github.io/OpenDiophantineTracker/). This is its GitHub [repo](https://github.com/JAgbanwa/OpenDiophantineTracker).


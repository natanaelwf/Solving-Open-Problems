# An Explicit 6 × 6 Magic Square of Distinct Positive Integer Cubes

## Part IV: Non-uniqueness, minimization, verification, and references

[Part III: Exact construction and proof](exact-construction-and-proof.md) · [Part I: Product construction and cube-sum reduction](README.md)

## 16. The construction is not unique

There are two distinct sources of non-uniqueness.

First, the $B$ values are not unique in principle. Any number with three representations as a sum of two positive cubes can be tested, together with the orders and orientations of its three pairs. Each choice produces new values of $\lambda_1,\lambda_2,\lambda_3$, then a new $\kappa$, a new $C$, and usually a new elliptic curve.

Second, even with the present $B$ values fixed, the elliptic curve supplies more than one rational point.

**Proposition 1.** The fixed product template and the fixed six $B$ values above produce infinitely many rational root matrices satisfying the magic identities, and infinitely many primitive integer magic squares after denominator clearing.

**Proof.** Reduce the point $(X,Y)$ of Equation (35) on $E_N$ modulo 61. The curve has good reduction, the point reduces to $(2,53)$, and exact group arithmetic shows that this reduced point has order 21. By Mazur's torsion theorem [10], an elliptic curve over $\mathbb{Q}$ has no rational torsion point of order 21. The reduction map is injective on rational torsion at the good prime 61, so $P$ is non-torsion.

The real curve $E_C(\mathbb{R})$ is connected because the cubic on the right of Equation (38) has one real root. As a real Lie group it is a circle, and the multiples of a non-torsion point are dense. The conditions

```math
x\gt0,
\qquad
0\lt\lvert y\rvert\lt36C
```

select an open arc. The point $3P$ lies in that arc.

Within this arc, positivity of all six $A$ values follows from Equation (15). A collision between two products $A_aB_b$ is the zero set of a nonzero rational function on the curve. There are only finitely many such exceptional points for each of the finitely many possible collisions. Therefore an open neighborhood of $3P$ gives positive, distinct products. Density supplies infinitely many multiples in this neighborhood.

Finally, two proportional rational root matrices from this parametrization must have proportional $A$ vectors. But $A_1-A_4=2$ for every point, so the proportionality factor must be 1. Thus infinitely many points give infinitely many distinct primitive integer squares after normalization.

This proposition is not needed for the existence proof. It explains why the large displayed square should be regarded as one witness in a family, not as a unique object.

## 17. Could one find the smallest such square?

The present search was designed to prove existence, not minimality. The primitive roots have between 3912 and 3914 decimal digits. Their size comes from the height of the elliptic point, tripling, the formula for $q$, and final denominator clearing.

Before asking for a smallest square, one must choose an objective. Reasonable possibilities include:

1. the smallest possible largest root;
2. the smallest magic sum;
3. the smallest sum of the roots;
4. the lexicographically smallest sorted list of roots.

These objectives need not select the same square. Primitive normalization is essential, because otherwise any solution can be enlarged by a common factor.

For a fixed objective such as the largest primitive root, a global minimum does exist: positive integers are well ordered, and there are only finitely many 6 × 6 integer matrices below any fixed root bound. Finding and proving that minimum is another matter.

Within the present product family, a systematic minimization program would need to:

1. enumerate candidate values $V$ with three cube-sum representations;
2. test all relevant pair orders and orientations;
3. compute the associated elliptic curves and their locally soluble coverings;
4. find enough Mordell-Weil generators, or obtain rigorous height bounds;
5. enumerate rational points by canonical height;
6. test positivity, distinctness, and the final denominator size;
7. prove that every candidate below the claimed optimum has been exhausted.

Even for one fixed elliptic curve, proving that a chosen point is optimal can require a complete Mordell-Weil computation and rigorous height estimates. Across all possible $B$ choices, and especially across constructions not based on this product template, the problem becomes much larger. The present square therefore gives no evidence of global minimality. It is plausible that far smaller witnesses exist, but neither the supplied search record nor the proof establishes that.

## 18. Exact verification and reproducibility

The accompanying verifier reconstructs the entire rational construction from the integer identity in Equation (31), carries the point through every rational map, forms $3P$, recovers $s$ and $z$, constructs the rational root matrix, clears denominators, and checks the resulting primitive integer square.

It uses only Python's standard library and exact integer and rational arithmetic.

```text
python verify_magic_square.py
```

It checks all of the following:

1. the exact diagonal-cubic identity and all maps through the two Mordell curves;
2. every displayed interval certificate and positivity inequality;
3. the equal cube sums of the two $A$ triples and the weighted diagonal identity;
4. positivity and pairwise distinctness of all 36 rational and integer roots;
5. all six row sums, all six column sums, and both main diagonal sums;
6. primitive normalization of the integer roots;
7. every digit count stated in Section 7;
8. the bound $q\gt567/292$;
9. reduction of $(X,Y)$ to $(2,53)$ modulo 61 and exact order 21 there;
10. the decimal lengths of the primitive roots and the magic sum;
11. the SHA-256 digest of the common magic sum.

A successful run ends with

```text
All exact checks passed.
primitive roots: 36 distinct positive integers
root digits: 3912 to 3914
magic-sum digits: 11741
magic-sum SHA-256: eb99f70814caa7481996c9ab871ed9b7b1e2f15cae20788aeee41dbd8baaf8f0
```

The expanded primitive roots and the common magic sum can be generated after verification with

```text
python verify_magic_square.py --write-witness witness
```

This creates `witness/roots.txt` and `witness/magic_sum.txt`. The magic-sum file contains only the decimal representation of the common sum, with no spaces or trailing newline.

The complete program is available in [`verify_magic_square.py`](verify_magic_square.py).

## Acknowledgments

I thank Christian Boyer for checking the construction and for suggesting that the origin of its numerical constants be explained. The product construction described by Lee Morgenstern on Boyer's "Magic squares of cubes" page is the starting point of the method.

## Computational assistance

Natanael Wildner Fraga initiated and directed this AI-assisted investigation. OpenAI Codex assisted with construction, search, code, and verification. Independent exact-arithmetic implementations checked the final witness. The validity of the result depends only on the explicit identities, inequalities, and finite computations stated above.

## References

1. W. Bosma, J. Cannon, and C. Playoust, "The Magma algebra system I: The user language," *Journal of Symbolic Computation* 24 (1997), 235-265.
2. Christian Boyer, ["Magic squares of cubes"](https://www.multimagie.com/English/SquaresOfCubes.htm), Multimagie.com, accessed 17 October 2026.
3. Christian Boyer, ["Enigmas on magic squares"](https://www.multimagie.com/English/Enigmas.htm), Multimagie.com, accessed 17 October 2026.
4. J. W. S. Cassels, "Arithmetic on curves of genus 1. I. On a conjecture of Selmer," *Journal für die reine und angewandte Mathematik* 202 (1959), 52-99.
5. H. Cohen and F. Pazuki, ["Elementary 3-descent with a 3-isogeny"](https://doi.org/10.4064/aa140-4-6), *Acta Arithmetica* 140 (2009), 369-404.
6. J. E. Cremona, T. A. Fisher, C. O'Neil, D. Simon, and M. Stoll, "Explicit n-descent on elliptic curves. III. Algorithms," *Mathematics of Computation* 84 (2015), 895-922.
7. J. E. Cremona, T. A. Fisher, and M. Stoll, "Minimisation and reduction of 2-, 3- and 4-coverings of elliptic curves," *Algebra and Number Theory* 4 (2010), 763-820.
8. T. A. Fisher, ["Finding rational points on elliptic curves using 6-descent and 12-descent"](https://arxiv.org/abs/0711.3774), *Journal of Algebra* 320 (2008), 853-884.
9. A. K. Lenstra, H. W. Lenstra Jr., and L. Lovász, "Factoring polynomials with rational coefficients," *Mathematische Annalen* 261 (1982), 515-534.
10. B. Mazur, "Rational points on modular curves," in *Modular Functions of One Variable V*, Lecture Notes in Mathematics 601, Springer (1977), 107-148.
11. The PARI Group, [*PARI/GP user manual*](https://pari.math.u-bordeaux.fr/dochtml/html/), Bordeaux, online documentation.
12. J. H. Silverman, *The Arithmetic of Elliptic Curves*, second edition, Springer, 2009.


---

[Back to Part III: Exact construction and proof](exact-construction-and-proof.md) · [Return to Part I](README.md)

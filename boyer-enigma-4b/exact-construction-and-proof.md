# An Explicit 6 × 6 Magic Square of Distinct Positive Integer Cubes

## Part III: Exact construction and proof

[Part II: Elliptic curve and descent](elliptic-curve-and-descent.md) · [Part IV: Non-uniqueness, minimization, verification, and references](discussion-and-verification.md)

## 11. From the rational point to positive parameters

The point in Equation (30) maps through Equations (27) and (25), followed by the scaling by $\varepsilon$, to a rational point $P$ on $E_C$. The elliptic-curve group law then gives $2P$ and $3P$.

The first three multiples behave as follows. The decimal values are only for interpretation; the proof uses exact rational inequalities.

| Point | $s$ | $z$ | Sign pattern | All six $A$ values positive? |
|---|---:|---:|---|---|
| $P$ | 1.319773 | -1.193662 | mixed | no |
| $2P$ | 0.864549 | -0.363884 | mixed | no |
| $3P$ | 0.838442 | 0.204941 | positive | yes |

Here $3P$ means addition in the elliptic-curve group, not multiplication of the coordinates by 3. It was the first tested multiple that entered the positive arc and passed the constructor's positivity and distinctness checks.

The resulting values are approximately

```math
s\approx0.8384422802,
\qquad
z\approx0.2049412979,
\qquad
q\approx1.9993365167,
```

and

```math
(A_1,\ldots,A_6)
\approx
(2.9993365,1.1842579,1.6763283,0.9993365,3.1842579,0.4097466).
```

These decimals make the construction visible, but they prove nothing. The next sections replace them with exact identities and strict rational inequalities.

## 12. The integer seed and the exact maps

The preceding descent produced the following integers. From this point onward, no descent software or search history is needed: the construction is verified only by the displayed identity, rational formulas, and exact inequalities. Set

```math
\begin{aligned}
\alpha&=101179,&
\beta&=178406452,&
\gamma&=179002991,\\
r&=346019997410663,&
t&=6386245077085,&
w&=28503453708407.
\end{aligned}
```

They satisfy the exact identity

**Equation (31).**

```math
\alpha r^3-\beta t^3=\gamma w^3.
```

Both sides are exactly

```text
4145269254257638029028622350240763695994114372713
```

Define

**Equation (32).**

```math
N=\alpha\beta\gamma=3231180557336875061828,
```

and

**Equation (33).**

```math
u=\frac{4\alpha\beta rt}{w^2},
\qquad
v=-\frac{4\alpha\beta(\alpha r^3+\beta t^3)}{w^3}.
```

Equation (31) gives

**Equation (34).**

```math
v^2-u^3
=
\frac{16\alpha^2\beta^2(\alpha r^3-\beta t^3)^2}{w^6}
=
16N^2.
```

Since $u\gt0$, define

**Equation (35).**

```math
X=\frac{u^3+64N^2}{u^2},
\qquad
Y=\frac{v(u^3-128N^2)}{u^3}.
```

Then

**Equation (36).**

```math
Y^2=X^3-432N^2.
```

This follows directly from Equation (34); equivalently, substitute $h=N^2$ and $Z=u^3$ into

```math
(Z+16h)(Z-128h)^2-(Z+64h)^3=-432hZ^2.
```

Now set

**Equation (37).**

```math
\varepsilon=\frac{8}{140379939},
\qquad
C=\frac{45456067647371264}{76010890912625781}
=N\varepsilon^3.
```

Then

**Equation (38).**

```math
P=(x_1,y_1)=(\varepsilon^2X,\varepsilon^3Y)
```

lies on

```math
E_C:
\qquad
y^2=x^3-432C^2.
```

Define $2P=(x_2,y_2)$ and $3P=(x_3,y_3)$ by

**Equation (39).**

```math
\begin{aligned}
d&=\frac{3x_1^2}{2y_1},\\
x_2&=d^2-2x_1,\\
y_2&=d(x_1-x_2)-y_1,
\end{aligned}
```

and

**Equation (40).**

```math
\begin{aligned}
e&=\frac{y_2-y_1}{x_2-x_1},\\
x_3&=e^2-x_1-x_2,\\
y_3&=e(x_1-x_3)-y_1.
\end{aligned}
```

These are the usual tangent and chord formulas.

The following table is an exact interval certificate. Each entry $L$ means

```math
\frac{L}{1000}\lt T\lt\frac{L+1}{1000}.
```

| $T$ | $x_1$ | $y_1$ | $x_2-x_1$ | $x_3$ | $\lvert y_3\rvert$ | $36C$ |
|---|---:|---:|---:|---:|---:|---:|
| $L$ | 56903 | 429072 | -42571 | 6877 | 13071 | 21528 |

Exact rational arithmetic verifies these inequalities. In particular,

```math
y_1\ne0,
\qquad
x_2-x_1\ne0,
\qquad
x_3\gt0,
\qquad
0\lt\lvert y_3\rvert\lt36C.
```

Thus all displayed divisions are valid. Define

**Equation (41).**

```math
s=\frac{36C+\lvert y_3\rvert}{6x_3},
\qquad
z=\frac{36C-\lvert y_3\rvert}{6x_3}.
```

Then $s\gt z\gt0$, and

**Equation (42).**

```math
s^3+z^3
=
\frac{2(36C)^3+6(36C)y_3^2}{216x_3^3}
=C,
```

where the final equality uses $y_3^2=x_3^3-432C^2$.

## 13. The six $B$ values and the six rational $A$ values

Fix

**Equation (43).**

```math
(B_1,B_2,B_3,B_4,B_5,B_6)
=
(560,70,198,552,525,315).
```

Their cubes satisfy

**Equation (44).**

```math
B_1^3+B_2^3
=
B_3^3+B_4^3
=
B_5^3+B_6^3
=V,
\qquad
V=175959000.
```

Define

**Equation (45).**

```math
(\lambda_1,\lambda_2,\lambda_3)
=
(175273000,-160434216,113447250),
```

so that

**Equation (46).**

```math
\kappa
=-\frac{\lambda_1}{\lambda_2}
=\frac{21909125}{20054277}.
```

Direct substitution gives

**Equation (47).**

```math
C=\frac{2\lambda_1(\kappa^2-1)}{\lambda_3}.
```

Finally, set

**Equation (48).**

```math
q=\frac{6(\kappa^2-1)}{s^3-z^3},
```

and

**Equation (49).**

```math
(A_1,A_2,A_3,A_4,A_5,A_6)
=
(1+q,\kappa q-1,sq,q-1,\kappa q+1,zq).
```

The denominator in Equation (48) is positive because $s\gt z\gt0$. Equation (15) also gives $q\gt1$, so every $A$ value is positive.

## 14. Two identities produce all fourteen equal sums

**Lemma 1.** The six rational $A$ values satisfy

**Equation (50).**

```math
A_1^3+A_2^3+A_3^3
=
A_4^3+A_5^3+A_6^3
=:
U,
```

and

**Equation (51).**

```math
\lambda_1(A_1^3+A_4^3)
+
\lambda_2(A_2^3+A_5^3)
+
\lambda_3(A_3^3+A_6^3)
=0.
```

**Proof.** Subtracting the second triple in Equation (50) from the first gives

```math
\begin{aligned}
&(6q^2+2)+(-6\kappa^2q^2-2)+(s^3-z^3)q^3\\
&\qquad
=q^2\left[6(1-\kappa^2)+(s^3-z^3)q\right]
=0
\end{aligned}
```

by Equation (48).

Expanding the left side of Equation (51) and using Equation (42) gives

```math
q^3\left[2\lambda_1+2\lambda_2\kappa^3+\lambda_3C\right]
+
6q\left[\lambda_1+\lambda_2\kappa\right].
```

The linear coefficient vanishes because $\lambda_2\kappa=-\lambda_1$. The cubic coefficient reduces to

```math
2\lambda_1(1-\kappa^2)+\lambda_3C=0
```

by Equation (47).

Consider the rational root matrix

**Equation (52).**

```math
R=
\begin{pmatrix}
A_1B_1 & A_3B_1 & A_2B_1 & A_5B_2 & A_6B_2 & A_4B_2\\
A_3B_3 & A_2B_3 & A_1B_3 & A_4B_4 & A_5B_4 & A_6B_4\\
A_2B_5 & A_1B_5 & A_3B_5 & A_6B_6 & A_4B_6 & A_5B_6\\
A_2B_6 & A_1B_6 & A_3B_6 & A_6B_5 & A_4B_5 & A_5B_5\\
A_3B_4 & A_2B_4 & A_1B_4 & A_4B_3 & A_5B_3 & A_6B_3\\
A_1B_2 & A_3B_2 & A_2B_2 & A_5B_1 & A_6B_1 & A_4B_1
\end{pmatrix}.
```

**Lemma 2.** After every entry of $R$ is cubed, all six row sums, all six column sums, and both main diagonal sums equal $UV$.

**Proof.** Each row contains the first three $A$ values, in some order, multiplied by one member of a $B$ pair. It also contains the last three $A$ values, in some order, multiplied by the other member. Equations (44) and (50) make its cube sum $UV$.

In each column, the two members of every $B$ pair occur with the same $A$ value. Adding pair by pair gives $V$ times one of the two equal $A$ triple sums, again $UV$.

The two diagonal sums are

```math
\begin{aligned}
D_+
&=B_1^3(A_1^3+A_4^3)
+B_3^3(A_2^3+A_5^3)
+B_5^3(A_3^3+A_6^3),\\
D_-
&=B_2^3(A_1^3+A_4^3)
+B_4^3(A_2^3+A_5^3)
+B_6^3(A_3^3+A_6^3).
\end{aligned}
```

Equations (44) and (50) give $D_++D_-=2UV$. Equation (51) gives $D_+-D_-=0$. Hence $D_+=D_-=UV$.

## 15. Exact positivity, distinctness, and integer scaling

The following exact bounds hold:

**Equation (53).**

```math
\frac{L_i}{10^6}
\lt
A_i
\lt
\frac{L_i+1}{10^6}
\qquad
(1\le i\le6),
```

with the corresponding lower numerators

```math
(L_1,L_2,L_3,L_4,L_5,L_6)
=
(2999336,1184257,1676328,999336,3184257,409746).
```

These are strict rational inequalities checked after clearing positive denominators, not rounded floating-point statements.

The following matrix records the floor of every product $A_aB_b$, with rows corresponding to $A_1,\ldots,A_6$ and columns corresponding to $B_1,\ldots,B_6$.

**Equation (54).**

```math
\begin{pmatrix}
1679 & 209 & 593 & 1655 & 1574 & 944\\
663 & 82 & 234 & 653 & 621 & 373\\
938 & 117 & 331 & 925 & 880 & 528\\
559 & 69 & 197 & 551 & 524 & 314\\
1783 & 222 & 630 & 1757 & 1671 & 1003\\
229 & 28 & 81 & 226 & 215 & 129
\end{pmatrix}.
```

For each product, multiplying the corresponding bounds in Equation (53) by the positive integer $B_b$ proves that the product lies strictly between the displayed floor and the next integer. Since all 36 floors in Equation (54) are different, all 36 rational roots are positive and pairwise distinct.

Let $H$ be the least common multiple of the denominators of the 36 reduced entries of $R$. The matrix $HR$ has positive integer entries. Let $g$ be their greatest common divisor, and define

**Equation (55).**

```math
Z=\frac{H}{g}R.
```

Then $Z$ is a matrix of 36 distinct positive integers with greatest common divisor 1.

**Theorem 1.** Cubing every entry of $Z$ produces a 6 × 6 magic square of 36 distinct positive integer cubes. Its common line sum is

```math
\left(\frac{H}{g}\right)^3UV.
```

**Proof.** The common positive scaling $H/g$ preserves distinctness. Cubing is injective on positive integers. Before scaling, all fourteen required cube sums are $UV$; after scaling, every one is multiplied by $(H/g)^3$.

---

[Back to Part II](elliptic-curve-and-descent.md) · [Continue to Part IV](discussion-and-verification.md)

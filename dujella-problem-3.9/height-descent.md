# The upper bound by descent and heights

We give a second argument for the equality of ranks in [Theorem 1](README.md). We use the two rational models

```math
E:\quad y^2=(x-u)(x-v)(x-w),\qquad
(u,v,w)=(1298283376802401,-637703335220400,-660580041582000)
```

and its twist $T$ with roots $-w,-v,-u$. In the calculation on either curve the letters $u>v>w$ denote its own roots in decreasing order. Put $G=E(\mathbb Q(i))$ and write $f_E,f_T$ for the two maps into $G$. The first is inclusion and the second comes from the isomorphism of the twist with $E$ over $\mathbb Q(i)$.

For $P\in G$, conjugation fixes $P+\overline P$ and negates $P-\overline P$. Consequently

```math
2P=f_E(X)+f_T(Y),\qquad X\in E(\mathbb Q),\quad Y\in T(\mathbb Q).
```

The intersection of the two images is killed by two. Four independent points on each rational model therefore give eight independent points in $G$. Let $L$ be the subgroup they generate. The argument below shows directly that every point of $G$ has a nonzero integral multiple in $L$.

## Five characters on each model

On either rational curve use the five characters $\operatorname{ord}_p(x-v)\bmod2$ at the following primes.

| Model | Primes |
|---|---|
| $E$ | $2,5,13,47,73$ |
| $T$ | $2,3,5,7,13$ |

At infinity the value is zero. At $(v,0)$ use the valuation of $(v-u)(v-w)$, which is the negative of a square, so the value is again zero. Additivity follows by evaluating the chord or tangent identity at $v$, using the derivative when the line contains $(v,0)$.

For each model, the matrix on the four chosen points and one point of order four is invertible over $\mathbb F_2$. Subtracting a suitable subset sum kills all five characters. If the resulting point is not killed by two, adding $(v,0)$ if necessary places it in the component $x>u$ without changing the characters.

Write $x=n/d$ in lowest terms with $d>0$ and set

```math
X=n-ud,\qquad Y=n-vd,\qquad Z=n-wd.
```

Then $dXYZ$ is an integer square. If $A$ is the squarefree part of $Xd$, we have $Xd=At^2$ and $YZ=Aj^2$. A prime dividing $A$ divides $X$ and one of $Y,Z$, since each of $X,Y,Z$ is coprime to $d$. Thus $A\mid(u-v)(u-w)$. The squarefree parts $B,C$ of $Yd,Zd$ satisfy analogous restrictions. Moreover $ABC$ is a square, and none of the five primes in the relevant row can divide $B$.

Applying the quadratic residue tests `passE` and `passT` of the [formal calculation](../lean/dujella-3-9/Dujella39.lean) leaves $(1,1,1)$ and, only for $E$, the exceptional triple

```math
(4337261711,2808501,13899).
```

The latter would give

```math
13899z^2-2808501y^2=(4782960d)^2.
```

Four successive divisions by $4$ are justified by reducing the equation modulo $4$. The right side becomes $(298935d)^2$, which forces $d$ even since the left side is never $1$ modulo $4$. Then $n$ is odd, so $YZ\equiv1\bmod4$ as $v,w$ are multiples of four. This contradicts $YZ=Aj^2$ with $A\equiv3\bmod4$.

All three differences $x-u,x-v,x-w$ are now rational squares. Choose roots $\alpha,\beta,\gamma$ with product $y$. The point

```math
\left(x+\alpha\beta+\beta\gamma+\gamma\alpha,\ 
(\alpha+\beta)(\beta+\gamma)(\gamma+\alpha)\right)
```

doubles to $(x,y)$ by the tangent formula. Including the points killed by two, we have proved that for every rational point $P$ there is a correction $D$ from a fixed finite set and a rational point $Q$ with $P+D=2Q$. For either map $f$ all corrections have $4f(D)\in L$.

## Bounding the successive halves

Let $H(P)$ be the maximum of the absolute numerator and the positive denominator of $x-v$ in lowest terms, with $H(O)=1$. Put $X=x-v$, $A=v-u<0$, $B=v-w>0$. The duplication formula reads

```math
x(2P)-v=\frac{(X^2-AB)^2}{4X(X+A)(X+B)}.
```

The homogeneous numerator is at least $H(P)^4$. The common factor of numerator and denominator divides

```math
F=4(B^2-AB)^2(A^2-AB)^2(AB)^2.
```

Indeed, for $X=m/n$ in lowest terms one can bound cancellation separately against the four factors $n,m,m+An,m+Bn$ by reducing $m^2-ABn^2$ modulo each. Thus $H(P)^4\le F H(2P)$ when $2P\ne O$. The chord formula gives $H(P+D)\le C_DH(P)^2$ for $P\ne\pm D$.

Set $\phi(P)=4f(P)\bmod L$. If $\phi(P)\ne0$, then $\phi(P)=2\phi(Q)$ and $H(Q)^4\le F C_D H(P)^2$. When $\phi(P)=0$ take $O$ for the next point. The finitely many constants $C_D$ and the initial height give a common bound for the entire iteration. There are only finitely many rational points of bounded height. Hence in $\phi(P)=2^j\phi(Q_j)$ two different indices have the same $Q_j$, so a nonzero integer annihilates $\phi(P)$.

Applying this to both models and using the decomposition of $2P$ proves the assertion about $L$. Nine independent points of $G$ would yield nine independent multiples in $L$, a contradiction. This proves the equality in `D39.rankEight`. Explicit halves of the two-torsion and reductions at $17$ and $29$ give the torsion statement in `D39.torsionDone`. The two conclusions are combined with the inducing triple and change of model in `D39.exact39`.

# Uniqueness by a height bound and two Pell recurrences

We give the alternative proof of [Theorem 1.1](README.md) underlying [`Dujella.problem_4_4`](../lean/bounds/Enunciado44.lean). Assume that

```math
0<u<a<b<c<d
```

and that both $\{u,b,c,d\}$ and $\{a,b,c,d\}$ are Diophantine quadruples. Of the ten pairs, only $(u,a)$ has no prescribed square root. We first deduce that root, then bound the indices of a common term of three sequences. The final comparison needs only the first two sequences.

## The missing square

Given $s^2=pb+1$, $z^2=bc+1$, $x^2=pc+1$, the Pell transformation

```math
v=(2pb+1)z-2bsx,\qquad y=(2pb+1)x-2psz
```

preserves the simultaneous equations with a new entry. For $z\ge b$ we have $-b<v<z$ and $v\equiv z\pmod{2b}$. There is at most one representative in $(-b,b)$. Comparing the descents for $p=u$ and $p=a$ yields regularity in the range $c<16a^2b^3$.

In the complementary range the simultaneous approximation method of Franušić and Pejković gives the bound $34$ for the first index. The integer specialization is `D44.intApprox`. The index bound and the two exclusions by residues and growth are `D44.indexCap` and `D44.excludeLarge` in [`Dujella44.lean`](../lean/bounds/Dujella44.lean). Together the two ranges give `D44.forcePair`, namely a positive root $r$ with

```math
r^2=ua+1,\qquad (b+c-u-a)^2=4(ua+1)(bc+1).
```

Writing $s^2=ub+1$, $t^2=ab+1$, this becomes

```math
(c-u-a-b-2uab)^2=(2rst)^2.
```

The inequality $c>4uab$ selects the positive sign, giving $c=u+a+b+2uab+2rst$.

## The lower bound on the index

The three recurrences in `D44.threeRows` have a common term $Z$ with $Z^2=cd+1$ at indices $i>j>k>0$ for $p=u,a,b$, respectively. Their common origin satisfies $v^2=cw+1$. The descent in `D44.forceZero` gives $w=0$, so $v=\pm1$. With $X_p=\sqrt{pc+1}>0$, the sequences are

```math
\begin{aligned}
U_p(0)&=v,\qquad U_p(1)=v+2c(pv+X_p),\\
U_p(n+2)&=(2+4pc)U_p(n+1)-U_p(n).
\end{aligned}
```

They are strictly increasing and positive from index one.

We claim $c<4i^2a$. Otherwise $u+1\le a$ and $j<i$ give $2iX_u\le c-2i^2$ and $2jX_a<c$ by squaring. Put $F_p(n)=pvn^2+nX_p$. Induction gives

```math
U_p(n)\equiv v+2cF_p(n)\pmod{4c^2}.
```

Both $F_u(i)$ and $F_a(j)$ lie in $(0,c)$, so equality of the final terms implies $F_u(i)=F_a(j)$. Consequently

```math
(ui^2-aj^2)\bigl(c+v(iX_u+jX_a)\bigr)=j^2-i^2.
```

The second factor exceeds $i^2$ for either sign, whereas the absolute value on the right is strictly between zero and $i^2$. This proves the claim. Since $4uab<c$, we obtain $ub<i^2$.

## The height estimate

The construction adapts the degree-twelve cover of Bo He. Write $x^2=ud+1$, $y^2=ad+1$, $z^2=bd+1$ and use

```math
\begin{aligned}
B&=ab,\quad G=ab(a-u)(b-u),\quad D=u(b-a),\\
U&=u(a+b+2abd),\quad M=2uyz,\quad V=a(b-u)+b(a-u).
\end{aligned}
```

Then

```math
U^2=M^2B+D^2,\quad V^2=4G+D^2,\quad U+V=2Bx^2,\quad dV\le U.
```

Put $A=U+M\sqrt B$, $C=-V+2\sqrt G$ and $W^{12}=A/C$. Denote by a prime the change of sign of the corresponding radical. Then $AA'=CC'=D^2$ and $(A-C)(A-C')=4Bx^2 A$.

Here are the estimates used in the [height calculation](../lean/bounds/). Counting possible images of the generators gives a Galois field of degree at most $2^{20}$. The derivative bounds and the local distances to the twelve roots of unity in `Jatos44` through `Bandeiras44` have total arithmetic cost $T=1152GD^2$. The product formula gives total mass at least

```math
12h(W)-\log 2-\log12-4\log T
```

in the separated range, with the mass of a single direction at most $h(W)+\log2$. These are the stability estimates of `Alturas44` and `Estavel44`.

For the archimedean comparison take $R^2=3$. Adjoin to each row $(X,Y)$ the three rows

```math
(X,RX-Y),\quad (RX-2Y,2X-RY),\quad (RX-2Y,X-RY).
```

Including $(2,R)$ and $(R,2)$ makes the Gram matrix plus the identity exactly proportional to the matrix with rows $(2,R)$ and $(R,2)$. In `Gram44` through `Posto44` this gives a mean contribution $(\log 2)/2$ for the active directions. The local estimates enter `ATG44.spectral` through the relative spectral comparison `uniform_of_primes` and the prime estimates `split12_result` and `inert12_result` of JSP-000300-Lean. The [source record](../lean/bounds/SOURCES.md) identifies the imported results and their applications here.

For $d>8192$ every conjugate of $W$ has modulus at most $1/2$ or at least $2$, since $d\le2\max(|W|^{12},|W|^{-12})$ at every embedding. The comparison gives $h(W)\le4\log T+105$. Combining this with the elementary small case yields `ATG44.log_d`,

```math
\log d\le96\log T+2521.
```

Since $T\le1152(uab)^2b^2\le2c^4$, we obtain $\log d\le384\log c+2589$.

## The finite comparison

Growth of the first sequence gives $(4c)^{i-1}c\le Z$. Since $Z^2=cd+1\le2cd$, it follows that

```math
(2i-385)\log c+(4i-4)\log2\le2590.
```

The elementary reduction gives $b\ge8$ and $c>8ub\ge64$. Thus $i\le380$, and $i\le264$ if $c\ge2^{19}$. If $s\ge265$, then $ub=s^2-1$ and $c>8ub\ge2^{19}$, contradicting $ub<i^2$. Hence $r<s\le264$.

Set $A_0=r^2-1$ and $B_0=s^2-1$. We have

```math
(ut)^2=A_0B_0+u^2,\qquad A_0s^2-(ut)^2=u(a-u).
```

As $t>a$, the last difference lies in $[0,2ut+1)$. Thus $ut=\lfloor\sqrt{A_0s^2}\rfloor$, after which $u=\sqrt{(ut)^2-A_0B_0}$. Division recovers $a,b,t$ and the regularity formula gives $c$.

For both signs of $v$, start with the first positive terms for $u,a$ and advance the smaller one. The lemma `D44.Cert.merge` shows that a common term would be found within $528$ comparisons when $c\ge2^{19}$ and $760$ otherwise. The [certificate](../lean/bounds/Teste44.lean) covers $\sum_{s=0}^{264}s=34\,980$ pairs before filtering. The recovery argument in `Raizes44` ensures that any counterexample passes the filters. The kernel evaluates the seven ranges in [`Tabela44`](../lean/bounds/Tabela44/), and `D44.Cert.all_tests` combines them. For the same comparison a counterexample would give equality and the calculation gives inequality. This contradiction proves uniqueness.

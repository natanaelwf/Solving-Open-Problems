# Counting by mixed differences

We derive the recurrence used to compute the coefficients of [Theorem 1 and Section 6.1](README.md). It starts from the convex hull definition and works over the integers until the final division by $n!$.

## Capacities of subsets

Write $a_i=b_1+\cdots+b_{n+1-i}-1$, a nonincreasing sequence, and $A_k=\sum_{i=1}^k a_i$. After translation by $-\mathbf 1$ the polytope is the region $x_i\ge0$ with $\sum_{i\in S}x_i\le A_{|S|}$ for all subsets $S$ of $[n]$. Indeed the inequalities hold for parking functions by summing their largest coordinates. Conversely, for a linear functional with weights in decreasing order $c_1\ge\cdots\ge c_n$, let $p_i=\max(c_i,0)$. Summation by parts gives

```math
\sum_i c_ix_i\le\sum_i p_ix_i\le\sum_i p_ia_i .
```

Equality is attained by taking $x_i=a_i$ where $c_i\ge0$ and $0$ elsewhere. Restoring the order and adding $\mathbf1$ gives a parking function. Separation proves the [convex hull identity](../lean/hltv/Separacao.lean).

Let $G(x)$ indicate feasibility for $x\in\mathbb N^n$ under the dilated inequalities with right sides $tA_{|S|}$. Translation by $t\mathbf1$ identifies the feasible vectors with the lattice points of the dilate, including $t=0$.

## A boundary strip

For $z\in\mathbb N^n$ let $S=\operatorname{supp}z$, $k=|S|$, $M(z)=\sum_i z_i$ and

```math
\delta(z)=\sum_{U\subseteq S}(-1)^{|U|}G(z-\mathbf1_U).
```

For $k>0$ the [mixed difference](../lean/hltv/Diferencas.lean) satisfies

```math
\delta(z)\ne0\quad\Longrightarrow\quad tA_k<M(z)\le tA_k+k .
```

The upper bound follows from the constraint on $S$. For the lower bound suppose $M(z)\le tA_k$ and choose $i$ minimizing $z_i$ on $S$. Pair $U\subseteq S\setminus\{i\}$ with $U\cup\{i\}$. Removing one unit at $i$ preserves feasibility. To restore it, consider $V\subseteq S$ containing $i$, with $r=|V|$. If $z_i\le ta_r$, use the inequality on $V\setminus\{i\}$. Otherwise

```math
tA_k\le tA_r+(k-r)z_i,\qquad
\sum_{j\in S\setminus V}z_j\ge(k-r)z_i .
```

The constraint on $V$ holds even before the subtractions. The paired terms therefore cancel.

## Binomial moments

Let $w_j(0)=1$ and $w_j(m)=(-1)^j\binom{m-1}{j}$ for $m>0$. Set

```math
d_S(j)=\sum_{\operatorname{supp}z=S}\delta(z)w_j(M(z)).
```

Let $L_S$ count feasible vectors supported in $S$. For $0\le j\le k$,

```math
\sum_{V\subseteq S}d_V(j)=[j=k]L_S .
```

Expanding the mixed difference, the contribution of each feasible $x$ is $\sum_{U\subseteq S}(-1)^{|U|}w_j(M(x)+|U|)=[j=k]$ by $w_{j+1}(m+1)=w_{j+1}(m)-w_j(m)$.

For $k>0$ and $j\ge k$ we also have

```math
\sum_{i=0}^j B(tA_k,j-i)d_S(i)=0,\qquad B(b,q)=\binom{b+q-1}q,\qquad B(0,0)=1 .
```

Indeed Pascal's rule gives $\sum_{i=0}^j B(b,j-i)w_i(b+m)=w_j(m)$. Taking $b=tA_k$, the strip restricts $m=M(z)-tA_k$ to $1,\ldots,k$, where $w_j(m)=0$.

## Integer recurrence

Put $R(A,m)=\prod_{v=0}^{m-1}(AX+v)$, with empty product one. Define

```math
\begin{aligned}
F_{0,j}&=j!,\\
F_{k,j}&=-\sum_{\ell<k}\binom{k}{\ell} F_{\ell,j} && (0\le j<k),\\
F_{k,j}&=-\sum_{\ell<j}\binom{j}{\ell}R(A_k,j-\ell)F_{k,\ell} && (1\le k\le j).
\end{aligned}
```

The two moment identities and $R(A,m)(t)=m!B(tA,m)$ give $F_{k,j}(t)=j!d_S(j)$ by induction on $k+j$. The first identity with $S=[n]$ and $j=n$ gives

```math
n!E_{\mathbf b}(X)=\sum_{k=0}^n\binom nk F_{k,n}(X).
```

Every $F_{k,j}$ has degree at most $j$. For $n\ge2$, the dilate by $nt$ contains, in translated coordinates, the vectors with entries in $\{0,\ldots,t-1\}$. Thus $E_{\mathbf b}(nt)\ge t^n$, proving exact degree $n$.

For the quadratic coefficients one computes [modulo $X^3$](../lean/hltv/Tripla.lean). The product of two triples is

```math
(c,d,e)(u,v,w)=(cu,cv+du,cw+dv+eu).
```

The magic basis has unit triangular change-of-basis matrix, giving

```math
\mu_2=e_2-(n-1)e_1+\binom n2 e_0 .
```

When the capacities are affine in $m=h-1$, multiplication preserves the respective degree bounds $0,1,2$ in $m$ for these three entries. The [formal interpolation](../lean/hltv/Familia.lean) uses the following data for dimension fourteen.

| $h$ | $14!e_0$ | $14!e_1$ | $14!e_2$ |
|---:|---:|---:|---:|
| 1 | 87178291200 | 11899836748800 | 783405919296000 |
| 2 | 87178291200 | 13873944833280 | 1043192970346176 |
| 321 | 87178291200 | 643614423782400 | −821950522099200 |

They determine both polynomials in Section 6.1. The [thresholds](../lean/hltv/Limiares.lean) follow by comparing signs on the two sides of each positive zero. The same recurrence with the two binary vectors computes the rational coefficients in [dimension 19](../lean/hltv/Resultado19.lean) and [dimension 64](../lean/hltv/Resultado64.lean).

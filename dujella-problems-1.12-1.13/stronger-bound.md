# A stronger bound for algebraic integer tuples

## Second proof for Problems 1.12 and 1.13

Let $K$ be a number field of degree $d$. Suppose that $A$ is a finite set of nonzero algebraic integers in $K$ and that $xy+1$ is a square in $K$ whenever $x,y\in A$ are distinct. A square root may be zero. Every such root is integral, since its square is integral.

**Theorem.** In this setting,

```math
\begin{aligned}
\# A&\le U(d),\\
U(d)&=2^{(12d+2)d}+(3+2\cdot2^{3d})(4d+1)^d(2^{18}d^2+1)(d+4+d^2).
\end{aligned}
```

We prove Theorem 1.3 of [Uniform Bounds for D(1)-Tuples in Rings of Integers](README.md). The counting argument uses a height estimate for a degree-twelve cover. We give the estimate and its proof below, with references to the [formal development](../lean/bounds/).

### The first interval

Use the maximum logarithmic height

```math
h_\infty(x)=\max_{\sigma:K\hookrightarrow\mathbb C}\log\max(1,|\sigma x|).
```

Write $B(H)=\{x\in\mathcal O_K:h_\infty(x)\le H\}$. For nonzero $x\in B(H)$, the absolute norm is a positive integer, so every conjugate has absolute value at least $e^{-dH}$ and some conjugate has absolute value at least 1.

The reduction of $B(8d)$ modulo $m=2^{12d+2}$ is injective. Otherwise, for $x-y=mz$ with $z$ a nonzero algebraic integer, some embedding would give $m\le|\sigma(x-y)|\le2e^{8d}<m$. Since $\mathcal O_K$ is free of rank $d$ over $\mathbb Z$, there are at most $m^d$ entries in this first interval.

### Counting one higher interval

Fix $T\ge8d$ and put $t=T/(2d)$. In the range $T<h_\infty(x)\le2T$, classify the entries by the $d$ integers

```math
k_\sigma(x)=\left\lfloor\frac{\log\max(1,|\sigma x|)}{t}\right\rfloor.
```

There are at most $(4d+1)^d$ classes. Fix one class and put $u_\sigma=t k_\sigma$. We have $u_\sigma\ge T$ at some embedding because $T/t$ is an integer.

Choose three distinct members $a_1,a_2,a_3$ of the class, if possible. For every remaining member $x$, choose a column $p(x)$ of three roots in $K$ with $p_i(x)^2=a_i x+1$. For each embedding fix square roots of the images of the entries. Write

```math
\sigma p_i(x)=\epsilon_{i,\sigma,x}\sqrt{\sigma a_i}\sqrt{\sigma x}+\eta_{i,\sigma,x},
```

choosing the sign to minimize the error. The product of the two possible error magnitudes is 1. For $u_\sigma>0$ the larger is at least $|\sqrt{\sigma a_i}\sqrt{\sigma x}|\ge e^{u_\sigma}$. For $u_\sigma=0$ the smaller is at most 1. Thus $|\eta_{i,\sigma,x}|\le e^{-u_\sigma}$ in all cases. Each main term has magnitude at most $e^{u_\sigma+t}$.

Suppose three columns have the same $3d$ signs. At each embedding the three main columns are proportional. In the multilinear expansion of the determinant $\delta$ only four terms can survive, each with at least two error columns. The six permutations in each determinant give

```math
|\sigma\delta|\le24e^{-u_\sigma+t},\qquad
|N_{K/\mathbb Q}(\delta)|\le\exp(d\log24-T/2)<1.
```

In fact $\delta\ne0$. Squaring the equality of cross products in a vanishing two-by-two minor would give $(a_i-a_j)(x-y)=0$. A vanishing three-by-three determinant would therefore imply a relation $L p_1+M p_2+N p_3=0$ with $LM\ne0$ on all three columns. Squaring twice gives

```math
\big[N^2(a_3X+1)-L^2(a_1X+1)-M^2(a_2X+1)\big]^2
=(2LM)^2(a_1X+1)(a_2X+1)
```

at three distinct values of $X$, hence identically. The right side has two simple roots, which is impossible for a square. This proves the required nonvanishing, contradicting the norm bound for the algebraic integer $\delta$.

There are at most two columns per sign pattern, in addition to the three distinguished entries. The bound for one higher interval is therefore $(3+2\cdot2^{3d})(4d+1)^d$. The formal result is `D113.Tuple.layer_count`.

### How many intervals can be occupied?

Say that $\sigma,\tau$ agree at scale $H$ if they agree on every element of $B(2H)$. The factor 2 in this definition is needed for the square roots.

**Height estimate** (`D113.Tuple.gap` in `Ancora113.lean`). Suppose $1\le H\le T$, at least $d+3$ entries of $A$ belong to $B(H)$, and each pair of embeddings agreeing at scale $H$ still agrees at scale $T$. Put $s=2^{18}d^2$. Then

```math
A\cap B(T)\subseteq B(2^s H).
```

Set $H_j=8d\,2^j$ for $j\ge0$ and assign each entry to the first $j$ for which it belongs to $B(H_j)$. Let $P_j$ be the set of ordered pairs of embeddings disagreeing at scale $H_j$ and put

```math
c_j=\min(d+3,\#(A\cap B(H_j)))+\#P_j.
```

Both terms are nondecreasing. If $i<j$ are occupied and $c_i=c_j$, the actual count of entries in the box grew, so its truncated count must already have reached $d+3$ at $i$. Also $P_i=P_j$ by inclusion and equality of cardinalities. The height estimate now gives $j-i\le s$. Thus the pair $(c_j,j\bmod(s+1))$ distinguishes all occupied indices. Since $0\le c_j\le d+3+d^2$, there are at most $(s+1)(d+4+d^2)$ of them. Adding the first-interval estimate and using the higher-interval estimate for all positive occupied indices proves the theorem.

In degree two this gives

```math
U(2)=2^{52}+131\cdot81\cdot1\,048\,577\cdot10
=4\,503\,710\,891\,875\,966<2^{53}.
```

The comparison with the constants of the original paper is proved in `Constantes113.lean`. We have $U(d)\le N_d$ for $d\ge2$ and $U(d)\le C_d$ for $d\ge1$.

### The height estimate on a degree-twelve cover

We describe the local and global estimates that enter the proof of `D113.Tuple.gap`. The relative spectral inequality takes the place of the quantitative Subspace Theorem in Sections 5 and 6 of the paper.

Fix $x\in A\cap B(T)$ outside $B(H)$. Each embedding can exclude at most one $a\in A\cap B(H)$ by the test $|\sigma(ax+1)|<e^{-5dH}$. Indeed, if it excluded two distinct entries $a,b$, then $a(bx+1)-b(ax+1)=a-b$ would contradict the lower bound for $a-b\in B(2H)$. Choose $a$ excluded by no embedding and two other distinct entries $b,c$ from the smaller box. Write

```math
r^2=ax+1,\qquad y^2=bx+1,\qquad z^2=cx+1.
```

We have $r\ne0$. The proof permits $y=0$ or $z=0$.

Put $B=bc$, $D=a(c-b)$, $s_0^2=B$, $t_0^2=B(b-a)(c-a)$ and

```math
A_u=a(b+c+2Bx)+2ayzu,\qquad V_v=a(b+c)-2B+2v .
```

The two products $A_{s_0}A_{-s_0}$ and $V_{t_0}V_{-t_0}$ are $D^2\ne0$. Take $w^{12}=A_{s_0}/V_{t_0}$. The identities in `Trio113.lean` give

```math
\begin{aligned}
A_{s_0}+A_{-s_0}-V_{t_0}-V_{-t_0}&=4Br^2,\\
(w^{12}-1)(A_{s_0}-V_{-t_0})&=4Br^2w^{12}.
\end{aligned}
```

In particular $w^{12}\ne1$. Adjoining the two square roots, $\sqrt3$, $\sqrt{-1}$ and $w$ gives absolute degree at most $192d$. The normal closure $E$ has degree $R\le(192d)^{192d}$ by the permutation action on embeddings.

An automorphism of $E$ fixing $B(2H)$ fixes $a,b,c,x,r,y,z$. Indeed these elements lie in $B(2T)$ and one can compare the restrictions of two embeddings to $K$. For each remaining automorphism $\phi$, choose $b_\phi\in B(2H)$ moved by $\phi$. Write $I$ for the set of these remaining automorphisms. In `Traco113.lean` and `Selecao113.lean` the trace argument uses

```math
\Delta=\#(I^c)\prod_{\phi\in I}(b_\phi-\phi(b_\phi))^2
```

to control the local derivative terms. The squared factors eliminate both the value and first derivative at the unwanted embeddings. This keeps the cost in terms of the small box, even at ramified primes. The two alternatives for $A_{s_0}-V_{t_0}$ in `Perda113.lean` use $V_{t_0}-V_{-t_0}=4t_0$ and the second identity above. The formal local estimates are combined in `Certificado113.lean`.

In `Aplicacao113.lean`, `D113.Point.height_bound` uses `Erdos364.Relative.uniform_of_primes` with `split12_result` and `inert12_result`. The local hypotheses, stability and cost estimates are proved in the development. If every archimedean absolute value of $w$ is 1, the logarithms vanish directly. In either case `Vertical113.lean` gives

```math
\big|\log|\sigma w|\big|\le2200R^3H,\qquad h_\infty(x)\le30000R^3H.
```

Finally $30000R^3\le2^{15+3(192d)^2}\le2^{2^{18}d^2}$, as in `Separacao113.lean`. This yields the constant in the height estimate.

The covering argument adapts the construction used for [Problem 4.4](../dujella-problem-4.4/second-proof.md), inspired by Sections 6 and 7 of Bo He, *The regularity of Diophantine quadruples via arithmetic tensor geometry*. The relative spectral inequality and the prime estimates come from the JSP-000300-Lean formalization, which uses the OpenAI mathematics library. The application here consists of the choice of anchors, the interpolation at the embeddings, the uniform height estimate and the count of occupied intervals. See [sources and attribution](../lean/bounds/SOURCES.md).

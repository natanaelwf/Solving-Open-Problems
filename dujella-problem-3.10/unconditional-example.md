# A rational Diophantine quadruple inducing an elliptic curve of rank at least eleven

## An unconditional answer to Dujella’s Problem 3.10

Dujella asks whether a rational Diophantine quadruple can induce an elliptic curve of rank greater than ten over $\mathbb Q$. An explicit quadruple and thirteen binary characters suffice to answer the question. The characters distinguish eleven independent points and account for the full rational subgroup killed by two.

### The quadruple

**Theorem.** The positive rational Diophantine quadruple

```math
(a,b,c,d)=\left(\frac{795}{1292},\frac{353133835}{36900812},
\frac{142384964}{9225203},\frac{1822641387}{36900812}\right)
```

induces an elliptic curve of rank at least eleven over $\mathbb Q$.

**Proof.** The four entries are strictly increasing. In the order $ab,ac,ad,bc,bd,cd$, the square roots of the products increased by one are

```math
\frac{573077}{218348},\quad\frac{176858}{54587},\quad
\frac{1223387}{218348},\quad\frac{112495962}{9225203},\quad
\frac{803117683}{36900812},\quad\frac{254880926}{9225203}.
```

The quadruple comes from the family in Section 2.2 of Dujella and Soydan, *On elliptic curves induced by rational Diophantine quadruples* (2022), at $t=169/646$ and $v=34/19$. With $u=(t^2+3)/(2t)$, the entries are

```math
a=\frac{v^2-1}{2v},\qquad b=\frac{(u-a)^2-4}{4a},\qquad
c=\frac{(u+a)^2-4}{4a},\qquad d=\frac{u^2-4}{a}.
```

Put $\alpha=(b-a)(d-c)$ and $\beta=(c-a)(d-b)$. The induced model is $y^2=x(x+\alpha)(x+\beta)$. To see the relation to the defining quartic $w^2=(az+1)(bz+1)(cz+1)(dz+1)$, set $U=(d-b)(d-c)$ and $K=(d-a)U$. On the open sets where the denominators are nonzero the transformations are

```math
x=\frac{(az+1)U}{dz+1},\qquad y=\frac{wK}{(dz+1)^2},
\qquad z=\frac{U-x}{dx-aU},\qquad w=\frac{Ky}{(dx-aU)^2}.
```

Let $D=9225203$. Scaling by $X=D^2x$, $Y=D^3y$ gives

```math
E:\quad Y^2=f(X)=X(X+A)(X+B),\qquad
A=25878727011813940,\quad B=50223530526801142.
```

Indeed $A=D^2\alpha$ and $B=D^2\beta$. The three roots are distinct. In particular the discriminant $16A^2B^2(A-B)^2$ is nonzero.

### A certificate of independence

For a root $e$ of $f$, put $q_e(O)=1$, $q_e((e,0))=f'(e)$ and $q_e((X,Y))=X-e$ otherwise. For any prime $p$ define $\chi_{p,e}(P)=v_p(q_e(P))\bmod 2$.

Each character is additive. A nonvertical line $Y=\ell(X)$ through two points, with tangency counted when appropriate, meets $E$ at three points with abscissas $X_1,X_2,X_3$. Factoring $f-\ell^2$ and evaluating at $e$ gives

```math
\prod_{j=1}^3(X_j-e)=\ell(e)^2.
```

If $\ell(e)=0$, the root $e$ is simple since $f'(e)\ne0$. Differentiating the factorization shows that the other two differences have product $f'(e)$. The product of the adjusted values is then $f'(e)^2$. In either case the sum of the three parities vanishes. Negation preserves the abscissa, which also handles vertical lines. The identity has character zero.

The following table gives $P_i=(n_i/m_i^2,r_i/m_i^3)$. The coordinates can be checked with the integer identity $r_i^2=n_i(n_i+Am_i^2)(n_i+Bm_i^2)$.

```text
 i     m                                  n                                             r
 1 1779937    -135295350727729432439498366584  13107479364556785892398633918282953731429368
 2    1109           -54607983218107952275252            2984650070917653724247102746846320
 3      10                 295874126706095201                  2130176072236812939547691901
 4      29               48210646461868512820                552386267423743145360142895720
 5      33               52867491958896275530                678885561576033915536384919760
 6     104              135847234701729927585               6192955967884122535626105658575
 7      71             2335013026952438797184             122065343054872102673476514146464
 8    1751            14365949155676116006932           15054584639009421822835561563456936
 9    1607            71006046948480172160896           44321021284422969106535279452811552
10    4868           461860528106676067427993          905717258164446289416552264451807923
11     431          1766933196763440107635750         2358108167994867606526863819758636900
```

Append $T_1=(0,0)$ and $T_2=(-A,0)$ to the eleven points, in that order. For each pair $(p,e)$ below, the left bit string is the row of values of $\chi_{p,e}$ on these thirteen columns. The right block gives the rows of the inverse. Multiplication over $\mathbb F_2$ gives $RC=I_{13}$.

```text
   p    e       C                R
  59    0   0000111100111    0001101110010
 191    0   1010000111011    1010001100101
 313    0   1001100010011    0101101011111
 919    0   1111111101111    0101110010110
3299    0   1010100111011    0100100000000
 409    0   1110010100110    1010011001111
 457    0   0000011001110    1100101000001
3637    0   0101000000010    0000000010111
  31   -A   1010000111101    0011010111110
 349   -A   1101000000001    0010111011110
 373   -A   1000001010001    1011111000011
1733   -A   0010000100101    1111111010011
3433   -A   0000001101001    1110010001001
```

Suppose $\sum n'_i P_i=O$ for integers $n'_i$. Applying the characters and multiplying by $R$ shows that every coefficient is even. The point $S=\sum(n'_i/2)P_i$ satisfies $2S=O$. Its only possible nonzero values are $T_1,T_2,T_1+T_2=(-B,0)$. Their images lie outside the span of the first eleven columns, whereas the image of $S$ lies in that span. It follows that $S=O$. Iteration makes each $n'_i$ divisible by every power of two. Thus all coefficients vanish and the eleven points are independent. This proves the theorem.

### Two certificates for the rank bound

The proof gives a lower bound. The earlier construction of infinitely many quadruples inducing one fixed Dujella–Peral curve still involves the positive-rank question for its auxiliary curve. The explicit quadruple above settles the existence question independently of that construction.

The [direct proof](../lean/dujella-3-10/Dujella310Direct.lean) gives `Dujella310.Direct.dujella_3_10`. Its proof uses the rational point group in Mathlib and computes on the unscaled model. Scaling changes the character arguments by rational squares. The file [`verify_310.py`](../lean/dujella-3-10/verify_310.py) checks the numerical tables using exact rational arithmetic. The original curve family is due to Andrej Dujella and Gökhan Soydan, *Proceedings of the Japan Academy, Series A* 98 (2022), 1–6.

The [alternative certificate](../lean/dujella-3-10/alternative/Dujella310/Rank.lean) uses the same eleven points. The tactic `certify_curve` of Bhavik Mehta and collaborators' ECCompute implements Cremona's method using characters at primes of good reduction. The change of variables back to the induced model gives `Dujella310.witness_rank`. The two Lean proofs are checked against the same proposition in [`Audit.lean`](../lean/dujella-3-10/Audit.lean).

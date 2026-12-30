# A quantitative bound with a shifted horizon

30 December 2026. A partial solution of Berry's Conjecture B in the [Weber / OMA formulation](https://lefttosolve.com/p/finance-berry-two-armed-bandit). This proof uses neither a numerical certificate nor a conjecture about the rest of the parameter space.

## Theorem

Choose between two Bernoulli arms with independent beta priors $U=(a,b)$ and $Y=(c,d)$. The shapes are positive real numbers. Write $s_A$ for the sum of the shapes of an arm $A$ and $p_A$ for its mean. Let $s=s_U,\ t=s_Y,\ x=p_U,\ y=p_Y$. Let $G_n(U,Y)$ be the difference in expected total reward between starting on $U$ and starting on $Y$, with optimal continuation and **$n+1$ pulls in total**. Assume

$$
 s\le t,\qquad x\ge y,\qquad n+s-t\le 2\lfloor1/y\rfloor+5. \tag{1}
$$

Then

$$
 G_n(U,Y)\ \ge\
 \left(\prod_{j=0}^{n-1}\frac{a+j}{s+j}\right)
 \left(\frac{a+n}{s+n}-\frac{c+n}{t+n}\right)\ge0. \tag{2}
$$

The actions tie exactly when $x=y$ and either $n=0$ or $s=t$. Equality in the first inequality of (2) is a separate question.

For example, at $s=2,t=5,x=y=1/2,n=12$ the shifted index is nine, exactly the boundary of (1). The minimum in (2) is $9/1547$, while the exact gap is $3335383/38928384$. Here $ny=6$. The [earlier result](PROOF.md) used $ny\le2$. Since $2/y<2\lfloor1/y\rfloor+2$, the earlier region is contained in (1). Beyond (1) the general question remains open in this work.

The main Lean theorems are [Shift.gap_lower and Shift.tie_iff](BerryB/ShiftBonus.lean). The first theorem gives the first inequality in (2). The sign of the product follows by the identity in section 5, formalized using `top_diff` and `bonus_nonneg` in the library.

## 1. Recursion and budget

Write $W A,D A$ for one observed success and failure. Let $J_n=[G_n]_+$, $F_n=[-G_n]_+$, and

$$
 P_m(A,B)=p_A J_m(WA,B)+(1-p_A)J_m(DA,B),\qquad Q_m(A,B)=P_m(B,A).
$$

Thus $Q_m(A,B)$ is the average of $F_m(A,B')$ over one observation on $B$. Subtraction of the common policy that plays each arm once and then optimizes gives

$$
 G_0(A,B)=p_A-p_B,\qquad G_{m+1}(A,B)=P_m(A,B)-Q_m(A,B). \tag{3}
$$

We use coordinate monotonicity from [OMA R3](OMAReductions/R_finance_berry_two_armed_bandit_R3.lean). Raising the first success shape or lowering its failure shape cannot decrease $G$. For the second arm the directions reverse. The same source gives nonnegativity in the ordered problem when the shifted index is at most four.

For $r>0$ write $\mathcal B(r,T)$ for the requirement $T\le2i+3$ at every integer $i\ge0$ with $ri>1$. The least such integer is $\lfloor1/r\rfloor+1$. The condition is preserved on reducing either $T$ or $r$. In the first induction we prove the sign in (1) by strong induction on $n$. An earlier instance must have strictly smaller index and satisfy its own budget.

## 2. A ratio for adjacent success counts

For $z\le p_B$ define $\phi(U)=U.a-z(s_U+1)$. Fix $V$ with $\phi(V)>0$. At remaining index $m$ the following implication is useful. Suppose at all levels $d=0,\dots,m$ and all $U$ with $s_U=s_V+d,\ U.a\ge V.a$ one has

$$
 \phi(U)\le z\quad\Longrightarrow\quad J_{m-d}(DU,B)=0.
$$

Then

$$
 (\phi(V)+1)J_m(DV,B)\le \phi(V)J_m(WV,B). \tag{4}
$$

At zero remaining index the unclipped inequality reduces to $z\le p_B$. Taking positive parts preserves it. At a positive index the left side vanishes at the cutoff. Otherwise both child denominators $\phi(V)-z$ and $\phi(V)-z+1$ are positive. Apply (4) inductively at $DV,WV$. The three successive positive parts divided by $\phi(V)-z,\phi(V)-z+1,\phi(V)-z+2$ are ordered. The middle child is shared. Each of the two averages divided by its parent denominator becomes a convex combination of two adjacent ratios times the same factor $(s_V+2)/(s_V+1)$. This follows by averaging the denominators. The opposing cost $Q$ is nonnegative, decreases along the two parent states, and is divided by a larger denominator on the right. This proves (4) after clipping. [ContactRatio.lean](BerryB/ContactRatio.lean) uses cross multiplication throughout.

Here is the key application. Let $A=(a,b)$ have mass $s$, let $B$ have mass $v$, and write $p=p_A$, $q=p_B$, $u=p_{DA}$. Suppose $q\ge u$ and $\mathcal B(p,m+2+v-s)$. Then

$$
             2J_m(DWA,B)\le J_m(WWA,B). \tag{5}
$$

In (4) put $V=WA,\ z=a/(s+2)$, so $\phi(V)=1$ and $z<u<p$. At the cutoff after $d$ steps, $s_U=s+1+d$ and $a+1\le U.a\le z(s_U+2)$. Hence $1\le z(d+1)<p(d+1)$ and $p_{DU}\le u\le q$. The budget gives

$$
        (m-d)+v-s_{DU}=m+2+v-s-2-2(d+1)\le1 .
$$

At zero remaining index the mean suffices. Otherwise $v\le s_{DU}$ and the short comparison from R3, applied in the opposite direction, gives $J_{m-d}(DU,B)=0$. This verifies every cutoff.

## 3. Paying for the first failure

Keep these letters for this section. For $m<n$, $B.a\ge a$ and $\mathcal B(p,m+1+v-s)$, we prove

$$
 Q_m(A,B)\le pG_m(WA,B)+(1+p)F_m(DA,B). \tag{6}
$$

This implies both

$$
 J_{m+1}(A,B)\ge(1-p)J_m(DA,B),\qquad
 F_{m+1}(A,B)\le(1+p)F_m(DA,B)-pF_m(WA,B). \tag{7}
$$

For the first inequality discard the case of zero right side. Otherwise $F_m(DA,B)=0$ and use (3). For the second, the proposed bound is nonnegative by coordinate order and bounds $-G_{m+1}$ by (3) and (6).

Induct on $m$, first treating $q\ge u$ at the current index. At $m=0$, both posterior means of $B$ are at least $2u-p$. For $v\le s$ this follows from $B.a\ge a$. Otherwise $p_{DB}\ge us/(s+1)\ge2u-p$. Thus the opposing average is at most $q+p-2u$, equal to the right side of (6) by the martingale mean identity for $A$.

For $m\ge1$ put $R=J_{m-1}(DWA,B)$, $H=J_{m-1}(WWA,B)$ and $V=J_{m-1}(DDA,B)$. The two children of $B$ keep the same budget at index $m-1$. The child $DA$ reduces the shifted index by two and lowers the mean. All preserve the success-shape inequality. The second part of (7) at the two children of $B$ bounds $Q_m(A,B)$ by

$$
 (1+p)Q_{m-1}(DA,B)-p Q_{m-1}(WA,B).
$$

Substitution of (3) bounds the right side of (6) minus its left side from below by

$$
 (1+p)\{J_m(DA,B)-uR-(1-u)V\}+p\{p_{WA}H+(1-p_{WA})R\}.
$$

Apply (7) at $DA$ to cancel the term in $V$. The result is at least $p((a+1)H-2aR)/(s+1)\ge0$ by (5). In particular, the induction never needs (6) at $WA$.

To finish each index with $q<u$, increase $q$ to $u$ at fixed mass $v$ and denote the new arm by $C$. Here $v>s+1$ since $B.a\ge a$. For $(DA,C)$ the index $m<n$ and the shifted amount $m+s+1-v\le m+1+v-s$ permit the outer induction at mean $u$. This gives $F_m(DA,C)=0$. By the already proved boundary case (6) at $C$, $Q_m(A,C)\le p G_m(WA,C)$. Returning to $B$ decreases the left side and increases the right side by coordinate monotonicity and the ordering of the two outcomes. This proves (6). See [ShiftPotential.lean](BerryB/ShiftPotential.lean) and [ShiftBudget.lean](BerryB/ShiftBudget.lean).

### Corollary for the isolated success comparison

Suppose $A.a\le B.a$, $\mathcal B(p_A,m+1+s_B-s_A)$ and $G_m(DA,B)\ge0$. Use the completed sign theorem at all earlier indices in (6), taking $n=m+1$. Then

$$
 p_B F_m(A,WB)\le Q_m(A,B)\le p_A G_m(WA,B).
$$

This implies H2 in [Liuning Peng's proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/408779). Its hypothesis $p_A(m+1+s_B-s_A)\le2$ implies the budget since $1<p_A i$ gives $m+1+s_B-s_A<2i$. Neither the ordering of means nor the strict signs at both children are required here. [Payment.lean](BerryB/Payment.lean) gives both the stronger statement and the exact H2. This is a separate corollary. The proof of the shifted theorem below does not depend on H2.

## 4. Comparing the assignments of two records

Reduce the first mean to $y$ at fixed mass, obtaining $X$. Set $r=y$ and $N=n+s_X-s_Y$. Give a record of length $i$ with $k$ successes to $X,Y$ respectively, obtaining $A,C$. Give a second record $(j,l)$ to $X,Y$ respectively, obtaining $B,Z$. A record is good if its success count is at least its length times $r$. For a good first record,

$$
        (p_A-r)s_A=(p_C-r)s_C=k-ri\ge0,\qquad p_A\ge p_C\ge r.
$$

Suppose the first record has become bad, still with $k\ge1$, the other is good, and $h+i+j\le n$. Then $ri>1$, so $h+s_B-s_C\le N-2i\le3$. We claim $G_h(C,B)\le0$. When $s_B\le s_C$, including $j=0$, the short comparison from R3 applies at once. Otherwise $j>0$. Following [Peng’s determinant argument](https://github.com/Magicalliuning/math-research-supplements/blob/37eb11f0c5d6b2aa4c43500b9d74f9323d590b76/increments/berry/price/MassGap.lean#L757-L786), the positive integer $li-kj$ gives

$$
 B.a\,s_C-C.a\,s_B=(l-rj)s_Y+(ri-k)s_X+li-kj\ge1. \tag{8}
$$

### The two short comparisons

Here let $S=s_C<T=s_B,\ \xi=p_C<\eta=p_B$ and $\Delta=(\eta-\xi)ST\ge1$. Write $\xi^+,\xi^{+-}$ etc. for the updated means and $u=T-S$. Since $h+u\le3$, only $h=0,1,2$ occur. At $h=0$ the means settle the claim.

For $h=1$ we have $u\le2$. Now

$$
 (\eta\eta^+-\xi\xi^+)(S+1)(T+1)
 =(\eta-\xi)(S+1)(1+(\xi+\eta)T)-\xi(1-\xi)u\ge0.
$$

Indeed the first term is at least $(\xi+\eta)\Delta$ and the subtracted term is at most $2\xi$. A positive gap would require $\xi^+>\eta$ and $\xi(\xi^+-\eta)>\eta(\eta^+-\xi)$ by (3), a contradiction.

For $h=2$ we have $u\le1$. In a common record of length $m$ with $w$ successes the difference of the two new means is

$$
 \frac{-\Delta+wu-m(B.a-C.a)}{(S+m)(T+m)} .
$$

Since $B.a\ge C.a$ this gives $\xi^+\le \eta^+$, $\xi^{+-}\le \eta^{+-}$ and $\xi^{++}-\eta^{++}\le \eta-\xi$. Thus $P_0(WC,B)\le P_0(WB,C)$ by ordering the two outcomes and then their weights. The opposing cost at $(WB,C)$ is zero since $\eta^+\ge \xi^+$. Therefore $J_1(WC,B)\le J_1(WB,C)$. Also $J_1(DC,B)=0$ by R3 since $S+1\ge T$. A final application of (3) proves the claim. See [ShiftCross.lean](BerryB/ShiftCross.lean) and [ShiftHistory.lean](BerryB/ShiftHistory.lean).

### The empty record

Let $M_h(Y,A)=\min(P_h(Y,A),Q_h(Y,A))$. For a good first record and $h+1+i\le n$,

$$
             M_h(Y,A)\le r J_h(WY,A). \tag{9}
$$

When $J_h(DY,A)=0$, use $P_h(Y,A)$. Otherwise $s_A>s_{DY}$, since if $s_A\le s_{DY}$ then the ordered comparison at $(A,DY)$ has shifted index at most $N-2$ and lower mean $p_{DY}<r$, so the outer induction would contradict positivity. Consequently $A.a\ge Y.a$. Use (6) at $(Y,A)$ with $h+1+s_A-s_Y\le N$. Here $F_h(DY,A)=0$, so $Q_h(Y,A)\le rJ_h(WY,A)$.


### The induction on the pair of records

When both records are good, $1\le k\le i$, $0\le l\le j$ and $h+i+j\le n$, we prove

$$
                    J_h(C,B)\le J_h(A,Z). \tag{10}
$$

At zero the result follows from $p_A\ge p_C$ and $p_B\ge p_Z$. Suppose $h=m+1$. The induction hypothesis after a success, and after a failure that leaves the record good, compares the corresponding terms of $P_m(C,B)$ and $P_m(A,Z)$. If a failure makes the first record bad, the short comparisons above give $J_m(DC,B)=0$. Since the success payoff dominates the failure payoff and $p_C\le p_A$, we obtain

$$
                  P_m(C,B)\le P_m(A,Z).
$$

For the opposing amount it is enough to show $M_m(Z,A)\le P_m(B,C)$. When $l>0$, exchange the two records in the last argument and use $M_m(Z,A)\le P_m(Z,A)$. Otherwise goodness implies $j=0$. Now $Z=Y,\ B=X$. Apply (9), then (10) at $m$ with the one-success record followed by the record $(i,k)$. This gives

$$
 M_m(Y,A)\le rJ_m(WY,A)\le rJ_m(WX,C)\le P_m(X,C).
$$

In both cases $M_m(Z,A)=P_m(A,Z)-J_h(A,Z)$. Subtracting in (3) proves (10).

At the root $n=m+1$, (10) with the one-success record and the empty record gives $J_m(WY,X)\le J_m(WX,Y)$. Also $G_m(X,DY)\ge0$ by the outer induction, as the shifted index drops by two and the lower mean drops. Thus $J_m(DY,X)=0$. Equation (3) proves the sign for $X,Y$. Restoring the original first mean proves (1)'s sign by coordinate monotonicity. The case $n=0$ follows directly from the means. This completes the first strong induction. See [ShiftCoupling.lean](BerryB/ShiftCoupling.lean).

## 5. Retaining the all-success contribution

Let $L_h(U,C)$ denote the product on the right of (2) with arms $U,C$ and index $h$. Then

$$
 L_0(U,C)=p_U-p_C,\qquad L_{m+1}(U,C)=p_U L_m(WU,WC).
$$

Say $U$ dominates $C$ in coordinates if $U.a\ge C.a$ and $U.b\le C.b$. For three arms ordered this way, $U$ above $C$ above $Y$, we have at **every** index

$$
               J_h(C,Y)+L_h(U,C)\le J_h(U,Y). \tag{11}
$$

At zero this follows by adding differences of means. For the step, $G_h(C,Y)\ge0$ by dominance. On the success branch apply induction at $WU,WC,Y$. On the failure branch use coordinate monotonicity. The weight change from $p_C$ to $p_U$ is favorable, as is the cost change from $Q_m(C,Y)$ to $Q_m(U,Y)$. In detail, for $0\le z\le w\le1$, $f+b\le F$, $g\le H$ and $f\ge g$,

$$
 z f+(1-z)g+w b\le w F+(1-w)H.
$$

This proves (11) by (3). Taking $C=Y$ gives (2) under coordinate dominance alone.

Now prove (2) under (1) by a second strong induction on $n$. Keep $X$ as in section 4 and call the actual first arm $U_0$. After $i\ge1$ consecutive successes let $A,C,U$ be the updates of $X,Y,U_0$ respectively. We strengthen (10) with the second record empty to

$$
          J_h(C,X)+L_h(U,C)\le J_h(U,Y),\qquad h+i\le n. \tag{12}
$$

Here $U$ dominates $A$, $U.b=(1-x)s\le (1-y)t=Y.b$, $p_U\ge p_C\ge r$, and $C$ dominates $Y$. At $h=0$ add the two differences of means, using $p_X=p_Y$. Induct on $h$.

If $G_h(C,X)\le0$, restart at $(U,Y)$. For $s_U\le s_Y$ the outer induction applies since $h<n$ and $h+s_U-s_Y\le N$. Otherwise $U.a\ge Y.a$ and we have coordinate dominance, so (11) applies. In either case $L_h(U,C)\le L_h(U,Y)\le G_h(U,Y)$ since the all-success posterior mean of $C$ is at least that of $Y$.

In the active case $h=m+1$, apply (12) one step deeper on the success branch. The failure branch satisfies $J_m(DC,X)\le J_m(DA,Y)\le J_m(DU,Y)$ by (10) or the short comparisons, followed by coordinate monotonicity. The same weighted inequality as in (11) gives

$$
           P_m(C,X)+L_h(U,C)\le P_m(U,Y).
$$

For the other side $G_m(U,DY)\ge0$ by the sign theorem if $s_U\le s_{DY}$, and by coordinate dominance otherwise. Hence

$$
 M_m(Y,U)\le rJ_m(WY,U)\le rJ_m(WY,A)\le rJ_m(WX,C)\le P_m(X,C).
$$

The middle steps use coordinate order and (10). Subtract as in section 4, using $G_h(C,X)>0$, to obtain (12).

Finally at $n=m+1$ take $i=1,\ h=m$. The opposing failure term is zero by $G_m(U_0,DY)\ge0$. The opposing success term is at most $x J_m(WY,X)$ by $y\le x$ and coordinate order. Thus (12) and (3) give $G_n(U_0,Y)\ge xL_m(WU_0,WY)=L_n(U_0,Y)$. For $n=0$ the lower bound is exact. The product is positive apart from the stated ties because

$$
 (a+n)(t+n)-(c+n)(s+n)=st(x-y)+n\bigl(t(1-y)-s(1-x)\bigr).
$$

At equal means with zero further pulls, or with identical priors, the choices tie by symmetry. This proves (2) and the tie criterion. See [ShiftBonus.lean](BerryB/ShiftBonus.lean).

## 6. A limitation of the pointwise comparison

A pointwise comparison on the first failure that makes a record bad is false in general. With $r=9/16$, $s_X=1$, $s_Y=2$, records $(i,k)=(2,1)$ and $(j,l)=(16,9)$, and $h=1$, direct computation gives

$$
              G_1(C,B)=1/512,\qquad G_1(A,Z)=-1/1024.
$$

The shifted index here is at least 18, while the cutoff in (1) is 7. The example does not establish sharpness of (1). The first record can start with one success, then fail. The second record is good. These data violate the isolated comparison and have no implication that these histories arise simultaneously under an optimal policy. **They do not refute Berry B.** The exact computation and 400 additional comparisons in the range of the theorem are in [tests/shifted.py](tests/shifted.py).

For the sources of the earlier short comparison, the determinant idea, other bounds and the arithmetic overlap, see [SOURCES.md](SOURCES.md).

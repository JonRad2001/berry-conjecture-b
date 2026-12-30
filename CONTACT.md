# A failure comparison for real success shapes

This is an **induction lemma** for Berry B. It uses the conjecture at strictly shorter horizons. The [shifted theorem](SHIFT.md) is unconditional and uses only the adjacent-count lemma of this argument, proved separately in [ContactRatio.lean](BerryB/ContactRatio.lean).

Keep the notation $W,D,J,F,P,Q$ of [the recursion](SHIFT.md#1-recursion-and-budget). Let $A=(a,b), B=(c,d)$ have positive real shapes, with masses $s,v$ and means $p,q$. For an integer $n\ge0$, let $\mathrm{Below}(n)$ mean that for **all** pairs of arms and all $0\le h<n$, $s\le v$ and $p\ge q$ imply $G_h(A,B)\ge0$. This is vacuous for $n=0$.

**Theorem.** Under $\mathrm{Below}(n)$, for $a\le c$,

$$
           J_{n+1}(A,B)\ge (1+1/s)J_n(DA,B). \tag{1}
$$

There is no assumption comparing $s,v$ or $p,q$ at the target. In particular $G_{n+1}(A,B)\le0$ implies $G_n(DA,B)\le0$. A tie at the parent is included. This controls the positive parts, whereas the [integer comparison](FAILURE.md) controls signed gaps under different hypotheses.

## Two adjacent-count bounds

Put $M=s+1$, $u=a/M$, $z=(a+1)/M$. For $m\ge1$ abbreviate

$$
 R=J_{m-1}(DWA,B),\qquad T=J_{m-1}(WWA,B).
$$

First $(a+2)R\le(a+1)T$. This follows by using cutoff parameter zero in [the adjacent-count lemma](SHIFT.md#2-a-ratio-for-adjacent-success-counts) at $WA$. No shorter Berry assumption is used.

Next suppose $c\le a+1,\ q\ge u$ and $\mathrm{Below}(m)$. Then $2R\le T$. Take the cutoff parameter $\lambda=a/(s+2)$ at $WA$, so the starting denominator is one. At any cutoff after $j$ steps the state $U$ satisfies $s_U=M+j$ and $a+1\le U.a\le\lambda(s_U+2)$. It follows that $j+1\ge1/\lambda>1/u$, and

$$
 s_{DU}=M+j+1>M+1/u=(a+1)/u\ge v,\qquad
 p_{DU}\le\lambda(1+1/s_{DU})\le u\le q.
$$

The reversed shorter comparison at index $m-1-j$ gives $J_{m-1-j}(DU,B)=0$. This verifies the cutoff hypothesis.

## Joint induction

Define

$$
 L_n=sJ_{n+1}(A,B)-(s+1)J_n(DA,B),\quad
 H_n=sF_{n+1}(A,B)-(s+2)F_n(DA,B).
$$

Prove $L_n\ge0$ for $c\ge a$ and $H_n\le0$ for $c\ge a+1$ together. Whenever $H_n\le L_n$, both signs follow. In fact $L_n<0$ would force $J_n(DA,B)>0$ and hence $H_n\ge0$. Similarly $H_n>0$ would force $F_{n+1}(A,B)>0$ and hence $L_n\le0$.

At $n=0$ the lower assertion needs only $q<u$, whence $v>M$. The failure child of $B$ has mean below $p$. From the exchange equation,

$$
 (1+1/s)(u-q)-G_1(A,B)=q\left([p_{WB}-p]_+-1/s\right)\le0.
$$

Indeed $p_{WB}\le p+(1-p)/(v+1)$. For the upper assertion when $v\ge s$, the one-step estimate in [Integral.lean](BerryB/Integral.lean) gives $G_1(A,B)\ge u-q$. When $v<s$ and $c\ge a+1$, both updated means of $B$ exceed $p$. Thus $Q_0(A,B)=q-p$, and $G_1(A,B)\ge p-q>u-q$. In both cases $F_1(A,B)\le F_0(DA,B)$.

For $m\ge1$, expand the exchange equation and use $WDA=DWA$ to obtain

$$
 \begin{aligned}
 H_m-L_m={}&qH_{m-1}(A,WB)+(1-q)H_{m-1}(A,DB)\\
            &-uL_{m-1}(WA,B)-(1-u)L_{m-1}(DA,B).
 \end{aligned} \tag{2}
$$

For $c\ge a+1$ each term has the required sign by induction. Now suppose $a\le c<a+1$. Only $L_m\ge0$ is needed and we may assume $J_m(DA,B)=D_*>0$. Coordinate order forces $d>b+1$, hence $v>M$. In (2) the term at $WB$ and that at $DA$ have the desired signs by induction. The term at $DB$ is nonpositive since $F_m(A,DB)=0$ by coordinate order.

It remains to show $L_{m-1}(WA,B)\ge0$. With $K=Q_{m-1}(WA,B)$,

$$
                 J_m(WA,B)\ge zT+(1-z)R-K .
$$

If $K=0$, the first adjacent-count bound makes this at least $(1+1/M)R$. If $K>0$, then $G_{m-1}(WA,WB)<0$ by coordinate order. Since $s<v$, the shorter Berry hypothesis forces $p_{WB}>z$. Consequently $q>p$, as otherwise $q+(1-q)/(v+1)\le z$. The second adjacent-count bound gives $T\ge2R$. With $S=J_{m-1}(DDA,B)$, induction gives $D_*\ge(1+1/M)S$. Therefore

$$
 K\le Q_{m-1}(DA,B)=uR+(1-u)S-D_*\le uR .
$$

It follows that $J_m(WA,B)\ge(1+z-u)R=(1+1/M)R$, as required. Equation (2) finishes the induction.

[Contact.lean](BerryB/Contact.lean) proves the theorem as `BerryUniform.Contact.descent` and its consequence as `BerryUniform.Contact.inactive`. Applying this at an unbounded sequence of horizons still requires the indicated shorter Berry cases.

# Two expected successes in Berry's finite Bernoulli problem

OpenAI Codex developed the mathematical argument for Jonathan Radeck on 29 and 30 December 2026. Lean 4.33.1 has checked the [two-success theorem](UniformTwo.lean), [quantitative bound](BerryB/Quantitative.lean) and [equivalence](BerryB.lean) over the OMA definitions. The [verification notes](KERNEL.md) explain the weaker numerical estimates used in the independent kernel certificate. The prose proof has not been peer reviewed.

## Statement and scope

For independent beta priors $A=(a,b),B=(c,d)$ with positive real shapes let
$s=a+b,\ v=c+d,\ x=a/s,\ y=c/v$.
Write $G_n(A,B)$ for the value of playing the first arm now and optimizing thereafter minus that of playing the second now and optimizing thereafter, with $n+1$ observations in total.

**Theorem.** For every nonnegative integer $n$,

$$
             s\le v,\qquad x\ge y,\qquad ny\le2
             \quad\Longrightarrow\quad G_n(A,B)\ge0.               \tag{1}
$$

The bound multiplies the number of pulls *after* the first by the **second** prior mean. It includes $ny=2$. This extends the $ny\le1$ result in [PR 405248](https://github.com/lefttosolve2/open-math-agents/pull/405248). It does not resolve the unrestricted conjecture or the entire high-mean step.

Write $X^+,X^-$ for the one-observation posteriors, $P_X$ for the corresponding expectation, and $J_n=[G_n]_+$, $F_n=[-G_n]_+$. The reward recursion gives

$$
 G_0=x-y,\qquad
 G_n=x-y+P_AV_n-P_BV_n,\qquad
 G_{n+1}=P_AJ_n-P_BF_n,                                         \tag{2}
$$

where $V_n$ is the optimal reward over $n$ pulls. In particular switching the arms changes the sign of $G_n$. We use coordinate monotonicity of $G$ under an increase in the success shape or a decrease in the failure shape of $A$, and the reverse order for $B$. For $V$, improving either arm increases value weakly. A free observation can be ignored, so $P_AV_n\ge V_n$ and similarly for $B$. These facts follow directly as in Section 1 of our [earlier proof](https://github.com/lefttosolve2/open-math-agents/pull/405248). An opponent posterior mean after $r$ observations of that arm alone will be written $Q_r(B)$, including $Q_0(B)=y$.

We prove (1) by strong induction on $n$. The [public R3 reduction](https://github.com/lefttosolve2/open-math-agents/blob/0da719936bfebac71be30b726121552f7dc031c0/reductions/finance-berry-two-armed-bandit.R3.lean) proves the range $n\le v-s+4$, so assume $n\ge5$. It suffices to prove the case $x=y=p$, by lowering the first mean at fixed mass. In particular $p\le2/5$. All uses of (1) at a shorter index are indicated below.

## 1. Two moment bounds

Use $\Phi(d,V)=(d+\sqrt{d^2+V})/2$ for $V\ge0$. This increases weakly in both arguments. For an integrable finite random variable $Z$ of variance at most $V$ and mean $d$, the identity $2[Z]_+=Z+|Z|$ gives $\mathbb E[Z]_+\le\Phi(d,V)$.

**Adaptive variance.** Take two arms $X,Y$ of masses at least $S>0$, with starting means $\xi,\upsilon$. Under any policy write $X_i,Y_i$ for the two posterior means after $i$ total observations. For $r\ge1$ let

$$
 W_i=S\,\mathbb E[Y_i-X_i]_+,\qquad W=\frac1r\sum_{i=0}^{r-1}W_i,
 \qquad t=\frac{r-1}{S}.
$$

Then

$$
 W\le\Phi\left(S(\upsilon-\xi)+\frac{t}{4+2t},
                  \frac{tS\xi}{2+t/2}\right),
 \qquad V_r(X,Y)\le r\xi+rW/S                                  \tag{3}
$$

where the second assertion uses an optimal policy for $W$. For $r=0$ the value bound holds with $W=0$.

To prove (3), the difference $Y_i-X_i$ is a martingale. At a pull of a current arm of mean $z$ and mass $M$, its conditional increment variance is $z(1-z)/(M+1)^2\le z/(M+1)^2$. In the sum of expected conditional variances through time $i$, replace each $z$ by that arm's time-$i$ posterior mean inside the expectation. This is valid by conditioning on the pre-pull history, which determines the chosen arm and its current mass. If $N_X+N_Y=i$ are the two realized counts, then

$$
 \operatorname{Var}\big(S(Y_i-X_i)\big)
 \le S^2\mathbb E\left[
 X_i\sum_{k=1}^{N_X}\frac1{(S+k)^2}
 +Y_i\sum_{k=1}^{N_Y}\frac1{(S+k)^2}\right]
 \le \frac{i}{S+i/2}(S\xi+W_i).
$$

Indeed each sum is at most $N/[S(S+N)]$ by telescoping. The function $N/(S+N)$ is concave, and $\mathbb E\max(X_i,Y_i)=\xi+W_i/S$. Now mix over a uniform $i$ from $0$ to $r-1$. All means of the signed difference agree, so the mixture variance is the average of the variances. Concavity bounds the average of $i/(S+i/2)$ by $t/(2+t/2)$, and its maximum is $t/(1+t/2)$. Therefore

$$
 4W\big(W-S(\upsilon-\xi)\big)
 \le tS\xi/(2+t/2)+tW/(1+t/2).
$$

Solving the quadratic gives (3). The selected posterior mean is at most the maximum, proving the value assertion.

**The cost of a single added success.** Let $X,Z$ have common mass $S$, where $Z$ has exactly one more success and one fewer failure in its shapes than $X$. Both have positive shapes. Against any rival $B$, put $A_*=S J_r(Z,B)$, $B_*=S J_r(X,B)$, and $m_0=S(\mu X-y)$, where $\mu$ denotes the prior mean. If $V_*$ bounds $\operatorname{Var}(S Q_r(X))$, then

$$
 B_*\le\Phi(m_0,V_*),\qquad A_*\ge B_*,
 \qquad (A_*-B_*)(m_0^2+V_*)\ge \frac{S}{S+r} B_*^2.            \tag{4}
$$

For a pure $r$-draw path from $X$, consider the event $E$ that at *every* prefix of length $i$, including $0$ and $r$, the posterior of $X$ has positive gap against the unchanged $B$ at index $r-i$. Dropping the costs in (2), and stopping wherever this condition fails, gives
$B_*\le\mathbb E[S(Q_r(X)-y)\mathbf1_E]$.
It also gives $B_*\le\mathbb E[S(Q_r(X)-y)]_+$, with the positive part taken inside the expectation.

At an active prefix both gaps are positive by coordinate order. The gap difference is at least the average child $J$-difference under the predictive probabilities of $X$. This follows by replacing the higher success probability of $Z$ by that of $X$, and dropping the nonnegative difference in opponent costs. At an inactive prefix the $J$-difference is nonnegative. At any surviving leaf it is exactly $1/(S+r)$. Induction back to the root gives $A_*-B_*\ge S\Pr(E)/(S+r)$. Apply Cauchy–Schwarz to the preceding estimate of $B_*$. This proves (4), also when $B_*=0$.

For an arm of mean $z$ and mass $T$ the exact variance

$$
 \operatorname{Var}(Q_r)=\frac{z(1-z)r}{(T+1)(T+r)}             \tag{5}
$$

follows by conditioning the sum of $r$ outcomes on the latent probability. We may replace $T+1$ by $T$ for an upper bound.

## 2. A scalar inequality with an exact certificate

We state the scalar assertion separately to make the finite calculation independent of any bandit implementation. Take

$$
 \alpha\in[0,1],\quad p\in[0,2/5],\quad p<\rho\le2,\quad k\ge0,
 \quad 0\le H\le\min\left(2-\rho-2p,\,
          1-2p+k\frac{1+\alpha\rho}{1+2\alpha p}\right).
$$

Define

$$
 R=1+2\alpha p,\ f=1+\alpha k/R,\ C=(1+\alpha p)f,\quad
 g=R/(1+\alpha(\rho+p)),\quad d=k+2p,\quad D=d+(1-pf)g,
$$

$$
 w=p(1+\alpha)/R,\quad y'=p(1+\alpha D)/R,\quad
 \lambda=p(1+2\alpha)/(1+\alpha p),\quad e=[H-p]_+.
$$

Assume $pf,w,y'<1$. Put

$$
 V_B=\frac{(1-w)(1+\alpha)H}{R+\alpha H},\qquad
 V_T=\frac{(1-y')g^2(1+\alpha D)H}{R+\alpha H g},
 \qquad \delta=\frac{\alpha e}{4R+2\alpha e}.
$$

Write

$$
 W_X=\Phi\left(1-D+\delta,\frac{e(1+\alpha D)}{2R+\alpha e/2}\right),\quad
 W_Z=\Phi\left(D-2+\delta,\frac{e(1+2\alpha)}{2R+\alpha e/2}\right),
$$

$$
 A_0=[2-d-HfW_Z]_+,\quad
 F_0=D-\frac{p+HW_X}{1+\alpha p},\quad
 B_1=\Phi(1-d,V_B),\quad T_1=\Phi(D-2-\lambda,V_T).
$$

**Scalar lemma.** Suppose real $A_*,B_*$ satisfy

$$
 A_*\ge\max(A_0,B_*),\quad B_1\ge B_*\ge\max(0,CF_0),
 \qquad
 (A_*-B_*)\big((1-d)^2+V_B\big)\ge \frac{R}{R+\alpha H}B_*^2 .
                                                                    \tag{6}
$$

Then

$$
                     (1+\alpha)A_*-B_*\ge C T_1.                \tag{7}
$$

First $k\ge3$ is impossible. In that case $D\ge d\ge3$, $\delta\le1/4$, $e\le2$, and the variance argument of $W_X$ is at most $1+D$. Since $\Phi(-z,V)\le V/(4z)$ for $z>0$, we have $W_X\le (1+D)/(4(D-5/4))\le4/7$. Thus $F_0\ge3-2/5-8/7>1$ while $B_1\le4/(4\cdot2)=1/2$. This contradicts (6).

For $0\le k\le3$, [certificate.py](tests/certificate.py) verifies the inequality on the entire closed outer box in four variables $(\alpha,p,\rho,k)$, with $H$ eliminated by its upper bound. Only exact integers, rational fractions and integer square roots rounded upwards are used. Run
    python3 -B tests/certificate.py

The independent rational verification covers 3,781 leaves at maximum depth 27. Here is the full logic of the certificate. Split a closed interval at its rational midpoint retaining both endpoints in the two subintervals. Discard boxes violating the domain. In a retained box replace $H$ by the upper bound obtained by minimizing the two upper expressions in its constraint. The upper bounds on $V_B,V_T,\delta,W_X,W_Z$ use the monotonicity of $h/(z+b h)$ in $h$ for $z>0,b\ge0$, with nonnegative factors bounded separately elsewhere. The code names the upper bound on $H$ by M, and uses lower or upper endpoints according to the signs. The square root is bounded by the next dyadic number with denominator $2^{32}$, followed by an exact squaring check.

For clarity write $L,U$ on expressions for their computed lower and upper bounds. Put $Q=U(C T_1)$. Reject a box as inconsistent if $L(C)[L(F_0)]_+>U(B_1)$. A direct proof is available if either
$(1+L(\alpha)) L(A_0)-U(B_1)\ge Q$ or $L(\alpha)L(A_0)\ge Q$.
Otherwise a violation of (7) would force

$$
 B_*\ge b_0=\max(0,L(C)[L(F_0)]_+,(1+L(\alpha))L(A_0)-Q).
$$

Reject an inconsistent box if $b_0>U(B_1)$. If $L(\alpha)b_0\ge Q$, use $A_*\ge B_*$. Otherwise write $m=U((1-d)^2+V_B)$. When $m>0$, (6) suffices as soon as

$$
 (1+L(\alpha)) L(R)b_0^2\ \ge\
 (Q-L(\alpha)b_0)m\big(U(R)+U(\alpha)U(H)\big).
$$

Indeed $A_*-B_*\ge0$, so we can enlarge the second moment in (6) to $m$. These are all accepting cases. The program subdivides every other box or exits with an error at the depth limit.

## 3. Application to the one-failure estimate

In this section take $A=(a,b)$ of mean $p=a/s\le2/5$, and $B=(c,d_B)$ of mean $y=c/v$. The letter $d$ without a subscript will denote the scalar variable in Section 2. Write

$$
 j=v-s,\qquad u=\frac a{s+1},\quad z=\frac{a+1}{s+1},\quad
 L=\frac{a+2}{s+1}.
$$

Suppose $a>1,\ m\ge1,\ 0<\eta\le1,\ j\ge0,\ c\ge a+\eta$ and

$$
 y\ge p,\quad p(m+1+j)\le1+\eta,\quad
 G_m(A^-,B)>0,\quad
 uJ_{m-1}(A^{-+},B)\ge yF_{m-1}(A^-,B^+).                     \tag{8}
$$

The last comparison will come from induction. We claim

$$
 zJ_{m-1}(A^{++},B)-uJ_{m-1}(A^{-+},B)
        \ \ge\ y\,\mathbb E[(Q_{m-1}(B^+)-L)_+].               \tag{9}
$$

First $j>1+\eta$, since otherwise $B$ dominates $A^-$ in coordinate order. Put $S=s+2,\ r=m-1,\ X=A^{-+},\ Z=A^{++}$. In the scalar lemma use

$$
 \alpha=1/a,\quad \rho=pj,\quad k=S(y-p),\quad H=rp .
$$

Then $R=pS/a$, $f=y/p$, $C=y/u$, $g=S/(v+1)$, $d=Sy-a$, $D=S\mu(B^+)-a$, $w=\mu X$, $y'=\mu(B^+)$, $\lambda=SL-a-2$. Both constraints on $H$ follow from $H+\rho+2p\le1+\eta$, since $\eta\le1$ and
$c-a=\rho+k(1+\alpha\rho)/R\ge\eta$.

Define $A_*,B_*$ by (4) and let $F_*=S F_r(A^-,B^+)$. Formula (5) bounds the variances of $S Q_r(X),S Q_r(B^+)$ by $V_B,V_T$ respectively. Therefore (4) gives the upper bound on $B_*$ and the last part of (6), and

$$
 S\,\mathbb E[(Q_r(B^+)-L)_+]\le T_1.
$$

To see $A_*\ge A_0$, the benefit of observing $B$ for free at $(Z,B)$ is at most $y(V_r(Z,B^+)-r\mu Z)$. Indeed the failure child cannot improve value, and $V_r(Z,B)\ge r\mu Z$. Use (3) on $Z,B^+$, whose masses are at least $S$. Its upper bound on $W$ is exactly $W_Z$, since $t=\alpha e/R$ for $r\ge1$. Hence (2) gives $A_*\ge [2-d-ry W_Z]_+=A_0$. Likewise the free-observation benefit of $A^-$ at $(A^-,B^+)$ is at most $u(V_r(X,B^+)-r\mu(B^+))$, where (3) now uses $B^+$ as the baseline and $X$ as the other arm. This gives
$F_*\ge D-u-ru W_X=F_0$.
For $r=0$ the terms with $r$ vanish and the same bounds are immediate. The last condition in (8) gives $B_*\ge C F_*$. The scalar lemma applies. Multiply (7) by $u/S$, using $z=(1+\alpha)u$, to obtain (9).

## 4. An induction for a loss after one observation

Keep the outer induction assumption that (1) holds at every index below $n$. For any integer $1\le l<n$, assume

$$
 p=\mu A\le2/5,\quad j=v-s\ge0,\quad 0<\eta\le1,\quad
 c\ge a+\eta,\qquad p(l+j)\le1+\eta.                            \tag{10}
$$

The parameter $\eta$ may be fractional. Let $\beta=p$ for $a\le1$ and $\beta=0$ otherwise. With the notation of Section 3 define

$$
 K_l=F_l(A,B)-(1+\beta)F_{l-1}(A^-,B)+pF_{l-1}(A^+,B).
$$

We prove simultaneously

$$
 K_l\le \begin{cases}
 0,&a\le1,\\
 p\,\mathbb E[(Q_{l-1}(B)-L)_+],&a>1,
 \end{cases}
 \quad
 y\ge p\quad\Longrightarrow\quad
 J_l(A,B)\ge(1-p)J_{l-1}(A^-,B).                                \tag{11}
$$

If $y<p$, the shorter case (1) gives $F_l(A,B)=0$, since $ly<lp\le2$. Now $K_l\le0$ by coordinate order. Otherwise take $y\ge p$ and introduce

$$
 T_l=P_BF_{l-1}(A,B)-pJ_{l-1}(A^+,B)
          -(1+\beta)F_{l-1}(A^-,B)+pF_{l-1}(A^+,B).
$$

Then $K_l\le[T_l]_+$ directly from (2) if $F_l>0$, and by coordinate order otherwise. For $l=1$ the second assertion of (11) is immediate, as $y>u$. Direct subtraction gives

$$
 T_1=\mathbb E[(p-Q_1(B))_+]+p(y-L)-\beta(y-u).
$$

The expectation is at most $p/(v+1)$, since $y\ge p$ and the failure mean is at least $pv/(v+1)$. For $a\le1$ this gives $T_1\le p/(v+1)-2p/(s+1)<0$. For $a>1$, if the expectation is positive then $y<p(1+1/v)\le z$. Indeed $p\le2/5,\ s=a/p>5/2$ imply $p\le s/(2s+1)\le v/(s+v+1)$. Thus $T_1\le0$ in that case, and the bound follows directly if the expectation is zero.

Write $l=m+1$ and assume (11) through $m$. We have

$$
 J_m(A^-,B)\ge(1-u)J_{m-1}(A^{--},B).
$$

If $j\ge1$, use (11) after one failure, with $u\le p,\ j$ replaced by $j-1$, and $y\ge p\ge u$. If $j<1$, $B$ dominates $A^{--}$ in coordinate order. Expanding (2) at the two children of the first arm gives the identity

$$
\begin{aligned}
 T_{m+1}={}&P_BK_m-(1+\beta)
       \big(J_m(A^-,B)-(1-u)J_{m-1}(A^{--},B)\big)\\
 &+(p+\beta)uJ_{m-1}(A^{-+},B)-pzJ_{m-1}(A^{++},B).
\end{aligned}
$$

The second line is nonpositive by coordinate order, using $2u\le z$ when $a\le1$. The assumptions on $K_m$ are preserved by both observations of $B$, so averaging gives the first assertion of (11).

For the second assertion it suffices to show $T_{m+1}\le0$ when $G_m(A^-,B)>0$. The case $a\le1$ is already established. Otherwise (2) and the preceding induction estimate at $A^-$ give the final inequality in (8). Since $G_m(A,B^-)\ge G_m(A^-,B)>0$, we have $K_m(A,B^-)\le0$. Thus

$$
 P_BK_m\le py\,\mathbb E[(Q_{m-1}(B^+)-L)_+].
$$

The second line of the identity is now at most the negative of that upper bound by (9). This proves (11). In particular when $G_{l-1}(A^-,B)>0$, (11) and (2) give

$$
 pJ_{l-1}(A^+,B)\ \ge\ P_BF_{l-1}(A,B).                        \tag{12}
$$

Here (12) is used only when $y\ge p$.

## 5. Matched histories and the first passage below the mean

Return to common mean $p$ and initial masses $s\le t$. Put $X_w=(pw,(1-p)w)$ and let $X_w^{i,k}$ denote its posterior after $i$ observations with $k$ successes. In this section $i,j,k,\ell,h$ are integers. Write $A_w=X_w^{i,k}$ and $Y=X_t^{j,\ell}$. When $k\ge pi$ the first-arm means satisfy $\mu A_s\ge\mu A_t\ge p$.

**Both histories contain a success.** If $k,\ell\ge1,\ k\ge pi,\ i+j+h\le n$, we have

$$
                         G_h(A_s,Y)\ge G_h(A_t,Y).               \tag{13}
$$

Induct on $h$. At $h=0$ this is the mean comparison. For the two opponent children the history condition is unchanged and the first-arm success also preserves it. A first-arm failure can only cause trouble when $k<p(i+1)$. Then $k=1$, since $np\le2$, and $j<1/p<i+1$. As $\ell\ge1$, the opponent has mean at least $p$, whereas $A_t^-$ has mean below $p$ and greater mass than the opponent. Thus $J_{h-1}(A_t^-,Y)=0$ by the shorter case of (1) with the arms reversed. This suffices for comparison of the failure contributions. Use (2) and the ordering of the first-arm success and failure children to compare their probabilities. This proves (13).

**The opponent is untouched.** For $k\ge1,\ k\ge pi,\ i+h\le n$, we claim

$$
                       J_h(A_s,X_t)\ge J_h(A_t,X_t).             \tag{14}
$$

Induct on $h$, the initial case being immediate. Suppose $h>0$ and $J_h(A_t,X_t)>0$. As above the first-arm children are ordered by induction, with the same argument for a failure crossing $p$, now against $X_t$ itself. The opponent-success cost is ordered by (13). Consequently

$$
 P_{A_s}J_{h-1}(A_s,X_t)-pF_{h-1}(A_s,X_t^+)
                 \ \ge\ G_h(A_t,X_t)>0.                         \tag{15}
$$

We show $F_{h-1}(A_s,X_t^-)=0$. If $s+i\le t$, this follows immediately by (1) at the shorter index, since $\mu A_s\ge p>\mu X_t^-$. Otherwise apply (12) with the arms interchanged, to the fresh $X_t$ against $A_s$, with $l=h,\ j'=s+i-t>0$ and
$\eta=\min(1,k-p(t-s))>0$.
Indeed $k-p(t-s)\ge p j'$, the success shape of $A_s$ is $pt+k-p(t-s)$, and $p(h+j')\le 2-p(t-s)\le1+\eta$ because $k\ge1$. Also $h<n$. If the asserted cost were positive, (12) and antisymmetry would contradict (15). Hence (15) is exactly the required gap comparison when its right side is positive. This proves (14).

**Fresh first arm.** If $j\ge1,\ \ell\ge1,\ h+j\le n$, then

$$
                         F_h(X_s,Y)\le F_h(X_t,Y).               \tag{16}
$$

Induct on $h$, starting with equality at zero. If $\mu Y<p$, the shorter case of (1) gives $F_h(X_s,Y)=0$. Otherwise, when this cost is positive, drop the subtracted first-arm failure term in (2). Apply induction at both opponent children and (13) after the first-arm success. This gives the upper bound

$$
                      P_YF_{h-1}(X_t,Y)-pJ_{h-1}(X_t^+,Y).
$$

When $G_{h-1}(X_t^-,Y)\le0$, this equals $-G_h(X_t,Y)$ and is at most $F_h(X_t,Y)$. Otherwise it is nonpositive by (12) with $l=h,\eta=1$. This proves (16).

Finally the shorter case (1) gives $F_{n-1}(X_s,X_t^-)=0$. Apply (2), (14) with one success and (16) with $Y=X_t^+$. We obtain

$$
 G_n(X_s,X_t)\ge pJ_{n-1}(X_t^+,X_t)-pF_{n-1}(X_t,X_t^+)=0
$$

by antisymmetry. This completes the induction.

## 6. A lower bound and exact ties

We can now use (1) at every horizon in its stated range. For an arm $U$, let $U_i$ be its posterior after $i$ successes, $\tau_i(U)=\mu U_i$, and $\pi_i(U)=\prod_{r=0}^{i-1}\tau_r(U)$. Define

$$
 L_n(A,B)=\pi_n(A)(\tau_n(A)-\tau_n(B)).
$$

We prove for the original, possibly unequal means and $s\le t,\ x\ge y,\ ny\le2$ that

$$
                        G_n(A,B)\ge L_n(A,B).                   \tag{17}
$$

First remove the restriction $p\le2/5$ from the use of (14) and (16). In Section 5 this restriction enters only through (12). Whenever (12) is needed, (10) holds apart from that restriction, $y\ge p$ and $G_{l-1}(A^-,B)>0$ in the local notation of Section 4. Necessarily $l-1\ge2$. Indeed $G_0(A^-,B)<0$, and, writing $u=\mu A^-$, the positive expectation in the exchange formula for $G_1(A^-,B)$ is at most $u/s=p-u$. This follows because the second failure gives zero positive part and $\mu A^{-+}-y\le 1/s$. The negative expectation is at least $y-u$ by convexity. Also $j>1+\eta$ by coordinate order. Consequently $p(4+\eta)\le1+\eta$, hence $p\le2/5$. For (14) the remaining case where the first arm has smaller or equal mass uses (1) directly. These arguments justify the same comparisons at all short horizons.

Write $R=B$. Introduce the arm $E=(ys,(1-y)s)$, which is dominated by $A$ in coordinate order. For $i\ge1,\ h+i=n$, put $U=A_i$ and $C=R_i$. Then

$$
                   J_h(U,R)\ \ge\ J_h(C,R)+L_h(U,C).            \tag{18}
$$

At $h=0$ both signed gaps are nonnegative, giving equality. Suppose $h>0$. For the success children use (18) with $i+1,h-1$. For the failure children use (14) for the matched records on $E,R$, followed by coordinate order. If $\mu C^-<y$, the reference positive part is zero by (1) at the shorter horizon with the arms reversed. Since $\mu U\ge\mu C$, shifting probability toward the larger reference child can only improve the comparison. More explicitly, writing $w=\mu U,\ v=\mu C$ and taking $H,K$ to be the success and failure reference positive parts, the extra term is $(w-v)(H-K)\ge0$. The surplus propagated from the success child is exactly $wL_{h-1}(U^+,C^+)=L_h(U,C)$.

The cost against $R^+$ is no larger for $U$ than for $C$, by (13) and coordinate order. Against $R^-$ the cost for $U$ is zero. When $s+i\le t$, use (1), and otherwise $U$ has at most the failure shape of $R$ and at least its success shape. The reference gap $G_h(C,R)$ is nonnegative by coordinate order. This proves (18) by (2).

For $n\ge1$, apply (18) at $i=1$. By (16) and coordinate order,

$$
 F_{n-1}(A,R^+)\le F_{n-1}(R,R^+)=J_{n-1}(R^+,R).
$$

Also $F_{n-1}(A,R^-)=0$ by (1). In (2) we may drop the nonnegative contribution after an initial failure of $A$. The reference terms leave $(x-y)J_{n-1}(R^+,R)\ge0$, so the remaining gain is at least $xL_{n-1}(A^+,R^+)=L_n(A,R)$. This proves (17). For $n=0$ it is an identity.

Finally

$$
 \tau_n(A)-\tau_n(B)=
 \frac{(x-y)s(t+n)+n(1-y)(t-s)}{(s+n)(t+n)}.
$$

Every factor in $\pi_n(A)$ is positive. Thus the action gap is strictly positive if $x>y$ or if $n>0$ and $s<t$. In the remaining cases the actions tie by equality of the initial means at $n=0$, or by identical priors. This proves the claimed tie criterion.

## 7. A single remaining comparison

For clarity this section concerns the full OMA beta-prior question. Let the starting means agree, $x=y=p$, let $s<t$, and put $n=k+1$. If the shorter comparison $G_k(A,B)\ge0$ holds, coordinate order in (2) gives

$$
 G_{k+1}(A,B)=pG_k(A^+,B)+(1-p)J_k(A^-,B)-pF_k(A,B^+).
$$

When $G_k(A,B^+)\ge0$ the right-hand side is nonnegative. In the other case nonnegativity is equivalent to

$$
       a(-G_k(A,B^+))\le aG_k(A^+,B)+bJ_k(A^-,B).              \tag{19}
$$

The remaining proposition asks for (19) only under the above hypotheses and $np>2,\ s+n>t+4$. It is H3 of [Peng’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/408779).

The full conjecture implies (19) by the displayed identity. Conversely, induct on the horizon at fixed equal means and strictly ordered masses. The initial comparison is equality. For $np\le2$ use (1). For $s+n\le t+4$ use the R3 theorem. In the remaining region the identity and (19) give the step. Equal masses at equal means give identical arms, and lowering the better mean at fixed mass recovers the ordered-mean statement. This establishes the equivalence. The proof leaves (19) open under exactly the hypotheses of `Late`.

See [SOURCES.md](SOURCES.md) for prior results, including the earlier asymptotic all-success comparison, and [KERNEL.md](KERNEL.md) for the relation between the two numerical certificates.
